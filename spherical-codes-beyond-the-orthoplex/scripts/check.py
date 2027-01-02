#!/usr/bin/env python3
"""Build from Lean sources, inspect every declaration and replay it in the kernel.

Use Python 3.11 or later. Only trusted external libraries belong on LEAN_PATH.
Every project object is built in the selected directory.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
INDEX = 'scripts/manifest.json'
ROOT = 'SphericalCodes'
ENTRY = ('EndStatement', 'PaperStatements', ROOT)
WORKERS = 'SC_THREADS'
LEAN = '4.33.1'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
# Release pins begin
MANIFEST = 'c3f7f2abfbcc9ae3352f5c6182b85a63edfb1cbab2b27233c59488a13f1d6367'
TARGETS = [
    'SphericalCodes.theorem_1_1',
    'SphericalCodes.all_orders_no_log',
    'SphericalCodes.theorem_1_2',
    'SphericalCodes.theorem_1_3',
    'SphericalCodes.corollary_1_4',
    'SphericalCodes.theorem_3_1',
    'SphericalCodes.proposition_3_4',
    'SphericalCodes.proposition_3_6',
    'SphericalCodes.stability_sharp',
    'SphericalCodes.proposition_4_1',
    'SphericalCodes.corollary_4_2',
    'SphericalCodes.proposition_4_3',
    'SphericalCodes.lemma_5_1',
    'SphericalCodes.theorem_6_1',
    'SphericalCodes.theorem_6_1_minimum',
    'SphericalCodes.kernel_minimum',
    'SphericalCodes.theorem_7_1',
    'SphericalCodes.corollary_7_2',
    'SphericalCodes.theorem_7_3',
    'SphericalCodes.theorem_6_1_interval',
    'SphericalCodes.theorem_7_1_interval',
    'SphericalCodes.corollary_7_2_interval',
    'SphericalCodes.theorem_7_3_interval',
    'SphericalCodes.theorem_8_1',
    'SphericalCodes.proposition_10_1',
    'SphericalCodes.corollary_10_3',
    'SphericalCodes.antipodal_absolute',
    'SphericalCodes.proposition_11_1',
    'SphericalCodes.unpaired_example',
    'SphericalCodes.corollary_12_1',
    'SphericalCodes.corollary_12_2',
    'SphericalCodes.kappa_two',
    'SphericalCodes.antipodal_minimum',
    'SphericalCodes.kappa_two_interval',
    'SphericalCodes.antipodal_minimum_interval',
    'SphericalCodes.lemma_A_1',
    'SphericalCodes.lemma_A_2',
]
# Release pins end

AUDITS = ('AuditClosure.lean', 'ReplayLocal.lean')
PINS = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'worker-map.json',
        'scripts/check.sh', 'scripts/type-audit/Specification.lean',
        'scripts/type-audit/ExternalClosure.lean', 'scripts/type-audit/Inspect.lean')
SUPPLEMENTS = ('README.md', 'paper.pdf', 'paper.tex', 'scripts/check.py',
               'scripts/type-audit/cross.py')
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
MOD = r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*'
IMP = re.compile(r'(?m)^import +([A-Za-z0-9_.]+)$')
FORBIDDEN = re.compile(
    r'\b(?:native_decide|sorry|sorryAx|implemented_by|ofReduceBool|ofReduceNat|'
    r'skipKernelTC|trustCompiler|axiom|admit|unsafe|include_str|__dir__|FilePath)\b|'
    r'\+native\b|IO\.FS\.|(?m:^\s*(?:opaque|extern|partial|prelude|public import|private import)\s)')
REPORT = re.compile(r"(?m)^'([^\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
RESERVED = {'Init', 'Std', 'Lean', 'Mathlib', 'Report', 'AuditClosure', 'ReplayLocal',
            'Lake', 'Batteries', 'Qq', 'Aesop', 'ProofWidgets', 'ImportGraph',
            'LeanSearchClient', 'Plausible', 'LeanChecker', 'LeanIR', 'Leanc', 'LakeMain'}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    def distinct(pairs):
        d = dict(pairs)
        need(len(d) == len(pairs), 'duplicate JSON key')
        return d
    def invalid_number(text):
        raise ValueError('nonfinite number ' + text)
    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=distinct,
                      parse_constant=invalid_number)

def same(first, second):
    # A Boolean or floating point value must never stand in for an exit code.
    def canonical(record):
        return json.dumps(record, sort_keys=True, allow_nan=False)
    return canonical(first) == canonical(second)

def write(path, data):
    tmp = path.with_suffix(path.suffix + '.part')
    tmp.write_text(json.dumps(data, sort_keys=True, indent=1) + '\n', encoding='utf-8')
    tmp.replace(path)

def natural(text):
    need(re.fullmatch('0|[1-9][0-9]*', text), 'invalid count')
    return int(text)

def package_key(entry):
    """Lean may stop at a directory or any path named PACKAGE.olean."""
    name = entry.name.casefold()
    for suffix in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'):
        if name.endswith(suffix):
            return name.removesuffix(suffix)
    return name if entry.is_dir() else None


def module_path(name, suffix):
    return '/'.join(name.split('.')) + suffix

def imports(name, text):
    found = IMP.findall(text)
    need(len(set(found)) == len(found) == len(re.findall(r'(?m)^\s*import\s', text)),
         'ambiguous imports in ' + name)
    if FORBIDDEN.search(text):
        # This is a source lint. The declaration audit and kernel replay
        # below inspect the actual dependencies of the compiled proofs.
        code = re.sub(r'/-(?s:.*?)-/|--[^\n]*', '', text)
        need(not FORBIDDEN.search(code), 'prohibited proof feature in ' + name)
    need(not re.search(r'/Users/|\.\./', text), 'non-local reference in ' + name)
    return found

def graph_for(man):
    rows = man['modules']
    return {n: [d for d in r['imports'] if d in rows] for n, r in rows.items()}

def order_for(man):
    rows = man['modules']
    need(set(ENTRY) <= rows.keys() and all(re.fullmatch(MOD, n) and
         (n in ENTRY or n.startswith(ROOT + '.')) for n in rows), 'unexpected module names')
    need(len({n.casefold() for n in rows}) == len(rows) and
         not {n.casefold() for n in ENTRY} & {n.casefold() for n in RESERVED},
         'ambiguous or reserved module name')
    need(all(type(r['imports']) is list and len(set(r['imports'])) == len(r['imports'])
             for r in rows.values()), 'invalid import list')
    libs = {'Init'} | {d for r in rows.values() for d in r['imports'] if d not in rows}
    need(sorted(libs) == man['external'] and all(
        re.fullmatch(r'(?:Mathlib|Lean|Init|Std)(?:\.[A-Za-z0-9_]+)*', k) for k in libs),
         'unexpected library or missing local import')
    graph = graph_for(man)
    need(not graph['EndStatement'] and graph['PaperStatements'] == ['EndStatement']
         and 'PaperStatements' in graph[ROOT], 'unexpected public statement dependencies')
    missing = [ROOT]
    used = set()
    while missing:
        name = missing.pop()
        if name not in used:
            used.add(name)
            missing.extend(graph[name])
    need(used == set(rows), f'unreachable from {ROOT}: {sorted(rows.keys() - used)}')
    order = man['order']
    need(type(order) is list and len(order) == len(rows) and set(order) == set(rows),
         'invalid replay coverage')
    seen = set()
    for name in order:
        need(set(graph[name]) <= seen, 'replay order error at ' + name)
        seen.add(name)
    return order

def checked_file(base, name, record):
    p = base / name
    need(record['path'] == name and p.is_file() and p.resolve() == p.absolute(),
         'unexpected, missing or indirect input ' + name)
    need(type(record['bytes']) is int and 0 < record['bytes'] == p.stat().st_size and
         digest(p) == record['sha256'], 'input mismatch in ' + name)
    return p

def toolchain(base, man):
    need(set(man['pins']) == set(PINS), 'wrong release pins')
    for name in PINS:
        checked_file(base, name, man['pins'][name])
    need((base / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v' + LEAN,
         'toolchain version mismatch')
    packages = read(base / 'lake-manifest.json')['packages']
    need([e['rev'] for e in packages if e['name'] == 'mathlib'] == [MATHLIB],
         'Mathlib revision mismatch')
    need(same(read(base / 'worker-map.json'), dict.fromkeys(man['modules'], 1)),
         'expected a one-thread reservation for every module')

def input_inventory(root):
    """Ignore only regular Finder metadata. Never follow links or stage it."""
    need(root.is_dir() and not root.is_symlink(), 'missing or indirect directory ' + str(root))
    actual = set()
    for q in root.rglob('*'):
        need(not q.is_symlink(), 'indirect package member ' + str(q))
        if q.is_dir():
            continue
        need(q.is_file(), 'nonregular package member ' + str(q))
        if q.name != '.DS_Store':
            actual.add(q.relative_to(root).as_posix())
    return actual

def supplements(base):
    docs = sorted('docs/' + p for p in input_inventory(base / 'docs'))
    need(docs and all(p.endswith('.md') for p in docs), 'unexpected documentation inventory')
    return [*SUPPLEMENTS, *docs]

def inspector(base=HERE):
    index = base / INDEX
    need(index.is_file() and index.resolve() == index.absolute(), 'missing or indirect proof manifest')
    need(digest(index) == MANIFEST, 'changed proof manifest')
    man = read(index)
    need(man['format'] == 'lean-kernel-1' and man['lean'] == LEAN and man['mathlib'] == MATHLIB
         and man['root'] == ROOT, 'unsupported proof inventory')
    toolchain(base, man)
    order = order_for(man)
    files = {}
    for n in order:
        record = man['modules'][n]
        name = module_path(n, '.lean')
        p = checked_file(base, name, record)
        need(imports(n, p.read_text(encoding='utf-8')) == record['imports'], 'wrong imports in ' + n)
        files[name] = p
    need(TARGETS and man['targets'] == TARGETS and len(TARGETS) == len(set(TARGETS)),
         'incorrect theorem targets')
    need(set(man['audit']) == set(AUDITS), 'wrong audit files')
    tools = {n: checked_file(base, 'scripts/audit/' + n, man['audit'][n]) for n in AUDITS}
    need({p.name for p in base.glob('*.lean')} == {n + '.lean' for n in ENTRY},
         'unexpected top-level Lean file')
    need(input_inventory(base / ROOT) == {s.removeprefix(ROOT + '/') for s in files
         if s.startswith(ROOT + '/')}, 'extra file or missing input under ' + ROOT)
    extras = supplements(base)
    for name in extras:
        p = base / name
        need(p.is_file() and p.resolve() == p.absolute(), 'missing or indirect file ' + name)
    expected = {p.removeprefix('scripts/') for p in (INDEX, *PINS, *extras)
                if p.startswith('scripts/')}
    expected.update('audit/' + n for n in AUDITS)
    need(input_inventory(base / 'scripts') == expected, 'extra file or missing input in scripts')
    return man, order, files, tools

def environment(man, root=HERE):
    for name in ('LD_PRELOAD','DYLD_INSERT_LIBRARIES','LEAN_PLUGIN_PATH'):
        need(not os.environ.get(name), 'remove override ' + name)
    cmd = shutil.which('lean')
    need(cmd, 'put Lean on PATH')
    prefix = Path(subprocess.check_output([cmd, '--print-prefix'], cwd=root, text=True).strip())
    lean = prefix / 'bin/lean'
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    need(version.startswith('Lean (version ' + LEAN + ','), 'Lean version mismatch')
    libs = list(dict.fromkeys(Path(p).resolve() for p in os.environ.get('LEAN_PATH', '').split(os.pathsep)
                              if p and Path(p).is_dir()))
    # Lake also puts the package's own build products on LEAN_PATH.
    # A previous local Lake build must never supply part of this proof.
    libs = [p for p in libs if p != (root / '.lake/build/lib/lean').resolve()]
    need(libs, 'set LEAN_PATH to the built external libraries')
    local = set(ENTRY) | {'AuditClosure', 'ReplayLocal', 'Report'}
    roots = list(dict.fromkeys([*libs, (prefix / 'lib/lean').resolve()]))
    local_names = {n.casefold() for n in local}
    for p in roots:
        packages = {package_key(f) for f in p.iterdir()}
        need(not packages & local_names, 'local objects in ' + str(p))
    external = {}
    for name in man['external']:
        suffix = Path(*name.split('.')).with_suffix('.olean')
        package = name.split('.')[0]
        dirs = [p for p in roots if (p / package).is_dir() or (p / (package + '.olean')).exists()]
        need(len(dirs) == 1 and (dirs[0] / suffix).is_file(), 'missing or ambiguous external object ' + name)
        external[name] = digest(dirs[0] / suffix)
    return {'version': version, 'lean': str(lean), 'lean_sha256': digest(lean),
            'libraries': list(map(str, libs)), 'external': external}

def workers():
    value = natural(os.environ.get(WORKERS, '1'))
    need(1 <= value <= 32, WORKERS + ' must be an integer from 1 to 32')
    return value

def lean_env(cfg, local=()):
    env = {k:v for k,v in os.environ.items() if not k.startswith('LEAN_')}
    env['LEAN_PATH'] = os.pathsep.join([*map(str, local), *cfg['libraries']])
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_SYSROOT'] = str(Path(cfg['lean']).parents[1])
    env['PATH'] = str(Path(cfg['lean']).parent) + os.pathsep + env.get('PATH', '')
    return env

def check_report(text, required=()):
    need(not re.search(r'\b(?:sorry|sorryAx|native_decide)\b|: error(?:\(|:)', text), 'bad compiler output')
    reports = {}
    for name, names in REPORT.findall(text):
        axioms = names.split(', ') if names else []
        need(len(axioms) == len(set(axioms)) and set(axioms) <= STANDARD, 'unexpected axiom in ' + name)
        if name in reports:
            need(reports[name] == axioms, 'inconsistent axiom report')
        reports[name] = axioms
    for name in required:
        need(name in reports and set(reports[name]) == STANDARD, 'missing or wrong proof scope ' + name)
    if required:
        need(len(REPORT.findall(text)) == len(required), 'incorrect number of target reports')
        need(text.endswith('\n') and len(text.splitlines()) == len(required) and
             all(REPORT.fullmatch(row) for row in text[:-1].split('\n')),
             'unexpected output in the target axiom report')
    return reports

def report_count(path):
    return len(re.findall(rb'(?m)^#print axioms ', path.read_bytes()))

def transcript(text):
    lines = text.splitlines()
    need(text.endswith('\n') and lines == text[:-1].split('\n'), 'malformed transcript')
    return lines

def census_for(order, text):
    lines = transcript(text)
    need(len(lines) == len(order) + 1 and lines[-1] == 'END_CLOSURE', 'incomplete axiom audit')
    counts = {}
    for name, row in zip(order, lines[:-1], strict=True):
        f = row.split('\t')
        need(len(f) == 8 and f[:2] == ['MODULE', name] and f[4:7] == ['0','0','0'],
             'unexpected postulate, dependency or unsafe declaration in ' + name)
        declarations, theorems, companions = map(natural, [f[2], f[3], f[7]])
        need(theorems + companions <= declarations and name not in counts,
             'inconsistent census in ' + name)
        counts[name] = (declarations, theorems, companions)
    need(counts[ROOT][1] >= len(TARGETS), 'missing public theorems')
    return counts

def check_closure(order, text):
    """The supplementary raw dependency traversal compares both totals per module."""
    return {name: pair[:2] for name, pair in census_for(order, text).items()}

def check_replay(rows, order, text, census):
    lines = transcript(text)
    need(lines and lines[0] == 'CONTROL\tdeclTypeMismatch', 'missing invalid-proof control')
    need(lines[-1] == 'END_REPLAY\t' + str(len(order)), 'incomplete kernel replay')
    pos = 0
    repeated = companions = 0
    copies, partials = set(), set()
    for line in lines[1:-1]:
        need(pos < len(order), 'extra replay data')
        name = order[pos]
        f = line.split('\t')
        need(len(f) >= 2 and f[1] == name, 'replay order mismatch at ' + name)
        if f[0] in ('REPEATED','COMPANION'):
            need(len(f) == 3 and f[2] and f[2].endswith('._unsafe_rec') == (f[0] == 'COMPANION'),
                 'wrong replay tag in ' + name)
            group = partials if f[0] == 'COMPANION' else copies
            need(f[2] not in group, 'duplicate replay tag in ' + name)
            group.add(f[2])
            continue
        need(len(f) == 8 and f[0] == 'REPLAY' and f[4] == '0', 'unchecked declaration in ' + name)
        a, b, c = census[name]
        need((natural(f[2]), natural(f[3]), natural(f[6])) == (a, b, c),
             'kernel and census disagree in ' + name)
        need(natural(f[5]) == len(copies) <= b and len(partials) == c,
             'wrong duplicate or companion checks in ' + name)
        need(f[7].split(',') == ['Init','Init', *rows[name]['imports']],
             'object imports differ from source in ' + name)
        repeated += len(copies)
        companions += len(partials)
        copies.clear()
        partials.clear()
        pos += 1
    need(pos == len(order), 'unreplayed modules')
    return {'modules': len(order), 'declarations': sum(c[0] for c in census.values()),
            'theorems': sum(c[1] for c in census.values()), 'local_axioms': 0,
            'repeated_theorems': repeated, 'recursion_companions': companions,
            'nonstandard_dependencies': 0, 'unsafe_declarations': 0, 'invalid_proof_rejected': True}

def reject_controls(rows, order, closure, replay, census):
    """Check damaged transcripts, including builds with no recursion companions."""
    count = 0
    def rejected(f, *args):
        nonlocal count
        try:
            f(*args)
        except ValueError:
            count += 1
            return
        raise ValueError('accepted a deliberately corrupted audit')

    head, tail = closure.split('\n', 1)
    def damaged(index, value):
        fields = head.split('\t')
        fields[index] = value
        return '\t'.join(fields) + '\n' + tail

    for s in [closure[:-1], closure.split('END_CLOSURE')[0],
              closure.replace('MODULE\t', 'MISSING\t', 1),
              damaged(4, '1'), damaged(5, '1'), damaged(6, '1'), damaged(4, '0.5')]:
        rejected(census_for, order, s)
    first = 'REPLAY\t' + order[0] + '\t'
    for s in [replay[:-1],
              replay.replace(first, 'COMPANION\t' + order[0] + '\ttest._unsafe_rec\n' + first, 1),
              replay.replace(first, 'REPEATED\t' + order[0] + '\ttest.copy\n' + first, 1),
              replay.replace(first, first + '0\t', 1),
              replay.replace('declTypeMismatch','noRejection',1),
              replay.split('END_REPLAY')[0],
              replay.replace('Init,Init','Init,ExtraLibrary',1),
              replay.replace('REPLAY\t','AXIOM\t',1)]:
        rejected(check_replay, rows, order, s, census)
    rejected(check_report, "'test' depends on axioms: [propext, fictitious]\n")
    rejected(check_report, '', TARGETS)
    valid = ''.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                    for n in TARGETS)
    rejected(check_report, valid + 'unexpected text\n', TARGETS)
    return count

def copy_checked(p, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        tmp = target.with_suffix(target.suffix + '.part')
        shutil.copyfile(p, tmp)
        tmp.replace(target)
    need(target.is_file() and not target.is_symlink() and digest(p) == digest(target), 'bad copy ' + str(p))

def export(out, files, tools):
    need(not out.exists(), 'select an unused export path')
    out.mkdir(parents=True)
    for p in (*files.values(), *tools.values()):
        copy_checked(p, out / p.relative_to(HERE))
    for n in (INDEX, *PINS, *supplements(HERE)):
        copy_checked(HERE / n, out / n)
    (out / 'scripts/check.sh').chmod(0o755)
    inspector(out)
    print('Standalone export verified', out, flush=True)

def compiler(cfg, name, src, target, serial, libs, log):
    """Run a single Lean thread per compiler process."""
    command = [cfg['lean'], '-j1', '-s65536']
    if serial:
        command.append('-DElab.async=false')
    command += ['-o', str(target), module_path(name, '.lean')]
    with log.open('wb') as f:
        code = subprocess.call(command, env=lean_env(cfg, libs), cwd=src, stdout=f,
                               stderr=subprocess.STDOUT)
    if code or not target.is_file():
        print(log.read_text(encoding='utf-8', errors='replace')[-3000:], flush=True)
        raise ValueError(f'failed compilation of {name}, exit {code}, log {log}')

def record(name, row, target, log, deps):
    need(target.is_file() and target.stat().st_size and not target.is_symlink(), 'missing object ' + name)
    reports = check_report(log.read_text(encoding='utf-8'), TARGETS if name == ROOT else ())
    return {'module': name, 'source': row['sha256'], 'deps': deps, 'serial': True,
            'object': digest(target), 'log': digest(log), 'reports': reports, 'exit': 0}

def schedule(order, graph, run, accept):
    """One reserved worker per ready module. Only the coordinator releases dependents."""
    budget = workers()
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    rank = {n: i for i, n in enumerate(order)}
    ready, active = set(), {}
    with ThreadPoolExecutor(max_workers=budget) as pool:
        while sorter.is_active():
            ready.update(sorter.get_ready())
            for name in sorted(ready, key=rank.get)[:budget-len(active)]:
                active[pool.submit(run, name)] = name
                ready.remove(name)
            need(active, 'no runnable module')
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                accept(name, future.result())
                sorter.done(name)
    need(not ready and not active, 'incomplete schedule')

def build_sources(out, cfg, man, order, files, verify_only):
    obj = out / 'obj'
    objects = {module_path(n, '.olean') for n in order}
    need(input_inventory(obj) <= objects, 'extra build object')
    folders = {p for s in objects for p in (obj / s).parents if p.is_relative_to(obj)}
    need(all(not p.is_dir() or p in folders for p in obj.rglob('*')), 'extra object directory')
    logs = {n + '.log' for n in order}
    receipts = {n + '.json' for n in order}
    need(input_inventory(out / 'logs') <= logs, 'extra build log')
    need(input_inventory(out / 'receipts') <= receipts | {s + '.part' for s in receipts},
         'extra receipt')
    graph = graph_for(man)
    done = {}
    hashes = {}

    def module(name, saved):
        row = man['modules'][name]
        need(all(n in done for n in graph[name]), 'missing receipt dependency of ' + name)
        deps = {n: done[n] for n in graph[name]}
        target = obj / module_path(name, '.olean')
        receipt = out / 'receipts' / (name + '.json')
        log = out / 'logs' / (name + '.log')
        source = files[module_path(name, '.lean')]
        if not saved:
            need(not (out / 'STOP').exists(), 'stop requested')
            need(shutil.disk_usage(out).free > 2**31, 'less than 2 GiB of free space')
            target.parent.mkdir(parents=True, exist_ok=True)
            compiler(cfg, name, out / 'src', target, True, [obj], log)
        need(digest(source) == row['sha256'], 'staged source changed in ' + name)
        result = record(name, row, target, log, deps)
        need(len(REPORT.findall(log.read_text(encoding='utf-8'))) == report_count(source),
             'wrong number of axiom reports for ' + name)
        if saved:
            need(same(read(receipt), result), 'stale compile record for ' + name)
        else:
            write(receipt, result)
        return result['object'], digest(receipt)

    def accept(name, pair):
        done[name], hashes[name] = pair
        if not verify_only:
            print(f'{len(done)}/{len(order)}', name, flush=True)

    # Finish checking prior work before releasing even independent jobs.
    for name in order:
        if (out / 'receipts' / (name + '.json')).exists():
            accept(name, module(name, True))
        else:
            need(not verify_only, 'missing receipt ' + name)
    pending = {n: [d for d in graph[n] if d not in done] for n in order if n not in done}
    if pending:
        schedule(order, pending, lambda name: module(name, False), accept)
    need(set(done) == set(hashes) == set(order), 'incomplete compile records')
    need(input_inventory(obj) == objects and input_inventory(out / 'logs') == logs and
         input_inventory(out / 'receipts') == receipts, 'unexpected compilation products')
    return hashes

def check_audit_files(out, *, partial):
    expected = {'Report.lean', 'plan.tsv', 'AuditClosure.olean', 'AuditClosure.log',
                'closure.tsv', 'replay.tsv'}
    present = input_inventory(out)
    need(present <= expected and (partial or present == expected) and
         not any(p.is_dir() for p in out.iterdir()), 'unexpected audit files')

def plans(man, order, objects, root=ROOT):
    report = f'import AuditClosure\nimport {root}\nauditAll "' + ' '.join(order) + '"\n'
    replay = ''.join('EXT\t' + n + '\n' for n in man['external'])
    replay += ''.join(f'LOCAL\t{n}\t{objects[n]}\n' for n in order)
    return report, replay

def audit_lean(out, cfg, man, order, tools, objects, libraries, root=ROOT):
    out.mkdir(parents=True, exist_ok=True)
    check_audit_files(out, partial=True)
    report, replay = plans(man, order, objects, root)
    (out / 'Report.lean').write_text(report,encoding='utf-8')
    (out / 'plan.tsv').write_text(replay,encoding='utf-8')
    compiler(cfg, 'AuditClosure', tools['AuditClosure.lean'].parent,
             out / 'AuditClosure.olean', True, [], out / 'AuditClosure.log')
    with (out / 'closure.tsv').open('wb') as f:
        subprocess.run([cfg['lean'],'-j1','-s65536','Report.lean'],cwd=out,check=True,
                       env=lean_env(cfg,[out,*libraries]),stdout=f,stderr=subprocess.STDOUT)
    check_closure(order, (out / 'closure.tsv').read_text(encoding='utf-8'))
    print('All-declaration axiom audit passed. Rechecking proofs in the kernel.',flush=True)
    # No project library on the search path. The driver reads each named object
    # explicitly and sends its declarations back to the stock Lean kernel.
    with (out / 'replay.tsv').open('wb') as f:
        subprocess.run([cfg['lean'],'-j1','-s65536','--run',str(tools['ReplayLocal.lean']),str(out / 'plan.tsv')],
                       cwd=out,check=True,env=lean_env(cfg),stdout=f,stderr=subprocess.STDOUT)

def audit_verify(out,man,order,objects,root=ROOT):
    check_audit_files(out, partial=False)
    report, plan = plans(man, order, objects, root)
    need((out / 'Report.lean').read_text(encoding='utf-8') == report and
         (out / 'plan.tsv').read_text(encoding='utf-8') == plan, 'wrong audit plan')
    closure = (out / 'closure.tsv').read_bytes().decode('utf-8')
    replay = (out / 'replay.tsv').read_bytes().decode('utf-8')
    counts = census_for(order,closure)
    result = check_replay(man['modules'],order,replay,counts)
    result['malformed_reports_rejected'] = reject_controls(man['modules'],order,closure,replay,counts)
    result['checks'] = {k:digest(out / k) for k in
        ('AuditClosure.olean','AuditClosure.log','Report.lean','plan.tsv','closure.tsv','replay.tsv')}
    return result

def process(out, mode, man, order, files, tools):
    workers()
    cfg = environment(man)
    verify = mode == 'verify'
    config = {'compiler':cfg, 'manifest':digest(HERE / INDEX),
              'checker':digest(Path(__file__).resolve()), 'root':str(HERE)}
    if mode == 'build':
        need(not out.exists(), 'use a new output directory or the resume command')
        out.mkdir(parents=True)
        for d in ('src','obj','logs','receipts'):
            (out / d).mkdir()
        write(out / 'config.json',config)
    else:
        need(same(read(out / 'config.json'), config), 'compiler, libraries or input changed')
    need(not (out / 'STOP').exists(), 'stop requested')
    # Preserve each qualified module name in both the source tree and object tree.
    input_inventory(out / 'src')
    selected = {}
    for name,p in files.items():
        q = out / 'src' / name
        if verify:
            need(q.is_file() and not q.is_symlink() and digest(p) == digest(q), 'changed staged file ' + name)
        else:
            copy_checked(p,q)
        selected[name] = q
    need(input_inventory(out / 'src') == set(selected), 'unexpected staged file')
    receipt_hashes = build_sources(out,cfg,man,order,selected,verify)
    objects = {n:out / 'obj' / module_path(n, '.olean') for n in order}
    if not verify:
        need(not (out / 'STOP').exists(), 'stop requested before the kernel audit')
        audit_lean(out / 'audit',cfg,man,order,tools,objects,[out / 'obj'])
    result = audit_verify(out / 'audit',man,order,objects)
    result['compiler'] = cfg['version']
    result['manifest'] = config['manifest']
    result['targets'] = read(out / 'receipts' / (ROOT + '.json'))['reports']
    need(set(result['targets']) == set(TARGETS), 'incomplete theorem reports')
    result['receipts'] = receipt_hashes
    if verify:
        need(same(read(out / 'verified.json'), result), 'verification receipt mismatch')
    else:
        need(receipt_hashes == build_sources(out,cfg,man,order,selected,True), 'objects changed during audit')
        need(all(digest(selected[n]) == digest(p) for n,p in files.items()), 'staged sources changed')
        need(same(inspector()[0], man) and same(environment(man), cfg), 'configuration changed during build')
        write(out / 'verified.json',result)
    print(json.dumps({k:v for k,v in result.items() if k not in ('receipts','checks')},indent=2))

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='mode',required=True)
    sub.add_parser('sources', help='validate pinned sources and the reachable module graph')
    for mode, msg in [('export','make a stand-alone source tree'),
                      ('build','compile from an empty directory, audit, and replay in the kernel'),
                      ('resume','validate completed modules and continue a partial build'),
                      ('verify','check existing products, dependencies, compiler logs and audit results')]:
        p = sub.add_parser(mode, help=msg)
        p.add_argument('directory',type=Path)
    a = ap.parse_args()
    man, order, files, tools = inspector()
    print('Verified',len(order),'local Lean sources',flush=True)
    if a.mode == 'sources':
        return
    out = a.directory.resolve()
    need(not any(c in str(out) for c in '\t\n\r' + os.pathsep), 'invalid output path')
    need(not out.is_relative_to(HERE), 'choose a directory outside the source package')
    if a.mode == 'export':
        export(out,files,tools)
    else:
        process(out,a.mode,man,order,files,tools)

if __name__ == '__main__':
    main()
