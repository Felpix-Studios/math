#!/usr/bin/env python3
"""Compare independent statements and recheck the external dependencies.

Use run after the main build and verify. The comparison has no project
library on Lean's search path. It reads just the listed objects. The
separate dependency traversal covers every declaration in the build.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MAIN = '71c15a5bd7edb11e23aba2d690283726a4de0b8c448c9abb945b7522e03d4a85'
TOOLS = {
    'ExternalClosure.lean': '0414a3efc87c6c0d060e87ecfe31f4c7f784c878d75e7dccfa5af62576a919df',
    'Inspect.lean': '807dea977171b09f069ce21cf11a488e8d7f0dd253a54940b8ad5acc5db9ea38',
    'Specification.lean': '0768ff333a1c2d78c96407595679c6d482b258f599421cd816a382695393ba0f',
}
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
BAD = 'Lean.ofReduceBool'

# The object order and comparison names correspond to Inspect.lean.
ROOT = 'SphericalCodes'
OBJECTS = ['EndStatement', 'PaperStatements', ROOT]
CONSTRUCTORS = ['EndStatement.StochasticPair.mk', 'SC.Pairing.mk', 'SC.Projected.mk',
                'SC.Limit.Sample.mk']
DEFINITIONS = ['EndStatement.ρ', 'SC.Capacity.excess', 'SC.Capacity.boundary']
DEFINITIONS += ['PaperStatements.Interval.' + name for name in (
    'Acts', 'Admissible', 'OperatorLimit', 'WeakLimit', 'trace', 'OnCell', 'Reciprocal', 'Grid')]
THEOREMS = [ROOT + '.' + name for name in (
    'theorem_1_1', 'all_orders_no_log', 'theorem_1_2', 'theorem_1_3', 'corollary_1_4',
    'theorem_3_1', 'proposition_3_4', 'proposition_3_6', 'stability_sharp', 'proposition_4_1',
    'corollary_4_2', 'proposition_4_3', 'lemma_5_1', 'theorem_6_1_interval', 'theorem_6_1_minimum',
    'theorem_7_1_interval', 'corollary_7_2_interval', 'theorem_7_3_interval', 'theorem_8_1',
    'proposition_10_1', 'corollary_10_3', 'antipodal_absolute', 'proposition_11_1',
    'unpaired_example', 'corollary_12_1', 'corollary_12_2', 'kappa_two_interval',
    'antipodal_minimum_interval', 'lemma_A_1', 'lemma_A_2')]
# The seven operator or auxiliary formulations also undergo full proof replay.
REFORMULATIONS = {ROOT + '.' + name for name in (
    'theorem_6_1', 'kernel_minimum', 'theorem_7_1', 'corollary_7_2', 'theorem_7_3',
    'kappa_two', 'antipodal_minimum')}
GROUPS = [('CONSTRUCTOR', CONSTRUCTORS), ('DEFINITION', DEFINITIONS), ('THEOREM', THEOREMS)]
TYPES = ''.join(f'{kind}\t{name}\tMATCH\tREJECTED\n' for kind, names in GROUPS for name in names)
TYPES += f'END\t{len(THEOREMS)}\t{len(DEFINITIONS)}\t{len(CONSTRUCTORS)}\n'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    require(p.is_file() and p.resolve() == p, 'missing or indirect file ' + str(p))
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def load_checker(root):
    main = root / 'scripts/check.py'
    require(digest(main) == MAIN, 'unexpected main checker')
    for name, pin in TOOLS.items():
        require(digest(HERE / name) == pin, 'changed ' + name)
    spec = importlib.util.spec_from_file_location('proof_checker', main)
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    require(api.HERE == root and api.ROOT == ROOT and api.STANDARD == set(AXIOMS),
            'incompatible checker')
    return api


def parse(api, counts, repeated, trace, comparison):
    require(comparison == TYPES, 'wrong statement comparison or negative control')
    lines = trace.splitlines()
    require(trace.endswith('\n') and lines == trace[:-1].split('\n'),
            'truncated or malformed traversal')
    expected = ['REJECTED\t' + BAD]
    expected += [f'LOCAL\t{n}\t{d}\t{t}' for n, (d, t) in counts.items()]
    expected += ['EXPORT\t' + name for name in api.TARGETS]
    require(lines[:-4] == expected, 'incomplete traversal, export or control mismatch')
    require(sorted(lines[-4:-1]) == ['ASSUMPTION\t' + k for k in AXIOMS], 'wrong assumptions')
    end = lines[-1].split('\t')
    keys = 'modules declarations distinct local_edges roots external external_edges shared'.split()
    require(len(end) == len(keys)+1 and end[0] == 'END', 'missing totals')
    totals = dict(zip(keys, (api.natural(k) for k in end[1:]), strict=True))
    require(totals['modules'] == len(counts) and
            totals['declarations'] == sum(d for d, _ in counts.values()), 'wrong totals')
    # Kernel replay counts each copy of a theorem already in its environment.
    # A local name which also occurs in the external libraries therefore has
    # one extra copy in the replay tally. The raw traversal counts such names.
    n, d, r, e = (totals[k] for k in ('distinct', 'declarations', 'roots', 'external'))
    a, b, shared = (totals[k] for k in ('local_edges', 'external_edges', 'shared'))
    require(0 < max(pair[0] for pair in counts.values()) <= n <= d and
            n == d - repeated + shared and shared <= min(r, n, repeated) and
            0 < r <= e and len(AXIOMS) <= e and 0 < a <= d * (n + r) and
            r <= a + shared and e - r <= b <= e * e and b > 0, 'invalid dependency counts')
    return totals


def controls(api, counts, repeated, trace, comparison):
    lines = trace.splitlines(keepends=True)
    distinct = lines[-1].split('\t')
    distinct[3] = str(api.natural(distinct[3]) - 1)
    row = f'THEOREM\t{THEOREMS[0]}\tMATCH\tREJECTED\n'
    damaged = [
        (trace[:-1], comparison),
        (trace.replace('\n', '\u2028', 1), comparison),
        (''.join(lines[1:]), comparison),
        (''.join(lines[:-1]), comparison),
        (''.join(lines[:1] + lines[2:]), comparison),
        (''.join(lines[:1] + [lines[2]] + lines[2:]), comparison),
        (trace.replace('EXPORT\t', 'UNVERIFIED\t', 1), comparison),
        (''.join(lines[:-2] + ['ASSUMPTION\t' + BAD + '\n', lines[-1]]), comparison),
        (''.join(lines[:-2] + [lines[-3], lines[-1]]), comparison),
        (trace[:-1] + '.5\n', comparison),
        (trace.replace('END\t', 'END\t0\t', 1), comparison),
        (''.join(lines[:-1]) + '\t'.join(distinct), comparison),
        (trace, comparison.replace(row, '', 1)),
        (trace, comparison.replace(row, row + row, 1)),
        (trace, comparison.replace(THEOREMS[0], 'Other', 1)),
        (trace, comparison.replace('MATCH', 'MISMATCH', 1)),
        (trace, comparison.replace('REJECTED', 'ACCEPTED', 1)),
        (trace, comparison + comparison),
        (trace, comparison[:-1]),
        (trace, comparison.replace('END\t', 'END\t0\t', 1)),
    ]
    for rows, text in damaged:
        try:
            parse(api, counts, repeated, rows, text)
        except ValueError:
            continue
        raise ValueError('accepted a damaged cross-check')
    return len(damaged)


def examine(api, out, counts, repeated):
    parts = ['Specification.olean', 'reference.log', 'compare.log', 'trace.tsv']
    pins = {k: digest(out / k) for k in parts}
    require((out / parts[0]).stat().st_size > 0 and not (out / parts[1]).read_bytes(),
            'missing reference or unexpected compiler output')
    comparison = (out / parts[2]).read_bytes().decode('utf-8')
    trace = (out / parts[3]).read_bytes().decode('utf-8')
    stats = parse(api, counts, repeated, trace, comparison)
    negatives = controls(api, counts, repeated, trace, comparison)
    comparisons = sum(len(names) for _, names in GROUPS)
    return dict(comparisons=comparisons, theorem_types=THEOREMS, definitions=DEFINITIONS,
                constructors=CONSTRUCTORS, negative_type_tests=comparisons,
                exports=len(api.TARGETS), external_negative_test=BAD, assumptions=AXIOMS,
                traversal=stats, damaged_reports_rejected=negatives, files=pins)


def proof(api, build):
    man, order, files, tools = api.inspector()
    api.process(build, 'verify', man, order, files, tools)
    cfg = api.environment(man)
    require(api.same(cfg, api.read(build / 'config.json')['compiler']), 'library change')
    report = api.read(build / 'verified.json')
    expected = set(THEOREMS) | REFORMULATIONS
    require(len(expected) == len(THEOREMS) + len(REFORMULATIONS) == len(api.TARGETS) and
            expected == set(api.TARGETS) == set(report['targets']) and
            all(sorted(v) == AXIOMS for v in report['targets'].values()), 'unexpected targets')
    require(order[-1] == ROOT and all(k in order for k in OBJECTS), 'missing comparison object')
    closure = (build / 'audit/closure.tsv').read_bytes().decode('utf-8')
    counts = api.check_closure(order, closure)
    record = dict(checker=MAIN, tools=TOOLS, cross=digest(HERE / 'cross.py'),
                  verification=digest(build / 'verified.json'), configuration=digest(build / 'config.json'),
                  plan=digest(build / 'audit/plan.tsv'))
    imports = ','.join(man['modules'][ROOT]['imports'])
    return record, cfg, counts, report['repeated_theorems'], imports


def run(api, out, build, cfg, imports):
    ref = out / 'Specification.olean'
    api.compiler(cfg, 'Specification', HERE, ref, True, [], out / 'reference.log')
    objects = [build / 'obj' / api.module_path(k, '.olean') for k in OBJECTS]
    args = [('Inspect.lean', [ref, *objects, imports], 'compare.log'),
            ('ExternalClosure.lean', [build / 'audit/plan.tsv', BAD, *api.TARGETS], 'trace.tsv')]
    for program, inputs, name in args:
        with (out / name).open('xb') as f:
            subprocess.run([cfg['lean'], '-j1', '-s65536', '--run', str(HERE/program), *map(str, inputs)],
                           cwd=out, env=api.lean_env(cfg), stdout=f, stderr=subprocess.STDOUT, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['run', 'verify'])
    p.add_argument('build', type=Path)
    p.add_argument('out', type=Path, help='Use a new directory for run')
    a = p.parse_args()
    root = HERE.parents[1]
    build, out = a.build.resolve(), a.out.resolve()
    require(out != build and not out.is_relative_to(root) and
            not out.is_relative_to(build), 'choose a separate diagnostic directory')
    api = load_checker(root)
    meta, cfg, counts, repeated, imports = proof(api, build)
    if a.action == 'run':
        out.mkdir()
        run(api, out, build, cfg, imports)
        require(api.same(meta, proof(api, build)[0]), 'proof changed during check')
    result = dict(inputs=meta, **examine(api, out, counts, repeated))
    path = out / 'cross.json'
    if a.action == 'run':
        api.write(path, result)
    require(api.same(result, api.read(path)), 'wrong saved diagnostic result')
    print(json.dumps({k:v for k,v in result.items() if k not in ('inputs','files')}, indent=2))


if __name__ == '__main__':
    main()
