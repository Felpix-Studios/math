# Checking the formalization

Run these commands from [the package directory](../). The full check
compiles every local module from source. It requires no earlier project
objects, numerical evidence or records of an author run.

## Requirements

Use a POSIX shell, Python 3.11 or later, Git and elan with Lean and Lake
on the search path. The [toolchain](../lean-toolchain) selects Lean 4.33.1.
The [Lake manifest](../lake-manifest.json) pins Mathlib 4.33.1 at
`0df444a360eaa60ab8c11dca51a86af692955474` and locks its dependencies.
The first download requires network access. Use paths without tabs,
newlines or colons. These characters separate fields in the replay plan
or entries in the library search path.

Allow room for the toolchain and compiled libraries. The clean proof
build used about 26 MiB in addition to the libraries. The driver checks
for at least 2 GiB of free space before compiling each module. A separate
Lake build keeps its own objects and generated files in `.lake/build`.

## Full check

```sh
scripts/check.sh
```

The [wrapper](../scripts/check.sh) verifies the source inventory, obtains
the locked libraries, builds and replays the proof and runs the independent
checks. It needs two unused paths beside the package directory. Require
exit zero and inspect `../gs-kernel-build/verified.json` and
`../gs-cross/cross.json`.

| Command | What it does |
|---|---|
| `scripts/check.sh sources` | Use Python alone to check source hashes, imports, reachability, replay order, worker reservations and pinned inputs. |
| `scripts/check.sh` | Build the proof, audit the declarations, replay the proofs, compare statements and trace external dependencies. |
| `scripts/check.sh resume` | Validate completed modules, continue the build and run the audits. Use this before a supplementary directory exists. |
| `scripts/check.sh verify` | Validate both sets of saved results against the files on disk. This does not repeat compilation, replay or the supplementary computations. |

Set `PYTHON` to choose a different interpreter. To export the proof and
its documentation to a fresh directory outside the package, run
`python3 -I -B scripts/check.py export ../gs-source`.

For ordinary Lean development, use `lake build EndStatement PaperStatements`
to check the two statement files and `lake build` to build the
`GraphSphericity` target. These are alternative entry points for compilation.
The separate audits and replay are part of `scripts/check.sh`.

### Parallel builds

The default is one worker. Set `GS_THREADS` to an integer from 1 to 32
to compile independent modules in parallel. For a large machine use

```sh
GS_THREADS=32 scripts/check.sh
```

The [worker map](../worker-map.json) reserves one thread per ready
module. The driver sets `-j1` and disables asynchronous elaboration
inside each module. It starts a dependent module only after accepting
the records of all its imports. Parallelism varies with the dependency
graph. The longest local import chain has 15 modules. Grouping modules
by the length of the longest chain ending there gives up to 13 independent
modules in one group. Memory use grows with the number of simultaneous
compiler processes. Reduce the worker count on smaller machines. Kernel replay
always follows the order in the [manifest](../scripts/manifest.json).
With the locked libraries installed, the clean check took about
one minute with 32 workers on a 32-thread Linux machine.

### Running the stages individually

Run the following commands in order, stopping on any failure.

```sh
set -e
lake exe cache get
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
python3 -I -B scripts/check.py build ../gs-kernel-build
python3 -I -B scripts/check.py verify ../gs-kernel-build
python3 -I -B scripts/type-audit/cross.py run ../gs-kernel-build ../gs-cross
python3 -I -B scripts/type-audit/cross.py verify ../gs-kernel-build ../gs-cross
```

If the locked external libraries are already installed, export `LEAN_PATH`
with their compiled library directories and skip the two Lake commands.
For the wrapper use `GS_USE_LEAN_PATH=1 scripts/check.sh`. Use the same
environment for `resume` and `verify`. Exclude project objects from the
search path. The driver removes this package's `.lake/build/lib/lean`
directory and rejects local modules on the remaining path.

### Pausing and resuming

Create an empty file `../gs-kernel-build/STOP` to stop between modules or
before the audit. Allow active modules to finish. After the process exits,
remove the marker and run `scripts/check.sh resume` from the same checkout
with the same compiler and libraries. The driver validates completed
records before starting more jobs. An interrupted replay starts over.

If only the supplementary run was interrupted, keep the proof build and
run the last two Python commands above, using a new directory in place of
`../gs-cross` in both commands. A partial transcript cannot be verified.

## What the kernel checks

The [driver](../scripts/check.py) compares the manifest with the source
tree and stages the modules under their original Lean names. A compilation
record identifies the source, imported objects, output, exit status and
log. [AuditClosure.lean](../scripts/audit/AuditClosure.lean) examines
every local declaration. [ReplayLocal.lean](../scripts/audit/ReplayLocal.lean)
starts from the external libraries alone at trust level zero. It first
checks that the kernel rejects `True.intro` as a proof of `False`.
It then replays the local declarations in dependency order. Repeated
theorems are checked again under fresh names. Generated recursion
companions are checked separately. The primary transcripts are
`audit/closure.tsv` and `audit/replay.tsv` under the build directory.

| Clean check | Count |
|---|---:|
| Local modules including the three entry files | 70 |
| Declaration entries | 851 |
| Theorem entries | 647 |
| Distinct local names | 845 |
| Repeated theorems checked under fresh names | 6 |
| Generated recursion companions | 0 |
| Named axiom reports | 18 |
| Added axioms, nonstandard axiom dependencies and unsafe declarations | 0 |
| Damaged primary reports rejected | 18 |

The 18 [named theorems](../GraphSphericity.lean) each report exactly
`propext`, `Classical.choice` and `Quot.sound`. No proof depends on
`native_decide`. The driver compares counts per module across the census,
replay and supplementary traversal. Run a fresh build to repeat the
kernel check. Saved records alone do not establish a proof.

## Independent statement and dependency checks

The [supplementary driver](../scripts/type-audit/cross.py) verifies the
primary records before and after the diagnostic run. Its programs supply
no declarations to the proof. [Specification.lean](../scripts/type-audit/Specification.lean)
imports Mathlib alone. [Inspect.lean](../scripts/type-audit/Inspect.lean)
checks the statements by kernel definitional equality against the
independent specification. Each comparison must also reject a deliberate
change to the specification.

| Comparison | Scope |
|---|---|
| 12 definitions | Every definition in [EndStatement.lean](../EndStatement.lean), including both thresholds, the signed code and the projected dimension |
| 5 theorem types | Maximum, balanced biclique, universal dimension and Theorems 1.1 and 1.2 |
| 7 theorem types | Threshold equivalence, attainment, upper and lower bounds, arbitrary extensions, the one-vertex case and short or long assignments |
| 6 theorem types | Lemmas 2.1, 3.1 (finite strict case), 3.2 and 4.1, the code dimension bound and the two-sided cut |

Expect 30 matches and 30 rejections in `compare.log`. The changes include
allowing coincident sites, changing a strict threshold to a weak one,
rounding the larger part down, replacing an induced copy by a subgraph,
accepting equality in the odd bound, dividing the cut bound by three
instead of two and replacing $1.95$ by $1.96$ in the loss estimate.
The general Hilbert space statement of Lemma 3.1 is proved by
[`move_hilbert`](../GraphSphericity/Time/Move.lean#L52) and covered by
kernel replay. The separate type comparison checks its specialization
to the finite, strict case used by the biclique argument. See the
[index](INDEX.md) for the proof of each result.

[ExternalClosure.lean](../scripts/type-audit/ExternalClosure.lean) first
checks that it detects `Lean.ofReduceBool`. It then follows references
from local declarations into external types, bodies and recursor rules.
The traversal must find exactly the same three standard axioms. In the
clean check `trace.tsv` and `cross.json` recorded 39,217 external
declarations visited. The driver rejected 20 damaged supplementary
reports.

## Optional scalar checks

The [SymPy script](../check.py) checks the Section 4 scalar comparisons
separately. The Lean proof and both audits run without it. To repeat
these checks with SymPy installed, use `python3 -B -O check.py`.
Expect `PASS` and six rows giving $m$ and the integer parts of the
leading coefficient $a$ and $4ac-b^2$ for the quadratic $ap^2+bp+c$.

```text
1 69 15
3 126 3
5 191 13
7 263 59
9 343 131
11 431 196
```
