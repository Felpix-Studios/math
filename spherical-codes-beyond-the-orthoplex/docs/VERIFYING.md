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
build used about 170 MiB in addition to the libraries. The driver checks
for at least 2 GiB of free space before compiling each module. A separate
Lake build keeps its own objects and generated files in `.lake/build`.

## Full check

```sh
scripts/check.sh
```

The [wrapper](../scripts/check.sh) verifies the source inventory, obtains
the locked libraries, builds and replays the proof and runs the independent
checks. It needs two unused paths beside the package directory. Require
exit zero and inspect `../sc-kernel-build/verified.json` and
`../sc-cross/cross.json`.

| Command | What it does |
|---|---|
| `scripts/check.sh sources` | Use Python alone to check source hashes, imports, reachability, replay order, worker reservations and pinned inputs. |
| `scripts/check.sh` | Build the proof, audit the declarations, replay the proofs, compare statements and trace external dependencies. |
| `scripts/check.sh resume` | Validate completed modules, continue the build and run the audits. Use this before a supplementary directory exists. |
| `scripts/check.sh verify` | Validate both sets of saved results against the files on disk. This does not repeat compilation, replay or the supplementary computations. |

Set `PYTHON` to choose a different interpreter. To export the proof and
its documentation to a fresh directory outside the package, run
`python3 -I -B scripts/check.py export ../sc-source`.

For ordinary Lean development, use `lake build EndStatement PaperStatements`
to check the two statement files and `lake build` to build the
`SphericalCodes` target. These are alternative entry points for compilation.
The separate audits and replay are part of `scripts/check.sh`.

### Parallel builds

The default is one worker. Set `SC_THREADS` to an integer from 1 to 32
to compile independent modules in parallel. For a large machine use

```sh
SC_THREADS=32 scripts/check.sh
```

The [worker map](../worker-map.json) reserves one thread per ready
module. The driver sets `-j1` and disables asynchronous elaboration
inside each module. It starts a dependent module only after accepting
the records of all its imports. Parallelism varies with the dependency
graph. The longest local import chain has 21 modules. Grouping modules
by the length of the longest chain ending there gives up to 35 independent
modules in one group. Memory use grows with the number of simultaneous
compiler processes. Reduce the worker count on smaller machines. Kernel replay
always follows the order in the [manifest](../scripts/manifest.json).
With the locked libraries installed, the clean check took about
two and a half minutes with 32 workers on a 32-thread Linux machine.

### Running the stages individually

Run the following commands in order, stopping on any failure.

```sh
set -e
lake exe cache get
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
python3 -I -B scripts/check.py build ../sc-kernel-build
python3 -I -B scripts/check.py verify ../sc-kernel-build
python3 -I -B scripts/type-audit/cross.py run ../sc-kernel-build ../sc-cross
python3 -I -B scripts/type-audit/cross.py verify ../sc-kernel-build ../sc-cross
```

If the locked external libraries are already installed, export `LEAN_PATH`
with their compiled library directories and skip the two Lake commands.
For the wrapper use `SC_USE_LEAN_PATH=1 scripts/check.sh`. Use the same
environment for `resume` and `verify`. Exclude project objects from the
search path. The driver removes this package's `.lake/build/lib/lean`
directory and rejects local modules on the remaining path.

### Pausing and resuming

Create an empty file `../sc-kernel-build/STOP` to stop between modules or
before the audit. Allow active modules to finish. After the process exits,
remove the marker and run `scripts/check.sh resume` from the same checkout
with the same compiler and libraries. The driver validates completed
records before starting more jobs. An interrupted replay starts over.

If only the supplementary run was interrupted, keep the proof build and
run the last two Python commands above, using a new directory in place of
`../sc-cross` in both commands. A partial transcript cannot be verified.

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
| Local modules including the three entry files | 364 |
| Declaration entries | 5,792 |
| Theorem entries | 4,706 |
| Distinct local names | 5,766 |
| Repeated theorems checked under fresh names | 26 |
| Generated recursion companions | 1 |
| Named axiom reports | 37 |
| Added axioms, nonstandard axiom dependencies and unsafe declarations | 0 |
| Damaged primary reports rejected | 18 |

The 37 [named theorems](../SphericalCodes.lean) each report exactly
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
| 4 constructors | All fields of `StochasticPair`, `Pairing`, `Projected` and `Sample` |
| 3 definitions | The signed optimum `ρ`, the capacity excess and the boundary function |
| 8 definitions | Integral operators, admissibility, operator and weak limits, trace, cells, reciprocal parameters and the common grid |
| 5 theorem types | The two parts of Theorem 1.1, Theorems 1.2 and 1.3 and Corollary 1.4 |
| 4 theorem types | Theorem 3.1, Propositions 3.4 and 3.6 and the sharpness of the coefficient |
| 3 theorem types | Propositions 4.1 and 4.3 and Corollary 4.2 |
| 6 theorem types | Lemma 5.1, Theorem 6.1, its minimum, Theorem 7.1, Corollary 7.2 and Theorem 7.3 |
| 6 theorem types | Theorem 8.1, Proposition 10.1, Corollary 10.3, the antipodal construction, Proposition 11.1 and the unpaired example |
| 4 theorem types | Corollaries 12.1–12.3 and the bounds for the second constant |
| 2 theorem types | Lemmas A.1 and A.2 |

Expect 45 matches and 45 rejections in `compare.log`. The interval
comparisons use the original labels, finite projections and actual
rectangle values. Nine field projections are checked by position.
Examples of changes include replacing the signed product by its absolute
value, lowering the dimension cutoff, using the floor of half the excess,
transposing the mixed block, halving the gap coefficient and changing
the number of signs swapped at a step.

These comparisons cover all 30 public results whose statements use only
[EndStatement.lean](../EndStatement.lean) and [PaperStatements.lean](../PaperStatements.lean).
Seven additional exports restate results using the operator or finite
table definitions in the proof library. The driver accounts for all 37
names. Kernel replay and dependency tracing cover the entire library.

Read [`theorem_1_1`](../SphericalCodes.lean#L53) together with
[`all_orders_no_log`](../SphericalCodes.lean#L58) for Theorem 1.1.
The first includes the estimate of Appendix A. The second gives the
$O(d^{-7/2})$ error in (1.1). Both types are compared independently.
The [section index](INDEX.md) also links internal results such as the
full ceiling range in Proposition 3.4, the numerical constant in
Proposition 3.6 and the component proofs for Propositions 6.6 and B.1.
These are covered by replay. The 30 type comparisons apply only to the
listed public statements.

[ExternalClosure.lean](../scripts/type-audit/ExternalClosure.lean) first
checks that it detects `Lean.ofReduceBool`. It then follows references
from local declarations into external types, bodies and recursor rules.
The traversal must find exactly the same three standard axioms. In the
clean check `trace.tsv` and `cross.json` recorded 84,517 external
declarations visited. The driver rejected 20 damaged supplementary
reports.
