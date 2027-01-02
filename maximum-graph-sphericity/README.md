# Maximum sphericity of a graph on a given number of vertices

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Lean statements](EndStatement.lean) · [Verification guide](docs/VERIFYING.md)

The sphericity of a finite simple graph is the least dimension in which
its vertices can be placed at distinct points so that two vertices are
adjacent exactly when their distance is at most one. For every $N\ge2$
the greatest sphericity of an $N$-vertex graph is

$$
N-\left\lfloor\frac{N+5}{4}\right\rfloor.
$$

The complete bipartite graph with parts as equal as possible attains
the maximum. The Lean 4 formalization proves the upper bound for every
graph and the matching lower bound in every dimension. It includes a
strict bound for odd spherical codes.

**Start with [`EndStatement.lean`](EndStatement.lean).** It imports only
Mathlib and defines the representation, sphericity and extremal problems.
[`PaperStatements.lean`](PaperStatements.lean) imports only `EndStatement`
and states the results used for the graph bound and their consequences.
[`GraphSphericity.lean`](GraphSphericity.lean) proves the claims.
Lean and Mathlib are pinned at `v4.33.1`.

| Claim | Scope | Theorem in `GraphSphericity` |
|---|---|---|
| Theorem 1.1 | Maximum, both formulas and an extremizer | `theorem_1_1`, `maximum`, `balanced` |
| Universal dimension | Every graph and every assignment of short and long pairs | `universal`, `dichotomy` |
| Threshold conventions | Equivalence at each dimension and existence of the minimum | `strict_iff`, `attainment` |
| Upper bound | Sharing coordinates and realizing all graphs | `lemma_2_1`, `upper` |
| Lower bound | Change of time axis, projection and the balanced biclique | `lemma_3_1`, `lemma_3_2`, `lower` |
| Extremal examples | Arbitrary one-vertex extensions at $N=4k+3$ and the singleton case | `extension`, `one_vertex` |
| Theorem 1.2 | Odd spherical codes and the dimension consequence | `theorem_1_2`, `code_dimension` |
| Section 4 estimates | Both blocks of a single cut and the loss of matched pairs | `weighted_cut`, `lemma_4_1` |

## Main results

Write $a=\lfloor N/2\rfloor$ and $b=\lceil N/2\rceil$. Theorem 1.1 gives

$$
\max_{|V(G)|=N}\operatorname{sph}(G)
=\operatorname{sph}(K_{a,b})
=a-1+\lceil b/2\rceil
=N-\left\lfloor\frac{N+5}{4}\right\rfloor.
$$

The same number is the least dimension that realizes every assignment
of short and long distances to unordered pairs of distinct labels. Short
means strictly below one and long means strictly above one. For finite
graphs, a small uniform contraction makes the two definitions equivalent.
A single vertex has sphericity zero.

The maximizing graph need not be unique. At $N=4k+3$, add one vertex
with **any** neighborhood to $K_{2k+1,2k+1}$. The induced biclique already
requires the full dimension, so every resulting graph is extremal.

**Theorem 1.2.** Among any $2d+1$ unit vectors in $\mathbb R^d$ with
$d\ge1$, two distinct labels have inner product **strictly greater**
than $1/(2d+1)$. It follows that $q$ unit vectors with all distinct-pair
products strictly below $1/q$ require at least $\lceil q/2\rceil$
dimensions.

## How the proof works

Section 2 saves a coordinate for each pair of vertices placed on a shared
axis. The signs of triangles determine which pairs can be used together.
Small displacements set the distances on the required sides of one.
A final perturbation separates the sites.

Section 3 lifts a biclique representation to a space with one negative
direction. Lemma 3.1 ([`move_hilbert`](GraphSphericity/Time/Move.lean#L52)) changes the
time axis for an arbitrary family in a real Hilbert space, allowing zero
off-diagonal products. The graph proof uses the finite, strict case.
For one ordering $p,q$ of the part sizes, a representation in
dimension $D\le p+q-3$ gives $q$ unit vectors in dimension $D+1-p$ with
products below $1/(p+1)$. In the balanced case $q\le p+1$, so Theorem 1.2
and its dimension consequence give the required lower bound.

Section 4 proves Theorem 1.2 by comparing a fourth moment with the
midpoints of nearly opposite pairs. The last step reduces to six exact
quadratic discriminants. The [proof guide](docs/PROOF.md) explains these
arguments and their implementation in Lean. The [section index](docs/INDEX.md)
links the results to their statements and proofs.

## What a reader must trust

The graph problem uses these definitions from [`EndStatement.lean`](EndStatement.lean).

```lean
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Represents {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ x : V → Space d, Function.Injective x ∧
    ∀ i j, i ≠ j → (G.Adj i j ↔ dist (x i) (x j) ≤ 1)

def sphericity {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | Represents G d}

def bound (N : ℕ) : ℕ := N - (N+5)/4

def Maximum : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    IsGreatest (Set.range (fun G : SimpleGraph (Fin N) => sphericity G)) (bound N)
```

Natural number division implements the floor. [Attainment](GraphSphericity/Core/Upper.lean)
ensures that the infimum is a feasible dimension for every finite graph.
`IsGreatest` requires both a universal bound and an example attaining it.
The spherical code estimate uses signed products.

Read the statement of interest and the definitions it uses. Verification
relies on Lean's kernel, the installed toolchain and the locked libraries,
including Mathlib's definitions. The public theorems use only `propext`,
`Classical.choice` and `Quot.sound`. The Lean proof requires no private
files, earlier project objects, numerical optimization or external
mathematical results beyond its pinned dependencies.

## Verification

Run from this directory.

```sh
scripts/check.sh
```

Use a POSIX shell, Python 3.11 or later, Git, and Lean and Lake through
elan. The first installation needs network access. The default is one
worker. Use `GS_THREADS=32 scripts/check.sh` on a large machine. See the
[verification guide](docs/VERIFYING.md) for the expected results and
instructions on resuming a build.

The driver compiles the proof from source, audits every declaration and
replays the proofs in the kernel at trust level zero. It checks all 18
public theorem types and the 12 definitions in `EndStatement` against an
independent specification and traces dependencies into the libraries.
For the inventory alone use `scripts/check.sh sources`. With dependencies
installed, `lake build EndStatement PaperStatements` checks the two files
of statements and `lake build` checks the proof through Lake.

### Optional scalar checks

To check the scalar comparisons in Section 4 separately, run the
[scalar checker](check.py) with Python 3 and SymPy installed.

```sh
python3 -B -O check.py
```

It uses exact rationals to check the small dimensions, tangent
inequalities, row estimates, pair loss bounds, midpoint substitution and
all six discriminants. It raises an exception on failure. The Lean
formalization proves both the algebra and the geometry independently.

## Security considerations

Lake downloads and runs code from the pinned dependencies. The Mathlib
cache supplies compiled libraries. Lean executes tactics and macros during
elaboration. Inspect the [scripts](scripts/) and [build file](lakefile.toml)
before running them, and use an isolated environment for unfamiliar code.

## How the files are laid out

| Path | Contents |
|---|---|
| [`EndStatement.lean`](EndStatement.lean) | Definitions and main claims |
| [`PaperStatements.lean`](PaperStatements.lean) | Statements with the paper's numbering |
| [`GraphSphericity.lean`](GraphSphericity.lean) | Public proofs and axiom reports |
| [`GraphSphericity/`](GraphSphericity/) | Lean modules grouped by subject |
| [`docs/INDEX.md`](docs/INDEX.md) | Correspondence with the paper |
| [`docs/PROOF.md`](docs/PROOF.md) | Guide to the proof |
| [`docs/VERIFYING.md`](docs/VERIFYING.md) | Build, replay and checks |
| [`scripts/`](scripts/) | [Manifest](scripts/manifest.json), build driver and Lean audits |
| [`worker-map.json`](worker-map.json) | Thread reservations for independent modules |
| [`check.py`](check.py) | Optional exact checks of the Section 4 scalar algebra |

## License and earlier work

The repository uses the [Apache 2.0 license](../LICENSE).

[Bilu and Linial](https://arxiv.org/pdf/math/0401293#page=17) posed the
question in 2004. The [source notes of Angelini et al.](https://arxiv.org/src/2503.07361v1)
conjectured the extremizer, listed the exact values through eight
vertices and gave a logarithmic saving in dimension.

[RT's equal-part formula](https://doi.org/10.5281/zenodo.25775785) gives
the sharp lower bound for even $N$ and for $N\equiv3\pmod4$. For
$N=4d+1$, the induced equal-part graph gives $3d-1$. RT's general
formula and [He's result on odd spherical codes](https://hexagonmath.org/2612.02972v1)
together give $3d$ for sufficiently large $d$. Section 4 refines He's
moment and pairing method. Sections 3 and 4 prove the lower bound
independently for every $N\ge2$.

The graph problem prescribes a single threshold. For the separate
problem of prescribing a strict order of all distances,
[Talia's preprint](https://projectdiderot.com/papers/5b6b4096-a4c1-47ef-8643-0b72e23fe1ba)
reports the exact worst-case dimension $N-2$ for $N\ge3$.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
