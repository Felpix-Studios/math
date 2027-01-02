# Spherical Codes Beyond the Orthoplex: Exact Bounds, Paired Limits, and a Phase Transition

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Lean statements](EndStatement.lean) · [Verification guide](docs/VERIFYING.md)

Let $\rho(d,n)$ be the least possible maximum **signed** inner product
between distinct labels among $n$ unit vectors in $\mathbb R^d$. For
$d\ge2$ the orthoplex attains zero at $n=2d$. We ask how the optimum
grows when we add $k$ points. No symmetry is assumed.

The Lean 4 formalization proves the exact bound for two extra points,
the paired limits and the transition between the two growing-excess
regimes. It also proves the equality and stability results, the minimum
over kernels and the inverse bounds.

**Start with [`EndStatement.lean`](EndStatement.lean).** It imports only
Mathlib. [`PaperStatements.lean`](PaperStatements.lean) imports only
`EndStatement` and groups the main claims by number. [`SphericalCodes.lean`](SphericalCodes.lean)
gives the proofs and collects the main results of the analytic sections.
Lean and Mathlib are pinned at `v4.33.1`.

| Claim | Scope | Lean theorem |
|---|---|---|
| Two extra points | Lower bound, exact orders, multiplicity and all orders | `theorem_1_1`, `all_orders_no_log` |
| Fixed excess | Both parities, attained minimum, recovery and strictness | `theorem_1_2`, `theorem_6_1_interval`, `theorem_6_1_minimum` |
| Growing or varying excess | Transition, uniform order and a single asymptotic formula | `theorem_1_3`, `corollary_1_4` |
| Equality and stability | Classification, matching and sharp coefficient | `theorem_3_1`, `proposition_3_4`, `proposition_3_6`, `stability_sharp` |
| Reciprocal matrices | Construction, approximation and the coloring test | `proposition_4_1`, `corollary_4_2`, `proposition_4_3` |
| First minimum | Parametrization, equality on cells and the sharp second-order gap | `theorem_7_1_interval`, `corollary_7_2_interval`, `theorem_7_3_interval` |
| Pairing and constructions | Projection, defect, full nullity and both upper bounds | `lemma_5_1`, `theorem_8_1`, `proposition_10_1`, `corollary_10_3`, `antipodal_absolute`, `proposition_11_1`, `unpaired_example` |
| Capacity | Bounded and growing excess, including the boundary | `corollary_12_1`, `corollary_12_2` |
| Limiting constants | Three-cell bound and the antipodal comparison | `kappa_two_interval`, `antipodal_minimum_interval` |
| Appendix A | Balanced sign changes and a circulant fixed point | `lemma_A_1`, `lemma_A_2` |
| Proposition B.1 | Explicit construction without a logarithmic factor | [`circulant_admissible`](SphericalCodes/Constructions/Circulant.lean#L34), [`upper_no_log`](SphericalCodes/Constructions/AllOrders.lean#L14) in `SC.Constructions` |

Unless indicated otherwise, the theorems are in `SphericalCodes`.
The six theorems ending in `_interval` use kernels on the unit square.
The names without this suffix give the corresponding results in the
notation of the proof library.
The [section index](docs/INDEX.md) links both versions to the proofs.

## Main results

### Two extra points

For $d\ge 10^6$, every code of $2d+2$ points has a product at least
$1/(d+2)$ between distinct labels. The cutoff is sufficient and may be
far from sharp. Equality holds whenever $d+1$ has an odd prime power
divisor congruent to $1$ modulo $4$. For each fixed positive integer
$N$, dimensions with at least $N$ nonisometric optimizers at this value
have relative density one in every fixed infinite arithmetic progression.
In all large dimensions,

$$
0\le \rho(d,2d+2)-\frac{1}{d+2}
=O(d^{-7/2}).
$$

Theorem 1.1 combines two Lean results. `theorem_1_1` gives the lower
bound, the exact families, multiplicity and the estimate with
$\sqrt{\log d}$ from Appendix A. `all_orders_no_log` gives the error
displayed above. The [construction in Appendix B](docs/ALL_ORDERS.md)
bounds the gap by $10^{47}/(d+1)^{7/2}$ when $\sqrt{d+1}\ge10^{120}$.
The [two path lemmas](SphericalCodes/Path/Statements.lean) of Appendix A
are proved separately.

In the range of the lower bound, an equality code consists of two
centered simplices. Its matched cross products are $-1+2/(d+2)$ and
all its other cross products are $1/(d+2)$. A single support graph
determines both simplices up to isometry. Their Gram matrices correspond
to symmetric nonnegative stochastic matrices $C_+,C_-$ of order $d+1$
with zero diagonal and

$$
C_+C_-=C_-C_+=(C_++C_-)/2,\qquad (I-2C_+)|_{\mathbf 1^\perp}\succ0.
$$

Conversely, these conditions give a code at the bound at every order
where such matrices exist. Paley graphs and repetition give exact
constructions. It remains open whether equality holds in every
sufficiently large dimension.

Sections 3–4 give explicit stability bounds. For every optimizer, one
matching makes both the total error in the squared center lengths and
the Frobenius error in the reciprocal Gram approximation $O(d^{-3/2})$.

### Fixed and growing excess

For each fixed $h\ge1$ the adjacent excesses $2h-1$ and $2h$ have the
same leading constant,

$$
\lim_{d\to\infty}d\rho(d,2d+2h-1)
=\lim_{d\to\infty}d\rho(d,2d+2h)=\kappa_h.
$$

We have $\kappa_1=1$, $\kappa_h>\sqrt h$ for $h\ge2$ and
$\kappa_h\sim\sqrt h$. Sections 5–7 express $\kappa_h$ as an attained
minimum over three kernels and recover every admissible triple in all
large dimensions for both parities. Proposition 6.6 also gives
$\kappa_h$ as an infimum over finite tables with equal masses. Section 6.6
uses these tables to prove the limits with finite matrices alone. An
operator version of the reciprocal formula describes all minimizers for
$h=1$. For $k=2$, Theorem 7.3 relates the second-order gap to the trace
of the limiting center block and shows why strong convergence matters.

Corollary 12.3 identifies the limit $a_h$ for $d+h$ directions with an
absolute product bound. It is the minimum with $A=K=0$. We have
$\sqrt2<\kappa_2\le a_2\le3/2$. Both the value of $\kappa_2$ and
whether $\kappa_h=a_h$ for every $h$ remain open.

For $k\to\infty$ with $k=o(d^{3/4})$,

$$
\rho(d,2d+k)=(1+o(1))\min\left\{\frac{\sqrt{k/2}}{d},\frac{1}{2d^{3/4}}\right\}.
$$

The branches meet at $k\sim\sqrt d/2$. The first uses opposite pairs.
The second balances simplex vertices and affine functions on a common
axis. Sections 8–11 prove the matching lower bound using the paired
Gram matrix from Section 2. Section 12 gives bounds on the number of
points at a prescribed product. If $k/d^{3/4}\to c>0$, the lower limit
of $d^{3/4}\rho(d,2d+k)$ is strictly above $1/2$. The sharp coefficient
is open.

## How the proof works

Section 2 groups nearly opposite vectors into pairs and writes their
Gram matrix in terms of pair centers and differences. For two extra
points, a perfect matching and one linear relation force the cross
products at equality. For fixed excess, the same decomposition leads to
the three limiting kernels. For growing excess, the lower bound measures
how much of the code can still be organized into pairs.

The [proof guide](docs/PROOF.md) describes the finite and operator
arguments, including where the formalization uses different proofs. The
[section index](docs/INDEX.md) links each numbered result to its Lean
declarations, including the component proofs for Proposition 6.6.

## What a reader must trust

The optimization problem is defined in [`EndStatement.lean`](EndStatement.lean).

```lean
def Code {d : ℕ} {ι : Type} (x : ι → Space d) (s : ℝ) : Prop :=
  (∀ i, ⟪x i, x i⟫ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s

def Feasible (d n : ℕ) (s : ℝ) : Prop :=
  ∃ x : Fin n → Space d, Code x s

def ρ (d n : ℕ) : ℝ := sInf {s | Feasible d n s}
```

The off-diagonal bound is one-sided. The [compactness proof](SphericalCodes/Core/Minimum.lean)
shows that the infimum is attained for positive dimension and at least
two labels.

For the finite construction, [`Proposition_4_1`](PaperStatements.lean#L130)
gives the complete normalized Gram matrix. [`Proposition_4_3`](PaperStatements.lean#L159)
separates uniqueness of the symmetric fixed point from the test for a
stochastic pair.

For the analytic problem, start with [`Theorem_6_1`](PaperStatements.lean#L392).
It uses Lebesgue measure on the unit interval and the dimensions of the
nullspace and the residual range of explicit integral operators.
[`Grid`](PaperStatements.lean#L330) gives the values of all three projected
arrays on the same rectangles. The [trace](PaperStatements.lean#L305)
is the supremum of the finite orthonormal sums. The proof identifies
the trace loss with the squared $L^2$ error of the mixed block up to a term tending to zero.
[`Theorem_7_1`](PaperStatements.lean#L414) describes all minimizing
kernels at the first cost, including the signs. [`Theorem_7_3`](PaperStatements.lean#L476)
uses the largest product between distinct labels, even when the given
ceiling is larger.

Read the statement of interest and the definitions it uses. Verification
relies on the Lean kernel, the installed toolchain and the locked external
libraries, including Mathlib's definitions. The only axioms used by the
public theorems are `propext`, `Classical.choice` and `Quot.sound`. The proof
requires no numerical certificate, private files or earlier proof objects.

## Verification

Run from this directory.

```sh
scripts/check.sh
```

Use a POSIX shell, Python 3.11 or later, Git, and Lean and Lake through
elan. The first installation needs network access. For a parallel build
on a large machine use `SC_THREADS=32 scripts/check.sh`. The default is one
worker. The [verification guide](docs/VERIFYING.md) describes the worker
budget, the build directories, resuming and the expected results.

The driver compiles the sources, audits every declaration, replays the
proofs in the kernel at trust level zero and traces dependencies into
the libraries. A separate specification checks the 30 public theorems
stated directly in terms of the two statement files. For a source inventory
alone use `scripts/check.sh sources`.
After installing the dependencies, `lake build EndStatement PaperStatements`
checks the statements and `lake build` checks the proof through Lake.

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
| [`SphericalCodes.lean`](SphericalCodes.lean) | Public proofs and axiom reports |
| [`SphericalCodes/`](SphericalCodes/) | Lean modules grouped by subject |
| [`docs/INDEX.md`](docs/INDEX.md) | Correspondence with the paper |
| [`docs/PROOF.md`](docs/PROOF.md) | Guide to the proof |
| [`docs/ALL_ORDERS.md`](docs/ALL_ORDERS.md) | The construction in Appendix B |
| [`docs/VERIFYING.md`](docs/VERIFYING.md) | Build, replay and checks |
| [`scripts/`](scripts/) | [Manifest](scripts/manifest.json), build driver and Lean audits |
| [`worker-map.json`](worker-map.json) | Thread reservations for independent modules |

## License and earlier work

The repository uses the [Apache 2.0 license](../LICENSE).

[Bachoc and Vallentin](https://arxiv.org/abs/0708.3947) proved optimality
and uniqueness for the Petersen code in dimension four.
[Bukh and Cox](https://arxiv.org/abs/1803.02949) studied absolute products.
[Balla](https://arxiv.org/abs/2305.19047) proved a general lower bound.
[He](https://hexagonmath.org/2612.02972v1) solved the one-extra-point
problem in large dimensions, proved the fixed-excess lower-limit bound
with strictness for $k\ge3$, and obtained both limits for $h=1$.

## Build

Run three times from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
