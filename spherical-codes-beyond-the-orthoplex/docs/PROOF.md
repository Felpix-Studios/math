# Guide to the proof

The starting point is [`Code`](../EndStatement.lean#L26). The labels
are fixed, the vectors have norm one and only products of *different*
labels have an upper bound. [Minimum.lean](../SphericalCodes/Core/Minimum.lean)
proves that the infimum over ceilings is attained in positive dimension
for at least two labels. This lets us apply every lower bound to an
optimizer. The reverse step needs a single feasible code.

The [index](INDEX.md) follows the paper section by section. Here we follow
the same three matrices through the proof, beginning with finite codes and
ending with the two scales of the answer. [SphericalCodes.lean](../SphericalCodes.lean)
collects the main theorems and [VERIFYING.md](VERIFYING.md) explains the
checks.

## Keeping track of every label

Let $G$ be the Gram matrix of $n=2d+k$ unit vectors, with $k>0$ and
ceiling $0<s<1$. Following the pairing argument of He, put

$$
Z=I+\frac{sJ-G}{1-s},\qquad
\Lambda=1+\frac{ns}{1-s},\qquad
\mathcal E=\sum_i\left(1+\min_{j\ne i}G_{ij}\right).
$$

The diagonal of $Z$ vanishes and the rest of $Z$ is nonnegative.
Rank and the sign of the perturbation force at least $d+k-1$
eigenvalues equal to one. The [cubic identity](../SphericalCodes/Spectral/Cube.lean)
controls how far the lower eigenvalues can be from $-1$. The
[row estimates](../SphericalCodes/Spectral/Rows.lean) turn these spectral
bounds into estimates for $\mathcal E$. Lean can include the diagonal in
the minimum because no product exceeds one. The
[off-diagonal identity](../SphericalCodes/Pairing/Threshold.lean) makes
this convention explicit.

For a sufficiently small cutoff $\delta$, every row with minimum product
at most $-1+\delta$ has a unique partner. [`Pairing`](../PaperStatements.lean#L187)
retains a bijection with the original labels. Write the endpoints as
$u_i\pm w_i$, with $m$ pairs and $b$ remaining labels. Then

$$
2m+b=2d+k,\qquad
4\sum_i\|u_i\|^2+b\delta\le\mathcal E .
$$

Using columns $U=(u_i)$ and $W=(w_i)$, put
$D=I-W^TW$, $A=U^TW$ and $K=U^TU$. After subtracting the signed
identity on a diagonal cell, the four possible products are the entries of

$$
K+\sigma A^T+\tau A-\sigma\tau D,\qquad \sigma,\tau\in\{-1,1\}.
$$

The [Schur test](../SphericalCodes/Blocks/Schur.lean) states precisely
which positive Gram matrices of this form fit in a given dimension.
These are the two constraints to preserve as $d$ varies.

## When two extra points force equality

Take $k=2$, $d\ge10^6$ and $s=1/(d+2)$. The sharper
[finite estimate](../SphericalCodes/Spectral/Finite.lean) makes it
possible to force a perfect matching. If two independent relations
among projected differences are available, choose a direction in their
weighted plane on which the sum of absolute coordinates is small.
The [circle argument](../SphericalCodes/Rigidity/Circle.lean) and the
endpoint bounds give incompatible estimates if the projecting directions
can be represented too cheaply. Applying this first to the exceptional
labels and then with one pair set aside gives
[the matching and its quantitative bounds](../SphericalCodes/Rigidity/Theorems.lean).
In particular $m=d+1$. Proposition 3.4 works throughout
$0<(d+2)s\le1+10^{-11}$. We now take $s=1/(d+2)$ again.

Orient the pairs so that $Wq=0$ for a nonnegative vector $q$ of sum $m$.
Write $X=U+W$, $Y=U-W$, $\omega=1-s$, $P=I-J/m$ and

$$
X^TY=-\omega P+E,\qquad
\Delta_i=\|u_i\|^2-s,\qquad B=\sum_i|\Delta_i|.
$$

At the claimed ceiling, $E_{ii}=2\Delta_i$ and $E_{ij}\le0$ off
the diagonal. Testing the cross products against $q$ controls the
[mass of the error](../SphericalCodes/Rigidity/PaperMass.lean) in terms
of $B$. An absolute error bound here would lose rigidity when $B$ is tiny.

The [inverse argument](../SphericalCodes/Rigidity/Inverse.lean) solves
$(\omega I-E)L=E$ and bounds the sum of the absolute entries of $L$
by summing the equations along rows and then over all rows. This gives a
finite proof of the inverse estimate. As in Section 3.3, adjoin a row of
ones to $X$ and $Y$ to get square matrices $\widehat X,\widehat Y$. Then

$$
\omega I-E=\widehat X^T\operatorname{diag}(-I_d,s)\widehat Y,\qquad
\widehat Y(I+L)\widehat X^T=\operatorname{diag}(-\omega I_d,m).
$$

Test this [identity](../SphericalCodes/Rigidity/Ambient.lean) on $(u_i,-s)$.
Each product from the identity term is nonnegative. The two factors in
each error term are small on the centers. The paper sums over positive
$\Delta_i$. Lean's [total estimate](../SphericalCodes/Rigidity/Centers.lean)
at this ceiling gives $\omega B\le686000sB$. Either way $B=0$ and $E=0$.

The same estimate with ceiling $s+\tau$ keeps the term
$\omega m(m-1)\tau/2$. In the [stability range](../SphericalCodes/Rigidity/Stability.lean)
$d\ge10^{15}$, $0\le m\tau\le10^{-15}$, Proposition 3.6 gives the
coefficient $1/2+2\cdot10^9/m$, a pointwise bound and a bound for the
whole cross Gram. The [sharpness construction](../SphericalCodes/Reciprocal/Construction.lean)
uses both signs of a regular simplex. Even choosing a different matching
cannot lower the limiting coefficient.

### Reciprocal matrices and constructions

With $E=0$ the cross block forces both vertex families to be
[centered affine bases](../SphericalCodes/Reciprocal/Simplices.lean).
Multiplying the vertices of either by $m+1$ gives the polar vertices of
the other. Their Grams divided by $\omega$
are $I+J/m-2C_\pm$, positive inverses on the zero-sum subspace.
[Classification.lean](../SphericalCodes/Rigidity/Classification.lean)
derives the stochastic pair identities. The
[converse](../SphericalCodes/Constructions/Pair.lean) realizes the
specified Gram in dimension $m-1$. Some unmatched cross product
equals $s$, which also rules out every smaller ceiling.

For uniqueness take two pairs of centered factors $X,Y$ and $X',Y'$ and
put $T=X-X'$. Then $Y'TY=Y'-Y$. Compatibility of the supports gives
$\operatorname{tr}(T(Y'-Y))=0$. Factoring the positive matrices $Y,Y'$
expresses this trace as a squared Frobenius norm.
[Support.lean](../SphericalCodes/Constructions/Support.lean) concludes
$Y=Y'$ and $X=X'$. This argument also allows unused edges in a common
coloring. [Congruence.lean](../SphericalCodes/Core/Congruence.lean)
extends equality of Gram matrices to an ambient orthogonal map by
successive reflections. The [isometry criterion](../SphericalCodes/Reciprocal/Labelled.lean)
therefore classifies the actual codes, including interchange of the two
simplices.

The [reciprocal construction](../SphericalCodes/Reciprocal/Dictionary.lean)
uses a single centered symmetric matrix $V$ and
$H=\sqrt{I+V^2}-I$. The factors $P+H\pm V$ multiply to $P$.
A constant diagonal and an entrywise bound give a code. At the extreme
diagonal one recovers exactly the stochastic pairs. A
[contraction](../SphericalCodes/Reciprocal/FixedPoint.lean) tests a
given two-coloring. In [`Proposition_4_3`](../PaperStatements.lean#L159)
the equation has a unique symmetric solution for every coloring.
The row sums vanish exactly when a stochastic pair with the prescribed
supports exists. The [approximation theorem](../SphericalCodes/Reciprocal/Optimal.lean)
controls the center errors and the distance to the reciprocal block form
for the same labeling. Corollary 4.2 gives the Frobenius error
$219000\min\{m^2\tau,\sqrt{m\tau}\}$ as an upper bound. For optimal
codes Section 4.6 bounds both errors by $O(m^{-3/2})$.

Quadratic characters give the [Paley pairs](../SphericalCodes/Constructions/Paley.lean).
Repetition passes from $q$ to any multiple of $q$. In these constructions
the off-diagonal values of $1-(d+2)G_{ij}$ include $4q/(q-1)$, which
[distinguishes the divisors](../SphericalCodes/Constructions/Exact.lean)
when $d$ is large. A [density argument](../SphericalCodes/Constructions/Density.lean)
gives as many divisors as desired on a set of relative density one in each
fixed infinite arithmetic progression. The index lists the additional
finite families.

Two proofs concern the orders where an exact pair may be unavailable.
[Path](../SphericalCodes/Path/Theorems.lean) proves both sign-path lemmas
of Appendix A, including their uniform correlation estimates and the
coloring equation. The [matrix version](../SphericalCodes/Path/Statements.lean)
uses the trace of the cube divided by the order. Translating both matrix
indices preserves the coloring, so uniqueness makes the fixed point
circulant. Appendix B controls correlations only where a sign changes.
Centering inside the iteration then gives the [error bound](ALL_ORDERS.md)
$O(d^{-7/2})$ of Theorem 1.1. This is the conclusion of `all_orders_no_log`.
The export `theorem_1_1` includes the weaker estimate of Appendix A.
Existence of exact pairs at all large orders remains open.

## Projecting the remaining labels

For general $k$, the identity
$m+\lceil b/2\rceil=d+\lceil k/2\rceil$ explains the pairing of
adjacent excesses. Put $h=\lceil k/2\rceil$. Projecting off
$\lceil b/2\rceil$ independent exceptional directions leaves at most
$m-h$ dimensions. The off-diagonal bounds must survive this operation.

The [selection proof](../SphericalCodes/Pairing/Selection.lean) solves a
linear system with a diagonally perturbed exceptional Gram matrix. The
positive solution supplies weights for a cut. On a subset of the larger
side the centered Gram dominates $0.4I$ whenever $0<s\le0.01$ and
$bs\le0.01$. The data in [`Projected`](../PaperStatements.lean#L209)
include the selected labels and weights $t_i\ge1$. The new off-diagonal
ceilings are $st_it_j$. The loss in the $i$th squared difference norm is
at most $100(\|u_i\|^2+bs^2)$. When $s\le\delta$ this is at most
$150\delta$. The [dimension and loss estimates](../SphericalCodes/Pairing/Projected.lean)
use the same projection for all pairs.

## Fixed excess

### Obtaining the limit from finite tables

Sections 6.5 and 6.6 give a finite proof of the paired limits. A
[finite table](../SphericalCodes/Fixed/Setup.lean)
has atoms of positive masses $p_i$ totaling at most one. Its vectors
$x_i^\sigma$ lie in a space of dimension at most the number of atoms
minus $h$ and satisfy

$$
\langle x_i^\sigma,x_j^\tau\rangle
\le c+\mathbf 1_{i=j}\,\sigma\tau/p_i.
$$

The [compression argument](../SphericalCodes/Fixed/Compression.lean)
turns sufficiently accurate projected arrays into a table with arbitrarily
small extra cost. In Section 6.6, refining the partition increases the
sum of the squared Frobenius norms of the compressed blocks. After a
bounded number of refinements the cell averages need only small
corrections to fit in the required dimension. Lean applies a related
[partition argument](../SphericalCodes/Fixed/Energy.lean) directly to
the endpoint products. In the other direction, [repetition](../SphericalCodes/Fixed/Repeat.lean)
with extra simplex coordinates realizes a table of $t$ cells as a code
at ceiling $c/(d-2t)$ whenever $d>2t$.
The [infimum of table costs](../SphericalCodes/Fixed/Limits.lean) thus
bounds the odd limit from below and the even limit from above. Deletion
gives the reverse ordering and proves that both equal $\kappa_h$.

A projection onto $h$ null directions gives $c\ge\sqrt h$. For $h\ge2$
the [strictness proof](../SphericalCodes/Fixed/Strict.lean) works uniformly
near $\sqrt h$. The [mixed inequalities](../SphericalCodes/Fixed/Squares.lean) force the mean square of the
center Gram to become small. The projection estimates would then make
the Gram of the centered tensor squares small in mean square too.
[Covariance.lean](../SphericalCodes/Fixed/Covariance.lean) gives a lower bound of
one for this last mean square. This excludes a neighborhood of $\sqrt h$
even when the number of atoms varies.

### The attained minimum on the unit square

Use $L^2((0,1],dx)$ and send the $i$th coordinate of $\mathbb R^m$
to $\sqrt m$ times the indicator of its cell. The kernel of the
[lift](../SphericalCodes/Kernel/Defs.lean) has value $mB_{ij}$ on
rectangle $ij$. Its Hilbert–Schmidt norm is the Frobenius norm of $B$.
The [kernel representation](../SphericalCodes/Kernel/Correspondence.lean)
and [integral identity](../SphericalCodes/Kernel/Integral.lean) give
actual square-integrable kernels. Testing against all pairs of
nonnegative functions is [equivalent](../SphericalCodes/Kernel/Admissible.lean)
to the four almost-everywhere bounds with a common exceptional null set.

Start with [arbitrary codes](../SphericalCodes/Limit/Theorems.lean)
with $ds\to c$, using cutoff $d^{-1/2}$. Clipping and negligible
errors give uniformly bounded step kernels. Approximate each block by
a finite sum of rank-one terms. The [common sort](../SphericalCodes/Compactness/Theorems.lean)
uses both vectors from every term at every accuracy. This gives a single
permutation per order and a single subsequence for the simultaneous
operator-norm and weak $L^2$ limits.

The rank and trace estimates use the original projected arrays. Write
$T=I-D$, let $\Pi$ project onto its kernel, and put $r=\operatorname{rank}\Pi$.
The [residual argument](../SphericalCodes/Residual/Limit.lean) fixes this
*limiting* projection while taking inverses on its orthogonal complement.
Those inverses converge in norm even if nullity jumps in the limit.
The [transfer identity](../SphericalCodes/Residual/Transfer.lean) in
Section 6.3 adds a positive term of rank at most $r-r_m$, where
$r_m$ is the finite nullity. This leaves the total rank at most
$(r_m-h)+(r-r_m)=r-h$. Thus

$$
T\succeq0,\qquad r\ge h,\qquad A\Pi=0,\qquad
F=K-AT^\dagger A^*\succeq0,\qquad \operatorname{rank}F\le r-h .
$$

The residual traces converge. Splitting the restricted inverse into
identity and correction shows that the only possible loss of trace
is the squared error of the mixed block. The
[forward theorem](../SphericalCodes/Limit/Forward.lean) gives

$$
K_m\to K\text{ in }L^2,\qquad
\operatorname{tr}K_m=\operatorname{tr}K+\|A_m-A\|_2^2+o(1),
\qquad 0\le\operatorname{tr}K\le c.
$$

The [interval theorem](../SphericalCodes/Interval/Limit.lean) states these
conclusions directly for the kernels. The [grid identity](../SphericalCodes/Interval/Grid.lean)
uses the original projected Gram entries even on diagonal cells, and
the zero array at orders with no pairs. [Bridge.lean](../SphericalCodes/Interval/Bridge.lean)
compares the trace sums before taking suprema. Once the three operators
converge in norm, the weak limits and the trace identity hold on that
whole sequence.

### Recovering all sufficiently large dimensions

The [deterministic construction](../SphericalCodes/Recovery/Recover.lean)
of Proposition 6.6 compresses all three operators onto a common fine grid. Discarding a
small fraction of the cells makes the approximation errors uniformly
small on the rest. Correcting the vectors in the orthogonal complement
restores the dimension bound. Antipodal axes fill the discarded cells.
This gives an equal-mass table on every sufficiently fine grid with
arbitrarily small extra cost and arbitrarily small error in all three
Hilbert–Schmidt norms.

[Realization](../SphericalCodes/Repeat/Theorems.lean) returns normalized
vectors and verifies the pairing and projection for these actual codes.
For odd excess one label lies on a separate orthogonal axis. A
[diagonal choice](../SphericalCodes/Repeat/Strong.lean) makes the errors
tend to zero along every sufficiently large dimension. Section 6.4
gives a separate sampling proof. The [ordered](../SphericalCodes/Sampling/Ordered.lean) and
[uniform](../SphericalCodes/Sampling/Interval.lean) sampling theorems
establish Lemmas 6.4 and 6.5.

Taking limits of optimizers now gives an admissible triple at $\kappa_h$.
Recovery rules out any lower cost. The proof of
[`kernel_minimum`](../SphericalCodes.lean) states the result directly
for kernels on the square. The
[statement of the minimum](../PaperStatements.lean) uses the nullspace
of $T$ itself and four equations for its pseudoinverse. The
[equivalence of the cost sets](../SphericalCodes/Limit/Minimum.lean)
connects this formulation to the projection argument, with no restriction
on the additional nullity $r-h$.

## The first minimum

For $h=c=1$ the normalized nullvector has absolute value one. Orient by this sign
function. The [classification](../SphericalCodes/First/Theorems.lean)
gives a bounded symmetric $V$ annihilating constants, with

$$
D=J-K,\qquad A=-V/2,\qquad
K=(\sqrt{I+V^2}-I)/2,\qquad 2K(x,y)+|V(x,y)|\le2.
$$

Conversely these conditions suffice. In the [interval formulation](../SphericalCodes/Interval/First.lean)
the [measurable sign](../SphericalCodes/Interval/FirstSigns.lean) acts on both
coordinates of the difference kernel and only on the second coordinate
of the mixed kernel. The [positive square root](../SphericalCodes/Interval/FirstParameter.lean)
is specified by its square and positivity. The
[cell theorem](../SphericalCodes/First/CellValues.lean) recovers finite
equality precisely when the center kernel equals one on every diagonal
cell square. This condition is equivalent to $V$ being a step kernel on
that grid and $\operatorname{tr}K=1$.

For $k=1,2$ and $ds\to1$, take any subsequence on which all three
relabeled blocks converge in operator norm. Then $D_m$ and $K_m$
converge strongly in $L^2$.
The trace identity detects strong convergence of $A_m$. With two
extra points put $m=d+1$ and let $\sigma$ be the
[actual maximum](../SphericalCodes/Gap/Maximum.lean). Under strong
convergence the [second-order estimate](../SphericalCodes/Limit/Gap.lean)
is

$$
\liminf m(m-1)\left(\sigma-\frac1{m+1}\right)
\ge 2(1-\operatorname{tr}K).
$$

[Scaled five-cycle examples](../SphericalCodes/Sharpness/Theorem.lean)
attain this at every trace in $[0,1]$. The
[unrepeated Paley examples](../SphericalCodes/Discrepancy/Theorem.lean)
have zero finite gap but lose trace in the limit, even after passing to a
subsequence and changing the common labeling. The [general inequality](../SphericalCodes/Interval/Gap.lean)
keeps the squared mixed-block error. If $\sigma-1/(m+1)=o(m^{-2})$,
as for optimal codes, $|A_m|\to1-K$ strongly and the triple converges
strongly exactly when $\operatorname{tr}K=1$.

## Growing excess

The cubic identity gives $2k\le\Lambda^3$. Keep this term when estimating
the two ends of the spectrum and form

$$
\Psi=\frac{\Lambda^4+(\Lambda^3-2k)^{4/3}}{2d+k}.
$$

A [fourth-moment estimate](../SphericalCodes/Spectral/Few.lean) bounds the
number of exceptions at a fixed cutoff. The
[spectral](../SphericalCodes/Growth/CenterSpectrum.lean) and
[entrywise](../SphericalCodes/Growth/CenterEntries.lean) cubic estimates
for the centers give a [uniform implication](../SphericalCodes/Growth/Threshold.lean).
If $\limsup\Psi<1$, then $n\sim2d$ and $\mathcal E=o(d^{3/4})$.
Choosing a cutoff tending slowly to zero permits the weighted projection
above. The [rank argument](../SphericalCodes/Growth/FiniteLower.lean)
uses the full nullity of the projected differences, which is at least
$\lceil k/2\rceil$. Thus the limiting lower bound is the smaller of the
rank bound and the scale at which pairing can fail.

The [antipodal construction](../SphericalCodes/Spectral/Complement.lean)
gives the first branch. The [affine construction](../SphericalCodes/Affine/Construction.lean)
balances simplex vertices and vectors indexed by affine functions on
a common axis. It gives the second branch and can have total defect
asymptotic to $2d$. The [prime-interval theorem](../SphericalCodes/Primes/Supply.lean)
needed for both is proved here. It applies a Fourier test to the series
for primes congruent to three modulo four, using Mathlib's result on
the pole and continuous remainder for the von Mangoldt series.
The [transition theorem](../SphericalCodes/Bounds/Transition.lean)
combines the bounds. The [profile argument](../SphericalCodes/Bounds/Profile.lean)
keeps a putative sequence of failures unchanged and replaces successes
by $\lfloor\sqrt d\rfloor$. Every fixed excess eventually succeeds,
so the modified sequence tends to infinity and the growing bound applies.

## Prescribed ceilings

The [capacity equivalence](../SphericalCodes/Capacity/Basic.lean)
converts direct bounds to counts. For the jump at $1/(d+2)$,
[One.lean](../SphericalCodes/Capacity/One.lean) supplies an explicit
$2d+1$ point code at $1/(d+3)$ for $d\ge16$. The stochastic pair test
decides whether a second point fits. At $k/d^{3/4}\to c>0$, retaining
$2k$ in $\Psi$ gives the [boundary function](../SphericalCodes/Capacity/Boundary.lean)
of Section 12 and forces a strict increase over $1/2$. The
[capacity statements](../PaperStatements.lean) include
the upper bounds, the remainder $|b(c)-1/2-c/6|\le7c^2$ for $0\le c<1/2$
and both estimates at the critical ceiling.

The [interval formulation](../SphericalCodes/Interval/Antipodal.lean)
of Corollary 12.3 restricts the admissible triples to those with $A=K=0$. The
[restricted minimum](../SphericalCodes/Antipodal/Minimum.lean) equals the
limit of $d$ times the optimal maximum absolute inner product for $d+h$
vectors in dimension $d$. Writing $a_h$ for this limit, the three-cell example gives
$\sqrt2<\kappa_2\le a_2\le3/2$.
Equality of the restricted and unrestricted minima in general, the
exact value of $\kappa_2$, the sharp boundary coefficient and the order
of the critical capacity remain open.
