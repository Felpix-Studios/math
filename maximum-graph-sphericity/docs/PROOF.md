# Guide to the proof

Read the [definitions](../EndStatement.lean) and [statements](../PaperStatements.lean)
before the [proofs](../GraphSphericity.lean). The [index](INDEX.md) gives
a correspondence with the numbered results in the preprint.

The graph uses a single threshold. All sites are distinct. For a finite
graph, [a common contraction](../GraphSphericity/Core/Strict.lean) by a
factor just below one keeps every nonedge longer than one. This makes the
usual edge convention equivalent to strict inequalities on both sides.
The [unordered-pair formulation](../GraphSphericity/Core/Dichotomy.lean)
uses a Boolean assignment to every pair. Only distinct labels matter.

The upper bound constructs a strict representation in the stated
dimension. For sharpness, projection would turn any lower-dimensional
representation of the balanced biclique into a spherical code forbidden
by Section 4. All three steps are proved in this package.

## Sharing coordinates between vertices

For $N\ge2$ put $m=\lfloor(N+5)/4\rfloor$. Except when $N=3$, we
have $2m\le N$. Give each of $m$ disjoint pairs one axis and each
remaining vertex its own axis. This uses $m+(N-2m)=N-m$ dimensions.

For [three vertices](../GraphSphericity/Core/Three.lean), put one at
zero on the line. According to adjacency to zero, choose $3/4$ or $3/2$
as the distance of the second vertex, and $2/3$ or $4/3$ for the third.
Put them on the same side exactly when adjacent to each other.

### The condition on two axes

Write $\sigma_{xy}=1$ for an edge and $-1$ for a nonedge. The sign of a
triangle is the product of its three signs. For pair $P_i=(p_{i0},p_{i1})$ put
$s_i=\sigma_{p_{i0}p_{i1}}$, $k_i=(1,s_i)$ and $a_i=(1,-s_i)$.
A singleton is free for $i$ if it forms a positive triangle with $P_i$.
Two pairs conflict if every triangle on their four vertices is negative.
[The sign criterion](../GraphSphericity/Axes/Signs.lean) says this is
equivalent to all four $a_{ib}a_{jc}\sigma_{p_{ib}p_{jc}}$ having the
same value $\eta_{ij}$.

For radial coefficients $r_{ib}$, write

$$
R_{ij}=-\sum_{b,c}a_{ib}a_{jc}(r_{ib}+r_{jc}).
$$

[Lemma 2.1](../GraphSphericity/Core/Upper.lean) gives a strict representation
in $N-m$ dimensions under two conditions. Among the first $h$ pairs,
every conflict must satisfy $\eta_{ij}R_{ij}>0$. Each later pair needs
at least as many free singletons as earlier conflicts.

### Choosing displacements

With singleton set $S$, choose [rows](../GraphSphericity/Axes/Rows.lean)
$d_i\in\mathbb R^S$ in order. At nonfree coordinates $x$ require
$\sigma_{p_{i0}x}d_i[x]>0$. For every earlier conflict require

$$
\eta_{ij}(d_i\cdot d_j+R_{ij})>0.
$$

For the first $h$ rows sufficiently small signed entries work. For each
later row prescribe its dot products with the earlier conflicting rows
by varying only the free coordinates.

Lean [maintains interpolation](../GraphSphericity/Axes/Generic.lean)
directly. For any selected rows and at least as many columns, a vector
supported on those columns can have arbitrary dot products with the rows.
To add a row, consider each old selection with more columns than rows.
Set one coordinate to one and use the other columns to cancel its dot
products with the selected rows. This gives a nonzero vector $z$
orthogonal to them. Choose the new row off all the hyperplanes $z^\perp$.
There are finitely many, and each can be avoided by a small step along
$z$ preserving all previous strict conditions. Adding a multiple of $z$
to an interpolating vector now sets its dot product with the new row.

[Split](../GraphSphericity/Axes/Displacements.lean)
$d_i=u_{i0}-s_i u_{i1}$ with $u_{ib}[x]$ of sign $\sigma_{p_{ib}x}$.
On nonfree coordinates the two terms can contribute equally. On free
coordinates they have opposite signs, so any displacement is possible.

### Realizing the signs

Take orthonormal axes $e_i,f_x$ and use the points

$$
z_x=f_x+\delta\sum_{y\in S\setminus\{x\}}\sigma_{xy}f_y,\qquad
z_{ib}=k_{ib}e_i+\delta u_{ib}+\delta^2\sum_j w_{ib,j}e_j.
$$

The [diagonal correction](../GraphSphericity/Axes/Corrections.lean)
$w_{ib,i}=k_{ib}(r_{ib}-\|u_{ib}\|^2/2)$ makes the quadratic coefficient
of $\|z_{ib}\|^2$ equal to $2r_{ib}$. The
[exact tests](../GraphSphericity/Axes/Tests.lean) use $1-\|z-z'\|^2/2$.
Within a pair the constant term is $s_i$. For two singletons the linear
coefficient is $2\sigma_{xy}$, and for a pair endpoint and a singleton
it is $u_{ib}[x]$. Between distinct pairs the quadratic coefficient is

$$
M_{bc}=u_{ib}\cdot u_{jc}-r_{ib}-r_{jc}
       +w_{ib,j}k_{jc}+k_{ib}w_{jc,i}.
$$

Each [table](../GraphSphericity/Axes/Tables.lean) must satisfy
$a_i^\top M a_j=d_i\cdot d_j+R_{ij}$. In a conflict, equal positive
magnitudes with the prescribed signs suffice. Otherwise the four signed
contributions include both signs. Start all magnitudes at one and
increase one of them to reach the desired sum. Lean solves for the
corrections by matching the first column and row. The equation forces
the fourth entry.

The [leading signs](../GraphSphericity/Axes/Leading.lean) hold for all
sufficiently small positive $\delta$. [Finiteness](../GraphSphericity/Axes/Realize.lean)
gives one such $\delta$ for every comparison. Divide the points by
$\sqrt{2}$ to obtain threshold one. A second
[small perturbation](../GraphSphericity/Core/Strict.lean) by distinct
vectors separates coincident points while preserving every strict test.

### Finding the pairs

Lean [recurses](../GraphSphericity/Selection/Greedy.lean) on the number
of pairs requested. With $n$ vertices and $h$ pairs still needed, keep
$2h\le n$ and $4h\le n+5$. Stop at $h=0$ with only singletons. Otherwise,
if $n>2h$, remove a positive triangle whenever possible and recurse
with $(n-3,h-1)$.

If a positive triangle remains when $n=2h$, then $n=4$. Its vertices
[rule out a conflict](../GraphSphericity/Residue/Small.lean) between the
two pairs. If all triangles are negative, the signs to one vertex give
a [complete bipartition](../GraphSphericity/Residue/Color.lean).
For $h>0$ the larger class has at least $2h-2$ vertices. Put $h-1$ pairs
there with both coefficients one, giving $\eta=-1$ and $R=-8$ between
them. Take any two remaining vertices for the last pair. Its first
vertex has constant sign $\eta$ to the larger class. Lean uses a
[single choice](../GraphSphericity/Residue/Radial.lean) of coefficients
$(-1-\eta,-1)$. The second endpoint contributes zero, giving $R=2\eta$
against every earlier pair.

When restoring a triangle, let $k$ be the number of pairs and $\ell$
the number of singletons already chosen. Then $2k\le\ell+4$. Across
the [three candidate pairs](../GraphSphericity/Selection/Count.lean),
each old singleton is free at least once and each old pair conflicts
at most twice. Both facts follow because the three triangles made
with any one external vertex have sign product one. The unused vertex
is always free. Thus the sum of free counts minus conflict counts is at
least $\ell+3-2k\ge-1$. One of the three integer differences must be
nonnegative. [Appending](../GraphSphericity/Selection/Extend.lean) that
pair preserves the earlier conditions. The resulting
[bijection](../GraphSphericity/Selection/Plan.lean) accounts for every
vertex, so Lemma 2.1 applies.

## From a biclique to a spherical code

Suppose $a,b>0$ and $K_{a,b}$ has a strict representation in dimension
$D$ with $a+b\ge D+3$. [Lemma 3.2](../GraphSphericity/Lorentz/Projection.lean)
produces, for one ordering $p,q$ of the part sizes, $q$ unit vectors
in dimension $D+1-p$ with pairwise products strictly below $1/(p+1)$.
The key is to choose which part to project away.

### A timelike vector determines the ordering

[Lift](../GraphSphericity/Lorentz/Form.lean) each point $x$ to
$(x,-\|x\|^2,1)$ and use the form

$$
B((x,h,t),(y,k,u))=2x\cdot y+hu+kt+tu,\qquad T(x,h,t)=t.
$$

The product of two lifts is $1-\|x-y\|^2$. Negating one part makes
every off-diagonal product negative. A timelike vector $u$ has $B(u,u)<0$.
The form is nonnegative on $T=0$. Applying this to $T(v)u-T(u)v$ proves
the cone comparison used below.

Since the ambient space has dimension $D+2$, the signed lifts have a
[linear dependence](../GraphSphericity/Lorentz/Dependence.lean).
Nonnegative coefficients would all be positive, by testing against any
omitted label. Absorb those coefficients into the vectors $v_i$, so
$\sum_i v_i=0$. Then

$$
2B\Big(\sum_i c_i v_i,\sum_i c_i v_i\Big)
=-\sum_{i,j}(c_i-c_j)^2B(v_i,v_j).
$$

To reach a contradiction, replace the middle coordinate of each $v_i$ by one and take
another nontrivial dependence $c$. Then $\sum_i c_i=0$, so the right
side is positive. The original combination $\sum_i c_i v_i$ has only
its middle coordinate left, so its square is zero.

[Split](../GraphSphericity/Lorentz/Combinations.lean) the original
relation by sign. The two nonnegative combinations have disjoint
supports and the same value $X$. Their product gives $B(X,X)<0$.
[Order the parts](../GraphSphericity/Lorentz/Orientation.lean) so the
signed lifts are $-b_1,\ldots,-b_p$ and $a_1,\ldots,a_q$ with $T(X)>0$.
Either expression for $X$ must use some $a_i$, so $q\ge2$. Each label
is absent from at least one expression. Omitting $-b_j$ shows that
$B(X,b_j)>0$.

### Removing the positive block

For a nonzero nonnegative combination $Y$ of the $b_j$, both $T(Y)$ and
$B(X,Y)$ are positive. The cone comparison gives $B(Y,Y)>0$. Splitting
arbitrary coefficients into positive and negative parts now proves
[positive definiteness](../GraphSphericity/Lorentz/Positive.lean) of
$H=(B(b_i,b_j))$. Lean also proves $H^{-1}r\ge r$ coordinatewise for
$r\ge0$ without a spectral series. If $Hc=r$ and $c=c^+-c^-$ with
$c^-\ne0$, then $(c^-)^THc<0$ by the off-diagonal signs and positive
definiteness. Thus $c\ge0$, and the diagonal ones give $r\le c$.

Let $P$ be the $B$-orthogonal projection onto the span of the $b_j$.
The [remaining vectors](../GraphSphericity/Lorentz/Removal.lean)
$u_i=(I-P)a_i$ still have strictly negative pairwise products. Indeed,
$Pa_i$ has nonnegative coefficients, so $B(Pa_i,Pa_j)=B(Pa_i,a_j)\ge0$.
The vector $Z=(I-P)X$ stays
timelike, and omitting $a_i$ gives $B(Z,u_i)<0$.

For $e=(0,-1,0)$ let $g=(I-P)e$ and $\gamma^2=T(g)=\mathbf1^TH^{-1}\mathbf1\ge p$.
The [unit axis](../GraphSphericity/Lorentz/Axis.lean) $f=g/\gamma$ gives
$t_i=-B(f,u_i)=(1-\theta_i)/\gamma$, where $\theta_i$ is the sum of the
coefficients of $Pa_i$. Thus $t_i>0$ implies $0\le\theta_i<1$ and

$$
B(u_i,u_i)\ge1-\theta_i^2\ge(1-\theta_i)^2\ge p\,t_i^2.
$$

### Moving the time axis

The [spatial complement](../GraphSphericity/Core/Space.lean) is the common
kernel of the $p$ products with the $b_j$ and the product with $f$.
These constraints are independent by invertibility of $H$ and $B(f,f)=-1$.
Lean [realizes](../GraphSphericity/Lorentz/Spatial.lean) the spatial parts
of $u_i$ and $Z$ together in dimension $D+1-p$. Write $u_i=(y_i,t_i)$
and $Z=(z,r)$. Then $r>0$, $\|z/r\|<1$ and $(z/r)\cdot y_i<t_i$.

In [Lemma 3.1](../GraphSphericity/Time/Move.lean), take the least-norm
point $v$ satisfying $v\cdot y_i\le t_i$. For an inactive constraint $j$,
a short step in the direction $y_j-t_jv$ stays feasible. Indeed, if
$0<\delta$ and $\delta t_j<1$, then for every $i\ne j$,

$$
(v+\delta(y_j-t_jv))\cdot y_i
\le (1-\delta t_j)t_i+\delta t_jt_i=t_i.
$$

Only the constraint at $j$ needs a continuity argument. This works
in a real Hilbert space
for any family with $y_j\cdot y_i\le t_jt_i$ off the diagonal.
Minimality gives $v\cdot y_j\ge t_j\|v\|^2$.
With $s=\sqrt{1-\|v\|^2}$ the [change of axis](../GraphSphericity/Time/Normalized.lean)
has the formulas

$$
t'_i=(t_i-v\cdot y_i)/s,\qquad
y'_i=y_i-\frac{t_i+t'_i}{1+s}v.
$$

It preserves $B$ and gives $0\le t'_i\le\max(0,t_i)$.
Consequently $\|y'_i\|^2\ge(p+1)(t'_i)^2$ and
$y'_i\cdot y'_j<t'_i t'_j$ for $i\ne j$. Since $q\ge2$, no $y'_i$
can vanish. Normalization gives the claimed code.

### The balanced lower bound

For balanced parts $a=\lfloor N/2\rfloor$, $b=\lceil N/2\rceil$,
both orderings satisfy $q\le p+1$, so the products are strictly below
$1/q$. The [code dimension bound](../GraphSphericity/Core/Dimension.lean)
from the odd spherical code theorem gives $D+1\ge p+\lceil q/2\rceil$.
The [final comparison](../GraphSphericity/Core/Lower.lean) excludes
dimension zero by injectivity, which already handles $N=2,3$.
In positive dimension a putative $D<a-1+\lceil b/2\rceil$ forces
$N\ge D+3$. A [uniform contraction](../GraphSphericity/Core/Strict.lean)
makes the edge inequalities strict, so the projection applies and
either ordering contradicts that inequality. Integer arithmetic gives
$a-1+\lceil b/2\rceil=N-\lfloor(N+5)/4\rfloor$.

## The odd spherical code bound

Suppose $n=2d+1$ unit vectors in dimension $d\ge1$ have inner products
at most $s=1/n$ between distinct labels. The contradiction comes from two estimates on the
same quantity. The spectrum forces many nearly opposite pairs with very
little total loss. A linear dependence among the pair differences forces
more loss than the spectrum allows.

### A cut and two trace bounds

For the Gram matrix $G$ and the all-ones matrix $J$, put

$$
p=\frac{s}{1-s}=\frac1{2d},\quad C=1+2p,\quad L=2+p,\qquad
P=I+\frac{sJ-G}{1-s}.
$$

The [shift](../GraphSphericity/Spectral/Shift.lean) has diagonal zero and
entries in $[0,C]$. Its quadratic form is bounded above by that of $I+pJ$.

We use the [weighted cut](../GraphSphericity/Midpoint/Cut.lean) twice.
For any symmetric nonnegative matrix $W$ with zero diagonal and
$W\preceq tI$, one partition makes both principal blocks at most
$(t/2)I$. Take $r>t$ and
[solve](../GraphSphericity/Midpoint/Scaling.lean) $(rI-W)z=\mathbf1$.
Testing against the negative part gives $z\ge0$, and the equation gives
$z>0$. [Minimize](../GraphSphericity/Midpoint/Partition.lean) the total
weight $W_{ij}z_i z_j$ of pairs on the same side of a cut. Moving one
label shows that at most half its incident weight stays on its side.
Diagonal scaling gives the bound $r/2$ on both sides. If every partition
failed at $t/2$, each would still fail at $r/2$ for $r$ close enough
to $t$ by continuity. There are finitely many partitions, so a single
$r>t$ would rule them all out. This proves the bound at $t/2$.
Any principal submatrix of either block inherits the bound. The two
applications keep half the labels, rounded up, from the larger side.

In an [orthonormal eigenbasis](../GraphSphericity/Spectral/Basis.lean),
restrict $P-I=pJ-G/(1-s)$ to the eigenspaces of $P$ above one. There $pJ$ is
positive definite, so the block has size at most one. The block below
one has size at most $d$ by the same argument with $G$. If the top
eigenvalue were below two, the cut would give a positive definite Gram
matrix on $d+1$ labels. Thus the [rank bounds](../GraphSphericity/Spectral/Top.lean)
and [trace identities](../GraphSphericity/Spectral/Moments.lean) give

$$
\operatorname{spec} P=(\lambda,1^{(d)},-u_1,\ldots,-u_d),\qquad
2\le\lambda\le L,\quad -1\le u_i\le\lambda,
$$

$$
\sum_i u_i=d+\lambda,\qquad \sum_i u_i^3\le d+\lambda^3.
$$

The last inequality uses entrywise nonnegativity of $P^3$. For $w\ge1$
the [cubic tangent](../GraphSphericity/Spectral/Cubic.lean) has nonnegative
remainder $g_w(u)=(u-w)^2(u+2w)$ on this range. Hence

$$
0\le\sum_i g_w(u_i)\le d+\lambda^3-3w^2(d+\lambda)+2dw^3.
$$

At $w=1+\lambda/d$ this gives $(1-4p^2)\lambda^2-6p\lambda-3\ge0$,
forcing $d\ge6$ and $p\le1/12$.
To bound each $u_i$, use a second tangent at $w=1+5p/2$.
The upper bound on $\sum_i g_w(u_i)$ increases with $\lambda$.
Even at $L$, it falls short of $g_w(7/4)$ by
$7/64+3p/8+569p^2/16+49p^3$. Thus every $u_i<7/4$.

With the [parameters](../GraphSphericity/Odd/Defs.lean)
$\nu=2+22p$, $v=1+2pL$, $\alpha=3/2+p+14p^2$ and
$F(u)=(u^2-1)^2-\nu(u^2-1)$, the
[quartic comparison](../GraphSphericity/Spectral/Quartic.lean) is

$$
F(u)\le F(v)+F'(v)(u-v)+\alpha g_v(u)\qquad(-1\le u\le7/4).
$$

Sum this over the $u_i$. A secant estimate gives
$F(\lambda)+F'(v)(\lambda-L)\le F(L)$. Since $v\le2\le\lambda$, the cubic budget at $w=v$ also increases up to
$L$, where $dv=d+L$. Since $F$ is even and $F(1)=0$,
the [spectral estimate](../GraphSphericity/Spectral/Estimate.lean) becomes

$$
\mathcal E=\operatorname{tr}F(P)\le
F(L)+dF(v)+\alpha(d+L^3-dv^3)=E.
$$

### Charging the loss to the rows

Write $h_i=\sum_j P_{ij}^2$ and $r_i=\max_j P_{ij}^2$.
In the off-diagonal squares of $P^2$, keeping the squares of individual
summands gives at least $\sum_i(h_i^2-\sum_jP_{ij}^4)$. Bounding each
fourth power by $r_i P_{ij}^2$ gives $h_i(h_i-r_i)$ as a lower bound
for row $i$. Keeping only products involving a largest entry in the row
gives a second lower bound $2r_i(h_i-r_i)$.
Adding $(h_i-1)^2-\nu(h_i-1)$ and completing two squares gives
[simultaneous bounds](../GraphSphericity/Loss/Rows.lean) on each row.
With $A=2+\nu$ these are

$$
\phi_0(r)=A-1-(A+r)^2/8,\qquad
\phi_1(r)=A-1-2r^2-(A-2r)^2/4.
$$

[Pair labels](../GraphSphericity/Midpoint/Extract.lean) when
$P_{ij}\ge b=17/24+33p/16$. Then their product is at most
$-t=-(1-s)(b-p)$ with $2t^2-1>s$. If $x$ had two distinct partners $y,z$,
expanding $\|2tx+y+z\|^2\ge0$ would give $y\cdot z>s$.
The [matching](../GraphSphericity/Midpoint/Matching.lean) records all
$M$ pairs and $m$ remaining labels in one bijection. The entry $c_i$
of a pair is maximal in both its rows. Define the loss by

$$
2M+m=2d+1,\qquad B=\sum_i(C/c_i-1).
$$

Use $f=\phi_1(C^2)$ as the cost of each row before adding the
[extra terms](../GraphSphericity/Loss/Scalar.lean). An unpaired row
costs at least $f+D$. Each endpoint of pair $i$ costs at least
$f+H(C/c_i-1)$. For this [pair estimate](../GraphSphericity/Loss/Pair.lean),
Lean proves a tangent bound on $c(\phi_0(c^2)-f)-H(C-c)$ between
$b$ and $e=4/5+2p$. Above $e$ the factorization of $\phi_1(c^2)-f$
suffices, including at $C$. The [endpoint inequalities](../GraphSphericity/Loss/Endpoints.lean)
also give $E-nf\le T$. Thus the [sum over all labels](../GraphSphericity/Loss/Budget.lean)
gives

$$
nf+mD+2HB\le\mathcal E\le E,\qquad 2HB\le T-mD,
$$

where $D=7/15+1.95p+5p^2$, $H=9/8+9p$ and $T=6-49.5p-109p^2$.
Because $B\ge0$ and $m$ is odd, $m\le11$ and $mp<1$.

### Why the pair differences force more loss

Apply the cut to the $m$ unpaired labels. Their shift is bounded by
$(1+mp)I$, so we can [select](../GraphSphericity/Midpoint/Selection.lean)
$k=(m+1)/2$ columns $Y$ with $Y^TY\succeq\mu I$ for
$\mu=(1-s)(1-mp)/2>0$. There are $M+k=d+1$ pair differences and
selected columns altogether. Lean takes a dependence among them directly.
Independence of $Y$ forces a nonzero coefficient on some difference.
This gives precisely a dependence after projection away from $Y$.
[Orient the pairs](../GraphSphericity/Midpoint/Orientation.lean) by the
signs of the coefficients and normalize to obtain

$$
x=\sum_i q_i a_i,\quad z=\sum_i q_i b_i,\quad x-z=Yh,\qquad
q_i\ge0,\quad\sum_i q_i=1.
$$

Set $U=\|x-z\|$, $W=\|x+z\|$, $X=-x\cdot z$ and
$\gamma=sk/(2\mu)=pk/(1-mp)$. The
[paired products](../GraphSphericity/Midpoint/Pairs.lean)
$a_i\cdot b_i=s-(1-s)c_i$ and the triangle inequality give

$$
X+s\ge(1-s)\sum_i c_i q_i^2,\qquad
W\le\sqrt{2(1-s)}\sum_i q_i\sqrt{C-c_i}.
$$

The bounds $Y^Tx,Y^Tz\le s\mathbf1$ give
$U^2\le2s\|h\|_1+W\|Y\,|h|\|$. To control the
[absolute coefficients](../GraphSphericity/Midpoint/Absolute.lean),
expand $\|Y\,|h|\|^2-U^2$. The coefficient $|h_i||h_j|-h_i h_j$
vanishes on the diagonal and is nonnegative elsewhere, so this difference
is at most $s\|h\|_1^2$. Since $\mu\|h\|_1^2\le kU^2$, we get
$U\le2\sqrt{2s\gamma}+W\sqrt{1+2\gamma}$, including at $U=0$.
Substituting into $4X=U^2-W^2$ and
[completing the square](../GraphSphericity/Midpoint/Square.lean) gives

$$
\sqrt{X+s}\le\sqrt{s(1+2\gamma)}+\sqrt{\gamma/2}\,W.
$$

Cauchy–Schwarz against $(q_i\sqrt{c_i})_i$ now explains the reciprocal
loss. The squared norms of the two other vectors are
$\sum_i 1/c_i=(M+B)/C$ and $\sum_i(C-c_i)/c_i=B$.
Since $\sum_i q_i=1$, the common norm is positive and cancels, giving
the [midpoint inequality](../GraphSphericity/Midpoint/Theorems.lean)

$$
1\le\sqrt{p(1+2\gamma)(M+B)/C}+\sqrt{\gamma B}.
$$

### The six possible values of $m$

Put $V=pB/(1-mp)$. The second radicand is $kV$ and the first is at most
$1/2+V+kp^2/(1-mp)$. Using $(\sqrt a+\sqrt b)^2\le7a/5+7b/2$
and $2HB\le T-mD$, the [final comparison](../GraphSphericity/Loss/Final.lean)
forces

$$
R=\frac{6H}{35}(1-mp)-(k+2/5)p(T-mD)-\frac{4k}{5}Hp^2\le0.
$$

For each $m=1,3,5,7,9,11$ the cubic coefficient of $R$ is positive.
Replace $p^3$ by its tangent at $1/30$. The remainder is
$p^3-(p/300-1/13500)=(p-1/30)^2(p+1/15)\ge0$. Lean verifies the
[six table entries](../GraphSphericity/Loss/Table.lean) with exact
rational arithmetic. Each quadratic has positive leading coefficient and
negative discriminant. Hence $R>0$, completing the
[odd bound](../GraphSphericity/Loss/Theorems.lean).

Finally, [the dimension argument](../GraphSphericity/Core/Dimension.lean)
restricts a code with $q>2d$ and products below $1/q$ to any $2d+1$
labels. In dimension zero even one unit vector is impossible.
Thus $d\ge\lceil q/2\rceil$. Applied to the projected code from the
biclique, this gives $p+\lceil q/2\rceil\le D+1$ for $0<q\le p+1$,
where $p,q$ now denote the part sizes.

## Attainment and arbitrary extensions

The upper bound supplies a feasible dimension, including dimension zero
for the empty and one-vertex graphs. The natural infimum defining
sphericity is therefore [a minimum](../GraphSphericity/Core/Upper.lean)
under either threshold convention. Relabel the balanced biclique by
$\{0,\ldots,N-1\}$ to witness the [maximum](../GraphSphericity/Core/Maximum.lean)
among graphs on that label set.

For $N=4k+3$ the formula has the same value at $N$ and $N-1$. Restricting
any representation to an induced copy of $K_{2k+1,2k+1}$ gives the lower
bound at $N-1$, so every choice of a neighborhood for the last vertex
is extremal. The [arithmetic consequences](../GraphSphericity/Core/Consequences.lean)
include the equal-part formula, the values through eight vertices and
the strict improvement over $N-2$ from $N=7$ onward.
