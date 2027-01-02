# A bound without the logarithmic factor

This guide follows Proposition B.1 and its Lean proof. Write $m=d+1$
and $R=\sqrt m$. For $R\ge 10^{120}$ it gives

$$
\rho(d,2d+2) - \frac1{d+2} \le \frac{10^{47}}{(d+1)^{7/2}}.
$$

The cutoff and constant simplify the estimates. The theorem
[`upper_no_log`](../SphericalCodes/Constructions/AllOrders.lean#L14)
gives the upper bound. Together with Theorem 3.1 this gives an
$O(d^{-7/2})$ error. The final comparison in
[all_orders](../SphericalCodes/Constructions/AllOrders.lean) gives the
$O(\sqrt{\log d}\,d^{-7/2})$ estimate of Appendix A. The main
theorem uses [`all_orders_no_log`](../SphericalCodes.lean#L58) for the
error term and [`theorem_1_1`](../SphericalCodes.lean#L53) for the lower
bound, exact orders and multiplicity.

This proof uses a different path from the one in Lemma A.1. Two changes
remove the logarithmic factor. We change signs
only in a short interval of offsets, avoiding offsets where the
autocorrelation is large. We also center the column at every iteration,
so the fixed point already has zero row sums.

## A path of symmetric signs

All functions below are real columns on $G=\mathbb Z/m\mathbb Z$.
Use counting measure, convolution $*$, and the Euclidean inner product.
The circulant of $f$ has entries $f(i-j)$, so multiplication of circulants
corresponds to convolution. Write $X(f)=\langle f,f*f\rangle$.

We need symmetric sign columns $e$, with $e(0)=0$ and $|e(i)|=1$
elsewhere, satisfying

$$
\left|\sum_i e(i)\right|\le 3,\qquad
\|e*e\|_2\le 10^6 R^2.
$$

The sum must stay fixed along the path. We require $X(e)$ to start at
least $10^{25}R^2$ and finish at most $-10^{25}R^2$. Each step changes
at most four offsets. Only at these offsets do we require
$|(e*e)(i)|\le 10^{30}R$. The correlations at offsets $1$ and $-1$
can be of order $m$.

Group the offsets of radii $2j-1$ and $2j$ together, where the radius
is the least absolute representative. Within a group put a common
sign times $(-1)^{\mathrm{radius}}$. Every complete group sums to zero.
The last group, if incomplete, has at most three members.
[Alternating.lean](../SphericalCodes/Constructions/Alternating.lean)
also handles the antipodal singleton for even orders.

Set $k=\lceil10^{20}R\rceil$ and let $T$ be the offsets of radius
at most $2k$, including zero. Then $8k<m$ and $|T|\le10^{21}R$.
Let $g$ equal the alternating signs on $T\setminus\{0\}$, zero elsewhere.
Each nonzero summand of $X(g)$ equals one by parity, since in this
interval no sum of three signed radii can wrap around the group.
Taking $k+1\le i\le2k$ and $1\le j\le k$ gives $k^2$ such summands
$g(i)g(i-j)g(j)$. Thus $X(g)\ge10^{40}R^2$.
See [Window.lean](../SphericalCodes/Constructions/Window.lean).

## Selecting the remaining signs

Set $b=0$ on $T$ and take independent fair signs for the remaining
groups, using the alternating rule. Put $C=b*b$. We use the following
finite variance inequality for any function of the coins. If
$\omega^j$ flips coin $j$, then

$$
\mathbb E F^2 \le (\mathbb E F)^2 +
 \frac14\mathbb E\sum_j (F(\omega^j)-F(\omega))^2 .
$$

Averaging in a single coordinate decreases the second moment by exactly
one quarter of its expected squared difference. Convexity shows that
no other expected squared difference increases. Iterating proves the
inequality, formalized in [Coin.lean](../SphericalCodes/Constructions/Coin.lean).

For $i\notin\{0,1,-1\}$, at most six terms in $C(i)$ use a repeated
coin. Indeed the two radii differ by at most one in such a term,
forcing $2x\in\{i,i-1,i+1\}$ for the offset $x$. Each equation has at
most two solutions. Thus $|\mathbb E C(i)|\le6$. A flip has mass at
most eight in the column and changes $C(i)$ by at most sixteen.
The variance inequality gives $\mathbb E C(i)^2\le100R^2$.
On the three exceptional offsets use $|C(i)|\le R^2$. Hence

$$
\mathbb E\|C\|_2^2\le110R^4,\qquad
\mathbb E\sum_{i\in T}|C(i)|\le10^{23}R^2.
$$

The random variables $X(b)$ and $\langle b,u\rangle$ have mean zero
by simultaneous reversal of all coins. For one flip $b\mapsto b'$,

$$
X(b')-X(b)=\langle b'-b,b'*b'+b'*b+b*b\rangle.
$$

The last vector is bounded entrywise in absolute value by $3|C|+24$.
On the group of the flipped coin the squared norm of $b'-b$ is at most
sixteen. Cauchy–Schwarz on each group and the variance inequality give
$\mathbb E X(b)^2\le10^6R^4$. The same argument on a linear form gives
$\mathbb E\langle b,u\rangle^2\le4\|u\|_2^2$.
For $u=g*g$, Young's inequality gives $\|u\|_2\le |T|^{3/2}\le R^2$.

Choose one outcome on which

$$
\|C\|_2^2+\frac{X(b)^2}{10^8}
  +\frac{R^2}{10^{22}}\sum_{i\in T}|C(i)|
  +\langle b,g*g\rangle^2 \le 10^5R^4.
$$

The expectation bounds ensure existence. Details are in
[Moments.lean](../SphericalCodes/Constructions/Moments.lean) and
[Selection.lean](../SphericalCodes/Constructions/Selection.lean).

## Crossing the interval

Start at $b+g$. In increasing order of radius, reverse each group in
the interval unless some offset in it satisfies $|C(i)|>10^{29}R$.
There are at most $4R$ offsets in the skipped groups by the bound
$\sum_{i\in T}|C(i)|\le10^{28}R^2$.

At any step write $e=b+v$, with $v$ supported on $T$ and bounded by
one. We have $\|v*v\|_2\le R^2$. Symmetry gives
$\|b*v\|_2^2=\langle b*b,v*v\rangle$, which proves the required bound
on $\|e*e\|_2$. For two such columns $e,e'$,

$$
|(e*e')(i)|\le |C(i)|+2|T|.
$$

This proves the required estimate on the changed offsets. The cubic
expansion of $b\pm g$ has leading term $\pm X(g)$. The other three terms
are bounded by the selected estimates on $X(b)$, $\langle b,g*g\rangle$
and $\sum_{i\in T}|C(i)|$. For the actual endpoint apply the cubic
difference formula on the skipped offsets. Its cost is bounded by

$$
6\sum_{i\in T}|C(i)|+12|T|\cdot4R \le 10^{30}R^2.
$$

This proves the endpoint signs with room to spare.
See [Path.lean](../SphericalCodes/Constructions/Path.lean) and
[Endpoints.lean](../SphericalCodes/Constructions/Endpoints.lean).

## Centering inside the iteration

Write $[f]$ for the circulant of a column $f$. We seek $V=[v]/m$
and $H=[h]/m$. Let $u$ be zero at zero and
$1/(m-1)$ elsewhere. Write $Qf=f-(\sum f)u$ and put

$$
z=\frac{10^{45}}{R^3},\quad c=2-z,\quad
w=e(c-h),\qquad r=\sum w,\qquad v=Qw .
$$

The product defining $w$ is pointwise. On columns vanishing at zero,
$Q$ is an orthogonal projection. On symmetric $h$ with $\|h\|_2\le10^8$
iterate the map

$$
h\longmapsto (v*v-h*h)/(2m).
$$

Write $\|f\|_{\rm op}$ for the norm of convolution by $f$.
Young's inequality gives $\|f\|_{\rm op}\le R\|f\|_2$, and
$\|e\|_{\rm op}^2\le\|e*e\|_1\le10^6R^3$.
Projection and the sign balance give $\|v-ce\|_2\le10^9$.
Consequently $\|v\|_2\le3R$, and each of $v,ce,h$ has operator norm
at most $m/100$. In the square $v*v$ separate $c^2 e*e$ from
$(v+ce)*(v-ce)$. These bounds show the ball is invariant.
Factor both differences of squares. For fixed $e$ the bound
$\|\Delta v\|_2\le\|\Delta h\|_2$ gives a contraction factor at most
$1/50$. Lean uses the sufficient bound $1/2$ and minimizes displacement
on the compact ball to obtain a fixed point.
See [FixedColumn.lean](../SphericalCodes/Constructions/FixedColumn.lean).

The fixed equation $2mh=v*v-h*h$ implies $\sum h=0$ by summation and
the norm bound. It gives $|h(i)|\le5$ by Cauchy–Schwarz. Convolving it
with $x$ and using the operator bounds gives $\|h*x\|_2\le\|v*x\|_2$.
Taking the inner product with $x$ now gives $\langle x,h*x\rangle\ge0$.
In particular $0\le a_0=h(0)$ and $h(i)\le a_0$. Appendix B obtains
positivity directly from $(I+[h]/m)^2=I+([v]/m)^2$ and
$\|h\|_{\rm op}<m$.

## Finding a small row error

From $r=c\sum e-\langle e,h\rangle$ and the fixed equation we obtain

$$
2mr+c^2 X(e)=2mc\sum e
  -\langle e*(v+ce),v-ce\rangle+\langle e*h,h\rangle.
$$

The absolute values of the three terms on the right are bounded by
$12R^2$, $10^{20}R^2$ and $10^{16}R^2$, respectively. Thus
$|2mr+c^2X(e)|\le 10^{23}R^2$. Since $c\ge1$, the endpoint bounds on
$X(e)$ show that $r$ starts nonpositive and ends nonnegative.

For a step $e\to e'$ write $\Delta h=h'-h$ and $b_0=(e'-e)(c-h)$.
Then $\Delta v=Qb_0+t$ where $t=-Q(e'\Delta h)$.
Here $\|b_0\|_1\le56$, $\|Qb_0\|_1\le112$ and
$\|t\|_2\le\|\Delta h\|_2$. The difference of fixed equations is

$$
2m\Delta h=(v'+v)*(Qb_0+t)-(h'+h)*\Delta h.
$$

Young's inequality on $Qb_0$ and the operator bounds on the other
terms give $\|\Delta h\|_2\le10^4/R$. On changed offsets the bound
on $e*e$ gives $|h(i)|\le10^{32}/R$ by expanding around $ce$.

For the remaining term in $\Delta r$, pair the last display with $e'$.
The vector $W=(v'+v)*e'$ has length at most $10^{11}R^2$ and
$|W(i)|\le10^{32}R$ on changed offsets, by expansion around $ce,ce'$.
Pair $W$ with $b_0$ using the entrywise estimate. Pair it with $t$ and
$Qb_0-b_0$ using their $O(1/R)$ lengths. The last inner product uses
$\|(h'+h)*e'\|_2=O(R^2)$. After division by $2m$ this proves
$|\langle e',\Delta h\rangle|\le10^{40}/R$.
The sign count stays fixed, so $|\Delta r|\le10^{44}/R$.
At the crossing some column has $|r|\le10^{44}/R$.
See [RowChange.lean](../SphericalCodes/Constructions/RowChange.lean)
and [Swap.lean](../SphericalCodes/Constructions/Swap.lean). The crossing
is [balanced_on_route](../SphericalCodes/Constructions/Balanced.lean).

## Realization

Taking the fixed equation at zero and using the projection formula gives

$$
m(c^2-2a_0)=(c-a_0)^2+\frac{r^2}{m-1}.
$$

It follows that $a_0\le c^2/2\le c$. Now $(c-a_0)^2\le2(2-a_0)$,
$r^2/(m-1)\le mz$ and $c^2\ge4-4z$. Substitution gives
$(2m-2)(2-a_0)\le5mz$, hence $2-a_0\le10z$. The diagonal of
$H$ in Proposition 4.1 is $a=a_0/m$. Thus $0\le2/m-a\le10^{46}/m^{5/2}$.
For $i\ne0$,

$$
h(i)+|v(i)|\le c+\frac{|r|}{m-1}\le2.
$$

Let $P=I-J/m$. The centered factors $P+[h\pm v]/m$
are positive on the zero-sum subspace by the operator bounds. Their
product is $P$ by the fixed equation. Proposition 4.1's Gram construction
therefore gives a code in dimension $m-1$ at ceiling $1/(m-1+a_0)$.
Subtracting $1/(m+1)$ gives

$$
\frac{2-a_0}{(m-1+a_0)(m+1)}
 \le \frac{2\cdot10^{46}}{R^7}
 \le \frac{10^{47}}{(d+1)^{7/2}}.
$$

The diagonal estimates are in [FixedBounds.lean](../SphericalCodes/Constructions/FixedBounds.lean)
and the construction is in [Reciprocal.lean](../SphericalCodes/Constructions/Reciprocal.lean).
[`circulant_admissible`](../SphericalCodes/Constructions/Circulant.lean#L34)
checks all hypotheses of Proposition 4.1.

## The original coloring equation

The same signs also give a small common row sum in the coloring
equation of Proposition 4.3. This is a separate consequence of the
construction. Let $E$ have column $e$ at the crossing, set $Y$ equal to
the circulant with column $v/m$ and put

$$
\Phi(X)=E\circ(2J/m-(\sqrt{I+X^2}-I)).
$$

The fixed equation and positivity of the circulant with column $h$
give $\sqrt{I+Y^2}-I$ with column $h/m$. The residual $\Phi(Y)-Y$
therefore has column $(ze+ru)/m$. Its Frobenius norm is at most
$10^{46}/R^3$, using $\|e\|_2\le R$ and $\|u\|_2\le2/R$.

On the Frobenius ball of radius four, $\Phi$ has Lipschitz constant
at most $49/50$. This follows in the two eigenbases from
$|x|\le(49/50)\sqrt{1+x^2}$ for $|x|\le4$. Both $Y$ and the unique
symmetric fixed point $V$ belong to this ball. Hence
$\|V-Y\|_F\le50\|\Phi(Y)-Y\|_F$. Uniqueness implies translation
invariance of $V$, so its row sums are equal. Since the row sums of
$Y$ vanish, Cauchy–Schwarz bounds the absolute value of the common row
sum by $\|V-Y\|_F\le10^{48}/R^3$. See
[coloring_error](../SphericalCodes/Constructions/ColoringError.lean)
and [coloring_on_route](../SphericalCodes/Constructions/ColoringBalance.lean).
