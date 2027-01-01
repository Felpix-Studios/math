# A transition and paired limits for spherical codes beyond the orthoplex

[Preprint](paper.pdf) · [LaTeX](paper.tex)

Let $\rho(d,n)$ be the smallest possible maximum **signed** inner product of distinct labels among $n$ unit vectors in $\mathbb R^d$. The orthoplex has $2d$ points with maximum product zero. For $k\to\infty$ and $k=o(d^{3/4})$,

$$
\rho(d,2d+k)=(1+o(1))\min\left\{\frac{\sqrt{k/2}}d,\frac1{2d^{3/4}}\right\}.
$$

The transition occurs at $k\sim\sqrt d/2$. Opposite pairs attain the first branch asymptotically. In the second construction two families of simplex vertices and affine functions share a balancing axis. At $k$ comparable to $d^{3/4}$ the paper proves the order of magnitude.

## Fixed numbers of extra points

For every fixed $h\ge1$, adding $2h-1$ or $2h$ points gives the same limiting constant,

$$
\lim_{d\to\infty}d\rho(d,2d+2h-1)
=\lim_{d\to\infty}d\rho(d,2d+2h)=\kappa_h.
$$

The paper expresses $\kappa_h$ as a minimum over three bounded kernels with a common rank constraint. We have $\kappa_1=1$, $\kappa_h>\sqrt h$ for $h\ge2$ and $\kappa_h\sim\sqrt h$. Determining individual values for $h\ge2$ remains open here.

[Bukh and Cox](https://arxiv.org/abs/1803.02949) studied absolute products. [Balla](https://arxiv.org/abs/2305.19047) gave a lower bound across excesses. [He](https://hexagonmath.org/2612.02972v1) proved the fixed-excess lower-limit bound, its strictness for $k\ge3$ and the limits for $h=1$. The joint asymptotic above allows $d$ and $k$ to grow together. The [two-extra-point paper](../spherical-codes-two-extra/README.md) treats exact equality at $k=2$.

## Proof and build

Sections 2–5 give the constructions and the matching lower bound. The lower bound combines fourth moments, two cubic tests on pair centers and a rank estimate after a weighted projection. Sections 6–7 preserve the rank constraint through a common operator limit and reconstruct finite codes.

The proof requires no numerical certificate. Run twice in this folder.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper.tex
~~~
