# Spherical Codes Beyond the Orthoplex: Exact Bounds, Paired Limits, and a Phase Transition

[Preprint](paper.pdf) · [LaTeX](paper.tex)

Let $\rho(d,n)$ be the least possible maximum **signed** inner product of distinct labels among $n$ unit vectors in $\mathbb R^d$. The orthoplex attains zero at $n=2d$. We ask how the optimum grows when we add $k$ points. No symmetry is assumed.

## Main results

### Two extra points

For $d\ge 10^6$, every code of $2d+2$ points has a product at least $1/(d+2)$. The cutoff is sufficient and may be far from sharp. Equality holds whenever $d+1$ has an odd prime power divisor congruent to $1$ modulo $4$. For each fixed $N$, dimensions with at least $N$ nonisometric optimizers at this value have relative density one in every fixed infinite arithmetic progression. In all large dimensions,

$$
0\le \rho(d,2d+2)-\frac{1}{d+2}
=O\left(\frac{\sqrt{\log d}}{d^{7/2}}\right).
$$

An equality code consists of two centered simplices. Its matched cross products are $-1+2/(d+2)$ and all its other cross products are $1/(d+2)$. A single support graph determines both simplices. The two within-simplex Grams correspond to symmetric nonnegative stochastic matrices $C_+,C_-$ of order $d+1$ with zero diagonal and

$$
C_+C_-=C_-C_+=(C_++C_-)/2,\qquad (I-2C_+)|_{\mathbf 1^\perp}\succ0.
$$

Conversely, these conditions give a code at the bound at every order where such matrices exist. Sections 3–4 prove the classification and a sharp stability estimate for the pair centers. Paley graphs and repetition give exact constructions. Appendix A uses a path of balanced sign changes to prove the all-dimensions estimate. It remains open whether equality holds in every sufficiently large dimension.

### Fixed and growing excess

For each fixed $h\ge1$ the adjacent excesses $2h-1$ and $2h$ have the same leading constant,

$$
\lim_{d\to\infty}d\rho(d,2d+2h-1)
=\lim_{d\to\infty}d\rho(d,2d+2h)=\kappa_h.
$$

We have $\kappa_1=1$, $\kappa_h>\sqrt h$ for $h\ge2$ and $\kappa_h\sim\sqrt h$. Sections 5–7 express $\kappa_h$ as an attained minimum over three kernels and recover every admissible triple in all large dimensions for both parities. The same reciprocal matrices that describe finite equality give all minimizers for $h=1$ in operator form. For $k=2$, Theorem 7.3 relates the second-order gap to the trace of the limiting center block and shows why strong convergence matters. Whether $\kappa_2=3/2$ remains open.

For $k\to\infty$ with $k=o(d^{3/4})$,

$$
\rho(d,2d+k)=(1+o(1))\min\left\{\frac{\sqrt{k/2}}{d},\frac{1}{2d^{3/4}}\right\}.
$$

The branches meet at $k\sim\sqrt d/2$. The first uses opposite pairs. The second balances simplex vertices and affine functions on a common axis. Sections 8–11 prove the matching lower bound using the paired Gram matrix from Section 2. Section 12 gives bounds on the number of points at a prescribed product. If $k/d^{3/4}\to c>0$, the lower limit of $d^{3/4}\rho(d,2d+k)$ is strictly above $1/2$. The sharp coefficient is open.

## How the proof works

Section 2 groups nearly opposite vectors into pairs and writes their Gram matrix in terms of pair centers and differences. For two extra points, a perfect matching and one linear relation force the cross products at equality. For fixed excess, the same decomposition leads to the three limiting kernels. For growing excess, the lower bound measures how much of the code can still be organized into pairs.

The proof requires no numerical certificate.

## Earlier work

[Bachoc and Vallentin](https://arxiv.org/abs/0708.3947) proved optimality and uniqueness for the Petersen code in dimension four. [Bukh and Cox](https://arxiv.org/abs/1803.02949) studied absolute products. [Balla](https://arxiv.org/abs/2305.19047) proved a general lower bound. [He](https://hexagonmath.org/2612.02972v1) solved the one-extra-point problem in large dimensions, proved the fixed-excess lower-limit bound with strictness for $k\ge3$, and obtained both limits for $h=1$.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
