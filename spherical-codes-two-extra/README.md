# Spherical codes with two points beyond the orthoplex

[Preprint](paper.pdf) · [LaTeX](paper.tex)

For $d\ge10^8$, every set of $2d+2$ unit vectors in $\mathbb R^d$ has two distinct labels with inner product at least $1/(d+2)$. The product is signed. The code need not contain any opposite pairs.

The lower bound is attained whenever $d+1$ has an odd prime power divisor congruent to $1$ modulo $4$. For every fixed $N$, dimensions with at least $N$ nonisometric optimizers at this value have relative density one in each fixed infinite arithmetic progression. For the optimum $\rho$ over all codes, in all large dimensions,

$$
0\le \rho(d,2d+2)-\frac1{d+2}
=O\left(\frac{\sqrt{\log d}}{d^{7/2}}\right).
$$

The paper leaves open whether equality holds in every sufficiently large dimension. The cutoff is sufficient and is not asserted to be sharp.

## Classification and construction

A code meeting the bound in the theorem consists of two centered simplices. After permutation, all unmatched cross products are $1/(d+2)$ and all matched ones are $-1+2/(d+2)$. The two within-simplex Gram matrices are determined by symmetric nonnegative stochastic matrices $C,D$ of order $d+1$ with zero diagonal,

$$
CD=DC=(C+D)/2,\qquad (I-2C)|_{\mathbf 1^\perp}\succ0.
$$

The converse holds at every order where such a pair exists. The support of $C$ alone determines both matrices. The proof turns an approximate pairing into an exact identity by testing an inverse only on the pair centers. Paley graphs and repetition give exact examples. A path of balanced sign changes gives the all-dimensions approximation.

[Bachoc and Vallentin](https://arxiv.org/abs/0708.3947) proved optimality and uniqueness for the Petersen code in dimension four. [He](https://hexagonmath.org/2612.02972v1) established the leading limit $d\rho(d,2d+2)\to1$. See also the [transition for growing excess](../spherical-codes-fixed-excess/README.md).

## Build

The proof requires no numerical certificate. Run twice in this folder.

~~~sh
pdflatex -no-shell-escape -halt-on-error paper.tex
~~~
