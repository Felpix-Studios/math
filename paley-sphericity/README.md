# Sublinear representations of Paley graphs and Hadamard matrices along prime subsequences

[Preprint](paper.pdf) · [LaTeX](paper.tex)

For every $0<\varepsilon<1$ and every sufficiently large $X$, at least $c_\varepsilon X/\log X$ primes $p\equiv1\pmod4$ in $[X,2X]$ admit a realization of the Paley graph in fewer than $\varepsilon p$ Euclidean dimensions. The squared distances are at most $1-(1-\varepsilon)/\sqrt p$ on edges and at least $1+(1-\varepsilon)/\sqrt p$ on nonedges.

This disproves the linear lower bound proposed by [Bilu and Linial, §5](https://arxiv.org/pdf/math/0401293#page=17). The result gives a zero lower limit for the dimension divided by $p$. The constants and the first admissible interval depend on the tolerance. A bound of smaller order than $p$ for every prime and a fixed power saving along a subsequence both remain open here.

## Main results

1. The best squared-distance margin for a Paley graph of order $q$ is $1/\sqrt q$. Exact attainment forces affine dimension $(q-1)/2$. The prime representations above approach that margin in relative terms.
2. Both prime Paley Hadamard families have subsequences of order $N$ with sign rank $o(N)$ and unit-vector margin $(1-o(1))/\sqrt N$. Exact attainment requires dimension $N$. The estimate controls the minimum signed inner product and allows larger entries.
3. For a fixed index $d\ge2$, a single real subspace works for every nonempty proper union of the $d$ multiplicative classes. Each graph has its own positive semidefinite Gram matrix and achieves at least $1-\varepsilon$ times its optimal margin. There is also one increasing sequence of even extension degrees, each dividing the next, which works eventually for every fixed odd characteristic and every fixed index coprime to that characteristic.

## How the proof works

Section 2 converts nonnegative Fourier weights to Gram matrices. Their support gives the dimension. Sections 3 and 4 approximate prescribed Gauss-sum phases and construct sparse weights. Section 5 uses norm lifts to handle extension fields. Section 6 treats the two conference matrices and their Hadamard borders.

The proof uses the prime ideal theorem for Hecke characters, Chebotarev, Jacobi sums, the Stickelberger congruence and Hasse–Davenport. The paper gives the required integral relations and spells out the signs and normalizations. No search, optimization or numerical certificate is required.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
