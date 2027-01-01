# Sharp dimensions for Hamming graphs and Cartesian powers

[Preprint](paper.pdf) · [LaTeX](paper.tex)

How few coordinates suffice to realize the edges of the binary cube as unit contacts, keeping all other distances strictly greater than one? For Euclidean space the answer is asymptotic to $2n/\log_2 n$. Allowing shorter edges leaves the leading term unchanged. The same constant holds for cubicity.

## Main results

For any fixed connected graph $G$ on $q\ge2$ vertices and any fixed $1\le p\le\infty$, both the threshold dimension and the contact dimension of its Cartesian $n$th power in $\ell_p$ equal

$$
\frac{\min(p,2)n\log q}{\log n}
+O_{p,G}\left(\frac{n\log\log n}{(\log n)^2}\right).
$$

[Frankl and Maehara](https://doi.org/10.1016/S0195-6698(86)80026-9) bounded the leading Euclidean coefficient for the cube between $1$ and $2\log_2 3$. [Blokhuis and Chen](https://arxiv.org/abs/1605.05121) obtained the coefficient two when additional contacts are allowed. The strict inequality on every nonedge is essential for the graph representation.

## How the proof works

1. Martingale estimates place many vertices inside a small ball. Packing an independent subset there gives the sharp lower bound.
2. The upper bound uses sparse integer columns at several scales. Small changes have nearly disjoint supports. For large changes, reduction modulo $q$ detects the first scale with many changed symbols, even when $q$ is composite.
3. The same coordinates give sharp leading dimensions for fixed distance powers of Hamming graphs. The paper also gives ranges for growing powers and measures the largest possible nonedge gap.

For $2<p<\infty$, the binary cube has optimal minimum nonedge distance $2^{1-1/p}$ at edge bound one. Attainment in $n$ coordinates is equivalent to a real Hadamard matrix of order $n$. Near attainment uses only $(2+o(1))n/\log_2 n$ coordinates.

The proof is analytic and probabilistic. It requires no numerical certificate.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
