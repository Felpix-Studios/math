# Optimal density with nonparallel cylinders

[Preprint](paper.pdf) · [LaTeX](paper.tex)

One packing of infinite congruent circular cylinders in three dimensions, with no two axes parallel, has volume fraction tending to $\pi/\sqrt{12}$ in balls about every fixed center. This reaches the [Bezdek–Kuperberg upper bound](https://doi.org/10.1112/S0025579300012808). [Eliyahu](https://arxiv.org/pdf/2310.06943#page=19) obtained this value as an upper density and asked for the best lower density and its attainment. See also [AIM 779](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/779-can-nonparallel-cylinder-packings-approach-optimal-lower-density.md).

## How the proof works

The problem with tilting an axis is that its horizontal projection is a whole line. A later, nearly vertical axis must avoid a neighborhood of that line. The proof arranges whole strips to cover almost all of a square and overlap heavily outside it. This keeps the losses small at every large radius. A first-covering rule also controls the losses inside each square.

## Higher dimensions and sphere packings

- In $\mathbb R^{n+k}$, with $n\ge2$ and $k\ge1$, tubes around $k$-flats attain the parallel benchmark $\Delta_n$ with every two carrier directions intersecting in the smallest possible dimension $\max(0,k-n+1)$. For $n>2$ the paper leaves open whether skew tubes can beat this benchmark.
- A lattice section can be moved isometrically onto each tilted carrier while preserving the packing density and removing all contacts between different sections. In dimensions 3, 8 and 24 one obtains the optimal sphere packing density with exactly two contacts per ball, in doubly infinite straight strings with pairwise nonparallel axes. The Leech density also admits entire $E_8$ contact components, with 240 contacts per ball.

The density limit holds on every dilated bounded Jordan measurable set. The directions approach a common limiting plane. There is no assertion of translation invariance or uniform convergence over arbitrary moving centers.

The proof uses no numerical certificate.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
