# Maximum sphericity of a graph on a given number of vertices

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Scalar checks](check.py)

For every $N\ge 2$, the greatest Euclidean sphericity of an $N$-vertex graph is

$$
N-\left\lfloor\frac{N+5}4\right\rfloor.
$$

The complete bipartite graph with parts of sizes $\lfloor N/2\rfloor$ and $\lceil N/2\rceil$ attains the maximum. A representation uses distinct sites, with edges strictly shorter than one and nonedges strictly longer than one.

[Bilu and Linial](https://arxiv.org/pdf/math/0401293#page=17) posed the question in 2004. The [source notes of Angelini et al.](https://arxiv.org/src/2503.07361v1) conjectured the extremizer, listed the exact values through eight vertices and gave a logarithmic saving in dimension.

## How the proof works

Section 2 proves the upper bound for every graph by placing pairs of vertices on shared axes. [RT's equal-part formula](https://doi.org/10.5281/zenodo.25775785) gives the sharp lower bound for even $N$ and for $N\equiv3\pmod4$. For $N=4d+1$, the induced equal-part graph gives $3d-1$. RT's general formula and [He's result on odd spherical codes](https://hexagonmath.org/2612.02972v1) together give $3d$ for sufficiently large $d$. Sections 3 and 4 prove the lower bound independently for every $N$.

The graph problem prescribes a single threshold. For the separate problem of prescribing a strict order of all distances, [Talia's preprint](https://projectdiderot.com/papers/5b6b4096-a4c1-47ef-8643-0b72e23fe1ba) reports the exact worst-case dimension $N-2$ for $N\ge3$.

## Verification

The proof uses no numerical optimization or computer search. To check the scalar algebra in Section 4, use Python 3 with SymPy installed.

```sh
python3 -B -O check.py
```

The script uses exact rationals. It checks the small dimensions, tangent inequalities, row estimates, pair loss bounds, midpoint substitution and all six discriminants. It raises an exception on failure. The geometric arguments are in the paper.

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
