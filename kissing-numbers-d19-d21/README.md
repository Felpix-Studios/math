# Improved kissing numbers in nineteen and twenty-one dimensions

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Exact C++17 checker](check_kissing.cpp)

We prove that the kissing numbers in 19 and 21 dimensions are at least **12,460** and **31,560**, improving the best published bounds of 11,948 (Ho) and 29,768 (Cohn and Li).

## How the proof works

- **Dimension 19** ([data](d19/data/D19-12460.txt)). Cut the 20-dimensional odd-sign configuration by the hyperplane orthogonal to a tetrad and add one reshaped projected sign vector for each of the 1,792 head patterns of the punctured Golay code with a nonzero tail.
- **Dimension 21** ([data](d21/data/D21-31560.txt)). Keep every base point of the Cohn-Li odd-sign configuration and add 3,840 sign vectors of punctured Golay codewords weighted $\pm 2$ on one line of the projective plane of order 4 and $\pm 3$ elsewhere.

## Verification

`check_kissing.cpp` checks every pair of points (no symmetry reduction) in exact integer / $\mathbb Z[\sqrt 2, \sqrt 3]$ arithmetic, confirming $\langle x, y \rangle \le \|x\| \|y\| / 2$ for all pairs:

```sh
g++ -O2 -std=c++17 -pthread check_kissing.cpp -o check_kissing
./check_kissing d19/data/D19-12460.txt --threads 4
./check_kissing d21/data/D21-31560.txt --threads 4
```

Expected results: `D19-12460.txt` checks 77,619,570 pairs with 0 violations (`result: PASS`); `D21-31560.txt` checks 498,001,020 pairs with 0 violations (`result: PASS`).

## Build

Run twice from this directory.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```
