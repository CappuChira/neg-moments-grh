# Manuscript (`neg-moments-grh`)

**Title**: *Critical-Endpoint Negative Moments of $L$-Functions, the Mertens Function, and Möbius Sums in Arithmetic Progressions and Exponential Sums*  
**Author**: `Anon.` · **Format**: AMS `amsart` (37 pages) · **License**: Apache License 2.0 (`../LICENSE`)

## Files

- `main.tex`: LaTeX entry point (includes `sections/*.tex`).
- `main.pdf`: Precompiled PDF (37 pages, zero LaTeX errors, zero undefined references, zero overfull boxes).
- `sections/`: Modular section sources (`introduction.tex`, `moments.tex`, `contour.tex`, `progressions.tex`, `applications.tex`, `formal.tex`, `references.tex`).
- `checks.py`: Zero-dependency Python 3 script reproducing the exact rational calculations in Sections 2, 4, 6, 7, and 9 (Euler–Maclaurin disk constants `29/30` and `29/40`, four primitive-character Gram matrices, and strict rational Euler-product bounds `< 10` and `< 149`).

## Section Map

1. **Section 1** (`sections/introduction.tex`): Introduction, notation, Theorems 1.1–1.7, and literature comparison.
2. **Section 2** (`sections/moments.tex`): Explicit formula, hybrid large sieve, and Fejér–Schur mean square.
3. **Section 3** (`sections/moments.tex`): Halving stopping tree, integer moment orders, and negative moment bounds (Theorems 1.1–1.2).
4. **Section 4** (`sections/contour.tex`): Mertens, Liouville, and real powers of the Euler product (Theorem 1.3).
5. **Section 5** (`sections/contour.tex`): Scalar block-tail ceiling for curved contours (Theorem 1.4).
6. **Section 6** (`sections/progressions.tex`): Conductor Euler weights and arithmetic progressions (Theorem 1.5).
7. **Section 7** (`sections/applications.tex`): Sharp truncation, $L^p$ twisted moments, and uncentered BDH variance (Theorem 1.6).
8. **Section 8** (`sections/applications.tex`): Oscillatory Mellin integrals and global / short-interval exponential sums (Theorem 1.7).
9. **Section 9** (`sections/formal.tex`): Lean 4 (`v4.36.0`) formal verification scope (49 files, 213 theorems) and reproducible finite checks.

## Rebuild Locally

```sh
latexmk -pdf -interaction=nonstopmode main.tex
python3 -B checks.py
```

