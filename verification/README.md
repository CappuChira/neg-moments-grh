# Reproducible Zero-Dependency Finite Checks

All nine scripts in this directory use **Python 3 standard library only** (`decimal`, `fractions`, `math`, `cmath`, `itertools`, etc.; Python 3.10+ recommended for `itertools.pairwise` in script 09).

Run the complete verification suite:

```sh
./run_all.sh
```

| Script | Scope Verified |
|---|---|
| `verify_01_allcond_k1.py` | All-conductor $2:1$ $k=1$ kernel identities, Euler constant $3.036395\ldots$, critical stopping-tree inequalities |
| `verify_02_critical_endpoint.py` | Exact involution $H(H(x))=x$, primitive-character Gram matrices (`q = 15, 21, 32, 45`), 2,730 floor points, Euler–Maclaurin $\zeta$ checks |
| `verify_03_left_microline.py` | 8,446 finite checks (130-digit Decimal block inequalities, middle-range & contour balance) |
| `verify_04_mertens_floors.py` | 1,900-digit Decimal + exact `Fraction` interval-certified floors across 198 states / 19,789 blocks ($r \in \{0.5, 1, 1.25, 2, 3, 10\}$) |
| `verify_05_mertens_identities.py` | Guinand–Weil kernel integral ($7.36\times 10^{-9}$), Euler–Maclaurin zero-free disk $|G(s)-1|\le 0.4717 < 1$, exact $\sum_{n\le 50000}\mu_{0.5},\mu_{1.5}$ vs Hankel main term |
| `verify_06_liouville_and_curved.py` | 20,363 checks across 9 groups (Euler coefficients, Abel identities, 7,128 primitive Gram entries, 6,160 certified floors, 504 common-rare-set curved-contour constraints, CRT witness) |
| `verify_07_ap_polylog.py` | Fejér-weighted Gram row sums (`< 1e-70` interval width), explicit $\log D \ge 100$ density chain, primorial Euler weight convergence ($< 10$), 17,222 certified floors, 7,200 Gaussian-integer convolutions |
| `verify_08_bdh_and_expsums.py` | Squared Euler weight $\in (119, 149)$, 445,690 rationally certified floors, 6,759 exact cyclotomic Gauss-sum identities, 1,856 complete gcd-stratified sums, 56 Mellin IBP quadratures |
| `verify_09_short_intervals_and_mur.py` | 70,539 certified short-window moment floors, 111,101 adaptive-window geometry checks, 1,992 certified real-order Euler products, 4,500 exact kernel endpoint identities, 364 spline quadratures |

*Scope note*: Finite scripts check exact algebra, rational-interval floor certifications, and numerical diagnostics. Infinite-range asymptotic theorems and RH/GRH conclusions are proved analytically in `../paper/main.pdf`, and the algebraic/combinatorial core is machine-checked in `../lean/`.
