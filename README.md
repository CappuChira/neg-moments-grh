# `neg-moments-grh`

> **One engine — critical-endpoint and density-free negative moments of $L$-functions under RH/GRH — driving three headline bounds on Möbius and Liouville sums, with end-to-end Lean 4 formal verification.**  
> Author: `Anon.` · License: **Apache License 2.0** (`LICENSE`, `NOTICE`)

---

## Core Mechanism

Small values of $L(1/2 + \eta + it, \chi)$ dominate negative moments even on sets of tiny measure. In `paper/main.pdf`, a single analytic toolkit resolves this bottleneck across $\zeta(s)$ and Dirichlet $L$-functions:

1. **Critical-Endpoint Stopping Tree** *(Theorems 1.1–1.2)*: A halving-schedule stopping tree weighted by truncated short-prime exponential Taylor polynomials and synchronized integer moment orders reaches the exact critical endpoints $k = 1/2$ for $\zeta(s)$ (RH: $I_{-1/2}(\eta, T) \asymp_c \eta^{-1/4}$ down to $\eta = c/\log T$) and $k = 1$ over primitive conductors $\mathcal{F}(Q)$ (GRH: $O_c(\log Q)$).
2. **Density-Free Single-Modulus Mean Square** *(Theorem 1.2)*: A Fejér-window Schur–Gram estimate eliminates the $\varphi(q)/\varphi^*(q)$ density factor for every single modulus $q \ge 3$ ($\varphi^*(q) > 0$) with an explicit unconditional threshold $\log\log(qb) \ge 100$.
3. **Convergent Conductor Euler Weight** *(Section 6)*: Exact conductor regrouping satisfies
   $$\sum_{l \mid q}\frac{\varphi^*(l)}{\varphi(q)}\prod_{\substack{p \mid q \\ p \nmid l}}\left(1 + \frac{1}{\sqrt{p}-1}\right) = \prod_{p^m \| q}\left(1 + \frac{1}{\varphi(p^m)(\sqrt{p}-1)}\right) < 10 \qquad (\forall\, q \ge 1),$$
   removing all $\log\log x$ losses across arbitrary composite moduli, including primorials (with the squared weight strictly $< 149$).

---

## Three Headline Results

Let $X = \log x$ and $g \in \{\mu, \lambda\}$ (the Möbius and Liouville functions).

### 1. Classical Mertens & Liouville Bounds *(RH only — Theorem 1.3; Ceiling — Theorem 1.4)*
$$M(x) = \sum_{n \le x}\mu(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right), \qquad L(x) = \sum_{n \le x}\lambda(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right).$$
- Saves a factor of $\sqrt{\log\log x}$ inside the exponent over Bui–Florea–Heycock (`arXiv:2610.27591v1`, Theorem 1.4).
- **Sharpness of the method (Unconditional, Theorem 1.4)**: An explicit common-rare-set probability model satisfies all blockwise scalar tail bounds simultaneously across shifts, yet forces every measurable curved contour $a(t)$ to pay $\exp(\Omega(\sqrt{X}/\log X))$.

### 2. Universal All-Modulus Arithmetic Progressions *(Dirichlet GRH — Theorem 1.5)*
For every fixed $\delta > 0$ and **all** moduli $q \ge x^\delta$ (no upper bound on $q$, no composite exceptions):
$$\max_{(a,q)=1}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\mu(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4}, \qquad \max_{a \bmod q}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\lambda(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4}.$$

### 3. Global & Short-Interval All-Frequency Exponential Sums *(Dirichlet GRH — Theorem 1.7)*
$$\sup_{\alpha \in \mathbb{R}}\left|\sum_{n \le x} g(n)e(n\alpha)\right| \ll x^{3/4}(\log x)^{3/4}.$$
- Replaces the $x^\varepsilon$ factor of Baker–Harman (1991) and Zhang (2024) with an explicit $(\log x)^{3/4}$.
- Extends to **every origin $x$ and all real frequencies $\alpha \in \mathbb{R}$** on short intervals $(x, x+y]$, giving nontrivial cancellation $o(y)$ down to $y \ge \sqrt{x}\exp(A\sqrt{\log x}/\log\log x)$ (below the classical $x^{1/2+\varepsilon}$ scale).

---

## End-to-End Lean 4 Formalization (`lean/`)

All **24 / 24** analytic proof modules (`Conjectures.NegMoments.*`) together with the core `MertensRH` library and transitive multiplicative large-sieve support (`Conjectures.Goldbach.*`) are compiled and verified in one unified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) environment: **79 Lean files**, **263 kernel-audited exported theorems** (`239` in `MertensRH`, `24` in `Conjectures.NegMoments`), **0 `sorry`**, **0 custom axioms**, **0 errors**, **0 warnings in `MertensRH`/`AxiomsAudit`**, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Paper Result | Hypothesis | Interface-Free Lean 4 Declaration (`MertensRH.*`) | Verified End-to-End Scope |
|---|---|---|---|
| **Thm 1.1(1)** | RH | `thm1_1_critical_endpoint_zeta_rh` | $I_{-1/2}(\eta,T) \asymp_c \eta^{-1/4}$, $c/\log T \le \eta \le 1/4$ |
| **Lem 3.2** | RH | `lemma3_2_zeta_single_line_rh` | Dyadic $\zeta^{-r}$ moment $\le \exp(C E_a^{(r)})$, $\forall\, r > 0$ |
| **Thm 1.2(1)** | Dirichlet GRH | `thm1_2_critical_endpoint_dirichlet_grh` | $\mathbb{E}_{\mathcal{F}(Q)}|L(1/2+\eta+it,\chi)|^{-2k} \ll_{k,c} \eta^{-k^2}$, $0 < k \le 1$ |
| **Thm 1.2(2)** | Dirichlet GRH | `thm1_2_single_modulus_hybrid_grh` | Density-free single-modulus hybrid moment for $F_\mu, F_\lambda$ ($0 < r \le \theta \le 1$) |
| **Thm 1.3** | RH | `thm1_3_mertens_liouville_rh` | $|M(x)|, |L(x)| \ll \sqrt{x}\exp(C\sqrt{X}/\log X)$ |
| **Thm 1.4** | Unconditional | `curved_model_lintegral` | Common-set ceiling $\ge \frac{1}{4}e^{D_*}$ for all measurable $a(t) \ge 0$ |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_ap_all_moduli_grh` | Full three-branch spectrum for $S_\mu, S_\lambda$ ($1 \le q \le \sqrt{x}$) |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_liouville_all_classes_polylog_grh` | $S_\lambda(x;q,a) \ll_\delta \sqrt{x}X^{5/4}$ for **every** residue class $a$ and $q \ge x^\delta$ |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_subpolynomial_transition_grh` | $S_\mu, S_\lambda \ll \sqrt{x}\exp(C X^{1-\gamma})$ for $\log(2q) \ge c X^\gamma$, $\frac{1}{2} < \gamma < 1$ |
| **Thm 1.6** | Dirichlet GRH | `thm1_6_bdh_uncentered_variance_grh` | Sharp uncentered variance $V_g(x; x^\delta) \ll_\delta Q x \exp(C_\delta X^{1/2-\delta}/\log X)$ |
| **Thm 1.7** | Dirichlet GRH | `thm1_7_expsum_uniform_grh` | $\sup_{\alpha \in \mathbb{R}}|T_g(x,\alpha)| \ll x^{3/4}X^{3/4}$ for $g = \mu, \lambda$ |

- **Discharged Interfaces**: All four unconditional analytic interfaces (`EulerMaclaurinInputs`, `PrimitiveGramInputs`, `NormalizedGramOperatorInputs`, `HybridFejerIdentityInputs`) are discharged in [`lean/MertensRH/UnconditionalDischarges.lean`](lean/MertensRH/UnconditionalDischarges.lean), and all three conditional AP interfaces (`APCharacterPerronInputs`, `APCoarsePerronInputs`, `APTransitionInputs`) are discharged for both `moebius` and `liouville` from `DirichletGRH` in [`lean/MertensRH/APDischarges.lean`](lean/MertensRH/APDischarges.lean).
- **Honest Formalization Boundary**: Auxiliary extensions of Theorems 1.1–1.7 — short-window ($0 < \theta < 1$) and left-of-micro-line variants of Theorem 1.1; arbitrary-$t$, exceptional-modulus count, and supercritical/single-line variants of Theorem 1.2; reciprocal-weighted sums and non-integral $\mu_r$ / $f_{r,k}$ Hankel-slit expansions in Theorems 1.3 and 1.5; sharp $L^p$ character norms and smooth-cutoff variance $V_{g,w}$ in Theorem 1.6; and rational-arc / short-interval exponential sums in Theorem 1.7 — are proved classically in `paper/main.pdf` (Sections 2–8), with many of their analytic building blocks already formally verified under `Conjectures.NegMoments.*`.

---

## Repository Structure & Reproducing Locally

| Directory | Contents | Verification Status |
|---|---|---|
| [`paper/`](paper/) | 39-page preprint-ready AMS manuscript (`main.tex`, `sections/`, `main.pdf`, MSC 2020, complete 23-entry bibliography) + `checks.py` | 0 LaTeX errors, 0 warnings, 0 overfull/underfull boxes; `checks.py` PASS |
| [`lean/`](lean/) | Unified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) library: 52 core `MertensRH`/`AxiomsAudit` files (max 338 lines) + 27 harvested `Conjectures` files (78,261 lines) | **79 files**, **263 audited theorems**, 0 `sorry`, 0 errors, standard axioms `[propext, Classical.choice, Quot.sound]` only |
| [`verification/`](verification/) | 9 zero-dependency Python 3 standard-library verification scripts (`> 650,000` finite checks) | `./run_all.sh` **9/9 PASS** |

```sh
# 1. Lean 4 full build & TCB/axiom audit (requires elan / Lean v4.36.0)
cd lean && lake exe cache get && ./scripts/verify.sh

# 2. Python 3.10+ zero-dependency finite checks
cd verification && ./run_all.sh
cd ../paper && python3 -B checks.py

# 3. Rebuild manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

---

## Provenance, Acknowledgments & License

Licensed under the **Apache License, Version 2.0**. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

The 24 community proof modules under `lean/Conjectures/NegMoments/` and 3 large-sieve support modules under `lean/Conjectures/Goldbach/` originate from [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (Apache License 2.0). Full per-module contributor attribution (`caciniep`, `haor`, `huige233`, `laoshucike`, `maris205`, `taco2815`; plus `SaladDay`, `subfish-zhou`, and Yuanhang Chang) and exact upstream commit SHAs are documented in [`lean/Conjectures/NegMoments/ATTRIBUTION.md`](lean/Conjectures/NegMoments/ATTRIBUTION.md).
