# `neg-moments-grh`

> **Critical-Endpoint Negative Moments of $L$-Functions, the Mertens Function, and Möbius Sums in Arithmetic Progressions and Exponential Sums**  
> Author: `Anon.` · License: **Apache License 2.0** (`LICENSE`)

This repository contains:
1. **Self-contained manuscript** (`paper/main.tex`, compiled `paper/main.pdf`, 37-page AMS `amsart` format) proving seven unified theorems under the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions (and the Riemann Hypothesis alone for the $\zeta(s)$ results);
2. **Lean 4 (`v4.36.0`) formalization** (`lean/`, pinned Mathlib `fc4f59e5`) of the algebraic, combinatorial, integer-floor, Schur–Gram, Euler-weight, and curved-contour core (**49 modular files, 213 audited theorems, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only**);
3. **Zero-dependency Python 3 standard-library verification suite** (`verification/`, 9 scripts covering over 650,000 exact and rational-interval finite checks, plus `paper/checks.py`).

---

## Main Results (Summary)

Let $X = \log x$ and $g \in \{\mu, \lambda\}$, where $\mu$ is the Möbius function and $\lambda(n) = (-1)^{\Omega(n)}$ is the Liouville function.

1. **Exact Critical-Endpoint & Short-Window Negative Moments of $\zeta(s)$ (RH, Theorem 1.1)**:
   - Uniformly on $c/\log T \le \eta \le 1/4$:
     $$\frac{1}{T}\int_T^{2T} \left|\zeta\!\left(\tfrac{1}{2}+\eta+it\right)\right|^{-1}\,dt \asymp_c \eta^{-1/4}$$
     (closing the critical endpoint $k = 1/2$ left at quasi-polylogarithmic order in Bui–Florea–Heycock, `arXiv:2610.27591v1`, Theorem 1.2).
   - Short-window generalization on $[T, T + T^\theta]$ ($0 < \theta \le 1$): sharp upper bound $\eta^{-k^2}$ up to the critical endpoint $0 < k \le \theta/2$, supercritical down to $\eta \ge K_{k,\theta}(\log T)^{-\theta/(2k)}/\log\log T$, plus subcritical left-of-micro-line strengthening $D^{k^2}\exp(C_k R/\log(eR))$ and self-contained dyadic lower bound $I_{-k}(\eta,T)\gg_k D^{k^2}$ on $0 \le \eta \le 1/D$.
2. **All-Conductor $k = 1$ & Density-Free Single-Modulus Negative Moments (GRH, Theorem 1.2)**:
   - Over $\mathcal{F}(Q) = \{\chi \bmod q \text{ primitive} : Q/2 < q \le Q\}$: $\mathbb{E}_{\mathcal{F}(Q)}|L(1/2+\eta+it,\chi)|^{-2k} \ll_{k,c} \eta^{-k^2}$ for all $0 < k \le 1$ (in particular $O_c(\log Q)$ at $k = 1$, $\eta = c/\log Q$).
   - For **every single** modulus $q \ge 3$ ($\varphi^*(q) > 0$) and time window $[T, T+b]$, Fejér-window Schur Gram bounds with explicit unconditional threshold $\log\log(qb) \ge 100$ completely eliminate the $\varphi(q)/\varphi^*(q)$ density factor.
3. **Classical Mertens, Liouville, and Generalized $\mu_r$ Summatory Functions (RH, Theorem 1.3)**:
   $$M(x) = \sum_{n \le x}\mu(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right), \qquad L(x) = \sum_{n \le x}\lambda(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right),$$
   and for every fixed $r > 0$, $\sum_{n \le x}\mu_r(n) = \mathcal{H}_r(x) + O_r\!\left(\sqrt{x}\exp\!\left(C_r\frac{(\log x)^{r/(r+1)}}{\log\log x}\right)\right)$ (saving $\sqrt{\log\log x}$ for $M(x), L(x)$ and $(\log\log x)^{1/(r+1)}$ for general $r$ inside the exponent over Bui–Florea–Heycock, Theorems 1.4 & 8.1), with finite $N = \lfloor X/2 \rfloor$ Hankel truncation, unconditional zero-free disk $|s - 1| \le 3/4$, and unified $\zeta(2s)^k\zeta(s)^{-r}$ sums.
4. **Curved-Contour Scalar-Envelope Ceiling (Unconditional, Theorem 1.4)**:
   - An explicit common-rare-set probability model satisfies all blockwise scalar tail envelopes simultaneously across all shifts $a \ge 0$, yet forces every measurable curve $a(t)$ to pay $\exp(\Omega(\sqrt{X}/\log X))$.
5. **Universal All-Modulus Arithmetic-Progression Bounds (GRH, Theorem 1.5)**:
   - Via the exact unconditional conductor-grouped Euler weight identity $\sum_{l \mid q}\frac{\varphi^*(l)}{\varphi(q)} A_{q,l} = \prod_{p^m \| q}\!\left(1 + \frac{1}{\varphi(p^m)(\sqrt{p}-1)}\right) < 10$ (zero $\log\log x$ loss even along primorials), for every fixed $\delta > 0$ and **all** $q \ge x^\delta$ (no upper bound on $q$):
     $$\max_{(a,q)=1}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\mu(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4}, \qquad \max_{a \bmod q}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\lambda(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4},$$
     together with the full sub-polynomial transition $\sqrt{x}\exp(CX^{1-\gamma})$ ($\log q \asymp X^\gamma, 1/2 < \gamma < 1$) and generalized $\mu_r$ exponent drop from $r/(r+1)$ to $1 - 1/r$ for all $r > 1$.
6. **Sharp-Cutoff $L^p$ Twisted Mertens & Uncentered BDH Variance (GRH, Theorem 1.6)**:
   - For $Q = x^\delta$ ($0 < \delta < 1/2$): $\|M_g(x;\cdot)\|_{L^p(\mathcal{F}(Q))} \ll_{\delta,p} \sqrt{x}X^{1+p/4}$ for all $1 \le p \le 1 + 2\delta$; full uncentered variance $V_g(x; Q) \ll_\delta Qx\exp(C_\delta X^{1/2-\delta}/\log X)$; smoothed variance $V_{g,w}(x; x^\delta) \ll_{w,\delta} x^{1+\delta}\log x$ for all $\delta > 0$.
7. **Global & Short-Interval All-Frequency Exponential Sums (GRH, Theorem 1.7)**:
   $$\sup_{\alpha \in \mathbb{R}}\left|\sum_{n \le x} g(n)e(n\alpha)\right| \ll x^{3/4}(\log x)^{3/4}$$
   (replacing the $x^\varepsilon$ factor of Baker–Harman 1991 / Zhang 2024 by $(\log x)^{3/4}$), and for every origin $x$ and short interval $(x, x+y]$ with $y = x^\phi$ ($1/2 < \phi < 1$):
   $$\sup_{\alpha \in \mathbb{R}}\left|\sum_{x < n \le x+y} g(n)e(n\alpha)\right| \ll_\phi \sqrt{y}\,x^{1/4}\exp\!\left(C_\phi\frac{X^{(2-2\phi)/(3-2\phi)}}{\log X}\right),$$
   yielding $o(y)$ uniformly across all $\alpha \in \mathbb{R}$ as soon as $y \ge \sqrt{x}\exp(A\sqrt{\log x}/\log\log x)$.

---

## Verification & Reproducibility

### 1. Lean 4 (`v4.36.0`) Formalization (`lean/`)
- **Status**: `49` Lean files (maximum file length `272` lines), **`213` exported theorems**, `0` errors, `0` warnings, `0` forbidden tokens (`sorry`, `admit`, `native_decide`, `Float`, custom `axiom`s).
- **Axioms**: Every exported theorem is audited in `lean/AxiomsAudit.lean` and depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Verification Scope**:
  - **Unconditional Pure-Mathlib Proofs**: `HFunction` exact involution `H(H(b)) = b`, `DynamicBlocks`, `BlockDeficit` exact integer-floor inequalities & closed-form middle-band constant, `ContourBalance`, `HankelTruncation`, `BlockEnvelopeOptimality`, `EulerDivisorWeight` (`< 10` for all $q \ge 1$), `HybridDensityArithmetic` & `HybridDensityThreshold` (explicit $\log\log(qB) \ge 100$ density-free budget), `RightEdgeChord`, `CurvedContourCeiling` (both `lintegral` and integrable Bochner lower bounds), and `APReduction` (exact Liouville gcd reduction).
  - **Typed Analytic Inputs**: Classical analytic steps not yet in Mathlib `fc4f59e5` (Guinand–Weil explicit inequality, Fejér mean-value identity, Euler–Maclaurin $B_2$ remainder, Perron/Mellin contour shifts, character orthogonality) are proved classically in `paper/main.pdf` (Sections 2–8) and represented transparently as typed `structure` hypotheses in Lean rather than custom axioms.

```sh
cd lean
lake exe cache get   # fetch prebuilt Mathlib fc4f59e5 oleans
./scripts/verify.sh
```

### 2. Reproducible Finite Checks (`verification/` & `paper/checks.py`)
```sh
cd verification
./run_all.sh

cd ../paper
python3 -B checks.py
```

### 3. Rebuild Paper (`paper/`)
```sh
cd paper
latexmk -pdf -interaction=nonstopmode main.tex
```

---

## License

Licensed under the **Apache License, Version 2.0**. See [LICENSE](LICENSE).
