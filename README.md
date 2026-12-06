# `neg-moments-grh`

> **One engine — critical-endpoint and density-free negative moments of $L$-functions under RH/GRH — driving three headline bounds on Möbius and Liouville sums.**  
> Author: `Anon.` · License: **Apache License 2.0** (`LICENSE`)

---

## Core Mechanism

Small values of $L(1/2 + \eta + it, \chi)$ dominate negative moments even on sets of tiny measure. In `paper/main.pdf`, a single analytic toolkit resolves this bottleneck across $\zeta(s)$ and Dirichlet $L$-functions:

1. **Critical-Endpoint Stopping Tree** *(Theorems 1.1–1.2)*: A halving-schedule stopping tree weighted by truncated short-prime exponential Taylor polynomials and synchronized integer moment orders reaches the exact critical endpoints $k = 1/2$ for $\zeta(s)$ (RH: $I_{-1/2}(\eta, T) \asymp_c \eta^{-1/4}$ down to $\eta = c/\log T$) and $k = 1$ over primitive conductors $\mathcal{F}(Q)$ (GRH: $O_c(\log Q)$).
2. **Density-Free Single-Modulus Mean Square** *(Theorem 1.2)*: A Fejér-window Schur–Gram estimate eliminates the $\varphi(q)/\varphi^*(q)$ density factor for every single modulus $q \ge 3$ ($\varphi^*(q) > 0$) with an explicit unconditional threshold $\log\log(qb) \ge 100$.
3. **Convergent Conductor Euler Weight** *(Section 6)*: Exact conductor regrouping satisfies
   $$\sum_{l \mid q}\frac{\varphi^*(l)}{\varphi(q)}\prod_{\substack{p \mid q \\ p \nmid l}}\left(1 + \frac{1}{\sqrt{p}-1}\right) = \prod_{p^m \| q}\left(1 + \frac{1}{\varphi(p^m)(\sqrt{p}-1)}\right) < 10 \qquad (\forall\, q \ge 1),$$
   removing all $\log\log x$ losses across arbitrary composite moduli, including primorials.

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

<details>
<summary><strong>Further Consequences &amp; Technical Theorems in the Paper (Theorems 1.1–1.7)</strong></summary>

| Theorem | Hypothesis | Statement Summary |
|---|---|---|
| **Thm 1.1** | RH | Two-sided dyadic endpoint $I_{-1/2}(\eta,T) \asymp_c \eta^{-1/4}$ ($c/\log T \le \eta \le 1/4$); short windows $[T, T+T^\theta]$ sharp up to $k \le \theta/2$; supercritical shifts; subcritical left-of-micro-line strengthening $D^{k^2}\exp(C_k R/\log(eR))$; self-contained dyadic lower bound $I_{-k}(\eta,T) \gg_k D^{k^2}$. |
| **Thm 1.2** | Dirichlet GRH | All-conductor sharp negative moments on $\mathcal{F}(Q)$ up to $k = 1$ ($O_c(\log Q)$ at $\eta = c/\log Q$) with $O(Q/\sqrt{b})$ exception count; density-free single-modulus hybrid negative moments for all $q \ge 3$ ($\varphi^*(q) > 0$) and time windows $[T, T+b]$. |
| **Thm 1.3** | RH | Generalized Möbius $\sum_{n \le x}\mu_r(n) = \mathcal{H}_r(x) + O_r(\sqrt{x}\exp(C_r X^{r/(r+1)}/\log X))$ for all $r > 0$ (saving $(\log\log x)^{1/(r+1)}$ inside the exponent over `arXiv:2610.27591v1`, Thm 8.1), finite $N = \lfloor X/2 \rfloor$ Hankel truncation, unconditional zero-free disk $|s-1| \le 3/4$, reciprocal sums $\sum g(n)/n$, and unified $\zeta(2s)^k\zeta(s)^{-r}$ sums. |
| **Thm 1.5** | Dirichlet GRH | Full modulus transition $\sqrt{x}\exp(C X^{1-\gamma})$ for $\log q \asymp X^\gamma$ ($1/2 < \gamma < 1$), and all-$r$ generalized $\mu_r$ in APs ($q \ge x^\delta$) dropping the error exponent from $r/(r+1)$ to $1 - 1/r$ for every $r > 1$. |
| **Thm 1.6** | Dirichlet GRH | Sharp-cutoff $L^p$ twisted Mertens $\|M_g(x;\cdot)\|_{L^p(\mathcal{F}(x^\delta))} \ll_{\delta,p} \sqrt{x}X^{1+p/4}$ ($1 \le p \le 1 + 2\delta$, $0 < \delta < 1/2$); uncentered BDH variance $V_g(x; x^\delta) \ll_\delta x^{1+\delta}\exp(C_\delta X^{1/2-\delta}/\log X)$; smoothed variance $V_{g,w}(x; x^\delta) \ll_{w,\delta} x^{1+\delta}\log x$ ($\forall\,\delta > 0$). |
| **Thm 1.7** | Dirichlet GRH | Explicit rational-arc estimate $T_g(x, a/q + \beta)$ and fixed-exponent short-interval bound $\sup_\alpha |T_g(x+y,\alpha) - T_g(x,\alpha)| \ll_\phi \sqrt{y}\,x^{1/4}\exp(C_\phi X^{(2-2\phi)/(3-2\phi)}/\log X)$ for $y = x^\phi$ ($1/2 < \phi < 1$). |

</details>

---

## Repository Structure & Verification

| Directory | Contents | Verification Status |
|---|---|---|
| [`paper/`](paper/) | 37-page self-contained AMS manuscript (`main.tex`, `sections/`, `main.pdf`) + `checks.py` | 0 LaTeX errors, 0 warnings, 0 overfull boxes; `checks.py` PASS |
| [`lean/`](lean/) | Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) formalization of the algebraic, combinatorial, integer-floor, Schur–Gram, Euler-weight, and curved-contour core | **49 files** (max 272 lines), **213 exported theorems**, 0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only |
| [`verification/`](verification/) | 9 zero-dependency Python 3 standard-library verification scripts (`> 650,000` finite checks) | `./run_all.sh` **9/9 PASS** |

### Honest Formalization Boundary (`lean/`)
- **Unconditional Pure-Mathlib Proofs**: Exact involution `H(H(b)) = b`, dynamic block schedules & integer-floor deficit inequalities, contour balance, Hankel truncation signs/bounds, block-envelope optimality, exact conductor Euler weight `< 10` for all $q \ge 1$, explicit density-free hybrid budget ($\log\log(qB) \ge 100$), right-edge chord estimates, curved-contour common-set ceiling (`lintegral` and integrable Bochner versions), and Liouville gcd reduction.
- **Typed Analytic Inputs**: Classical analytic ingredients not yet in Mathlib `fc4f59e5` (Guinand–Weil explicit inequality, Fejér Fourier identity, Euler–Maclaurin $B_2$ remainder, Perron/Mellin contour shifts, character orthogonality) are proved classically in `paper/main.pdf` (Sections 2–8) and exposed transparently as typed `structure` hypotheses in Lean rather than custom axioms.

### Reproducing Locally

```sh
# 1. Lean 4 audit (requires elan / Lean v4.36.0)
cd lean && lake exe cache get && ./scripts/verify.sh

# 2. Python 3.10+ zero-dependency finite checks
cd verification && ./run_all.sh
cd ../paper && python3 -B checks.py

# 3. Rebuild manuscript PDF
cd paper && latexmk -pdf -interaction=nonstopmode main.tex
```

---

## License

Licensed under the **Apache License, Version 2.0**. See [LICENSE](LICENSE).
