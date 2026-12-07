# Attribution for Harvested Community Proofs (`Conjectures.*`)

All 24 Lean 4 proof modules under `lean/Conjectures/NegMoments/` (76,135 lines) were contributed and machine-verified on the Open Conjecture Platform (`goldbach.tech`, repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs), desk `neg-moments`, opening PR `#8307`) under the **Apache License 2.0**. Twenty-three modules are imported verbatim; in `ZetaSingleLineMoment.lean`, lines 11–949 (an inlined copy of `MertensRH.SingleLine` adapted from this repository) are deduplicated via `import MertensRH.SingleLine` so that `MertensRH` and `Conjectures` share one unified Lean environment while keeping every proof step and the exported theorem statement verbatim.

Two `Conjectures.NegMoments.*` modules (`BdhUncenteredVarianceClosure` and `CriticalEndpointDirichletMoment`) import the community multiplicative large sieve `Conjectures.Goldbach.SharpMultiplicativeLargeSieve` from the same repository (also Apache License 2.0). To keep this repository self-contained and lightweight, `lean/Conjectures/Goldbach/` includes `SharpMultiplicativeLargeSieve.lean` (87 lines) and `SelbergSharpLargeSieve.lean` (1,382 lines) verbatim, together with a minimal self-contained 657-line excerpt of `OAI.LargePrimeGaps` from `RoughFifthMass.lean` containing solely the additive/multiplicative large-sieve declarations imported by `SharpMultiplicativeLargeSieve.lean`.

All 27 community modules (78,261 lines total) are independently compiled and verified in this repository under `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero custom `axiom`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Harvest Summary (2026-12-07: 24 / 24 tasks complete — 100%)

- **Route 01 (`01-unconditional-analytic-core`)**: **9 / 9 (100%)** — discharges all four unconditional typed analytic interfaces of `MertensRH` (`EulerMaclaurinInputs`, `PrimitiveGramInputs`, `NormalizedGramOperatorInputs`, `HybridFejerIdentityInputs`) plus the Beurling–Selberg majorant, squared/$r$-th Euler divisor weights, rational-arc twisted weights, imprimitive Gauss GCD splitting, short-window stopping-tree algebra, and BDH $m=q/l$ regrouping.
- **Route 02 (`02-guinand-weil-explicit`)**: **4 / 4 (100%)** — truncated Perron formula for $\mu_r$, RH horizontal Hadamard derivative/zero-sum identity for $\xi(s)$, and the explicit Guinand–Weil upper bounds (Lemma 2.1) for $\zeta(s)$ and primitive Dirichlet $L$-functions.
- **Route 03 (`03-stopping-tree-moments`)**: **5 / 5 (100%)** — halving-tree tilted Hoeffding torus moments, full-dyadic $\zeta$ single-line exponential moment (Lemma 3.2), critical-endpoint matching $\zeta$ moment (Theorem 1.1(i)), all-conductor critical-endpoint Dirichlet $L$-function moment (Theorem 1.2(i)), and single-modulus hybrid moment for $F_\mu, F_\lambda$ (Theorem 1.2(ii)).
- **Route 04 (`04-perron-ap-expsums`)**: **6 / 6 (100%)** — oscillatory Mellin kernel van der Corput decay, unweighted good horizontal height for $\zeta$, and full end-to-end closures for Mertens & Liouville (Theorem 1.3), all-modulus arithmetic progressions (Theorem 1.5), uncentered BDH variance (Theorem 1.6), and uniform exponential sums (Theorem 1.7).

## Verified `Conjectures.NegMoments.*` Modules (24 / 24)

| Module (`Conjectures.NegMoments.*`) | Lines | Contributor | Upstream Commit (`main`) | Role in `neg-moments-grh` |
| --- | ---: | --- | --- | --- |
| `EulerMaclaurinZetaDisk` | 254 | `haor` | `94b5e6337` | Discharges `MertensRH.EulerMaclaurinInputs` (unconditional zero-free disk) |
| `PrimitiveCharGramIdentity` | 189 | `taco2815` | `ba4fee9e2` | Discharges `MertensRH.PrimitiveGramInputs` & `NormalizedGramOperatorInputs` |
| `FejerFourierHybridIdentity` | 233 | `haor` | `9bc62d9ab` | Discharges `MertensRH.HybridFejerIdentityInputs` (unconditional hybrid Fejér–Schur) |
| `BeurlingSelbergMajorant` | 617 | `haor` | `46f31458b` | Unconditional entire majorant $m(v)$, exact Fourier transform $\widehat{m}(y)$, and bounds for $b_h(y)$ |
| `EulerDivisorWeightSqAndR` | 887 | `taco2815` | `463afb246` | Unconditional squared ($<149$) and general $r$-th power Euler divisor weights |
| `RationalArcTwistedWeight` | 1,260 | `taco2815` | `e91a825bc` | Unconditional rational-arc GCD/conductor and $\tau$-twisted weight bounds |
| `ImprimitiveGaussGcdSplit` | 913 | `taco2815` | `947bd1391` | Unconditional conjugated imprimitive Gauss sum and GCD-stratified identity |
| `ShortWindowStoppingAlgebra` | 308 | `taco2815` | `dde512d59` | Unconditional short-window ($0<\theta\le 1$) synchronized stopping-tree algebra |
| `BdhSmoothShortRegrouping` | 790 | `taco2815` | `fe51aa1a5` | Unconditional BDH $m=q/l$ regrouping and convergent weighted Euler tails |
| `TruncatedPerronMobiusR` | 2,196 | `caciniep` | `083a74eed` | Unconditional truncated Perron formula for generalized $\mu_r(n)$ ($O_r(x^{1/4})$) |
| `ZetaHadamardVerticalDeriv` | 9,834 | `haor` | `a494ef78c` | RH horizontal logarithmic derivative and zero-sum identity for $\xi(s)$ |
| `ZetaGuinandWeilInequality` | 4,027 | `haor` | `88058e084` | RH Guinand–Weil pointwise upper bound for $-\log|\zeta(1/2+\eta+it)|$ (Lemma 2.1, $l=1$) |
| `DirichletGuinandWeilInequality` | 4,943 | `haor` | `68ab4893a` | Dirichlet GRH Guinand–Weil pointwise upper bound for primitive $L(1/2+\eta+it,\chi)$ (Lemma 2.1, $l\ge 3$) |
| `HalvingTreeTiltedHoeffding` | 613 | `haor` | `658e4ae7d` | Unconditional halving-tree torus normalization and tilted Hoeffding bound |
| `ZetaSingleLineMoment` | 1,598 | `haor` | `47180699e` | RH full-dyadic single-line exponential moment for $\zeta^{-r}$ (Lemma 3.2, $l=1$; deduplicated to `import MertensRH.SingleLine`) |
| `CriticalEndpointZetaMoment` | 4,208 | `laoshucike` | `ec8110265` | RH critical-endpoint matching bounds $I_{-1/2}(\eta,T)\asymp_c \eta^{-1/4}$ (Theorem 1.1(i)) |
| `CriticalEndpointDirichletMoment` | 9,084 | `maris205` | `d3f68e8d1` | Dirichlet GRH all-conductor critical-endpoint moment $\ll_{k,c}\eta^{-k^2}$ (Theorem 1.2(i)) |
| `SingleModulusHybridMoment` | 8,650 | `caciniep` | `c591bbb87` | Dirichlet GRH single-modulus hybrid moment for $F_\mu, F_\lambda$ (Theorem 1.2(ii)) |
| `OscillatoryMellinKernelDecay` | 931 | `haor` | `615ca07ac` | Unconditional van der Corput dyadic decay sum for $K_\omega(\sigma+it)$ |
| `ZetaUnweightedGoodHeight` | 627 | `haor` | `f94cbbd2c` | RH existence of good horizontal height $H\in[x,2x]$ with $|\zeta(d+iH)|\ge 1/2$ |
| `MertensLiouvilleRhClosure` | 861 | `haor` | `26fd7c598` | RH end-to-end Mertens $M(x)$ and Liouville $L(x)$ bounds (Theorem 1.3) |
| `ApAllModuliGrhClosure` | 9,262 | `caciniep` | `324f52139` | Dirichlet GRH all-modulus three-branch AP spectrum for $\mu,\lambda$ (Theorem 1.5) |
| `BdhUncenteredVarianceClosure` | 6,129 | `huige233` | `e3c28f455` | Dirichlet GRH sharp-cutoff uncentered BDH variance $V_g(x;x^\delta)$ (Theorem 1.6) |
| `ExpsumUniformGrhClosure` | 7,721 | `caciniep` | `9f95fa9a1` | Dirichlet GRH uniform exponential sum $\sup_\alpha|T_g(x,\alpha)|\ll x^{3/4}(\log x)^{3/4}$ (Theorem 1.7) |

## Transitive Large-Sieve Dependency Modules (`Conjectures.Goldbach.*`)

| Module (`Conjectures.Goldbach.*`) | Lines | Contributor | Upstream Commit (`main`) | Role |
| --- | ---: | --- | --- | --- |
| `SharpMultiplicativeLargeSieve` | 87 | `Yuanhang Chang` | `16ee0b53c` | Sharp multiplicative large sieve imported by `CriticalEndpointDirichletMoment` and `BdhUncenteredVarianceClosure` |
| `SelbergSharpLargeSieve` | 1,382 | `SaladDay` | `a68005de9` | Selberg sharp additive large sieve backing `SharpMultiplicativeLargeSieve` |
| `RoughFifthMass` (minimal excerpt) | 657 | `subfish-zhou` | `96e0f860c` | Self-contained `OAI.LargePrimeGaps` lines 40609–41249 backing `SharpMultiplicativeLargeSieve` |
