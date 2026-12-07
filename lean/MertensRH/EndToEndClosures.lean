import MertensRH.APArithmetic
import MertensRH.EulerConductorAlgebra
import MertensRH.UnconditionalDischarges
import Conjectures.NegMoments.BeurlingSelbergMajorant
import Conjectures.NegMoments.EulerDivisorWeightSqAndR
import Conjectures.NegMoments.RationalArcTwistedWeight
import Conjectures.NegMoments.ImprimitiveGaussGcdSplit
import Conjectures.NegMoments.ShortWindowStoppingAlgebra
import Conjectures.NegMoments.BdhSmoothShortRegrouping
import Conjectures.NegMoments.TruncatedPerronMobiusR
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv
import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import Conjectures.NegMoments.ZetaSingleLineMoment
import Conjectures.NegMoments.CriticalEndpointZetaMoment
import Conjectures.NegMoments.CriticalEndpointDirichletMoment
import Conjectures.NegMoments.SingleModulusHybridMoment
import Conjectures.NegMoments.OscillatoryMellinKernelDecay
import Conjectures.NegMoments.ZetaUnweightedGoodHeight
import Conjectures.NegMoments.MertensLiouvilleRhClosure
import Conjectures.NegMoments.ApAllModuliGrhClosure
import Conjectures.NegMoments.BdhUncenteredVarianceClosure
import Conjectures.NegMoments.ExpsumUniformGrhClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
End-to-end interface-free closures for Theorems 1.1(i), 1.2(i)-(ii), 1.3 (Mertens
and Liouville), 1.5 (all-modulus coprime spectrum), 1.6 (sharp-cutoff uncentered
BDH variance), and 1.7 (uniform exponential sums), together with Lemma 3.2 at
conductor 1 and the unconditional squared / general-power Euler divisor weight bounds.

All 24 community proof modules under `Conjectures.NegMoments.*` (Apache License 2.0,
see `lean/Conjectures/NegMoments/ATTRIBUTION.md`) are transitively imported and
verified under standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
namespace MertensRH
open Finset MeasureTheory

/-- The Generalized Riemann Hypothesis for all Dirichlet `L`-functions. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Theorem 1.1(i) (RH only): matching critical-endpoint bounds
`I_{-1/2}(η, T) ≍_c η^{-1/4}` for `c / log T ≤ η ≤ 1/4`. -/
theorem thm1_1_critical_endpoint_zeta_rh (hRH : RiemannHypothesis) (c : ℝ) (hc : 0 < c) :
    ∃ c1 c2 T0 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 10 ≤ T0 ∧
      ∀ T η : ℝ, T0 ≤ T → c / Real.log T ≤ η → η ≤ 1 / 4 →
        c1 * η ^ (-(1 / 4 : ℝ)) ≤
          (∫ t in Set.Icc T (2 * T),
            ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ∧
        (∫ t in Set.Icc T (2 * T),
          ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ≤
          c2 * η ^ (-(1 / 4 : ℝ)) :=
  Conjectures.NegMoments.CriticalEndpointZetaMoment hRH c hc

/-- Lemma 3.2 at conductor 1 (RH only): full-dyadic single-line exponential moment
bound for `|ζ(1/2 + e^{-a} + it)|^{-r}` for every `r > 0`. -/
theorem lemma3_2_zeta_single_line_rh (hRH : RiemannHypothesis) (r : ℝ) (hr : 0 < r) :
    ∃ C a0 : ℝ, 0 < C ∧ 1 ≤ a0 ∧
      ∀ a T : ℝ, a0 ≤ a → 10 ≤ T → Real.exp (r * a) / a ^ (r + 1) ≤ Real.log T →
        (∫ t in Set.Icc T (2 * T),
          ‖riemannZeta ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-r)) / T ≤
          Real.exp (C * (Real.exp (r * a) / a ^ (r + 1))) :=
  Conjectures.NegMoments.ZetaSingleLineMoment hRH r hr

/-- Theorem 1.2(i) (Dirichlet GRH): all-conductor critical-endpoint negative moment
bound `E_{F(Q)} |L(1/2 + η + it, χ)|^{-2k} ≪_{k,c} η^{-k^2}` for `0 < k ≤ 1`. -/
theorem thm1_2_critical_endpoint_dirichlet_grh (hGRH : DirichletGRH)
    (k c : ℝ) (hk0 : 0 < k) (hk1 : k ≤ 1) (hc : 0 < c) :
    letI := Classical.propDecidable
    ∃ C Q0 : ℝ, 0 < C ∧ 10 ≤ Q0 ∧
      ∀ Q η t : ℝ, Q0 ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 → |t| ≤ 100 * Real.log Q →
        let primCard : ℝ := ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ)
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ)
          else
            letI : NeZero q := ⟨hq⟩
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^
                (-(2 * k))) / primCard ≤ C * η ^ (-(k ^ 2)) :=
  Conjectures.NegMoments.CriticalEndpointDirichletMoment hGRH k c hk0 hk1 hc

/-- Theorem 1.2(ii) (Dirichlet GRH): single-modulus hybrid negative moment bound
for `F_μ(s, χ)` and `F_λ(s, χ)` without primitive-density loss. -/
theorem thm1_2_single_modulus_hybrid_grh (hGRH : DirichletGRH)
    (r θ c : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c) :
    letI := Classical.propDecidable
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T →
        let prims := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
        0 < prims.card → D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        (1 / (b * (prims.card : ℝ))) *
          (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b),
            ‖(DirichletCharacter.LFunction χ
              ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))⁻¹‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) ∧
        (1 / (b * (prims.card : ℝ))) *
          (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b),
            ‖DirichletCharacter.LFunction (χ ^ 2)
                (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)) /
              DirichletCharacter.LFunction χ
                ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) :=
  Conjectures.NegMoments.SingleModulusHybridMoment hGRH r θ c hθ0 hθ1 hr0 hrθ hc

/-- Theorem 1.3 (RH only): end-to-end Mertens and Liouville bounds
`|M(x)|, |L(x)| ≤ K √x exp(C √(log x) / log log x)`. -/
theorem thm1_3_mertens_liouville_rh (hRH : RiemannHypothesis) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x →
        |mertens x| ≤
          K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) ∧
        |liouvilleSum x| ≤
          K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) :=
  Conjectures.NegMoments.MertensLiouvilleRhClosure hRH

/-- Unconditional squared Euler divisor weight bound `< 149` and general `r > 0`
uniform bound (Section 5 and Section 6). -/
theorem euler_divisor_weight_sq_and_r :
    (∀ q : ℕ, 1 ≤ q →
      (∑ l ∈ q.divisors,
        (primitiveCount l / (Nat.totient q : ℝ)) * (A_ql q l) ^ 2) < 149) ∧
    (∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
      (∑ l ∈ q.divisors,
        (primitiveCount l / (Nat.totient q : ℝ)) * (A_ql q l) ^ r) ≤ C) :=
  Conjectures.NegMoments.EulerDivisorWeightSqAndR

/-- Theorem 1.5 (Dirichlet GRH): full three-branch progression spectrum for `μ` and `λ`
on all coprime classes `1 ≤ q ≤ √x`. -/
theorem thm1_5_ap_all_moduli_grh (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
        let bound : ℝ := min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤ K * bound ∧
        |apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a| ≤ K * bound :=
  Conjectures.NegMoments.ApAllModuliGrhClosure hGRH

/-- Theorem 1.6 (Dirichlet GRH): sharp-cutoff uncentered BDH variance bound
`V_g(x; x^δ) ≪_δ Q x exp(C_δ (log x)^{1/2 - δ} / log log x)` for `0 < δ < 1/2`. -/
theorem thm1_6_bdh_uncentered_variance_grh (hGRH : DirichletGRH)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x →
        let Q : ℝ := x ^ δ
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a) ^ 2) ≤
          K * Q * x * Real.exp (C * (Real.log x) ^ (1 / 2 - δ) / Real.log (Real.log x)) ∧
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a) ^ 2) ≤
          K * Q * x * Real.exp (C * (Real.log x) ^ (1 / 2 - δ) / Real.log (Real.log x)) :=
  Conjectures.NegMoments.BdhUncenteredVarianceClosure hGRH δ hδ0 hδ1

/-- Theorem 1.7 (Dirichlet GRH): uniform linear exponential sum bound
`sup_{α ∈ ℝ} |T_g(x, α)| ≪ x^{3/4} (log x)^{3/4}` for `g = μ, λ`. -/
theorem thm1_7_expsum_uniform_grh (hGRH : DirichletGRH) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x α : ℝ, x0 ≤ x →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
          C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
          C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) :=
  Conjectures.NegMoments.ExpsumUniformGrhClosure hGRH

end MertensRH
