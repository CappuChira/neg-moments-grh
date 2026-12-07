import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.NegMoments.SupercriticalSingleModulusMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Author: nap.
# Theorem 1.7 Reduced Rational and Major-Arc Exponential Sum Closures under Dirichlet GRH

Closes Target 1A (reduced rational points `|T_g(x, a/q)|` with both the sharpened
`X (log(2q))^{1/4}` factor and the `X^{5/4}` manuscript corollary) and Target 1B
(major-arc bound `|T_g(x, a/q + β)|` with exact secondary exponent `1/2 + 3/100 + ε`
and the `1/2 + 7/200 + ε` corollary) for both `g = ArithmeticFunction.moebius` and
`g = ArithmeticFunction.liouville`.
-/

namespace ExpsumArc

open MeasureTheory Complex Real Set Filter Finset ExpsumClosure
open scoped Topology

/-! ### Section 1: Shared twisted-weight and vertical-integral helpers -/

private lemma sum_vertical_bounds {q : ℕ} (hq1 : 1 ≤ q) (flag : Bool) (H ω η small large : ℝ)
    (hsmall : 0 ≤ small) (hlarge : 0 ≤ large)
    (hVert : ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
      Real.sqrt (l : ℝ) * ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l,
          ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
      small + Real.sqrt (l : ℝ) * large) :
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        twistedV q d l * Real.sqrt (l : ℝ) *
          (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            else 0
          else 0)) ≤
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * small +
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
        large := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
  have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
  have hl_ne0 : l ≠ 0 := hl_pos.ne'
  have : NeZero l := ⟨hl_ne0⟩
  have hdite_l : (if hl0 : l ≠ 0 then
      haveI : NeZero l := ⟨hl0⟩
      if 0 < (ApAllModuli.primSet l).card then
        (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
      else 0
    else 0) =
    if 0 < (ApAllModuli.primSet l).card then
      (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l,
          ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
    else 0 := by
    split_ifs <;> rfl
  rw [hdite_l]
  have hv_nn : 0 ≤ twistedV q d l := twistedV_nonneg hl_pos
  by_cases hcp : 0 < (ApAllModuli.primSet l).card
  · simp only [hcp, ite_true]
    have hvs := hVert l hcp
    have h1 := mul_le_mul_of_nonneg_left hvs hv_nn
    refine (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
  · simp only [hcp, ite_false, mul_zero]
    have h1 : 0 ≤ twistedV q d l * small := mul_nonneg hv_nn hsmall
    have h2 : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) * large :=
      mul_nonneg (mul_nonneg hv_nn (Real.sqrt_nonneg _)) hlarge
    linarith only [h1, h2]

private lemma twistedV_eq (q d l : ℕ) : twistedV q d l =
      (letI := Classical.propDecidable
       let h := q / d
       if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
         ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
           ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
             (Nat.totient h : ℝ)) *
           (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
       else 0) := by
  unfold twistedV ApAllModuli.primCount ApAllModuli.Aql
  dsimp only
  split_ifs
  · congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp
  · rfl

private lemma twistedV_sum_sqrt_bound :
    ∃ C_v : ℝ, 1 ≤ C_v ∧ ∀ q : ℕ, 1 ≤ q →
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ) ≤
        C_v * Real.sqrt (q : ℝ) := by
  obtain ⟨⟨C_v_raw, hCv_raw⟩, _⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  refine ⟨max 1 C_v_raw, le_max_left .., fun q hq1 => ?_⟩
  have h1 := hCv_raw q hq1
  dsimp only at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hrew : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) =
      Real.sqrt (q : ℝ) *
        (letI := Classical.propDecidable
         ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
           (let h := q / d
            if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
              ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
                  (Nat.totient h : ℝ)) *
                (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
            else 0) * Real.sqrt ((l : ℝ) / (q : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [twistedV_eq q d l, Real.sqrt_div (Nat.cast_nonneg l)]
    field_simp [(Real.sqrt_pos.mpr hq0).ne']
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_right 1 C_v_raw)) (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma twistedV_sum_exp_bound :
    ∃ C_tau : ℝ, 1 ≤ C_tau ∧ ∀ y : ℝ, Real.exp 2 ≤ y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ y →
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤
        Real.exp (C_tau * Real.sqrt (Real.log y) / Real.log (Real.log y)) := by
  obtain ⟨_, hRat2⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  obtain ⟨C_tau_raw, hCtau_raw⟩ := hRat2 (1 / 2) le_rfl (by norm_num)
  refine ⟨max 1 C_tau_raw, le_max_left .., fun y hy_e2 q hq1 hq_le => ?_⟩
  have h2 := hCtau_raw y hy_e2 q hq1 hq_le
  dsimp only at h2
  have hrew : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l =
      letI := Classical.propDecidable
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        (let h := q / d
         if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
           ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
             ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
               (Nat.totient h : ℝ)) *
             (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
         else 0) * ((l : ℝ) / (q : ℝ)) ^ ((1 / 2 : ℝ) - 1 / 2) := by
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sub_self, Real.rpow_zero, mul_one, twistedV_eq q d l]
  rw [hrew]
  refine h2.trans ?_
  have hlogy2 : (2 : ℝ) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 2) hy_e2
    rwa [Real.log_exp] at this
  have hloglogy_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith only [hlogy2])
  have hsq : (Real.log y) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (Real.log y) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hsq]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C_tau_raw) (Real.sqrt_nonneg _)) hloglogy_pos.le)

private lemma sum_v_le_rpow {q : ℕ} {x C_tau : ℝ}
    (hq1 : 1 ≤ q) (hx_e2 : Real.exp 2 ≤ x) (hq_le_x : (q : ℝ) ≤ x) (hCtau_ge1 : 1 ≤ C_tau)
    (hCtau : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤
      Real.exp (C_tau * Real.sqrt (Real.log x) / Real.log (Real.log x)))
    (hX_400 : (400 : ℝ) ≤ Real.log x) (hX_Ctau : (100 * C_tau) ^ 2 ≤ Real.log x) :
    ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤ x ^ (1 / 100 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  have hX0_pos : 0 < X := by linarith only [hX_400]
  refine hCtau.trans ?_
  rw [Real.rpow_def_of_pos hx_pos]
  apply Real.exp_le_exp.mpr
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := le_trans (by linarith only [Real.exp_one_lt_d9]) hX_400
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hdiv_le : C_tau * Real.sqrt X / Real.log X ≤ C_tau * Real.sqrt X :=
    div_le_self (by positivity) hlogX_ge1
  have hsq_ge : 100 * C_tau ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt hX_Ctau
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
  have hfinal : C_tau * Real.sqrt X ≤ X * (1 / 100) := by
    nlinarith only [hsq_ge, hsq, Real.sqrt_nonneg X, hCtau_ge1]
  exact hdiv_le.trans hfinal

private lemma vertical_integral_omega0_of_avg
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {x η M C_osc : ℝ} {l : ℕ} [NeZero l]
    (hx_e2 : Real.exp 2 ≤ x) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hM : 0 ≤ M) (hC_osc : 0 < C_osc)
    (hcard_pos : 0 < (ApAllModuli.primSet l).card)
    (hOsc : ∀ (N : ℕ),
      ∑ m ∈ Finset.range N, (2 : ℝ) ^ m *
        sSup {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧
          y = ‖∫ v in Icc (0 : ℝ) 1,
            (((∫ u in Icc (0 : ℝ) 1, if v ≤ 1 - u / (4 * ((⌊x⌋₊ : ℝ) + 1 / 2)) then ExpsumKernel.f0 u else 0) *
                v ^ (1 / 2 + η - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((0 : ℝ) * v + t * Real.log v : ℝ) : ℂ))‖} ≤
      C_osc * (Real.sqrt (1 + |(0 : ℝ)|) + Real.log x))
    (hLow16 : ∫ t in Icc (-16 : ℝ) 16,
      ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤ 40 * M)
    (hDyad : ∀ B : ℝ, 16 ≤ B →
      ∫ t in Icc B (2 * B),
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤ B * M) :
    (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * ((⌊x⌋₊ : ℝ) + 1 / 2)) 0 (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
    (80 + 2 * C_osc) * (1 + Real.log x) * M := by
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hX_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by linarith only [Real.add_one_le_exp (2 : ℝ)]) hx_e2)
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set H : ℝ := 4 * z
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx1)
    dsimp [z]; linarith only [hfl]
  have hz0 : 0 < z := by linarith only [hz_ge]
  have hH0 : 0 < H := by dsimp [H]; linarith only [hz0]
  have hσ_lo : 1 / 2 ≤ 1 / 2 + η := by linarith only [hη0]
  let K : ℝ → ℂ := fun t => ExpsumKernel.Kω H 0 (SingleModulusHybrid.lineS η t)
  let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
    ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  have hK_crude : ∀ t : ℝ, ‖K t‖ ≤ 2 := fun t => ExpsumKernel.norm_Kω_le_crude hH0 hσ_lo
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp [g]
    refine congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·) ?_
    have h1 : ∀ χ : DirichletCharacter ℂ l,
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
        ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ => by
      have := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t)
        (by linarith only [hη0])
        (Or.inr fun h => by have hre := congrArg Complex.re h; simp at hre; linarith only [hη_hi, hre])
      simpa [SingleModulusHybrid.lineS] using this
    simp_rw [h1]
    exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum (ApAllModuli.primSet l) fun χ _ =>
      CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hK_cont : Continuous K := by
    have hline : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by
      unfold SingleModulusHybrid.lineS; fun_prop
    exact (ExpsumKernel.Kω_differentiableOn hH0).continuousOn.comp_continuous hline
      (fun t => by simp [SingleModulusHybrid.lineS]; linarith only [hη0])
  have hint_each : ∀ χ ∈ ApAllModuli.primSet l,
      Integrable (fun t : ℝ => ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    intro χ _
    have hcs := (ExpsumKernel.oscillatory_contour_shift_exact hGRH flag χ (β := 0) hx1 le_rfl hη0 hη_hi).1
    have hω0 : 2 * Real.pi * (0 : ℝ) * z = 0 := by ring
    rw [hω0] at hcs
    have hpos_c : 0 < (z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos (by simp; exact hz0) _
    have heq : (fun t : ℝ => ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        fun t : ℝ => ((z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η))⁻¹ *
          ‖(((z / ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            ExpsumKernel.Kω H 0 (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
      ext t
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by simp; exact hz0)]
      have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
      rw [hre, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
    rw [heq]; exact hcs.norm.const_mul _
  have havg_eq : ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
      ∫ t : ℝ, ‖K t‖ * g t := by
    rw [← MeasureTheory.integral_finsetSum (ApAllModuli.primSet l) hint_each, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [havg_eq]
  have hint_Kg : Integrable (fun t : ℝ => ‖K t‖ * g t) := by
    have h1 := (MeasureTheory.integrable_finsetSum (ApAllModuli.primSet l) hint_each).const_mul
      (1 / ((ApAllModuli.primSet l).card : ℝ))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  let Sband (m : ℕ) : ℝ :=
    sSup {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t‖}
  have hSband_nn : ∀ m : ℕ, 0 ≤ Sband m := fun m => by
    have hbdd : BddAbove {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t‖} :=
      ⟨2, by rintro y ⟨t, _, _, rfl⟩; exact hK_crude t⟩
    exact (norm_nonneg (K ((2 : ℝ) ^ m))).trans (le_csSup hbdd ⟨(2 : ℝ) ^ m,
      by rw [abs_of_pos (by positivity)],
      by rw [abs_of_pos (by positivity), pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ m by positivity], rfl⟩)
  have hK_le_Sband : ∀ m : ℕ, ∀ t : ℝ, (2 : ℝ) ^ m ≤ |t| → |t| ≤ (2 : ℝ) ^ (m + 1) → ‖K t‖ ≤ Sband m := by
    intro m t h1 h2
    have hbdd : BddAbove {y : ℝ | ∃ t' : ℝ, (2 : ℝ) ^ m ≤ |t'| ∧ |t'| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t'‖} :=
      ⟨2, by rintro y ⟨t', _, _, rfl⟩; exact hK_crude t'⟩
    exact le_csSup hbdd ⟨t, h1, h2, rfl⟩
  have hOsc_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * Sband m ≤ C_osc * (1 + Real.log x) := by
    intro N
    have h1 := hOsc N
    simp only [abs_zero, add_zero, Real.sqrt_one] at h1
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun m _ => congrArg ((2 : ℝ) ^ m * ·) (congrArg sSup ?_)
    ext y; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, h1, h2, rfl⟩ <;> refine ⟨t, h1, h2, ?_⟩
    · change ‖ExpsumKernel.Kω H 0 (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ = _
      rw [ExpsumKernel.Kω_eq_Icc_osc]; rfl
    · change _ = ‖ExpsumKernel.Kω H 0 (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      rw [ExpsumKernel.Kω_eq_Icc_osc]; rfl
  have hg_neg_Icc : ∀ a b : ℝ, a ≤ b → ∫ t in Icc (-b) (-a), g t = ∫ t in Icc a b, g t := by
    intro a b hab
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hab] : -b ≤ -a),
      ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := a) (b := b)
    rw [intervalIntegral.integral_congr fun t _ => hg_even t] at hcomp
    exact hcomp.symm
  have hcenter : ∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t ≤ 80 * (1 + Real.log x) * M := by
    have h1 : ∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t ≤ 2 * ∫ t in Icc (-16 : ℝ) 16, g t := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hK_cont.norm.mul hg_cont).integrableOn_Icc
        (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t _ =>
        mul_le_mul_of_nonneg_right (hK_crude t) (hg_nn t)
    have h2 : 80 * M ≤ 80 * (1 + Real.log x) * M := by nlinarith only [hX_pos, hM]
    linarith only [h1, hLow16, h2]
  exact dyadic_symmetric_cover hint_Kg (fun t => mul_nonneg (norm_nonneg _) (hg_nn t)) fun N => by
    have hband : ∀ k : ℕ,
        (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), ‖K t‖ * g t) +
        (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), ‖K t‖ * g t) ≤
        (2 * M) * ((2 : ℝ) ^ (k + 4) * Sband (k + 4)) := by
      intro k
      set B : ℝ := (2 : ℝ) ^ (k + 4)
      have hB16 : 16 ≤ B := by
        dsimp [B]; rw [pow_add]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ 4 = 16 := by norm_num
        linarith only [h1, h2]
      have hB0 : 0 < B := by linarith only [hB16]
      have h2B : (2 : ℝ) ^ (k + 5) = 2 * B := by
        dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
      rw [h2B]
      have hpos_le : ∫ t in Icc B (2 * B), ‖K t‖ * g t ≤ Sband (k + 4) * ∫ t in Icc B (2 * B), g t := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hK_cont.norm.mul hg_cont).integrableOn_Icc
          (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
          mul_le_mul_of_nonneg_right
            (hK_le_Sband (k + 4) t (by rw [abs_of_pos (by linarith only [ht.1, hB0])]; exact ht.1)
              (by rw [abs_of_pos (by linarith only [ht.1, hB0]), show k + 4 + 1 = k + 5 by omega, h2B]; exact ht.2))
            (hg_nn t)
      have hneg_le : ∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t ≤ Sband (k + 4) * ∫ t in Icc B (2 * B), g t := by
        rw [← hg_neg_Icc B (2 * B) (by linarith only [hB0]), ← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hK_cont.norm.mul hg_cont).integrableOn_Icc
          (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
          mul_le_mul_of_nonneg_right
            (hK_le_Sband (k + 4) t (by rw [abs_of_neg (by linarith only [ht.2, hB0])]; linarith only [ht.2])
              (by rw [abs_of_neg (by linarith only [ht.2, hB0]), show k + 4 + 1 = k + 5 by omega, h2B]; linarith only [ht.1]))
            (hg_nn t)
      have hbg := mul_le_mul_of_nonneg_left (hDyad B hB16) (hSband_nn (k + 4))
      linarith only [hpos_le, hneg_le, hbg, show (2 * M) * (B * Sband (k + 4)) = 2 * (Sband (k + 4) * (B * M)) by ring]
    have hsum_le : ∑ k ∈ Finset.range N,
          ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), ‖K t‖ * g t) +
           (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), ‖K t‖ * g t)) ≤
        (2 * C_osc) * (1 + Real.log x) * M := by
      refine (Finset.sum_le_sum fun k _ => hband k).trans ?_
      rw [← Finset.mul_sum]
      have hshift : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 4) * Sband (k + 4) ≤
          ∑ m ∈ Finset.range (N + 4), (2 : ℝ) ^ m * Sband m := by
        rw [show ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 4) * Sband (k + 4) =
          ∑ m ∈ (Finset.range N).image (· + 4), (2 : ℝ) ^ m * Sband m from
          (Finset.sum_image (f := fun m : ℕ => (2 : ℝ) ^ m * Sband m) (fun a _ b _ h => by omega)).symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => mul_nonneg (by positivity) (hSband_nn m))
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      exact (mul_le_mul_of_nonneg_left (hshift.trans (hOsc_sum (N + 4))) (by positivity)).trans_eq (by ring)
    linarith only [hcenter, hsum_le, show (80 + 2 * C_osc) * (1 + Real.log x) * M =
      80 * (1 + Real.log x) * M + (2 * C_osc) * (1 + Real.log x) * M by ring]

/-! ### Section 2: Target 1A — Reduced Rational Frequencies `T_g(x, a/q)` -/

private lemma one_add_X_le_exp_E {X : ℝ} (hX : (16 : ℝ) ^ 8 ≤ X) :
    1 + X ≤ Real.exp (Real.sqrt X / Real.log X) := by
  have hX_pos : 0 < X := by positivity
  have hX2 : (2 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX2])
  have hlogX_le : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hX_pos] at h1
    linarith only [h1]
  have h16_le : (16 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hX (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : ((16 : ℝ) ^ 8) ^ (1 / 8 : ℝ) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hlogX_q : Real.log X ≤ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hX_pos.le (1 / 8 : ℝ))
    have hcomb : X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) = X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    linarith only [hlogX_le, hmul, hcomb]
  have hsq_le : 2 * (Real.log X) ^ 2 ≤ Real.sqrt X := by
    have h1 : (Real.log X) ^ 2 ≤ ((1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogX_pos.le hlogX_q 2
    have h2 : ((1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) ^ 2 = (1 / 4 : ℝ) * Real.sqrt X := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hX_pos.le]; norm_num
    linarith only [h1, h2, Real.sqrt_nonneg X]
  have hlog1X : Real.log (1 + X) ≤ 2 * Real.log X := by
    have h1 : 1 + X ≤ X ^ 2 := by nlinarith only [hX2]
    have h2 := Real.log_le_log (by linarith only [hX_pos]) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hexp_le : Real.log (1 + X) ≤ Real.sqrt X / Real.log X := by
    rw [le_div_iff₀ hlogX_pos]
    exact (mul_le_mul_of_nonneg_right hlog1X hlogX_pos.le).trans (by nlinarith only [hsq_le])
  rw [← Real.exp_log (by linarith only [hX_pos] : 0 < 1 + X)]
  exact Real.exp_le_exp.mpr hexp_le

private lemma coarse_vertical_bound_omega0
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_c K_c x0_c : ℝ, 0 < C_c ∧ 0 < K_c ∧ Real.exp 2 ≤ x0_c ∧
      ∀ x : ℝ, x0_c ≤ x →
        let X : ℝ := Real.log x
        let η_c : ℝ := 1 / (Real.sqrt X * Real.log X)
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        0 < η_c ∧ η_c ≤ 1 / 4 ∧
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          z ^ η_c *
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l,
                ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) ≤
          K_c * Real.exp (C_c * Real.sqrt X / Real.log X) := by
  obtain ⟨C_sl, a0, hC_sl, ha0_ge2, hCoarse⟩ :=
    SupercriticalSingleModulus.coarse_single_line_all_moduli_grh hGRH
  obtain ⟨C_osc, hC_osc, hOsc⟩ := Conjectures.NegMoments.OscillatoryMellinKernelDecay
    ExpsumKernel.f0 ExpsumKernel.f0_contDiff ExpsumKernel.f0_nonneg ExpsumKernel.f0_support ExpsumKernel.f0_integral
  let X0 : ℝ := max ((16 : ℝ) ^ 8) (Real.exp (2 * a0))
  have hX0_ge2 : (2 : ℝ) ≤ X0 := le_trans (by norm_num) (le_max_left ..)
  let C_c : ℝ := 4 * C_sl + 3
  let K_c : ℝ := 80 + 2 * C_osc
  refine ⟨C_c, K_c, Real.exp X0, by positivity, by positivity, Real.exp_le_exp.mpr hX0_ge2, ?_⟩
  intro x hx X η_c z
  have hx_e2 : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr hX0_ge2).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) hx
    rwa [Real.log_exp] at this
  have hX_16 : (16 : ℝ) ^ 8 ≤ X := (le_max_left ..).trans hX_ge
  have hX_pos : 0 < X := by positivity
  have hlogX_ge : 2 * a0 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos (2 * a0)) ((le_max_right ..).trans hX_ge)
    rwa [Real.log_exp] at this
  have hlogX_ge4 : (4 : ℝ) ≤ Real.log X := by linarith only [hlogX_ge, ha0_ge2]
  have hsqrtX_ge4 : (4 : ℝ) ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt (show (16 : ℝ) ≤ X by linarith only [hX_16])
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  set a : ℝ := Real.log (Real.sqrt X * Real.log X)
  have hη_eq : η_c = Real.exp (-a) := by
    dsimp [η_c, a]
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have ha_ge_half : (1 / 2 : ℝ) * Real.log X ≤ a := by
    dsimp [a]
    rw [Real.log_mul (Real.sqrt_pos.mpr hX_pos).ne' (by linarith only [hlogX_ge4]),
      Real.log_sqrt hX_pos.le]
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith only [hlogX_ge4])
    linarith only [hll]
  have ha_ge_a0 : a0 ≤ a := by linarith only [hlogX_ge, ha_ge_half]
  have ha_pos : 0 < a := by linarith only [ha_ge_a0, ha0_ge2]
  have hη0 : 0 < η_c := by rw [hη_eq]; exact Real.exp_pos _
  have hη_hi : η_c ≤ 1 / 4 := by
    dsimp [η_c]; rw [div_le_iff₀ (by positivity)]; nlinarith only [hsqrtX_ge4, hlogX_ge4]
  refine ⟨hη0, hη_hi, fun l _ hcard_pos => ?_⟩
  have hE_le : MertensRH.E 1 a ≤ 4 * Real.sqrt X / Real.log X := by
    rw [MertensRH.E_eq_exp_div_rpow ha_pos, one_mul, Real.exp_log (by positivity),
      show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have ha2 : ((1 / 2 : ℝ) * Real.log X) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (by positivity) ha_ge_half 2
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt X * Real.log X)
      (by positivity : 0 < ((1 / 2 : ℝ) * Real.log X) ^ 2) ha2
    refine h1.trans_eq ?_
    field_simp [(show Real.log X ≠ 0 by linarith only [hlogX_ge4])]
    ring
  have hC_inst := hCoarse flag l a hcard_pos ha_ge_a0
  rw [← hη_eq] at hC_inst
  set M : ℝ := Real.exp (C_sl * MertensRH.E 1 a)
  have hLow16 : ∫ t in Icc (-16 : ℝ) 16,
      ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) ≤ 40 * M := by
    have hcont : ∀ χ ∈ ApAllModuli.primSet l, Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) :=
      fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi
    have hsub : ∫ t in Icc (-16 : ℝ) 16,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) ≤
        ∫ t in Icc (-20 : ℝ) 20,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) :=
      setIntegral_mono_set
        ((continuous_const.mul (continuous_finsetSum _ hcont)).integrableOn_Icc)
        (Eventually.of_forall fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (Eventually.of_forall fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
    have hrew : ∫ t in Icc (-20 : ℝ) 20,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) =
        40 * ((1 / (40 * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun χ hχ => (hcont χ hχ).integrableOn_Icc)]
      have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      field_simp [hcard_ne]
    exact hsub.trans (hrew ▸ mul_le_mul_of_nonneg_left hC_inst.2 (by norm_num))
  have hDyad : ∀ B : ℝ, 16 ≤ B →
      ∫ t in Icc B (2 * B),
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) ≤ B * M := by
    intro B hB16
    have hcont : ∀ χ ∈ ApAllModuli.primSet l, Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) :=
      fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi
    have hrew : ∫ t in Icc B (2 * B),
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) =
        B * ((1 / (B * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun χ hχ => (hcont χ hχ).integrableOn_Icc)]
      have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      have hB_ne : B ≠ 0 := by linarith only [hB16]
      field_simp [hcard_ne, hB_ne]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (hC_inst.1 B (by linarith only [hB16])).1 (by linarith only [hB16])
  have hv := vertical_integral_omega0_of_avg hGRH flag hx_e2 hη0 hη_hi (Real.exp_pos _).le hC_osc hcard_pos
    (hOsc x 0 (1 / 2 + η_c) hx_e2 (by linarith only [hη0]) (by linarith only [hη_hi])).2 hLow16 hDyad
  have hz_pos : 0 < z := by
    have hfl : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    dsimp [z]; linarith only [hfl]
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    dsimp [z]; linarith only [hfl, hx_pos, show (1 : ℝ) ≤ x by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)]]
  have hzη_le : z ^ η_c ≤ Real.exp (2 * Real.sqrt X / Real.log X) := by
    rw [Real.rpow_def_of_pos hz_pos]
    apply Real.exp_le_exp.mpr
    have hlogz : Real.log z ≤ 2 * X := by
      have h1 := Real.log_le_log hz_pos hz_le_2x
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h1, hlog2, hX_16]
    have hmul := mul_le_mul_of_nonneg_right hlogz hη0.le
    refine hmul.trans_eq ?_
    dsimp [η_c]
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    field_simp [(Real.sqrt_pos.mpr hX_pos).ne', (show Real.log X ≠ 0 by linarith only [hlogX_ge4])]
    nlinarith only [hsq]
  have h1X_le : 1 + X ≤ Real.exp (Real.sqrt X / Real.log X) := one_add_X_le_exp_E hX_16
  have hM_le : M ≤ Real.exp ((4 * C_sl) * Real.sqrt X / Real.log X) := by
    dsimp [M]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hE_le hC_sl.le).trans_eq (by ring))
  calc z ^ η_c *
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖)
      ≤ Real.exp (2 * Real.sqrt X / Real.log X) * (K_c * (1 + X) * M) :=
        mul_le_mul hzη_le hv
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (Real.exp_pos _).le
    _ ≤ Real.exp (2 * Real.sqrt X / Real.log X) *
          (K_c * Real.exp (Real.sqrt X / Real.log X) * Real.exp ((4 * C_sl) * Real.sqrt X / Real.log X)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1X_le (by positivity))
          hM_le (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    _ = K_c * Real.exp (C_c * Real.sqrt X / Real.log X) := by
        dsimp [C_c]
        rw [show Real.exp (2 * Real.sqrt X / Real.log X) *
              (K_c * Real.exp (Real.sqrt X / Real.log X) * Real.exp (4 * C_sl * Real.sqrt X / Real.log X)) =
            K_c * (Real.exp (2 * Real.sqrt X / Real.log X) * Real.exp (Real.sqrt X / Real.log X) *
              Real.exp (4 * C_sl * Real.sqrt X / Real.log X)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

private lemma expsum_rational_coarse_flag
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_c K_c x0_c : ℝ, 0 < C_c ∧ 0 < K_c ∧ Real.exp 2 ≤ x0_c ∧
      ∀ x : ℝ, x0_c ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K_c * Real.sqrt ((q : ℝ) * x) * Real.exp (C_c * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
  obtain ⟨C_c, K_v, x0_c, hC_c, hK_v, hx0_c, hVert⟩ := coarse_vertical_bound_omega0 hGRH flag
  obtain ⟨C_v, hC_v, hSumSqrt⟩ := twistedV_sum_sqrt_bound
  let K_c : ℝ := (Real.sqrt 2 / (2 * Real.pi)) * C_v * K_v
  refine ⟨C_c, K_c, x0_c, hC_c, by positivity, hx0_c, ?_⟩
  intro x hx q a hq1 hcop
  have hx_e2 : Real.exp 2 ≤ x := hx0_c.trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  set η_c : ℝ := 1 / (Real.sqrt X * Real.log X)
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  obtain ⟨hη0, hη_hi, hV_l⟩ := hVert x hx
  have hred := expsum_divisor_reduction_var hGRH flag (α := (a : ℝ) / (q : ℝ)) (η := fun _ => η_c)
    hx_e2 hq1 hcop (fun _ _ => hη0) (fun _ _ => hη_hi)
  dsimp only at hred
  have hβ0 : (a : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ) = 0 := sub_self _
  have hω0 : 2 * Real.pi * ((a : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ)) * z = 0 := by rw [hβ0]; ring
  rw [hω0] at hred
  refine hred.trans ?_
  have hsum_le :
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        twistedV q d l * Real.sqrt (l : ℝ) * z ^ η_c *
          (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖
            else 0
          else 0)) ≤
      (C_v * Real.sqrt (q : ℝ)) * (K_v * Real.exp (C_c * Real.sqrt X / Real.log X)) := by
    have h1 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) * z ^ η_c *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖
              else 0
            else 0)) ≤
        (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
          (K_v * Real.exp (C_c * Real.sqrt X / Real.log X)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
      have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
      have : NeZero l := ⟨hl_pos.ne'⟩
      have hv_nn : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) := mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)
      by_cases hcp : 0 < (ApAllModuli.primSet l).card
      · have hdite : (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖
            else 0
          else 0) =
          (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l,
              ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖ := by
          simp [hl_pos.ne', hcp]
        rw [hdite, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hV_l l hcp) hv_nn
      · have hdite : (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_c t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖
            else 0
          else 0) = 0 := by simp [hl_pos.ne', hcp]
        rw [hdite, mul_zero]
        exact mul_nonneg hv_nn (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (hSumSqrt q hq1) (by positivity))
  have hsqz : Real.sqrt z ≤ Real.sqrt 2 * Real.sqrt x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hz_le : z ≤ 2 * x := by
      dsimp [z]; linarith only [hfl, show (1 : ℝ) ≤ x by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)]]
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hz_le
  have hpref : Real.sqrt z / (2 * Real.pi) ≤ Real.sqrt 2 / (2 * Real.pi) * Real.sqrt x := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsqz (by positivity)
  have hprod := mul_le_mul hpref hsum_le (Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => by
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
    have hz0 : 0 ≤ z := by dsimp [z]; positivity
    refine mul_nonneg (mul_nonneg (mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hz0 _)) ?_
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · exact le_rfl
    · exact le_rfl) (by positivity)
  refine hprod.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg q)]
  dsimp [K_c]; ring

private lemma sharp_vertical_bound_omega0
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ K_hi D0_hi : ℝ, 0 < K_hi ∧ 100 ≤ D0_hi ∧
      ∀ (x : ℝ) (q : ℕ), Real.exp 2 ≤ x → 1 ≤ q → D0_hi ≤ Real.log (q : ℝ) →
        let X : ℝ := Real.log x
        let η_q : ℝ := 2 / Real.log (q : ℝ)
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        0 < η_q ∧ η_q ≤ 1 / 4 ∧
        ∀ (l : ℕ) [NeZero l], Real.sqrt (q : ℝ) ≤ (l : ℝ) → 0 < (ApAllModuli.primSet l).card →
          z ^ η_q *
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l,
                ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_q t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖) ≤
          K_hi * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
            Real.exp (4 * X / Real.log (2 * (q : ℝ))) := by
  obtain ⟨C_sharp, D0, hC_sharp, hD0_e100, hBlock, hLowBlk⟩ := expsum_sharp_blocks hGRH flag
  obtain ⟨C_osc, hC_osc, hOsc⟩ := Conjectures.NegMoments.OscillatoryMellinKernelDecay
    ExpsumKernel.f0 ExpsumKernel.f0_contDiff ExpsumKernel.f0_nonneg ExpsumKernel.f0_support ExpsumKernel.f0_integral
  let D0_hi : ℝ := max 100 (2 * D0)
  let K_hi : ℝ := 4 * (80 + 2 * C_osc) * C_sharp
  refine ⟨K_hi, D0_hi, by positivity, le_max_left .., ?_⟩
  intro x q hx_e2 hq1 hlogq_ge X η_q z
  have hlogq_100 : (100 : ℝ) ≤ Real.log (q : ℝ) := (le_max_left ..).trans hlogq_ge
  have hlogq_D0 : 2 * D0 ≤ Real.log (q : ℝ) := (le_max_right ..).trans hlogq_ge
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith only [hlogq_100]
  have hη0 : 0 < η_q := div_pos (by norm_num) hlogq_pos
  have hη_hi : η_q ≤ 1 / 4 := by dsimp [η_q]; rw [div_le_iff₀ hlogq_pos]; linarith only [hlogq_100]
  refine ⟨hη0, hη_hi, fun l _ hl_ge hcard_pos => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (Real.sqrt_pos.mpr hq0) hl_ge
  have hlogl_ge : (1 / 2 : ℝ) * Real.log (q : ℝ) ≤ Real.log (l : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hq0) hl_ge
    rw [Real.log_sqrt hq0.le, div_eq_mul_inv, mul_comm, ← one_div] at h1
    exact h1
  have hl3 : 3 ≤ l := by
    have h1 : Real.log 3 < Real.log (l : ℝ) := by
      have hlog3 : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith only [hlog3, hlogq_100, hlogl_ge]
    have h2 : (3 : ℝ) < (l : ℝ) := (Real.log_lt_log_iff (by norm_num) hl0).mp h1
    exact_mod_cast h2.le
  have hD_ge : ∀ B : ℝ, 1 ≤ B → D0 ≤ Real.log ((l : ℝ) * B) ∧ 1 / Real.log ((l : ℝ) * B) ≤ η_q := by
    intro B hB1
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
    have hloglB : (1 / 2 : ℝ) * Real.log (q : ℝ) ≤ Real.log ((l : ℝ) * B) := by
      rw [Real.log_mul hl0.ne' (by linarith only [hB1])]; linarith only [hlogl_ge, hlogB]
    refine ⟨by linarith only [hlogq_D0, hloglB], ?_⟩
    dsimp [η_q]
    rw [div_le_div_iff₀ (by linarith only [hloglB, hlogq_pos]) hlogq_pos]
    linarith only [hloglB]
  set M : ℝ := C_sharp * η_q ^ (-(1 / 4 : ℝ))
  have hDyad_all : ∀ B : ℝ, 10 ≤ B →
      ∫ t in Icc B (2 * B),
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖) ≤ B * M := by
    intro B hB10
    obtain ⟨h1, h2⟩ := hD_ge B (by linarith only [hB10])
    exact (hBlock l B η_q hcard_pos hB10 h1 h2 hη_hi).trans_eq (by dsimp [M]; ring)
  have hLow16 : ∫ t in Icc (-16 : ℝ) 16,
      ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖) ≤ 40 * M := by
    let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖
    have hg_cont : Continuous g :=
      continuous_const.mul (continuous_finsetSum _ fun χ _ =>
        CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
      dsimp [g]
      refine congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·) ?_
      have h1 : ∀ χ : DirichletCharacter ℂ l,
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q (-t))‖ =
          ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η_q t)‖ := fun χ => by
        have := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η_q) (t := t)
          (by linarith only [hη0])
          (Or.inr fun h => by have hre := congrArg Complex.re h; simp at hre; linarith only [hη_hi, hre])
        simpa [SingleModulusHybrid.lineS] using this
      simp_rw [h1]
      exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖)
    have hsplit : ∫ t in Icc (-16 : ℝ) 16, g t =
        (∫ t in Icc (-16 : ℝ) (-10), g t) + (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 16, g t) := by
      simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
        ← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ -10),
        ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
        ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 16)]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-16) (-10)) (hg_cont.intervalIntegrable (μ := volume) (-10) 10)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-16) 10) (hg_cont.intervalIntegrable (μ := volume) 10 16)
      linarith only [ha, hb]
    have hneg_eq : ∫ t in Icc (-16 : ℝ) (-10), g t = ∫ t in Icc (10 : ℝ) 16, g t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ -10),
        ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 16)]
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 10) (b := 16)
      rw [intervalIntegral.integral_congr fun t _ => hg_even t] at hcomp
      exact hcomp.symm
    have h1016 : ∫ t in Icc (10 : ℝ) 16, g t ≤ 10 * M := by
      have hsub : ∫ t in Icc (10 : ℝ) 16, g t ≤ ∫ t in Icc (10 : ℝ) 20, g t :=
        setIntegral_mono_set hg_cont.integrableOn_Icc (Eventually.of_forall hg_nn)
          (Eventually.of_forall fun t ht => ⟨ht.1, by linarith only [ht.2]⟩)
      exact hsub.trans (by simpa [g, show (2 : ℝ) * 10 = 20 by norm_num] using hDyad_all 10 le_rfl)
    obtain ⟨hD20, hη20⟩ := hD_ge 20 (by norm_num)
    have hlow10 : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * M :=
      (hLowBlk l η_q hl3 hcard_pos hD20 hη20 hη_hi).trans_eq (by dsimp [M]; ring)
    change ∫ t in Icc (-16 : ℝ) 16, g t ≤ 40 * M
    linarith only [hsplit, hneg_eq, h1016, hlow10]
  have hv := vertical_integral_omega0_of_avg hGRH flag hx_e2 hη0 hη_hi (by positivity) hC_osc hcard_pos
    (hOsc x 0 (1 / 2 + η_q) hx_e2 (by linarith only [hη0]) (by linarith only [hη_hi])).2
    hLow16 (fun B hB16 => hDyad_all B (by linarith only [hB16]))
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
  have hlog2q_le : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log (q : ℝ) := by
    rw [Real.log_mul (by norm_num) hq0.ne']
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hlog2, hlogq_100]
  have hlog2q_ge : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ)) :=
    Real.log_le_log hq0 (by linarith only [hq0])
  have hη_pow : η_q ^ (-(1 / 4 : ℝ)) ≤ (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) := by
    dsimp [η_q]
    rw [Real.div_rpow (by norm_num) hlogq_pos.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hlogq_pos.le, div_inv_eq_mul, inv_mul_eq_div]
    exact (div_le_self (Real.rpow_nonneg hlogq_pos.le _) (Real.one_le_rpow (by norm_num) (by norm_num))).trans
      (Real.rpow_le_rpow hlogq_pos.le hlog2q_ge (by norm_num))
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    dsimp [z]; linarith only [hfl, show (1 : ℝ) ≤ x by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)]]
  have hzη_le : z ^ η_q ≤ 2 * Real.exp (4 * X / Real.log (2 * (q : ℝ))) := by
    have h1 := Real.rpow_le_rpow hz_pos.le hz_le_2x hη0.le
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
    have h2p : (2 : ℝ) ^ η_q ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hη_hi] : η_q ≤ 1)
    have hxη : x ^ η_q ≤ Real.exp (4 * X / Real.log (2 * (q : ℝ))) := by
      rw [Real.rpow_def_of_pos hx_pos]
      apply Real.exp_le_exp.mpr
      dsimp [η_q]
      have hdiv : 2 / Real.log (q : ℝ) ≤ 4 / Real.log (2 * (q : ℝ)) := by
        rw [div_le_div_iff₀ hlogq_pos (by linarith only [hlogq_pos, hlog2q_ge])]
        linarith only [hlog2q_le]
      exact (mul_le_mul_of_nonneg_left hdiv (by linarith only [hX_ge2])).trans_eq (by ring)
    exact h1.trans (mul_le_mul h2p hxη (Real.rpow_nonneg hx_pos.le _) (by norm_num))
  have h1X_le : 1 + X ≤ 2 * X := by linarith only [hX_ge2]
  calc z ^ η_q *
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS η_q t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_q t)‖)
      ≤ (2 * Real.exp (4 * X / Real.log (2 * (q : ℝ)))) * ((80 + 2 * C_osc) * (1 + X) * M) :=
        mul_le_mul hzη_le hv
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (by positivity)
    _ ≤ (2 * Real.exp (4 * X / Real.log (2 * (q : ℝ)))) *
          ((80 + 2 * C_osc) * (2 * X) * (C_sharp * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1X_le (by positivity))
          (mul_le_mul_of_nonneg_left hη_pow hC_sharp.le) (by positivity) (by positivity)) (by positivity)
    _ = K_hi * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (4 * X / Real.log (2 * (q : ℝ))) := by dsimp [K_hi]; ring

private lemma low_conductor_tail_bound {C_tau : ℝ} (hCtau_ge1 : 1 ≤ C_tau)
    (hSumV : ∀ y : ℝ, Real.exp 2 ≤ y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ y →
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤
        Real.exp (C_tau * Real.sqrt (Real.log y) / Real.log (Real.log y)))
    {q : ℕ} (hq1 : 1 ≤ q) (hlogq : max (Real.exp 1) ((8 * C_tau) ^ 2) ≤ Real.log (q : ℝ)) :
    ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
      twistedV q d l * Real.sqrt (l : ℝ) ≤
      Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlogq_e1 : Real.exp 1 ≤ Real.log (q : ℝ) := (le_max_left ..).trans hlogq
  have hlogq_sq : (8 * C_tau) ^ 2 ≤ Real.log (q : ℝ) := (le_max_right ..).trans hlogq
  have hlogq_ge2 : (2 : ℝ) ≤ Real.log (q : ℝ) := le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hlogq_e1
  have hq_e2 : Real.exp 2 ≤ (q : ℝ) := by
    rw [← Real.exp_log hq0]; exact Real.exp_le_exp.mpr hlogq_ge2
  have hfactor_le : ∀ d ∈ q.divisors, ∀ l ∈ (q / d).divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
      twistedV q d l * Real.sqrt (l : ℝ) ≤
        twistedV q d l * (Real.sqrt (q : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.log (q : ℝ))) := by
    intro d hd l hl
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1) hh_pos
    have hl_lt : (l : ℝ) < Real.sqrt (q : ℝ) := (Finset.mem_filter.mp hl).2
    have hsql : Real.sqrt (l : ℝ) ≤ Real.sqrt (q : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.log (q : ℝ)) := by
      have h1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (Real.sqrt (q : ℝ)) := Real.sqrt_le_sqrt hl_lt.le
      refine h1.trans_eq ?_
      rw [Real.sqrt_eq_rpow (Real.sqrt (q : ℝ)), Real.sqrt_eq_rpow (q : ℝ), ← Real.rpow_mul hq0.le,
        Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
      congr 1; ring
    exact mul_le_mul_of_nonneg_left hsql (twistedV_nonneg hl_pos)
  have h1 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
        twistedV q d l * Real.sqrt (l : ℝ)) ≤
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) *
        (Real.sqrt (q : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.log (q : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun l hl => hfactor_le d hd l hl).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun l hl _ => ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
    exact mul_nonneg (twistedV_nonneg hl_pos) (by positivity)
  have hv_bd := hSumV (q : ℝ) hq_e2 q hq1 le_rfl
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (q : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogq_e1; rwa [Real.log_exp] at this
  have hexp_le : C_tau * Real.sqrt (Real.log (q : ℝ)) / Real.log (Real.log (q : ℝ)) ≤ (1 / 8 : ℝ) * Real.log (q : ℝ) := by
    have hdiv : C_tau * Real.sqrt (Real.log (q : ℝ)) / Real.log (Real.log (q : ℝ)) ≤
        C_tau * Real.sqrt (Real.log (q : ℝ)) := div_le_self (by positivity) hll_ge1
    have hsq_ge : 8 * C_tau ≤ Real.sqrt (Real.log (q : ℝ)) := by
      have := Real.sqrt_le_sqrt hlogq_sq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsq : Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) = Real.log (q : ℝ) :=
      Real.mul_self_sqrt (by linarith only [hlogq_ge2])
    nlinarith only [hdiv, hsq_ge, hsq, Real.sqrt_nonneg (Real.log (q : ℝ)), hCtau_ge1]
  have h2 := mul_le_mul_of_nonneg_right (hv_bd.trans (Real.exp_le_exp.mpr hexp_le))
    (by positivity : 0 ≤ Real.sqrt (q : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.log (q : ℝ)))
  refine (h1.trans h2).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

private lemma expsum_rational_fine_flag
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_f K_f x0_f : ℝ, 0 < C_f ∧ 0 < K_f ∧ Real.exp 2 ≤ x0_f ∧
      ∀ x : ℝ, x0_f ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K_f * Real.sqrt ((q : ℝ) * x) * Real.log x * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
            Real.exp (C_f * Real.log x / Real.log (2 * (q : ℝ))) := by
  obtain ⟨C_c, K_vc, x0_c, hC_c, hK_vc, hx0_c, hVertC⟩ := coarse_vertical_bound_omega0 hGRH flag
  obtain ⟨C_cr, K_cr, x0_cr, hC_cr, hK_cr, hx0_cr, hCoarseAll⟩ := expsum_rational_coarse_flag hGRH flag
  obtain ⟨K_hi, D0_hi, hK_hi, hD0_hi, hVertHi⟩ := sharp_vertical_bound_omega0 hGRH flag
  obtain ⟨C_v, hC_v, hSumSqrt⟩ := twistedV_sum_sqrt_bound
  obtain ⟨C_tau, hC_tau, hSumV⟩ := twistedV_sum_exp_bound
  let K_thr : ℝ := max (max D0_hi (max (Real.exp 1) ((8 * C_tau) ^ 2))) (8 * C_c + 10)
  have hK_thr_ge10 : (10 : ℝ) ≤ K_thr := le_trans (by linarith only [hC_c]) (le_max_right ..)
  let C_f : ℝ := max 4 (C_cr * (K_thr + 1))
  let K_f : ℝ := max (2 * K_cr) ((Real.sqrt 2 / (2 * Real.pi)) * (C_v * K_hi + 2 * K_vc))
  let x0_f : ℝ := max (max x0_c x0_cr) (Real.exp ((16 : ℝ) ^ 8))
  have hx0_f_e2 : Real.exp 2 ≤ x0_f := hx0_c.trans ((le_max_left ..).trans (le_max_left ..))
  refine ⟨C_f, K_f, x0_f, by positivity, by positivity, hx0_f_e2, ?_⟩
  intro x hx q a hq1 hcop
  have hx_e2 : Real.exp 2 ≤ x := hx0_f_e2.trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  have hX_16 : (16 : ℝ) ^ 8 ≤ X := by
    have := Real.log_le_log (Real.exp_pos ((16 : ℝ) ^ 8)) ((le_max_right ..).trans hx)
    rwa [Real.log_exp] at this
  have hX_pos : 0 < X := by positivity
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := le_trans (by linarith only [Real.exp_one_lt_d9]) (le_trans (show (4 : ℝ) ≤ (16 : ℝ) ^ 8 by norm_num) hX_16)
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  set E_X : ℝ := Real.sqrt X / Real.log X
  have hEX_ge1 : 1 ≤ E_X := by
    have h1 := one_add_X_le_exp_E hX_16
    have h2 : Real.exp 1 ≤ 1 + X := by linarith only [Real.exp_one_lt_d9, hX_16]
    exact Real.exp_le_exp.mp (h2.trans h1)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  have hlog2q_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * (q : ℝ)) :=
    hlog2_ge_half.trans (Real.log_le_log (by norm_num) (by linarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq1]))
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := by linarith only [hlog2q_ge_half]
  have hlog2q_q_ge : (1 / 2 : ℝ) ≤ (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) := by
    have h1 : ((1 / 2 : ℝ) : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hlog2q_ge_half (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans h1
  have hX_log2q_ge1 : 1 ≤ X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) := by
    nlinarith only [hX_16, hlog2q_q_ge]
  by_cases hq_sm : Real.log (q : ℝ) < K_thr * E_X
  · have hcr := hCoarseAll x (((le_max_right ..).trans (le_max_left ..)).trans hx) q a hq1 hcop
    have hlog2q_lt : Real.log (2 * (q : ℝ)) ≤ (K_thr + 1) * E_X := by
      rw [Real.log_mul (by norm_num) hq0.ne']
      have hlog2_1 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hq_sm, hlog2_1, hEX_ge1]
    have hE_le_div : C_cr * E_X ≤ C_f * X / Real.log (2 * (q : ℝ)) := by
      have h1 : E_X ≤ (K_thr + 1) * X / Real.log (2 * (q : ℝ)) := by
        rw [le_div_iff₀ hlog2q_pos]
        have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
        have hEX2 : E_X * E_X ≤ X := by
          dsimp [E_X]
          rw [div_mul_div_comm, hsq]
          exact div_le_self hX_pos.le (by nlinarith only [hlogX_ge1])
        calc E_X * Real.log (2 * (q : ℝ))
            ≤ E_X * ((K_thr + 1) * E_X) := mul_le_mul_of_nonneg_left hlog2q_lt (by linarith only [hEX_ge1])
          _ = (K_thr + 1) * (E_X * E_X) := by ring
          _ ≤ (K_thr + 1) * X := mul_le_mul_of_nonneg_left hEX2 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hC_cr.le
      have h3 : C_cr * ((K_thr + 1) * X / Real.log (2 * (q : ℝ))) ≤ C_f * X / Real.log (2 * (q : ℝ)) := by
        rw [show C_cr * ((K_thr + 1) * X / Real.log (2 * (q : ℝ))) = (C_cr * (K_thr + 1)) * X / Real.log (2 * (q : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hX_pos.le) hlog2q_pos.le
      exact h2.trans h3
    refine hcr.trans ?_
    have hK_le : K_cr ≤ K_f := le_trans (by linarith only [hK_cr]) (le_max_left ..)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg ((q : ℝ) * x)))
      (Real.exp_le_exp.mpr hE_le_div) (Real.exp_pos _).le (by positivity)
    have h2 : K_f * Real.sqrt ((q : ℝ) * x) * Real.exp (C_f * X / Real.log (2 * (q : ℝ))) ≤
        K_f * Real.sqrt ((q : ℝ) * x) * (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ)) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := by
      have ha := le_mul_of_one_le_right (mul_nonneg (by positivity : 0 ≤ K_f) (Real.sqrt_nonneg ((q : ℝ) * x))) hX_log2q_ge1
      exact mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
    have hcr_eq : K_cr * Real.sqrt ((q : ℝ) * x) * Real.exp (C_cr * Real.sqrt (Real.log x) / Real.log (Real.log x)) =
        K_cr * Real.sqrt ((q : ℝ) * x) * Real.exp (C_cr * E_X) := by
      dsimp [E_X, X]; rw [mul_div_assoc]
    exact hcr_eq.le.trans ((h1.trans h2).trans_eq (by ring))
  · have hlogq_ge : K_thr * E_X ≤ Real.log (q : ℝ) := le_of_not_gt hq_sm
    have hlogq_ge_thr : K_thr ≤ Real.log (q : ℝ) := (le_mul_of_one_le_right (by positivity) hEX_ge1).trans hlogq_ge
    have hD0_q : D0_hi ≤ Real.log (q : ℝ) :=
      ((le_max_left ..).trans (le_max_left ..)).trans hlogq_ge_thr
    have hTail_q : max (Real.exp 1) ((8 * C_tau) ^ 2) ≤ Real.log (q : ℝ) :=
      ((le_max_right ..).trans (le_max_left ..)).trans hlogq_ge_thr
    obtain ⟨hηc0, hηc_hi, hVc⟩ := hVertC x (((le_max_left ..).trans (le_max_left ..)).trans hx)
    obtain ⟨hηq0, hηq_hi, hVhi⟩ := hVertHi x q hx_e2 hq1 hD0_q
    set η_c : ℝ := 1 / (Real.sqrt X * Real.log X)
    set η_q : ℝ := 2 / Real.log (q : ℝ)
    set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let ηfun : ℕ → ℝ := fun l => if Real.sqrt (q : ℝ) ≤ (l : ℝ) then η_q else η_c
    have hred := expsum_divisor_reduction_var hGRH flag (α := (a : ℝ) / (q : ℝ)) (η := ηfun)
      hx_e2 hq1 hcop (fun l _ => by dsimp [ηfun]; split_ifs <;> assumption)
      (fun l _ => by dsimp [ηfun]; split_ifs <;> assumption)
    dsimp only at hred
    have hω0 : 2 * Real.pi * ((a : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ)) * z = 0 := by ring
    rw [hω0] at hred
    refine hred.trans ?_
    set B_hi : ℝ := K_hi * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (4 * X / Real.log (2 * (q : ℝ)))
    set B_lo : ℝ := K_vc * Real.exp (C_c * E_X)
    have hinner : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) * z ^ (ηfun l) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS (ηfun l) t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (ηfun l) t)‖
              else 0
            else 0)) ≤
        (C_v * Real.sqrt (q : ℝ)) * B_hi + (Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ))) * B_lo := by
      have hterm : ∀ d ∈ q.divisors,
          (∑ l ∈ (q / d).divisors,
            twistedV q d l * Real.sqrt (l : ℝ) * z ^ (ηfun l) *
              (if hl0 : l ≠ 0 then
                haveI : NeZero l := ⟨hl0⟩
                if 0 < (ApAllModuli.primSet l).card then
                  (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                    ∑ χ ∈ ApAllModuli.primSet l,
                      ∫ t : ℝ, ‖ExpsumKernel.Kω (4 * z) 0 (SingleModulusHybrid.lineS (ηfun l) t)‖ *
                        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (ηfun l) t)‖
                else 0
              else 0)) ≤
          (∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * B_hi +
          (∑ l ∈ (q / d).divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
            twistedV q d l * Real.sqrt (l : ℝ)) * B_lo := by
        intro d hd
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
        rw [← Finset.sum_filter_add_sum_filter_not (q / d).divisors (fun l : ℕ => Real.sqrt (q : ℝ) ≤ (l : ℝ))]
        apply add_le_add
        · rw [Finset.sum_mul]
          refine (Finset.sum_le_sum fun l hl => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun l hl _ =>
              mul_nonneg (mul_nonneg (twistedV_nonneg (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos))
                (Real.sqrt_nonneg _)) (by positivity))
          have hl_ge : Real.sqrt (q : ℝ) ≤ (l : ℝ) := (Finset.mem_filter.mp hl).2
          have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1) hh_pos
          have : NeZero l := ⟨hl_pos.ne'⟩
          have hηl : ηfun l = η_q := by simp [ηfun, hl_ge]
          rw [hηl]
          have hv_nn : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) := mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)
          split_ifs with h0 hcp
          · rw [mul_assoc (twistedV q d l * Real.sqrt (l : ℝ))]
            exact mul_le_mul_of_nonneg_left (hVhi l hl_ge hcp) hv_nn
          · rw [mul_zero]; exact mul_nonneg hv_nn (by positivity : 0 ≤ B_hi)
          · exact absurd hl_pos.ne' h0
        · have hnot_eq : (q / d).divisors.filter (fun l : ℕ => ¬ Real.sqrt (q : ℝ) ≤ (l : ℝ)) =
              (q / d).divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)) := by
            ext l; simp [not_le]
          rw [hnot_eq, Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl => ?_
          have hl_lt : (l : ℝ) < Real.sqrt (q : ℝ) := (Finset.mem_filter.mp hl).2
          have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1) hh_pos
          have : NeZero l := ⟨hl_pos.ne'⟩
          have hηl : ηfun l = η_c := by simp [ηfun, not_le.mpr hl_lt]
          rw [hηl]
          have hv_nn : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) := mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)
          split_ifs with h0 hcp
          · rw [mul_assoc (twistedV q d l * Real.sqrt (l : ℝ))]
            exact mul_le_mul_of_nonneg_left ((hVc l hcp).trans_eq (by dsimp [B_lo, E_X, X]; rw [mul_div_assoc])) hv_nn
          · rw [mul_zero]; exact mul_nonneg hv_nn (by positivity : 0 ≤ B_lo)
          · exact absurd hl_pos.ne' h0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hSumSqrt q hq1) (by positivity))
        (mul_le_mul_of_nonneg_right (low_conductor_tail_bound hC_tau hSumV hq1 hTail_q) (by positivity))
    have hkill_tail : Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ)) * Real.exp (C_c * E_X) ≤ 1 := by
      rw [← Real.exp_add]
      have h8c : 8 * C_c ≤ K_thr := le_trans (by linarith) (le_max_right ..)
      have hneg : -(1 / 8 : ℝ) * Real.log (q : ℝ) + C_c * E_X ≤ 0 := by
        have h1 : 8 * C_c * E_X ≤ K_thr * E_X := mul_le_mul_of_nonneg_right h8c (by linarith only [hEX_ge1])
        linarith only [h1, hlogq_ge]
      exact Real.exp_le_one_iff.mpr hneg
    have hBlo_le : (Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ))) * B_lo ≤
        Real.sqrt (q : ℝ) * K_vc * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := by
      have h1 : (Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ))) * B_lo ≤
          Real.sqrt (q : ℝ) * K_vc := by
        dsimp [B_lo]
        calc Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ)) * (K_vc * Real.exp (C_c * E_X))
            = (Real.sqrt (q : ℝ) * K_vc) * (Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ)) * Real.exp (C_c * E_X)) := by ring
          _ ≤ (Real.sqrt (q : ℝ) * K_vc) * 1 := mul_le_mul_of_nonneg_left hkill_tail (by positivity)
          _ = Real.sqrt (q : ℝ) * K_vc := mul_one _
      have hexp1 : (1 : ℝ) ≤ Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := Real.one_le_exp (by positivity)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) hK_vc.le) hX_log2q_ge1
      have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ Real.sqrt (q : ℝ) * K_vc * (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ))) hexp1
      exact (h1.trans (h2.trans h3)).trans_eq (by ring)
    have hBhi_le : (C_v * Real.sqrt (q : ℝ)) * B_hi ≤
        Real.sqrt (q : ℝ) * (C_v * K_hi) * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := by
      dsimp [B_hi]
      have h4_le : 4 * X / Real.log (2 * (q : ℝ)) ≤ C_f * X / Real.log (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hX_pos.le) hlog2q_pos.le
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4_le) (by positivity)) (by positivity)).trans_eq (by ring)
    have hsqz : Real.sqrt z / (2 * Real.pi) ≤ Real.sqrt 2 / (2 * Real.pi) * Real.sqrt x := by
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hz_le : z ≤ 2 * x := by
        dsimp [z]; linarith only [hfl, show (1 : ℝ) ≤ x by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)]]
      rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hz_le
    have hcomb_in : (C_v * Real.sqrt (q : ℝ)) * B_hi +
          (Real.sqrt (q : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (q : ℝ))) * B_lo ≤
        (C_v * K_hi + 2 * K_vc) * Real.sqrt (q : ℝ) * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := by
      have hKvc_nn : 0 ≤ Real.sqrt (q : ℝ) * K_vc * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ))) := by positivity
      linarith only [hBhi_le, hBlo_le, hKvc_nn]
    have hprod := mul_le_mul hsqz (hinner.trans hcomb_in)
      (Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => by
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
        have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
        have hz0 : 0 ≤ z := by dsimp [z]; positivity
        refine mul_nonneg (mul_nonneg (mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hz0 _)) ?_
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact le_rfl
        · exact le_rfl) (by positivity)
    have hKf_ge : (Real.sqrt 2 / (2 * Real.pi)) * (C_v * K_hi + 2 * K_vc) ≤ K_f := le_max_right ..
    refine hprod.trans ?_
    rw [Real.sqrt_mul hq0.le]
    have hrew : Real.sqrt 2 / (2 * Real.pi) * Real.sqrt x *
        ((C_v * K_hi + 2 * K_vc) * Real.sqrt (q : ℝ) * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ)))) =
        ((Real.sqrt 2 / (2 * Real.pi)) * (C_v * K_hi + 2 * K_vc)) *
          (Real.sqrt (q : ℝ) * Real.sqrt x * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
            Real.exp (C_f * X / Real.log (2 * (q : ℝ)))) := by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hKf_ge (by positivity)).trans_eq (by ring)

private lemma expsum_rational_flag_both
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let S : ℝ := ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖
        S ≤ K * Real.sqrt ((q : ℝ) * x) *
          min (Real.exp (C * Real.sqrt X / Real.log X))
            (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) ∧
        S ≤ K * Real.sqrt ((q : ℝ) * x) *
          min (Real.exp (C * Real.sqrt X / Real.log X))
            (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
  obtain ⟨C_c, K_c, x0_c, hC_c, hK_c, hx0_c, hC⟩ := expsum_rational_coarse_flag hGRH flag
  obtain ⟨C_f, K_f, x0_f, hC_f, hK_f, hx0_f, hF⟩ := expsum_rational_fine_flag hGRH flag
  obtain ⟨C_u, x0_u, hC_u, hx0_u, hU⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure hGRH
  let C : ℝ := max (max C_c C_f) 1
  let K : ℝ := max (max K_c K_f) C_u
  let x0 : ℝ := max (max x0_c x0_f) (max x0_u (Real.exp ((16 : ℝ) ^ 8)))
  refine ⟨C, K, x0, by positivity, by positivity, hx0_c.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro x hx q a hq1 hcop X S
  have hx_e2 : Real.exp 2 ≤ x := (hx0_c.trans ((le_max_left ..).trans (le_max_left ..))).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_16 : (16 : ℝ) ^ 8 ≤ X := by
    have := Real.log_le_log (Real.exp_pos ((16 : ℝ) ^ 8)) ((le_max_right ..).trans ((le_max_right ..).trans hx))
    rwa [Real.log_exp] at this
  have hX_pos : 0 < X := by positivity
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX_16])
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) :=
    Real.log_pos (by linarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq1])
  have hC_ge_c : C_c ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hC_ge_f : C_f ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hC_ge_1 : 1 ≤ C := le_max_right ..
  have hK_ge_c : K_c ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hK_ge_f : K_f ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hK_ge_u : C_u ≤ K := le_max_right ..
  have hS_coarse : S ≤ K * Real.sqrt ((q : ℝ) * x) * Real.exp (C * Real.sqrt X / Real.log X) := by
    have h1 := hC x (((le_max_left ..).trans (le_max_left ..)).trans hx) q a hq1 hcop
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hK_ge_c (Real.sqrt_nonneg _))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_c (Real.sqrt_nonneg _)) hlogX_pos.le))
      (Real.exp_pos _).le (by positivity))
  have hS_fine_sharpened : S ≤ K * Real.sqrt ((q : ℝ) * x) *
      (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
    have h1 := hF x (((le_max_right ..).trans (le_max_left ..)).trans hx) q a hq1 hcop
    have hexp : Real.exp (C_f * X / Real.log (2 * (q : ℝ))) ≤ Real.exp (C * X / Real.log (2 * (q : ℝ))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_f hX_pos.le) hlog2q_pos.le)
    refine h1.trans ?_
    calc K_f * Real.sqrt ((q : ℝ) * x) * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
          Real.exp (C_f * X / Real.log (2 * (q : ℝ)))
        ≤ K * Real.sqrt ((q : ℝ) * x) * X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) *
            Real.exp (C * X / Real.log (2 * (q : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge_f (Real.sqrt_nonneg _)) hX_pos.le)
              (Real.rpow_nonneg hlog2q_pos.le _)) hexp (Real.exp_pos _).le (by positivity)
      _ = K * Real.sqrt ((q : ℝ) * x) *
            (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by ring
  refine ⟨by rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min hS_coarse hS_fine_sharpened, ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min hS_coarse ?_
  by_cases hq_le : (q : ℝ) ≤ Real.sqrt x
  · have h2q_le_x : 2 * (q : ℝ) ≤ x := by
      have hsq : 2 * Real.sqrt x ≤ x := by
        have h4 : (4 : ℝ) ≤ x := by
          have hex : X + 1 ≤ x := by have := Real.add_one_le_exp X; rwa [Real.exp_log hx_pos] at this
          linarith only [hex, hX_16]
        have h2s : (2 : ℝ) ≤ Real.sqrt x := by
          have := Real.sqrt_le_sqrt h4
          rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
        have hmul := Real.mul_self_sqrt hx_pos.le
        nlinarith only [h2s, hmul, Real.sqrt_nonneg x]
      linarith only [hq_le, hsq]
    have hlog2q_le_X : Real.log (2 * (q : ℝ)) ≤ X := Real.log_le_log (by positivity) h2q_le_x
    have hrpow : X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) ≤ X ^ (5 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog2q_pos.le hlog2q_le_X (by norm_num : (0 : ℝ) ≤ 1 / 4)) hX_pos.le
      refine h1.trans_eq ?_
      calc X * X ^ (1 / 4 : ℝ) = X ^ (1 : ℝ) * X ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact hS_fine_sharpened.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le) (by positivity))
  · have hq_gt : Real.sqrt x < (q : ℝ) := lt_of_not_ge hq_le
    have hu_pair := hU x ((a : ℝ) / (q : ℝ)) (((le_max_left ..).trans (le_max_right ..)).trans hx)
    have hS_u : S ≤ C_u * x ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
      cases flag
      · simpa only [S, ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] using hu_pair.1
      · simpa only [S, ApAllModuli.arithCoeff, ite_true] using hu_pair.2
    have hsq_ge : x ^ (3 / 4 : ℝ) ≤ Real.sqrt ((q : ℝ) * x) := by
      have h1 : Real.sqrt x * x ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_right hq_gt.le hx_pos.le
      have h2 := Real.sqrt_le_sqrt h1
      refine (le_of_eq ?_).trans h2
      rw [Real.sqrt_eq_rpow (Real.sqrt x * x), Real.sqrt_eq_rpow x, ← Real.rpow_add_one hx_pos.ne',
        ← Real.rpow_mul hx_pos.le]; norm_num
    have hX_pow : X ^ (3 / 4 : ℝ) ≤ X ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hX_16]) (by norm_num)
    have hexp1 : (1 : ℝ) ≤ Real.exp (C * X / Real.log (2 * (q : ℝ))) := Real.one_le_exp (by positivity)
    calc S ≤ C_u * x ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := hS_u
      _ ≤ K * Real.sqrt ((q : ℝ) * x) * X ^ (5 / 4 : ℝ) :=
          mul_le_mul (mul_le_mul hK_ge_u hsq_ge (Real.rpow_nonneg hx_pos.le _) (by positivity))
            hX_pow (Real.rpow_nonneg hX_pos.le _) (by positivity)
      _ ≤ K * Real.sqrt ((q : ℝ) * x) * (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
          rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hexp1

/-- Target 1A (sharpened): reduced rational exponential sum bound with `X (log(2q))^{1/4}` factor. -/
theorem thm1_7_expsum_rational_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac := by
  obtain ⟨C1, K1, x1, hC1, hK1, hx1, hM⟩ := expsum_rational_flag_both hGRH false
  obtain ⟨C2, K2, x2, hC2, hK2, hx2, hL⟩ := expsum_rational_flag_both hGRH true
  refine ⟨max C1 C2, max K1 K2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..),
    lt_of_lt_of_le hK1 (le_max_left ..), hx1.trans (le_max_left ..), ?_⟩
  intro x hx q a hq1 hcop X fac
  have hx_e2 : Real.exp 2 ≤ x := hx1.trans ((le_max_left ..).trans hx)
  have hX_pos : 0 < X := Real.log_pos (by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)])
  have hlogX_pos : 0 < Real.log X := by
    have h2 : (2 : ℝ) ≤ X := by have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
    exact Real.log_pos (by linarith only [h2])
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) :=
    Real.log_pos (by linarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq1])
  have hmono : ∀ C' K' : ℝ, C' ≤ max C1 C2 → K' ≤ max K1 K2 → 0 < K' →
      K' * Real.sqrt ((q : ℝ) * x) *
        min (Real.exp (C' * Real.sqrt X / Real.log X))
          (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C' * X / Real.log (2 * (q : ℝ)))) ≤
      max K1 K2 * Real.sqrt ((q : ℝ) * x) * fac := by
    intro C' K' hC' hK' hK'0
    apply mul_le_mul (mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _))
    · exact min_le_min
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)) hlogX_pos.le))
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hX_pos.le) hlog2q_pos.le))
          (by positivity))
    · exact le_min (Real.exp_pos _).le (by positivity)
    · positivity
  refine ⟨?_, ?_⟩
  · have h1 := (hM x ((le_max_left ..).trans hx) q a hq1 hcop).1
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (hmono C1 K1 (le_max_left ..) (le_max_left ..) hK1)
  · have h2 := (hL x ((le_max_right ..).trans hx) q a hq1 hcop).1
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (hmono C2 K2 (le_max_right ..) (le_max_right ..) hK2)

/-- Target 1A (manuscript corollary): reduced rational exponential sum bound with `X^{5/4}` factor. -/
theorem thm1_7_expsum_rational_grh_five_fourths
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac := by
  obtain ⟨C1, K1, x1, hC1, hK1, hx1, hM⟩ := expsum_rational_flag_both hGRH false
  obtain ⟨C2, K2, x2, hC2, hK2, hx2, hL⟩ := expsum_rational_flag_both hGRH true
  refine ⟨max C1 C2, max K1 K2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..),
    lt_of_lt_of_le hK1 (le_max_left ..), hx1.trans (le_max_left ..), ?_⟩
  intro x hx q a hq1 hcop X fac
  have hx_e2 : Real.exp 2 ≤ x := hx1.trans ((le_max_left ..).trans hx)
  have hX_pos : 0 < X := Real.log_pos (by linarith only [hx_e2, Real.add_one_le_exp (2 : ℝ)])
  have hlogX_pos : 0 < Real.log X := by
    have h2 : (2 : ℝ) ≤ X := by have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
    exact Real.log_pos (by linarith only [h2])
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) :=
    Real.log_pos (by linarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq1])
  have hmono : ∀ C' K' : ℝ, C' ≤ max C1 C2 → K' ≤ max K1 K2 → 0 < K' →
      K' * Real.sqrt ((q : ℝ) * x) *
        min (Real.exp (C' * Real.sqrt X / Real.log X))
          (X ^ (5 / 4 : ℝ) * Real.exp (C' * X / Real.log (2 * (q : ℝ)))) ≤
      max K1 K2 * Real.sqrt ((q : ℝ) * x) * fac := by
    intro C' K' hC' hK' hK'0
    apply mul_le_mul (mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _))
    · exact min_le_min
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)) hlogX_pos.le))
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hX_pos.le) hlog2q_pos.le))
          (Real.rpow_nonneg hX_pos.le _))
    · exact le_min (Real.exp_pos _).le (by positivity)
    · positivity
  refine ⟨?_, ?_⟩
  · have h1 := (hM x ((le_max_left ..).trans hx) q a hq1 hcop).2
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (hmono C1 K1 (le_max_left ..) (le_max_left ..) hK1)
  · have h2 := (hL x ((le_max_right ..).trans hx) q a hq1 hcop).2
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (hmono C2 K2 (le_max_right ..) (le_max_right ..) hK2)

/-! ### Section 3: Target 1B — Major-Arc Exponential Sum Bound -/

private lemma expsum_major_arc_flag
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ (x β : ℝ), x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        (q : ℝ) ≤ x → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
          C * (Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) +
            x ^ ((1 / 2 : ℝ) + 3 / 100)) := by
  obtain ⟨C_big, x0_v, hC_big, hx0_v_e2, hVert⟩ := expsum_vertical_split_at_scale hGRH flag
  obtain ⟨C_v, hC_v, hSumSqrt⟩ := twistedV_sum_sqrt_bound
  obtain ⟨C_tau, hC_tau, hSumV⟩ := twistedV_sum_exp_bound
  let X0 : ℝ := max 800 ((100 * C_tau) ^ 2)
  let x0 : ℝ := max (x0_v ^ 2) (Real.exp X0)
  have hx0_e2 : Real.exp 2 ≤ x0 := by
    have h1 : Real.exp 2 ≤ Real.exp X0 := Real.exp_le_exp.mpr (le_trans (by norm_num) (le_max_left ..))
    exact h1.trans (le_max_right ..)
  let C_pref : ℝ := (2 * Real.exp 200) / (2 * Real.pi)
  let C : ℝ := C_pref * max (4 * C_v * C_big) 72
  refine ⟨C, x0, by positivity, hx0_e2, ?_⟩
  intro x β hx q a hq1 hq_le_x hcop X α
  have hx_e2 : Real.exp 2 ≤ x := hx0_e2.trans hx
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hx_pos : 0 < x := by linarith only [hx1]
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx)
    rwa [Real.log_exp] at this
  have hX_800 : (800 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hX_Ctau : (100 * C_tau) ^ 2 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith only [hX_800]
  set u : ℝ := Real.sqrt x
  have hu_ge : x0_v ≤ u := by
    have h1 : x0_v ^ 2 ≤ x := (le_max_left ..).trans hx
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (lt_of_lt_of_le (Real.exp_pos 2) hx0_v_e2).le] at h2
  have hu_le : u ≤ x := Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith only [hx1]⟩
  have hlogu : Real.log u = (1 / 2 : ℝ) * X := by
    dsimp [u, X]; rw [Real.log_sqrt hx_pos.le]; ring
  set η : ℝ := 100 / Real.log u
  have hη_eq : η = 200 / X := by dsimp [η]; rw [hlogu]; ring
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hη_hi : η ≤ 1 / 4 := by rw [hη_eq, div_le_iff₀ hX0_pos]; linarith only [hX_800]
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set H : ℝ := 4 * z
  set ω : ℝ := 2 * Real.pi * β * z
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    dsimp [z]; linarith only [hfl, hx1]
  have hred := expsum_divisor_reduction hGRH flag (α := α) (η := η) hx_e2 hq1 hcop hη0 hη_hi
  dsimp only at hred
  have hsub : α - (a : ℝ) / (q : ℝ) = β := by dsimp [α]; ring
  rw [hsub] at hred
  refine hred.trans ?_
  have hv_sum := sum_vertical_bounds hq1 flag H ω η (72 * u ^ (4 / 100 : ℝ))
    (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X))
    (by positivity) (by positivity) (fun l _ hcp => (hVert x u ω hu_ge hu_le l hcp).trans_eq (by ring))
  have hsum_v : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤ x ^ (1 / 100 : ℝ) :=
    sum_v_le_rpow hq1 hx_e2 hq_le_x hC_tau (hSumV x hx_e2 q hq1 hq_le_x) (by linarith only [hX_800]) hX_Ctau
  have hu4 : u ^ (4 / 100 : ℝ) = x ^ (2 / 100 : ℝ) := by
    dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
  have hsmall_term : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * (72 * u ^ (4 / 100 : ℝ)) ≤
      72 * x ^ (3 / 100 : ℝ) := by
    rw [hu4]
    have h1 := mul_le_mul_of_nonneg_right hsum_v (by positivity : 0 ≤ 72 * x ^ (2 / 100 : ℝ))
    refine h1.trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
  have hω_le : 1 + |ω| ≤ 16 * (1 + x * |β|) := by
    dsimp [ω]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hz0]
    have h2pi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_d2]
    have h1 : 2 * Real.pi * |β| * z ≤ 8 * |β| * (2 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2pi (abs_nonneg β)) hz_le_2x hz0.le (by positivity)
    linarith only [h1]
  have hsqω : Real.sqrt (1 + |ω|) + X ≤ 4 * (Real.sqrt (1 + x * |β|) + X) := by
    have h1 := Real.sqrt_le_sqrt hω_le
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith only [h1, hX0_pos]
  have hlarge_term : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
        (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) ≤
      (4 * C_v * C_big) * Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) := by
    have h1 := mul_le_mul_of_nonneg_right (hSumSqrt q hq1) (by positivity : 0 ≤ C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X))
    have h2 := mul_le_mul_of_nonneg_left hsqω (by positivity : 0 ≤ C_v * Real.sqrt (q : ℝ) * (C_big * X ^ (1 / 4 : ℝ)))
    have hrew : C_v * Real.sqrt (q : ℝ) * (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) =
        C_v * Real.sqrt (q : ℝ) * (C_big * X ^ (1 / 4 : ℝ)) * (Real.sqrt (1 + |ω|) + X) := by ring
    exact h1.trans (hrew.le.trans (h2.trans_eq (by ring)))
  have hpref : (Real.sqrt z / (2 * Real.pi)) * z ^ η ≤ C_pref * x ^ (1 / 2 : ℝ) := by
    have hsqz : Real.sqrt z ≤ Real.sqrt 2 * x ^ (1 / 2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hz_le_2x
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x] at h1
    have hzη : z ^ η ≤ 2 ^ (1 / 4 : ℝ) * Real.exp 200 := by
      have h1 := Real.rpow_le_rpow hz0.le hz_le_2x hη0.le
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
      have h2p : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη_hi
      have hxη : x ^ η = Real.exp 200 := by
        rw [Real.rpow_def_of_pos hx_pos, hη_eq]
        change Real.exp (X * (200 / X)) = Real.exp 200
        rw [mul_div_cancel₀ _ hX0_pos.ne']
      rw [hxη] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.exp_pos 200).le)
    have h2comb : Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)
    have hprod := mul_le_mul hsqz hzη (Real.rpow_nonneg hz0.le _) (by positivity)
    have hprod2 : Real.sqrt z * z ^ η ≤ 2 * Real.exp 200 * x ^ (1 / 2 : ℝ) := by
      calc Real.sqrt z * z ^ η
          ≤ (Real.sqrt 2 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp 200) := hprod
        _ = (Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp 200 * x ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 * (Real.exp 200 * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h2comb (by positivity)
        _ = 2 * Real.exp 200 * x ^ (1 / 2 : ℝ) := by ring
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hprod2 (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by dsimp [C_pref]; ring)
  have hinner_tot :
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        twistedV q d l * Real.sqrt (l : ℝ) *
          (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            else 0
          else 0)) ≤
      max (4 * C_v * C_big) 72 *
        (Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) + x ^ (3 / 100 : ℝ)) := by
    have h1 : 72 * x ^ (3 / 100 : ℝ) ≤ max (4 * C_v * C_big) 72 * x ^ (3 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hx_pos.le _)
    have h2 : (4 * C_v * C_big) * Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) ≤
        max (4 * C_v * C_big) 72 * (Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X)) := by
      have ha := mul_le_mul_of_nonneg_right (le_max_left (4 * C_v * C_big) 72)
        (by positivity : 0 ≤ Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X))
      linarith only [ha, show (4 * C_v * C_big) * (Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X)) =
        (4 * C_v * C_big) * Real.sqrt (q : ℝ) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) by ring]
    linarith only [hv_sum, hsmall_term, hlarge_term, h1, h2]
  have hfinal := mul_le_mul hpref hinner_tot (Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => by
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
    refine mul_nonneg (mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)) ?_
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · exact le_rfl
    · exact le_rfl) (by positivity)
  refine hfinal.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_eq_rpow x, Real.rpow_add hx_pos]
  dsimp [C]; ring

/-- Target 1B (sharpened secondary exponent `1/2 + 3/100 + ε`): major-arc exponential sum bound
for `q ≤ J = ⌊√x / log x⌋` and `|β| ≤ 1 / (q J)`. -/
theorem thm1_7_expsum_major_arc_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 3 / 100 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs := by
  obtain ⟨C1, x1, hC1, hx1, hM⟩ := expsum_major_arc_flag hGRH false
  obtain ⟨C2, x2, hC2, hx2, hL⟩ := expsum_major_arc_flag hGRH true
  refine ⟨max C1 C2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..), hx1.trans (le_max_left ..), ?_⟩
  intro x β hx q a hq1 X J hqJ hcop _hβ α rhs
  have hx_e2 : Real.exp 2 ≤ x := hx1.trans ((le_max_left ..).trans hx)
  have hx1_le : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hx_pos : 0 < x := by linarith only [hx1_le]
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
  have hq_le_x : (q : ℝ) ≤ x := by
    have h1 : (q : ℝ) ≤ (J : ℝ) := by exact_mod_cast hqJ
    have h2 : (J : ℝ) ≤ Real.sqrt x / X := Nat.floor_le (by positivity)
    have h3 : Real.sqrt x / X ≤ Real.sqrt x := div_le_self (Real.sqrt_nonneg x) (by linarith only [hX_ge2])
    have h4 : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith only [hx1_le]⟩
    exact ((h1.trans h2).trans h3).trans h4
  have hrhs_mono : Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) +
      x ^ ((1 / 2 : ℝ) + 3 / 100) ≤ rhs :=
    add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hx1_le (by linarith only [hε]))
  have hrhs_nn : 0 ≤ rhs := add_nonneg (by positivity) (Real.rpow_nonneg hx_pos.le _)
  refine ⟨?_, ?_⟩
  · have h1 := hM x β ((le_max_left ..).trans hx) q a hq1 hq_le_x hcop
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (mul_le_mul (le_max_left ..) hrhs_mono (by positivity) (by positivity))
  · have h2 := hL x β ((le_max_right ..).trans hx) q a hq1 hq_le_x hcop
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (mul_le_mul (le_max_right ..) hrhs_mono (by positivity) (by positivity))

/-- Target 1B (manuscript corollary with secondary exponent `1/2 + 7/200 + ε`). -/
theorem thm1_7_expsum_major_arc_grh_seven_200
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 7 / 200 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs := by
  obtain ⟨C, x0, hC, hx0, h⟩ := thm1_7_expsum_major_arc_grh hGRH ε hε
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x β hx q a hq1 X J hqJ hcop hβ α rhs
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans (hx0.trans hx)
  have hle : Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + x * |β|) + X) +
      x ^ ((1 / 2 : ℝ) + 3 / 100 + ε) ≤ rhs :=
    add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  obtain ⟨h1, h2⟩ := h x β hx q a hq1 hqJ hcop hβ
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hle hC.le), h2.trans (mul_le_mul_of_nonneg_left hle hC.le)⟩

end ExpsumArc

/-! ### Top-level bundled theorem (`Conjectures.NegMoments.ExpsumRationalAndArcClosure`) -/

theorem Conjectures.NegMoments.ExpsumRationalAndArcClosure :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      (∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
        ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
          let X : ℝ := Real.log x
          let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
            (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
            K * Real.sqrt ((q : ℝ) * x) * fac ∧
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
            K * Real.sqrt ((q : ℝ) * x) * fac) ∧
      (∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
        ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
          let X : ℝ := Real.log x
          let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
            (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
            K * Real.sqrt ((q : ℝ) * x) * fac ∧
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
            K * Real.sqrt ((q : ℝ) * x) * fac) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
        ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
          let X : ℝ := Real.log x
          let J : ℕ := ⌊Real.sqrt x / X⌋₊
          q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
          let α : ℝ := (a : ℝ) / (q : ℝ) + β
          let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
            (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 3 / 100 + ε)
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
        ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
          let X : ℝ := Real.log x
          let J : ℕ := ⌊Real.sqrt x / X⌋₊
          q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
          let α : ℝ := (a : ℝ) / (q : ℝ) + β
          let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
            (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 7 / 200 + ε)
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs)) :=
  fun hGRH =>
    ⟨ExpsumArc.thm1_7_expsum_rational_grh hGRH,
     ExpsumArc.thm1_7_expsum_rational_grh_five_fourths hGRH,
     fun ε hε => ExpsumArc.thm1_7_expsum_major_arc_grh hGRH ε hε,
     fun ε hε => ExpsumArc.thm1_7_expsum_major_arc_grh_seven_200 hGRH ε hε⟩
