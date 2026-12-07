import MertensRH.EndToEndClosures
import MertensRH.ArithmeticCoefficients
import Mathlib.NumberTheory.LSeries.SumCoeff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: nap. Abel summation at the reciprocal weight in Theorem 1.3. -/

open Finset Filter MeasureTheory Set
open scoped Topology

namespace ReciprocalSums

noncomputable def envelope (C K x : ℝ) : ℝ :=
  K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))

noncomputable def partialSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

-- Beyond x, the logarithmic weight can be bounded by its value at x times (t/x)^(1/4).
theorem envelope_growth {C K x t : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hx : Real.exp 2 ≤ x) (ht : x ≤ t) :
    envelope C K t ≤
      (envelope C K x * Real.exp ((C / Real.log 2) ^ 2) * x ^ (-(3 / 4 : ℝ))) *
        t ^ (3 / 4 : ℝ) := by
  have hx₀ := (Real.exp_pos 2).trans_le hx
  have ht₀ := hx₀.trans_le ht
  have hxlog : 2 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 2) hx
  have hlogs : Real.log x ≤ Real.log t := Real.log_le_log hx₀ ht
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxx : Real.log 2 ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hxlog
  have hxt : Real.log (Real.log x) ≤ Real.log (Real.log t) :=
    Real.log_le_log (by linarith) hlogs
  let d := Real.log t - Real.log x
  have hd : 0 ≤ d := sub_nonneg.mpr hlogs
  have hs : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log x) + Real.sqrt d := by
    have h1 := Real.sq_sqrt (show 0 ≤ Real.log x by linarith)
    have h2 := Real.sq_sqrt hd
    have h3 := Real.sq_sqrt (show 0 ≤ Real.log t by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (Real.log x)) (Real.sqrt_nonneg d),
      Real.sqrt_nonneg (Real.log t), Real.sqrt_nonneg (Real.log x), Real.sqrt_nonneg d]
  have he :
      C * Real.sqrt (Real.log t) / Real.log (Real.log t) ≤
        C * Real.sqrt (Real.log x) / Real.log (Real.log x) + ((C / Real.log 2) ^ 2 + d / 4) := by
    calc
      _ ≤ C * (Real.sqrt (Real.log x) + Real.sqrt d) / Real.log (Real.log t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
          (htwo.trans_le (hxx.trans hxt)).le
      _ ≤ _ := by
        rw [mul_add, add_div]
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by positivity) (htwo.trans_le hxx) hxt
        · have hh : C * Real.sqrt d / Real.log (Real.log t) ≤ C * Real.sqrt d / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) htwo (hxx.trans hxt)
          apply hh.trans
          rw [mul_comm C, mul_div_assoc]
          nlinarith [sq_nonneg (Real.sqrt d / 2 - C / Real.log 2), Real.sq_sqrt hd]
  have hexp : Real.exp (d / 4) = t ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
    dsimp only [d]
    rw [sub_div, Real.exp_sub, Real.rpow_def_of_pos ht₀, Real.rpow_def_of_pos hx₀]
    rw [show Real.log x * (-(1 / 4 : ℝ)) = -(Real.log x / 4) by ring, Real.exp_neg]
    rw [show Real.log t / 4 = Real.log t * (1 / 4 : ℝ) by ring, div_eq_mul_inv]
  calc
    envelope C K t ≤ K * Real.sqrt t * Real.exp
        (C * Real.sqrt (Real.log x) / Real.log (Real.log x) +
          ((C / Real.log 2) ^ 2 + d / 4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by
      rw [envelope, Real.exp_add, Real.exp_add, hexp, Real.sqrt_eq_rpow t, Real.sqrt_eq_rpow x]
      rw [show (-(3 / 4 : ℝ)) = -(1 / 4) + -(1 / 2) by norm_num, Real.rpow_add hx₀,
        show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add ht₀]
      have hc : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hx₀, add_neg_cancel, Real.rpow_zero]
      linear_combination
        -(K * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) *
          Real.exp ((C / Real.log 2) ^ 2) * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) *
          x ^ (-(1 / 4 : ℝ))) * hc

theorem kernel_integrable {a : ℕ → ℂ} {D : ℝ}
    (hD : ∀ t ≥ 1, ‖partialSum a t‖ ≤ D * t ^ (3 / 4 : ℝ))
    {σ : ℝ} (hσ : 1 ≤ σ) :
    IntegrableOn (fun t : ℝ ↦ partialSum a t * (t : ℂ) ^ (-((σ : ℂ) + 1))) (Ioi 1) := by
  have hl : LocallyIntegrableOn
      (fun t : ℝ ↦ partialSum a t * (t : ℂ) ^ (-((σ : ℂ) + 1))) (Ici 1) := by
    simp_rw [mul_comm (partialSum a _), partialSum]
    refine locallyIntegrableOn_mul_sum_Icc a zero_le_one
      (ContinuousOn.locallyIntegrableOn (fun t ht ↦ ?_) measurableSet_Ici)
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  apply Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
  refine hl.integrableOn_of_isBigO_atTop (g := fun t ↦ t ^ (-(5 / 4 : ℝ))) ?_
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))
  refine Asymptotics.isBigO_iff.mpr ⟨D, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht₀ := zero_lt_one.trans_le ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  calc
    _ ≤ D * t ^ (3 / 4 : ℝ) * t ^ (-(σ + 1)) :=
      mul_le_mul_of_nonneg_right (hD t ht) (Real.rpow_nonneg ht₀.le _)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_add ht₀]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD t ht))
        (Real.rpow_pos_of_pos ht₀ _)

theorem integral_at_one_eq_zero {a : ℕ → ℂ} {D : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hD : ∀ t ≥ 1, ‖partialSum a t‖ ≤ D * t ^ (3 / 4 : ℝ))
    (hzero : Tendsto (fun σ : ℝ ↦ LSeries a σ) (𝓝[>] 1) (𝓝 0)) :
    (∫ t in Ioi (1 : ℝ), partialSum a t * (t : ℂ) ^ (-((1 : ℂ) + 1))) = 0 := by
  let F (σ t : ℝ) := partialSum a t * (t : ℂ) ^ (-((σ : ℂ) + 1))
  have hlim : Tendsto (fun σ : ℝ ↦ ∫ t in Ioi (1 : ℝ), F σ t)
      (𝓝[>] 1) (𝓝 (∫ t in Ioi (1 : ℝ), F 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F 1 t‖) ?_ ?_
      (kernel_integrable hD le_rfl).norm ?_
    · filter_upwards [eventually_mem_nhdsWithin] with σ hσ
      exact (kernel_integrable hD (le_of_lt hσ)).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
        Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht.le (by have : 1 < σ := hσ; linarith)) (norm_nonneg _)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      have ht₀ : 0 < t := zero_lt_one.trans ht
      have hc : Continuous (fun σ : ℝ ↦ F σ t) :=
        continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast ht₀.ne')))
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop]
      fun n ↦ (n : ℝ) ^ (3 / 4 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa [partialSum, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      using hD n (by exact_mod_cast hn)
  have hz : Tendsto (fun σ : ℝ ↦ (σ : ℂ) * ∫ t in Ioi (1 : ℝ), F σ t)
      (𝓝[>] 1) (𝓝 0) := by
    refine hzero.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
    have hs : 1 < (σ : ℂ).re := hσ
    exact LSeries_eq_mul_integral a (by norm_num) (by linarith)
      (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ha n) hs) hO
  have hcoe : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [F] using tendsto_nhds_unique (hcoe.mul hlim) hz

theorem reciprocal_transfer {a : ℕ → ℂ} {C K x₀ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hx₀ : Real.exp 2 ≤ x₀)
    (ha0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hS : ∀ x ≥ x₀, ‖partialSum a x‖ ≤ envelope C K x)
    (hzero : Tendsto (fun σ : ℝ ↦ LSeries a σ) (𝓝[>] 1) (𝓝 0)) {x : ℝ} (hx : x₀ ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ)‖ ≤
      5 * Real.exp ((C / Real.log 2) ^ 2) * K * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
  have hx₁ : 1 ≤ x := (show 1 ≤ Real.exp 2 by norm_num).trans (hx₀.trans hx)
  have hx₀₁ : 1 ≤ x₀ := (show 1 ≤ Real.exp 2 by norm_num).trans hx₀
  have hxpos := zero_lt_one.trans_le hx₁
  let D := envelope C K x₀ * Real.exp ((C / Real.log 2) ^ 2) * x₀ ^ (-(3 / 4 : ℝ))
  have hD : ∀ t ≥ 1, ‖partialSum a t‖ ≤ max x₀ D * t ^ (3 / 4 : ℝ) := by
    intro t ht
    by_cases h : x₀ ≤ t
    · exact ((hS t h).trans (envelope_growth hC hK hx₀ h)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
    · have hsum : ‖partialSum a t‖ ≤ t := by
        calc
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖a n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ ha n
          _ = (⌊t⌋₊ : ℝ) := by simp [Nat.card_Icc]
          _ ≤ t := Nat.floor_le (by linarith)
      refine hsum.trans ((le_of_not_ge h).trans ((le_max_left x₀ D).trans ?_))
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow ht (by norm_num : 0 ≤ (3 / 4 : ℝ)))
        (zero_le_one.trans (hx₀₁.trans (le_max_left _ _)))
  let G (t : ℝ) := partialSum a t * ((t : ℂ) ^ (-((1 : ℂ) + 1)))
  have hG : IntegrableOn G (Ioi 1) := kernel_integrable hD le_rfl
  have hcancel : (∫ t in Ioc (1 : ℝ) x, G t) = -(∫ t in Ioi x, G t) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG.mono_set fun _ ht ↦ ht.1) (hG.mono_set (Ioi_subset_Ioi hx₁)), Ioc_union_Ioi_eq_Ioi hx₁]
    exact integral_at_one_eq_zero ha hD hzero
  have habel : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n : ℂ)) =
      partialSum a x / (x : ℂ) + ∫ t in Ioc (1 : ℝ) x, G t := by
    let f (t : ℝ) : ℂ := (t : ℂ) ^ (-(1 : ℂ))
    have hf (t : ℝ) (ht : 1 ≤ t) : DifferentiableAt ℝ f t :=
      differentiableAt_id.ofReal_cpow_const _ (zero_lt_one.trans_le ht).ne'
    have hd (t : ℝ) (ht : 1 ≤ t) : deriv f t = -((t : ℂ) ^ (-((1 : ℂ) + 1))) := by
      dsimp only [f]
      rw [Complex.deriv_ofReal_cpow_const _ (zero_lt_one.trans_le ht).ne',
        show -(1 : ℂ) - 1 = -(1 + 1) by ring, neg_one_mul]
    have hi : IntegrableOn (deriv f) (Icc (1 : ℝ) x) := by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc (f := fun t : ℝ ↦
        -((t : ℂ) ^ (-((1 : ℂ) + 1)))) (fun t ht ↦ ?_)).congr_fun
          (fun t ht ↦ (hd t ht.1).symm) measurableSet_Icc
      exact (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (zero_lt_one.trans_le ht.1).ne')).neg.continuousWithinAt
    have h := sum_mul_eq_sub_integral_mul₀ (f := f) a ha0 x (fun t ht ↦ hf t ht.1) hi
    have he : (∫ t in Ioc (1 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k) =
        -(∫ t in Ioc (1 : ℝ) x, G t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hd t ht.1.le, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊),
        Finset.sum_insert (by simp), ha0, zero_add]
      simp [G, partialSum, mul_comm]
    rw [he, sub_neg_eq_add, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), ha0, mul_zero, zero_add,
      zero_add] at h
    simpa [f, partialSum, Complex.cpow_neg, div_eq_mul_inv, mul_comm] using h
  let E := envelope C K x * Real.exp ((C / Real.log 2) ^ 2) * x ^ (-(3 / 4 : ℝ))
  have htBound : ‖∫ t in Ioi x, G t‖ ≤ E * (4 * x ^ (-(1 / 4 : ℝ))) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(5 / 4 : ℝ)) (by norm_num) hxpos).const_mul E
    apply (norm_integral_le_of_norm_le hi ?_).trans
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxpos]
      ring_nf
      rfl
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      have htpos : 0 < t := hxpos.trans ht
      dsimp only [G]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      calc
        _ ≤ E * t ^ (3 / 4 : ℝ) * t ^ (-(1 + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right ((hS t (hx.trans ht.le)).trans
            (envelope_growth hC hK (hx₀.trans hx) ht.le)) (Real.rpow_nonneg htpos.le _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add htpos]; norm_num
  have hExp : 1 ≤ Real.exp ((C / Real.log 2) ^ 2) :=
    Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hpoint : ‖partialSum a x / (x : ℂ)‖ ≤ envelope C K x / x := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le]
    exact div_le_div_of_nonneg_right (hS x hx) hxpos.le
  rw [habel, hcancel, ← sub_eq_add_neg]
  refine ((norm_sub_le _ _).trans (add_le_add hpoint htBound)).trans ?_
  have hpow : x ^ (-(3 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_add hxpos, show -(3 / 4 : ℝ) + -(1 / 4) = -1 by norm_num, Real.rpow_neg_one]
  have hscale : envelope C K x / x =
        K * x ^ (-(1 / 2 : ℝ)) * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
      unfold envelope
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, Real.sqrt_eq_rpow]
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 + (-1) by norm_num, Real.rpow_add hxpos]
      ring
  calc
      _ = (1 + 4 * Real.exp ((C / Real.log 2) ^ 2)) * (envelope C K x / x) := by
        dsimp only [E]
        rw [div_eq_mul_inv]
        linear_combination (4 * envelope C K x * Real.exp ((C / Real.log 2) ^ 2)) * hpow
      _ ≤ _ := by
        rw [hscale]
        calc
          _ ≤ (5 * Real.exp ((C / Real.log 2) ^ 2)) *
              (K * x ^ (-(1 / 2 : ℝ)) *
                Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring

theorem zeta_inverse_limit :
    Tendsto (fun σ : ℝ ↦ (riemannZeta (σ : ℂ))⁻¹) (𝓝[>] 1) (𝓝 0) := by
  have hc : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun s : ℂ ↦ (s - 1) * (riemannZeta₁ s)⁻¹) (𝓝 1) (𝓝 0) := by
    have hh : ContinuousAt (fun s : ℂ ↦ (riemannZeta₁ s)⁻¹) 1 :=
      differentiable_riemannZeta₁.continuous.continuousAt.inv₀ (by simp [riemannZeta₁_one])
    have hs : ContinuousAt (fun s : ℂ ↦ s - 1) 1 := by fun_prop
    simpa using hs.tendsto.mul hh.tendsto
  refine (h.comp hc).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
  exact (inv_riemannZeta_eq_sub_mul_of_ne_one
    (Complex.ofReal_ne_one.mpr (ne_of_gt hσ))).symm

end ReciprocalSums

namespace MertensRH
open ReciprocalSums

/-- The reciprocal-weighted Möbius and Liouville bounds of Theorem 1.3 under RH. -/
theorem thm1_3_reciprocal_mertens_liouville_rh (hRH : RiemannHypothesis) :
    ∃ C K x₀ : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        let rhs := K * x ^ (-(1 / 2 : ℝ)) *
          Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)| ≤ rhs ∧
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ)| ≤ rhs := by
  obtain ⟨C, K, x₀, hC, hK, hx₀, h⟩ := thm1_3_mertens_liouville_rh hRH
  let μ (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  let liouvilleCoeff (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have h1 : Tendsto (fun σ : ℝ ↦ LSeries μ σ) (𝓝[>] 1) (𝓝 0) := by
    refine zeta_inverse_limit.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
    have hs : 1 < (σ : ℂ).re := hσ
    simpa only [μ, hχ, one_mul, DirichletCharacter.LFunction_modOne_eq] using
      (Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.moebius_twisted_LSeries
      (1 : DirichletCharacter ℂ 1) hs).symm
  have h2 : Tendsto (fun σ : ℝ ↦ LSeries liouvilleCoeff σ) (𝓝[>] 1) (𝓝 0) := by
    have hc : Tendsto (fun σ : ℝ ↦ riemannZeta (2 * (σ : ℂ))) (𝓝[>] 1)
        (𝓝 (riemannZeta 2)) := by
      have hf : ContinuousAt (fun σ : ℝ ↦ 2 * (σ : ℂ)) 1 := by fun_prop
      have hz : ContinuousAt riemannZeta (2 : ℂ) :=
        (differentiableAt_riemannZeta (by norm_num)).continuousAt
      have hcomp := hz.comp_of_eq hf (by norm_num)
      simpa [Function.comp_def] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    refine (show Tendsto (fun σ : ℝ ↦ riemannZeta (2 * (σ : ℂ)) *
      (riemannZeta (σ : ℂ))⁻¹) (𝓝[>] 1) (𝓝 0) by simpa using hc.mul zeta_inverse_limit).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
    have hs : 1 < (σ : ℂ).re := hσ
    simpa only [liouvilleCoeff, hχ, one_mul, DirichletCharacter.LFunction_modOne_eq, div_eq_mul_inv] using
      (Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.liouville_twisted_LSeries
        (1 : DirichletCharacter ℂ 1) hs).symm
  refine ⟨C, 5 * Real.exp ((C / Real.log 2) ^ 2) * K, x₀, hC, by positivity, hx₀,
    fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hμ := reciprocal_transfer hC hK hx₀ (a := μ) (by simp [μ])
      (fun n ↦ by simpa [μ, ← Complex.ofReal_intCast] using
        (show |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 by exact_mod_cast
          (ArithmeticFunction.abs_moebius_le_one (n := n))))
      (fun t ht ↦ by simpa [partialSum, μ, ← Complex.ofReal_intCast, ← Complex.ofReal_sum,
        Complex.norm_real, mertens, summatory, envelope] using (h t ht).1) h1 hx
    simpa [μ, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, Complex.norm_real] using hμ
  · have hLiouville := reciprocal_transfer hC hK hx₀ (a := liouvilleCoeff) (by simp [liouvilleCoeff])
      (fun n ↦ by
        by_cases hn : n = 0
        · simp [liouvilleCoeff, hn]
        · simp [liouvilleCoeff, ArithmeticFunction.liouville_apply hn, norm_pow])
      (fun t ht ↦ by simpa [partialSum, liouvilleCoeff, ← Complex.ofReal_intCast, ← Complex.ofReal_sum,
        Complex.norm_real, liouvilleSum, summatory, envelope] using (h t ht).2) h2 hx
    simpa [liouvilleCoeff, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, Complex.norm_real] using hLiouville

end MertensRH
