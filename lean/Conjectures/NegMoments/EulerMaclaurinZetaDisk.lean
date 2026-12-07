import Mathlib

namespace Conjectures.NegMoments

open Finset Filter Set MeasureTheory Complex Asymptotics
open scoped BigOperators Topology

-- Mellin representation adapted from LeventFixedAGrhProgression.
private noncomputable def fracPart (t : ℝ) : ℂ := ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)

private theorem measurable_fracPart : Measurable fracPart := by
  unfold fracPart
  fun_prop

private theorem frac_norm {t : ℝ} (ht : 0 ≤ t) : ‖fracPart t‖ ≤ 1 := by
  rw [fracPart, Complex.norm_of_nonneg (Nat.zero_le_self_sub_floor ht)]
  exact (Nat.self_sub_floor_lt_one t).le

private noncomputable def fracMellinFun := (Set.Ioi (1 : ℝ)).indicator fracPart

private theorem mellin_frac_eq (s : ℂ) :
    mellin fracMellinFun (-s) = ∫ t in Set.Ioi (1 : ℝ), fracPart t * (t : ℂ) ^ (-(s + 1)) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fracMellinFun t) =
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => fracPart t * (t : ℂ) ^ (-(s+1))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;>
      simp [fracMellinFun, Set.indicator, ht, smul_eq_mul, show -s-1 = -(s+1) by ring, mul_comm]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]

private theorem frac_kernel_bound (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖fracPart t * (t : ℂ) ^ (-(s+1))‖ ≤ t ^ (-(s.re+1)) := by
  have ht' := zero_lt_one.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht'.le _) (frac_norm ht'.le)

private theorem frac_kernel_integrable (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => fracPart t * (t : ℂ) ^ (-(s+1))) (Set.Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (show -(s.re+1) < -1 by linarith) zero_lt_one).mono'
  · exact (measurable_fracPart.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact frac_kernel_bound s ht

private theorem zeta_mellin_right (s : ℂ) (hs : 1 < s.re) :
    riemannZeta₁ s = s - (s - 1) * s * mellin fracMellinFun (-s) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have h0 : 0 < s.re := zero_lt_one.trans hs
  have hZ : riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s+1)) := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one
      hs (LSeriesSummable_one_iff.mpr hs)]
    · simp [Nat.card_Icc]
    · apply Asymptotics.IsBigO.of_bound 1
      exact Eventually.of_forall (fun n => by simp [Nat.card_Icc])
  have he : (-s).re < -1 := by simpa using hs
  have hI := integral_Ioi_cpow_of_lt he zero_lt_one
  have hc : (s - 1) * (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s)) = 1 := by
    rw [hI, ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
    field_simp [sub_ne_zero.mpr hs1]
  have hsplit : (∫ t in Set.Ioi (1:ℝ), (⌊t⌋₊ : ℂ) * (t:ℂ)^(-(s+1))) =
      (∫ t : ℝ in Set.Ioi 1, (t:ℂ)^(-s)) - mellin fracMellinFun (-s) := by
    rw [mellin_frac_eq, ← integral_sub (integrableOn_Ioi_cpow_of_lt he zero_lt_one)
      (frac_kernel_integrable s h0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hp : (t:ℂ) ^ (-s) = (t:ℂ) * (t:ℂ) ^ (-(s+1)) := by
      conv_lhs => rw [show -s = 1 + (-(s+1)) by ring, cpow_add _ _ hz, cpow_one]
    dsimp only
    rw [hp, fracPart, ofReal_sub, ofReal_natCast]
    ring
  have hreg : riemannZeta₁ s = (s-1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
  rw [hreg, hZ, hsplit]
  linear_combination s * hc

/-- Euler's integral representation of the zeta function after removal of its
simple pole. The entire function on the left takes the value one at one. -/
private theorem zeta_pole_removed_eq_floor_integral (s : ℂ) (hs : 0 < s.re) :
    riemannZeta₁ s = s - (s - 1) * s * ∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have hbound (t : ℝ) : ‖fracMellinFun t‖ ≤ 1 := by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simpa only [fracMellinFun, Set.indicator_of_mem ht] using frac_norm (zero_lt_one.trans ht).le
    · simp [fracMellinFun, Set.indicator_of_notMem ht]
  have hloc : LocallyIntegrableOn fracMellinFun (Set.Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro K _ hK
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurable_fracPart.indicator measurableSet_Ioi).aestronglyMeasurable
      (Eventually.of_forall hbound)
  have htop : fracMellinFun =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall (fun t => by simpa using hbound t)
  have hbot (b : ℝ) : fracMellinFun =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsm] with t ht
    simp [fracMellinFun, not_lt.mpr ht.le]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (0:ℝ)) isOpen_Ioi
  have hd : AnalyticOnNhd ℂ (fun z : ℂ => z - (z - 1) * z * mellin fracMellinFun (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz)) (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul
      (hm.comp z differentiableAt_id.neg))).differentiableWithinAt
  have hZ := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho
  have hagree : riemannZeta₁ =ᶠ[𝓝 (2:ℂ)] fun z => z - (z-1)*z*mellin fracMellinFun (-z) := by
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with z hz
    exact zeta_mellin_right z hz
  have hh := hZ.eqOn_of_preconnected_of_eventuallyEq hd (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ U by change 0 < (2:ℂ).re; norm_num) hagree hs
  simpa only [mellin_frac_eq, fracPart] using hh

private noncomputable def kernel (x : ℝ) : ℝ :=
  ((Int.fract x)^2 - Int.fract x + 1/6) / 2

private theorem kernel_cont : Continuous kernel :=
  ContinuousOn.comp_fract'' (f := fun u : ℝ => (u^2-u+1/6)/2)
    (by fun_prop) (by norm_num)

private theorem kernel_bound (x : ℝ) : |kernel x| ≤ 1/12 := by
  have h := Int.fract_nonneg x
  have h' := (Int.fract_lt_one x).le
  apply abs_le.mpr
  unfold kernel
  constructor
  · nlinarith [sq_nonneg (Int.fract x - 1/2)]
  · nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

private theorem kernel_rightDeriv (x : ℝ) :
    HasDerivWithinAt kernel (Int.fract x - 1/2) (Ioi x) x := by
  have he : Int.fract =ᶠ[𝓝[≥] x] fun t : ℝ => t - (⌊x⌋ : ℝ) := by
    filter_upwards [tendsto_pure.mp (tendsto_floor_right_pure_floor x)] with t ht
    simp only [Int.fract, ht]
  have hd : HasDerivWithinAt Int.fract 1 (Ici x) x :=
    ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he (by simp)
  unfold kernel
  convert (((hd.pow 2).sub hd).add_const (1/6)).div_const 2 |>.mono (Ioi_subset_Ici_self) using 1; ring

private noncomputable def tail (s : ℂ) (x : ℝ) : ℂ :=
  (kernel x : ℂ) * (x : ℂ) ^ (-(s+1)-1)

private theorem tail_majorant (s : ℂ) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖tail s x‖ ≤ (1/12) * x ^ (-(s.re+1)-1) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [tail, norm_mul, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  simp only [sub_re, neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (kernel_bound x) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)

private theorem tail_integrable (s : ℂ) (hs : 0 < s.re) : IntegrableOn (tail s) (Ioi 1) := by
  apply ((integrableOn_Ioi_rpow_of_lt (show -(s.re+1)-1 < -1 by linarith) zero_lt_one).const_mul
    (1/12)).mono' _ (tail_majorant s)
  unfold tail
  exact ((continuous_ofReal.comp kernel_cont).measurable.mul (by fun_prop)).aestronglyMeasurable

private theorem frac_integral (s : ℂ) (hs : 0 < s.re) :
    (∫ x in Ioi (1:ℝ), fracPart x * (x:ℂ)^(-(s+1))) =
      (1/2 : ℂ) * s⁻¹ - 1/12 + (s+1) * ∫ x in Ioi (1:ℝ), tail s x := by
  let p := -(s+1)
  let w := fun x : ℝ => (x:ℂ)^p
  let D := fun x : ℝ => fracPart x * w x - (1/2 : ℂ) * w x - (s+1) * tail s x
  have hp : p.re < -1 := by change -(s.re + 1) < -1; linarith
  have hi : IntegrableOn w (Ioi 1) := integrableOn_Ioi_cpow_of_lt hp zero_lt_one
  have hf : IntegrableOn (fun x => fracPart x * w x) (Ioi 1) := frac_kernel_integrable s hs
  have ht := tail_integrable s hs
  have hD : IntegrableOn D (Ioi 1) := (hf.sub (hi.const_mul (1/2))).sub (ht.const_mul (s+1))
  have hft (n : ℕ) (hn : 1 ≤ n) : (∫ x in (1:ℝ)..n, D x) =
      (1/12 : ℂ) * (n:ℂ)^p - 1/12 := by
    have hc (x : ℝ) (hx : 0 < x) : ContinuousAt w x :=
      continuousAt_ofReal_cpow_const x p (Or.inr hx.ne')
    have hd (x : ℝ) (hx : 1 < x) : HasDerivWithinAt
        (fun t : ℝ => (kernel t : ℂ) * w t) (D x) (Ioi x) x := by
      have hxp := zero_lt_one.trans hx
      have hp0 : p ≠ 0 := by intro h; rw [h, zero_re] at hp; linarith
      have h := (kernel_rightDeriv x).ofReal_comp.mul
        (hasDerivAt_ofReal_cpow_const hxp.ne' hp0).hasDerivWithinAt
      convert h using 1
      dsimp [D, tail, fracPart, w, p]
      rw [natCast_floor_eq_intCast_floor hxp.le]
      simp only [Int.fract, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
      ring
    have hab : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      ((continuous_ofReal.comp kernel_cont).continuousOn.mul
        (fun x hx => (hc x (zero_lt_one.trans_le hx.1)).continuousWithinAt))
      (fun x hx => hd x hx.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (hD.mono_set (fun _ hx => hx.1)))
    convert h using 1
    simp [kernel, w, Int.fract_natCast]
    ring
  have hdec : Tendsto (fun n : ℕ => (n:ℂ)^p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -p.re)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, neg_neg, norm_natCast_cpow_of_pos hn]
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hD
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr := ((hdec.const_mul (1/12 : ℂ)).sub_const (1/12)).congr'
    ((eventually_ge_atTop 1).mono (fun n hn => (hft n hn).symm))
  have h := tendsto_nhds_unique hlim hr
  change (∫ x in Ioi (1:ℝ), (fracPart x * w x - (1/2:ℂ) * w x) - (s+1)*tail s x) = _ at h
  have hi₁ : IntegrableOn (fun x => fracPart x * w x - (1/2:ℂ) * w x) (Ioi 1) := hf.sub (hi.const_mul _)
  rw [integral_sub hi₁ (ht.const_mul (s+1)),
    integral_sub hf (hi.const_mul (1/2:ℂ)), integral_const_mul, integral_const_mul] at h
  have hw : (∫ x in Ioi (1:ℝ), w x) = s⁻¹ := by
    rw [show (∫ x in Ioi (1:ℝ), w x) = _ from integral_Ioi_cpow_of_lt hp zero_lt_one]
    simp [p, neg_add_rev, one_div]
  rw [hw] at h
  change (∫ x in Ioi (1:ℝ), fracPart x * w x) = _
  linear_combination h

private theorem tail_norm (s : ℂ) (hs : 0 < s.re) :
    ‖∫ x in Ioi (1:ℝ), tail s x‖ ≤ 1 / (12 * (s.re + 1)) := by
  have hlt : -(s.re+1)-1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul (1/12)) (tail_majorant s)).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow]
  have hn : s.re + 1 ≠ 0 := by linarith
  rw [sub_add_cancel, div_neg_eq_neg_div, neg_div, neg_neg]
  field_simp [hn]

theorem EulerMaclaurinZetaDisk :
    ∀ s : ℂ, ‖s - 1‖ ≤ (3 / 4 : ℝ) → s ≠ 1 → ‖riemannZeta s - (s - 1)⁻¹‖ ≤ 1 / 2 + ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1)) := by
  intro s hd hs1
  have hr := abs_le.mp (Complex.abs_re_le_norm (s-1))
  simp only [sub_re, one_re] at hr
  have hs : 0 < s.re := by linarith [hr.1]
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have he := zeta_pole_removed_eq_floor_integral s hs
  change riemannZeta₁ s = s - (s-1)*s* (∫ x in Ioi (1:ℝ), fracPart x * (x:ℂ)^(-(s+1))) at he
  rw [frac_integral s hs] at he
  have hz : riemannZeta s - (s-1)⁻¹ =
      1/2 + s/12 - s*(s+1)*(∫ x in Ioi (1:ℝ), tail s x) := by
    rw [riemannZeta_eq_inv_sub_mul hs1, he]
    field_simp [sub_ne_zero.mpr hs1, h0]
    ring
  rw [hz]
  calc
    _ ≤ ‖(1/2 : ℂ) + s/12‖ + ‖s*(s+1)*(∫ x in Ioi (1:ℝ), tail s x)‖ := norm_sub_le ..
    _ ≤ (‖(1/2 : ℂ)‖ + ‖s/12‖) + ‖s*(s+1)‖ * (1 / (12*(s.re+1))) := by
      rw [norm_mul]
      exact add_le_add (norm_add_le ..) (mul_le_mul_of_nonneg_left (tail_norm s hs) (norm_nonneg _))
    _ = _ := by norm_num [norm_div, div_eq_mul_inv]

end Conjectures.NegMoments
