import Mathlib
import Conjectures.NegMoments.RationalArcTwistedWeight
import Conjectures.NegMoments.ImprimitiveGaussGcdSplit
import Conjectures.NegMoments.OscillatoryMellinKernelDecay
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.SingleModulusHybridMoment
import Conjectures.NegMoments.ZetaSingleLineMoment
import Conjectures.NegMoments.ApAllModuliGrhClosure

/-! ### Section 1: Concrete Smooth Bump, Oscillatory Mellin Kernel, Inversion, and Contour Shift -/

namespace ExpsumKernel

open MeasureTheory Complex Real Set Filter Finset MellinBounds
open scoped Topology FourierTransform Pointwise

/-- Concrete `C^2` nonnegative bump on `(0, 1)` with unit integral: `140 u^3 (1 - u)^3`. -/
noncomputable def f0 (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then 140 * u ^ 3 * (1 - u) ^ 3 else 0

private noncomputable def f0Poly (u : ℝ) : ℝ := 140 * u ^ 3 * (1 - u) ^ 3
private noncomputable def f0Deriv1 (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then 420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u) else 0
private noncomputable def f0Deriv2 (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then 840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2) else 0

lemma f0_nonneg (u : ℝ) : 0 ≤ f0 u := by
  unfold f0
  split_ifs with h
  · have h1 : 0 ≤ u := h.1.le
    have h2 : 0 ≤ 1 - u := by linarith [h.2]
    positivity
  · exact le_rfl

lemma f0_support (u : ℝ) (hu : u ≤ 0 ∨ 1 ≤ u) : f0 u = 0 := by
  unfold f0
  have hn : ¬ (0 < u ∧ u < 1) := by
    rintro ⟨h1, h2⟩
    rcases hu with h | h <;> linarith
  simp only [hn, ite_false]

lemma f0_integral : ∫ u in Icc (0 : ℝ) 1, f0 u = 1 := by
  have hIoc : ∫ u in Icc (0 : ℝ) 1, f0 u = ∫ u in (0 : ℝ)..1, f0 u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIoc]
  have hcongr : ∫ u in (0 : ℝ)..1, f0 u = ∫ u in (0 : ℝ)..1, f0Poly u := by
    apply intervalIntegral.integral_congr_ae
    have hne0 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne0, hne1] with u hu0 hu1 hu_mem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu_mem
    have h0 : 0 < u := hu_mem.1
    have h1 : u < 1 := lt_of_le_of_ne hu_mem.2 hu1
    simp only [f0, f0Poly, h0, h1, and_self, ite_true]
  rw [hcongr]
  -- Antiderivative of 140 * u^3 * (1 - u)^3 = 140 * (u^3 - 3 u^4 + 3 u^5 - u^6)
  let F : ℝ → ℝ := fun u => 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f0Poly u) u := by
    intro u _
    have h1 : HasDerivAt F (140 * u ^ 3 - 420 * u ^ 4 + 420 * u ^ 5 - 140 * u ^ 6) u := by
      dsimp only [F]
      have d1 := ((hasDerivAt_pow 4 u).const_mul (35 : ℝ))
      have d2 := ((hasDerivAt_pow 5 u).const_mul (84 : ℝ))
      have d3 := ((hasDerivAt_pow 6 u).const_mul (70 : ℝ))
      have d4 := ((hasDerivAt_pow 7 u).const_mul (20 : ℝ))
      convert ((d1.sub d2).add d3).sub d4 using 1
      ring
    convert h1 using 1
    unfold f0Poly; ring
  have hint : IntervalIntegrable f0Poly volume 0 1 :=
    (show Continuous f0Poly by unfold f0Poly; fun_prop).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

private lemma hasDerivAt_f0 (u : ℝ) : HasDerivAt f0 (f0Deriv1 u) u := by
  by_cases h01 : 0 < u ∧ u < 1
  · have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
    have hev : f0 =ᶠ[𝓝 u] f0Poly := by
      filter_upwards [hopen.mem_nhds h01] with x hx
      simp only [f0, f0Poly, hx.1, hx.2, and_self, ite_true]
    have hd : HasDerivAt f0Poly (420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u)) u := by
      unfold f0Poly
      have d1 := ((hasDerivAt_pow 3 u).const_mul (140 : ℝ))
      have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        convert hsub.pow 3 using 1
      convert d1.mul d2 using 1
      ring
    simpa only [f0Deriv1, h01.1, h01.2, and_self, ite_true] using hd.congr_of_eventuallyEq hev
  · simp only [f0Deriv1, h01, ite_false]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hfz : f0 u = 0 := by simp only [f0, h01, ite_false]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (f0 (u + t) - f0 u)‖ ≤ 140 * |t| ^ 2 := by
      intro t ht
      rw [hfz, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hmem : 0 < u + t ∧ u + t < 1
      · simp only [f0, hmem.1, hmem.2, and_self, ite_true]
        have hu_out : u ≤ 0 ∨ 1 ≤ u := by
          by_contra h
          exact h01 ⟨by linarith [not_or.mp h |>.1], by linarith [not_or.mp h |>.2]⟩
        have hpos : 0 ≤ 140 * (u + t) ^ 3 * (1 - (u + t)) ^ 3 := by
          have h1 : 0 ≤ u + t := hmem.1.le
          have h2 : 0 ≤ 1 - (u + t) := by linarith [hmem.2]
          positivity
        rw [abs_of_nonneg hpos]
        have hnn1 : 0 ≤ (u + t) ^ 3 := pow_nonneg hmem.1.le 3
        have hnn2 : 0 ≤ (1 - (u + t)) ^ 3 := pow_nonneg (by linarith [hmem.2]) 3
        rcases hu_out with hu0 | hu1
        · have hut : u + t ≤ |t| := by linarith [le_abs_self t]
          have h1m : 1 - (u + t) ≤ 1 := by linarith [hmem.1]
          have hcube1 : (u + t) ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ hmem.1.le hut 3
          have hcube2 : (1 - (u + t)) ^ 3 ≤ 1 := by
            have := pow_le_pow_left₀ (by linarith [hmem.2]) h1m 3; simpa using this
          have hprod : 140 * (u + t) ^ 3 * (1 - (u + t)) ^ 3 ≤ 140 * |t| ^ 3 := by
            nlinarith [hnn1, hnn2, hcube1, hcube2]
          have h1 := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (abs_nonneg t))
          refine h1.trans_eq ?_
          field_simp [abs_ne_zero.mpr ht]
        · have h1m : 1 - (u + t) ≤ |t| := by linarith [neg_le_abs t]
          have hut : u + t ≤ 1 := hmem.2.le
          have hcube1 : (u + t) ^ 3 ≤ 1 := by
            have := pow_le_pow_left₀ hmem.1.le hut 3; simpa using this
          have hcube2 : (1 - (u + t)) ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ (by linarith [hmem.2]) h1m 3
          have hprod : 140 * (u + t) ^ 3 * (1 - (u + t)) ^ 3 ≤ 140 * |t| ^ 3 := by
            nlinarith [hnn1, hnn2, hcube1, hcube2]
          have h1 := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (abs_nonneg t))
          refine h1.trans_eq ?_
          field_simp [abs_ne_zero.mpr ht]
      · simp only [f0, hmem, ite_false, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun t : ℝ => 140 * |t| ^ 2) (𝓝[≠] 0) (𝓝 (140 * |(0 : ℝ)| ^ 2)) :=
        ((continuous_const.mul (continuous_abs.pow 2)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [abs_zero, zero_pow two_ne_zero, mul_zero] using h0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht

private lemma hasDerivAt_f0Deriv1 (u : ℝ) : HasDerivAt f0Deriv1 (f0Deriv2 u) u := by
  by_cases h01 : 0 < u ∧ u < 1
  · have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
    have hev : f0Deriv1 =ᶠ[𝓝 u] (fun x => 420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)) := by
      filter_upwards [hopen.mem_nhds h01] with x hx
      simp only [f0Deriv1, hx.1, hx.2, and_self, ite_true]
    have hd : HasDerivAt (fun x : ℝ => 420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x))
        (840 * u * (1 - u) * (1 - 5 * u + 5 * u ^ 2)) u := by
      have d1 : HasDerivAt (fun x : ℝ => 420 * x ^ 2) (840 * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (420 : ℝ)) using 1; ring
      have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - u)) u := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        convert hsub.pow 2 using 1; ring
      have d3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
        have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hsub : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
          simpa using hmul.const_sub (1 : ℝ)
        exact hsub
      convert (d1.mul d2).mul d3 using 1
      dsimp only [Pi.mul_apply]
      ring
    simpa only [f0Deriv2, h01.1, h01.2, and_self, ite_true] using hd.congr_of_eventuallyEq hev
  · simp only [f0Deriv2, h01, ite_false]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hfz : f0Deriv1 u = 0 := by simp only [f0Deriv1, h01, ite_false]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (f0Deriv1 (u + t) - f0Deriv1 u)‖ ≤ 420 * |t| := by
      intro t ht
      rw [hfz, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hmem : 0 < u + t ∧ u + t < 1
      · simp only [f0Deriv1, hmem.1, hmem.2, and_self, ite_true]
        have hu_out : u ≤ 0 ∨ 1 ≤ u := by
          by_contra h
          exact h01 ⟨by linarith [not_or.mp h |>.1], by linarith [not_or.mp h |>.2]⟩
        have h12 : |1 - 2 * (u + t)| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        have habs_eq : |420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 * (1 - 2 * (u + t))| =
            420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 * |1 - 2 * (u + t)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        rw [habs_eq]
        have hdrop : 420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 * |1 - 2 * (u + t)| ≤
            420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2)
          simpa using this
        rcases hu_out with hu0 | hu1
        · have hut : u + t ≤ |t| := by linarith [le_abs_self t]
          have h1m : 1 - (u + t) ≤ 1 := by linarith [hmem.1]
          have hsq1 : (u + t) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hmem.1.le hut 2
          have hsq2 : (1 - (u + t)) ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (by linarith [hmem.2]) h1m 2; simpa using this
          have hprod : 420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 ≤ 420 * |t| ^ 2 := by nlinarith
          have h1 := mul_le_mul_of_nonneg_left (hdrop.trans hprod) (inv_nonneg.mpr (abs_nonneg t))
          refine h1.trans_eq ?_
          field_simp [abs_ne_zero.mpr ht]
        · have h1m : 1 - (u + t) ≤ |t| := by linarith [neg_le_abs t]
          have hut : u + t ≤ 1 := hmem.2.le
          have hsq1 : (u + t) ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ hmem.1.le hut 2; simpa using this
          have hsq2 : (1 - (u + t)) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith [hmem.2]) h1m 2
          have hprod : 420 * (u + t) ^ 2 * (1 - (u + t)) ^ 2 ≤ 420 * |t| ^ 2 := by nlinarith
          have h1 := mul_le_mul_of_nonneg_left (hdrop.trans hprod) (inv_nonneg.mpr (abs_nonneg t))
          refine h1.trans_eq ?_
          field_simp [abs_ne_zero.mpr ht]
      · simp only [f0Deriv1, hmem, ite_false, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun t : ℝ => 420 * |t|) (𝓝[≠] 0) (𝓝 (420 * |(0 : ℝ)|)) :=
        ((continuous_const.mul continuous_abs).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht

private lemma continuous_f0Deriv2 : Continuous f0Deriv2 := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h01 : 0 < u ∧ u < 1
  · have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
    have hev : f0Deriv2 =ᶠ[𝓝 u] (fun x => 840 * x * (1 - x) * (1 - 5 * x + 5 * x ^ 2)) := by
      filter_upwards [hopen.mem_nhds h01] with x hx
      simp only [f0Deriv2, hx.1, hx.2, and_self, ite_true]
    exact ((show Continuous (fun x : ℝ => 840 * x * (1 - x) * (1 - 5 * x + 5 * x ^ 2)) by fun_prop).continuousAt).congr hev.symm
  · have hfz : f0Deriv2 u = 0 := by simp only [f0Deriv2, h01, ite_false]
    rw [ContinuousAt, hfz]
    have hbound : ∀ x : ℝ, ‖f0Deriv2 x‖ ≤ 8400 * |x - u| := by
      intro x
      rw [Real.norm_eq_abs]
      by_cases hmem : 0 < x ∧ x < 1
      · simp only [f0Deriv2, hmem.1, hmem.2, and_self, ite_true]
        have hu_out : u ≤ 0 ∨ 1 ≤ u := by
          by_contra h
          exact h01 ⟨by linarith [not_or.mp h |>.1], by linarith [not_or.mp h |>.2]⟩
        have hq : |1 - 5 * x + 5 * x ^ 2| ≤ 10 := by
          have hx1 : x ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
          exact abs_le.mpr ⟨by nlinarith [hmem.1, hmem.2], by nlinarith [hmem.1, hmem.2]⟩
        have habs_eq : |840 * x * (1 - x) * (1 - 5 * x + 5 * x ^ 2)| =
            840 * x * (1 - x) * |1 - 5 * x + 5 * x ^ 2| := by
          have hnn : 0 ≤ 840 * x * (1 - x) := by
            have hx0 : 0 ≤ x := hmem.1.le
            have h1x : 0 ≤ 1 - x := by linarith [hmem.2]
            positivity
          rw [abs_mul, abs_of_nonneg hnn]
        rw [habs_eq]
        have hdrop : 840 * x * (1 - x) * |1 - 5 * x + 5 * x ^ 2| ≤ 8400 * (x * (1 - x)) := by
          have hnn : 0 ≤ 840 * x * (1 - x) := by
            have hx0 : 0 ≤ x := hmem.1.le
            have h1x : 0 ≤ 1 - x := by linarith [hmem.2]
            positivity
          have := mul_le_mul_of_nonneg_left hq hnn
          linarith
        refine hdrop.trans ?_
        rcases hu_out with hu0 | hu1
        · have hxle : x ≤ |x - u| := by linarith [le_abs_self (x - u)]
          have h1m : 1 - x ≤ 1 := by linarith [hmem.1]
          nlinarith [hmem.1, hmem.2]
        · have h1m : 1 - x ≤ |x - u| := by linarith [neg_le_abs (x - u)]
          have hx1 : x ≤ 1 := hmem.2.le
          nlinarith [hmem.1, hmem.2]
      · simp only [f0Deriv2, hmem, ite_false, abs_zero]
        positivity
    refine squeeze_zero_norm hbound ?_
    have h0 : Tendsto (fun x : ℝ => 8400 * |x - u|) (𝓝 u) (𝓝 (8400 * |u - u|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).continuousAt
    simpa using h0

lemma f0_contDiff : ContDiff ℝ 2 f0 := by
  have hd1 : deriv f0 = f0Deriv1 := funext fun u => (hasDerivAt_f0 u).deriv
  have hd2 : deriv f0Deriv1 = f0Deriv2 := funext fun u => (hasDerivAt_f0Deriv1 u).deriv
  change ContDiff ℝ ((1 : ℕ) + 1) f0
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun u => (hasDerivAt_f0 u).differentiableAt, fun h => absurd h (by decide), ?_⟩
  rw [hd1]
  exact contDiff_one_iff_deriv.mpr ⟨fun u => (hasDerivAt_f0Deriv1 u).differentiableAt, hd2 ▸ continuous_f0Deriv2⟩

lemma f0_norm_le (u : ℝ) : ‖f0 u‖ ≤ 420 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (f0_nonneg u)]
  unfold f0
  split_ifs with h
  · have h1 : u ^ 3 ≤ 1 := by
      have := pow_le_pow_left₀ h.1.le h.2.le 3; simpa using this
    have h2 : (1 - u) ^ 3 ≤ 1 := by
      have := pow_le_pow_left₀ (by linarith [h.2]) (by linarith [h.1] : 1 - u ≤ 1) 3; simpa using this
    nlinarith [pow_nonneg h.1.le 3, pow_nonneg (by linarith [h.2] : 0 ≤ 1 - u) 3]
  · norm_num

lemma f0_deriv_norm_le (u : ℝ) : ‖deriv f0 u‖ ≤ 420 := by
  have hd : deriv f0 u = f0Deriv1 u := (hasDerivAt_f0 u).deriv
  rw [hd, Real.norm_eq_abs]
  unfold f0Deriv1
  split_ifs with h
  · have h12 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    have h1 : u ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ h.1.le h.2.le 2; simpa using this
    have h2 : (1 - u) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by linarith [h.2]) (by linarith [h.1] : 1 - u ≤ 1) 2; simpa using this
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hdrop : 420 * u ^ 2 * (1 - u) ^ 2 * |1 - 2 * u| ≤ 420 * u ^ 2 * (1 - u) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 420 * u ^ 2 * (1 - u) ^ 2)
      simpa using this
    nlinarith [sq_nonneg u, sq_nonneg (1 - u)]
  · norm_num

/-- Sharp smooth weight `wH H v = wt f0 H v`. -/
noncomputable def wH (H v : ℝ) : ℝ := wt f0 H v

lemma wH_eq_one {H v : ℝ} (hH : 0 < H) (hv : v ≤ 1 - 1 / H) : wH H v = 1 := by
  unfold wH wt
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, (if v ≤ 1 - u / H then f0 u else 0) = f0 u := by
    intro u hu
    have hle : v ≤ 1 - u / H := by
      have : u / H ≤ 1 / H := div_le_div_of_nonneg_right hu.2 hH.le
      linarith
    simp only [hle, ite_true]
  rw [setIntegral_congr_fun measurableSet_Icc heq, f0_integral]

lemma wH_eq_zero {H v : ℝ} (hH : 0 < H) (hv : 1 ≤ v) : wH H v = 0 := by
  unfold wH wt
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, (if v ≤ 1 - u / H then f0 u else 0) = 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [f0]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hlt : ¬ (v ≤ 1 - u / H) := by
        have : 0 < u / H := div_pos hu_pos hH
        linarith
      simp only [hlt, ite_false]
  rw [setIntegral_congr_fun measurableSet_Icc heq, integral_zero]

lemma wH_indicator {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (_hn : 1 ≤ n) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    wH (4 * z) ((n : ℝ) / z) = if n ≤ ⌊x⌋₊ then 1 else 0 := by
  intro z
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hH0 : 0 < 4 * z := by linarith
  by_cases hle : n ≤ ⌊x⌋₊
  · simp only [hle, ite_true]
    apply wH_eq_one hH0
    have hn_le : (n : ℝ) ≤ z - 1 / 2 := by
      have : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
      dsimp [z]; linarith
    rw [div_le_iff₀ hz0]
    have h1 : (1 - 1 / (4 * z)) * z = z - 1 / 4 := by field_simp [hz0.ne']
    linarith
  · simp only [hle, ite_false]
    apply wH_eq_zero hH0
    have hn_ge : z + 1 / 2 ≤ (n : ℝ) := by
      have : (⌊x⌋₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ n by omega)
      dsimp [z]; linarith
    rw [one_le_div hz0]
    linarith

lemma wH_nonneg {H : ℝ} (hH : 0 < H) (v : ℝ) : 0 ≤ wH H v :=
  (wt_props f0_contDiff.continuous f0_nonneg f0_integral hH).1 v

lemma wH_le_one {H : ℝ} (hH : 0 < H) (v : ℝ) : wH H v ≤ 1 :=
  (wt_props f0_contDiff.continuous f0_nonneg f0_integral hH).2.1 v

lemma wH_abs_le_one {H : ℝ} (hH : 0 < H) (v : ℝ) : |wH H v| ≤ 1 := by
  rw [abs_of_nonneg (wH_nonneg hH v)]
  exact wH_le_one hH v

lemma wH_eq_smoothW {H : ℝ} (hH : 0 < H) (v : ℝ) : wH H v = smoothW f0 H v := by
  by_cases hv : v ≤ 1
  · exact smooth_eq f0_support hH hv
  · have hv1 : 1 ≤ v := le_of_not_ge hv
    rw [wH_eq_zero hH hv1]
    unfold smoothW
    have hneg : H * (1 - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith)
    have hzero : ∫ u in (0 : ℝ)..(H * (1 - v)), f0 u = ∫ u in (0 : ℝ)..(H * (1 - v)), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_ge hneg] at hu
      exact f0_support u (Or.inl hu.2)
    rw [hzero, intervalIntegral.integral_zero]

lemma continuous_wH {H : ℝ} (hH : 0 < H) : Continuous (wH H) := by
  have heq : wH H = smoothW f0 H := funext (wH_eq_smoothW hH)
  rw [heq]
  unfold smoothW
  have h1 : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..y, f0 u) :=
    intervalIntegral.continuous_primitive (fun a b => f0_contDiff.continuous.intervalIntegrable a b) 0
  exact h1.comp (continuous_const.mul (continuous_const.sub continuous_id))

/-- Complex oscillatory Mellin transform of `wH H (v) * exp(i * ω * v)`. -/
noncomputable def Kω (H ω : ℝ) (s : ℂ) : ℂ :=
  ∫ v in Icc (0 : ℝ) 1,
    ((wH H v : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) * Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))

lemma Kω_eq_kern_integral {H ω σ t : ℝ} :
    Kω H ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v in (0 : ℝ)..1, kern (wt f0 H) σ ω t v := by
  unfold Kω
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hv0 : 0 < v := hv.1
  unfold kern ph wH
  rw [Complex.real_smul]
  have hcpow : (v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) =
      ((v ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log v : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
      ← Complex.ofReal_log hv0.le, Real.rpow_def_of_pos hv0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcpow]
  have hexp : Complex.exp (Complex.I * ((t * Real.log v : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) =
      Complex.exp (((ω * v + t * Real.log v : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  set cw : ℂ := ((wt f0 H v : ℝ) : ℂ)
  set cr : ℂ := ((v ^ (σ - 1) : ℝ) : ℂ)
  have h1 : cw * (cr * Complex.exp (Complex.I * ((t * Real.log v : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) =
      cw * cr * (Complex.exp (Complex.I * ((t * Real.log v : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) := by ring
  rw [h1, hexp, Complex.ofReal_mul]

lemma Kω_eq_Icc_osc {H ω σ t : ℝ} :
    Kω H ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v in Icc (0 : ℝ) 1,
        ((wt f0 H v * v ^ (σ - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * v + t * Real.log v : ℝ) : ℂ)) := by
  rw [Kω_eq_kern_integral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
  unfold kern ph
  rw [Complex.real_smul, mul_comm (((ω * v + t * Real.log v : ℝ) : ℂ)) Complex.I]

lemma norm_Kω_le_crude {H ω σ t : ℝ} (hH : 0 < H) (hσ : 1 / 2 ≤ σ) :
    ‖Kω H ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
  rw [Kω_eq_kern_integral]
  have h1 : wt f0 H = wH H := rfl
  rw [h1]
  simpa using crude (wH_nonneg hH) (wH_le_one hH) hσ ω t (by norm_num : (0 : ℝ) ≤ 1)

lemma norm_Kω_le_high {H ω σ t : ℝ} (hH : 0 < H) (hσ : 0 < σ) (ht : t ≠ 0) :
    ‖Kω H ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 420 * (H + |ω|) ^ 2 / t ^ 2 := by
  rw [Kω_eq_kern_integral]
  have hb := highBound f0_contDiff f0_support (M := 420) (by norm_num) f0_norm_le f0_deriv_norm_le
    hH (wH_abs_le_one hH) hσ ω t
  rw [sq_abs] at hb
  exact (le_div_iff₀ (sq_pos_of_ne_zero ht)).mpr hb

lemma Kω_differentiableOn {H ω : ℝ} (hH : 0 < H) :
    DifferentiableOn ℂ (Kω H ω) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0_pos : 0 < s0.re := hs0
  set σ0 : ℝ := s0.re / 2
  have hσ0_pos : 0 < σ0 := by dsimp [σ0]; linarith
  have hball_sub : Metric.ball s0 σ0 ⊆ {s : ℂ | σ0 < s.re} := by
    intro s hs
    have hdist : |s.re - s0.re| < σ0 := by
      have h1 : ‖s - s0‖ < σ0 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      exact (Complex.abs_re_le_norm (s - s0)).trans_lt h1
    have := (abs_lt.mp hdist).1
    dsimp [σ0] at this ⊢; linarith
  let F : ℂ → ℝ → ℂ := fun s v =>
    ((wH H v : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) * Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s v =>
    ((wH H v : ℝ) : ℂ) * (((v : ℂ) ^ (s - 1)) * Complex.log (v : ℂ)) *
      Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun v => v ^ (σ0 - 1) * |Real.log v|
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hK_eq : ∀ s : ℂ, Kω H ω s = ∫ v, F s v ∂μ := fun s => by
    unfold Kω F μ
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  have hF_meas : ∀ᶠ s in 𝓝 s0, AEStronglyMeasurable (F s) μ := by
    refine Eventually.of_forall fun s => ?_
    have hcont : ContinuousOn (F s) (Ioc (0 : ℝ) 1) := by
      intro v hv
      have hlog_c : ContinuousAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) v :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hv.1.ne')
      have hcpow_c : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) v := by
        have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1)) =ᶠ[𝓝 v]
            fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * (s - 1)) := by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hv.1] with x hx
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
            ← Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
        exact (Complex.continuous_exp.continuousAt.comp (hlog_c.mul continuousAt_const)).congr heq.symm
      have h1 : ContinuousAt (F s) v :=
        ((continuous_ofReal.comp (continuous_wH hH)).continuousAt.mul hcpow_c).mul
          ((Complex.continuous_exp.comp (continuous_const.mul
            (continuous_ofReal.comp (continuous_const.mul continuous_id)))).continuousAt)
      exact h1.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F s0) μ := by
    have hdom : Integrable (fun v : ℝ => v ^ (s0.re - 1)) μ := by
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := s0.re - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h1
    refine hdom.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wH_nonneg hH v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv.1, Complex.sub_re, Complex.one_re,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hv.1.le _) (wH_le_one hH v)
  have hF'_meas : AEStronglyMeasurable (F' s0) μ := by
    have hcont : ContinuousOn (F' s0) (Ioc (0 : ℝ) 1) := by
      intro v hv
      have hlog_c : ContinuousAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) v :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hv.1.ne')
      have hclog_c : ContinuousAt (fun x : ℝ => Complex.log (x : ℂ)) v := by
        have heq : (fun x : ℝ => Complex.log (x : ℂ)) =ᶠ[𝓝 v] fun x : ℝ => ((Real.log x : ℝ) : ℂ) := by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hv.1] with x hx
          exact (Complex.ofReal_log (Set.mem_Ioi.mp hx).le).symm
        exact hlog_c.congr heq.symm
      have hcpow_c : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s0 - 1)) v := by
        have heq : (fun x : ℝ => (x : ℂ) ^ (s0 - 1)) =ᶠ[𝓝 v]
            fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * (s0 - 1)) := by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hv.1] with x hx
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
            ← Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
        exact (Complex.continuous_exp.continuousAt.comp (hlog_c.mul continuousAt_const)).congr heq.symm
      have h1 : ContinuousAt (F' s0) v :=
        ((continuous_ofReal.comp (continuous_wH hH)).continuousAt.mul (hcpow_c.mul hclog_c)).mul
          ((Complex.continuous_exp.comp (continuous_const.mul
            (continuous_ofReal.comp (continuous_const.mul continuous_id)))).continuousAt)
      exact h1.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbound_int : Integrable bound μ := by
    -- On (0, 1], |log v| ≤ (2 / σ0) * v ^ (-σ0 / 2) so v^(σ0 - 1) * |log v| ≤ (2 / σ0) * v^(σ0/2 - 1)
    have hpow_int : Integrable (fun v : ℝ => (2 / σ0) * v ^ (σ0 / 2 - 1)) μ := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (r := σ0 / 2 - 1) (by linarith))
      exact h1.const_mul (2 / σ0)
    have hcont_b : ContinuousOn bound (Ioc (0 : ℝ) 1) := by
      intro v hv
      exact (((continuousAt_rpow_const v (σ0 - 1) (Or.inl hv.1.ne')).mul
        ((Real.continuousAt_log hv.1.ne').abs))).continuousWithinAt
    refine hpow_int.mono' (hcont_b.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (abs_nonneg _))]
    have hlog_le : |Real.log v| ≤ (2 / σ0) * v ^ (-(σ0 / 2)) := by
      rw [abs_of_nonpos (Real.log_nonpos hv.1.le hv.2)]
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv.1 (-(σ0 / 2)))
      rw [Real.log_rpow hv.1] at h1
      have h2 : (σ0 / 2) * (-Real.log v) ≤ v ^ (-(σ0 / 2)) := by linarith
      rw [← le_div_iff₀' (by linarith : 0 < σ0 / 2)] at h2
      refine h2.trans_eq ?_; field_simp [hσ0_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hv.1.le (σ0 - 1))
    refine hmul.trans_eq ?_
    rw [← mul_assoc, mul_comm (v ^ (σ0 - 1)) (2 / σ0), mul_assoc, ← Real.rpow_add hv.1]
    congr 2; ring
  have hbound_ae : ∀ᵐ v ∂μ, ∀ s ∈ Metric.ball s0 σ0, ‖F' s v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s hs
    have hs_re : σ0 < s.re := hball_sub hs
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wH_nonneg hH v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv.1, Complex.sub_re, Complex.one_re,
      ← Complex.ofReal_log hv.1.le, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hv_pow : v ^ (s.re - 1) ≤ v ^ (σ0 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by linarith)
    calc wH H v * (v ^ (s.re - 1) * |Real.log v|)
        ≤ 1 * (v ^ (σ0 - 1) * |Real.log v|) :=
          mul_le_mul (wH_le_one hH v) (mul_le_mul_of_nonneg_right hv_pow (abs_nonneg _))
            (mul_nonneg (Real.rpow_nonneg hv.1.le _) (abs_nonneg _)) zero_le_one
      _ = v ^ (σ0 - 1) * |Real.log v| := one_mul _
  have hdiff_ae : ∀ᵐ v ∂μ, ∀ s ∈ Metric.ball s0 σ0, HasDerivAt (fun z => F z v) (F' s v) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s _
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.1.ne'
    dsimp only [F, F']
    have hd1 : HasDerivAt (fun z : ℂ => (v : ℂ) ^ (z - 1)) (((v : ℂ) ^ (s - 1)) * Complex.log (v : ℂ)) s := by
      have := ((hasDerivAt_id s).sub_const (1 : ℂ)).const_cpow (Or.inl hv0)
      simpa using this
    exact (hd1.const_mul ((wH H v : ℝ) : ℂ)).mul_const _
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s0 hσ0_pos)
    hF_meas hF_int hF'_meas hbound_ae hbound_int hdiff_ae
  have hhd_K : HasDerivAt (Kω H ω) (∫ v, F' s0 v ∂μ) s0 := by
    have heq : Kω H ω = fun s => ∫ v, F s v ∂μ := funext hK_eq
    rw [heq]; exact hhd.2
  exact hhd_K.differentiableAt.differentiableWithinAt

/-- Exact Mellin inversion on `Re s = 2` for `Kω H ω` via Mathlib Fourier inversion. -/
lemma Kω_mellin_inversion {H ω y : ℝ} (hH : 0 < H) (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) =
      ((wH H (1 / y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)) := by
  -- Define G(u) = if 0 ≤ u then wH H (exp(-u)) * exp(-2u) * exp(i ω exp(-u)) else 0
  let G : ℝ → ℂ := fun u =>
    if 0 ≤ u then
      ((wH H (Real.exp (-u)) : ℝ) : ℂ) * ((Real.exp (-(2 * u)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ))
    else 0
  have hG_cont : Continuous G := by
    have hcont_pos : Continuous (fun u : ℝ =>
        ((wH H (Real.exp (-u)) : ℝ) : ℂ) * ((Real.exp (-(2 * u)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ))) := by
      have h1 : Continuous (fun u : ℝ => ((wH H (Real.exp (-u)) : ℝ) : ℂ)) :=
        continuous_ofReal.comp ((continuous_wH hH).comp (Real.continuous_exp.comp continuous_neg))
      have h2 : Continuous (fun u : ℝ => ((Real.exp (-(2 * u)) : ℝ) : ℂ)) :=
        continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id |>.neg))
      have h3 : Continuous (fun u : ℝ => Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))))
      exact (h1.mul h2).mul h3
    have hzero_at0 : ((wH H (Real.exp (-(0 : ℝ))) : ℝ) : ℂ) * ((Real.exp (-(2 * (0 : ℝ))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ω * Real.exp (-(0 : ℝ)) : ℝ) : ℂ)) = 0 := by
      rw [neg_zero, Real.exp_zero, wH_eq_zero hH le_rfl]; simp
    -- Patch continuous pieces on Ici 0 and Iic 0
    have hIci : ContinuousOn G (Ici (0 : ℝ)) :=
      hcont_pos.continuousOn.congr fun u hu => by simp only [G, Set.mem_Ici.mp hu, ite_true]
    have hIic : ContinuousOn G (Iic (0 : ℝ)) :=
      (continuousOn_const (c := (0 : ℂ))).congr fun u hu => by
        rcases (Set.mem_Iic.mp hu).eq_or_lt with rfl | hlt
        · simp only [G, le_rfl, ite_true, hzero_at0]
        · simp only [G, not_le.mpr hlt, ite_false]
    have hunion : Ici (0 : ℝ) ∪ Iic (0 : ℝ) = Set.univ := by
      ext u; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total 0 u
    rw [← continuousOn_univ, ← hunion]
    exact hIci.union_of_isClosed hIic isClosed_Ici isClosed_Iic
  have hG_int : Integrable G := by
    have hdom : Integrable (fun u : ℝ => (Ici (0 : ℝ)).indicator (fun u => Real.exp (-(2 * u))) u) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      have h1 : IntegrableOn (fun u : ℝ => Real.exp ((-2 : ℝ) * u)) (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) (0 : ℝ)
      have heq : (fun u : ℝ => Real.exp (-(2 * u))) = (fun u : ℝ => Real.exp ((-2 : ℝ) * u)) :=
        funext fun u => by congr 1; ring
      rw [heq, integrableOn_Ici_iff_integrableOn_Ioi]
      exact h1
    refine hdom.mono' hG_cont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    by_cases hu : 0 ≤ u
    · rw [Set.indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu)]
      simp only [G, hu, ite_true, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wH_nonneg hH _),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (wH_le_one hH _)
    · rw [Set.indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu)]
      simp [G, hu]
  -- Relate Fourier transform 𝓕 G ξ to Kω H ω (2 + 2π ξ i)
  have hFG_eq : ∀ ξ : ℝ, 𝓕 G ξ = Kω H ω ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    rw [Real.fourier_eq]
    have h0 : ∫ v : ℝ, Real.fourierChar (-(inner ℝ v ξ : ℝ)) • G v =
        ∫ u : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) • G u := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring
    rw [h0]
    have h1 : ∫ u : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) • G u =
        ∫ u in Ioi (0 : ℝ),
          ((wH H (Real.exp (-u)) : ℝ) : ℂ) * ((Real.exp (-(2 * u)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) := by
      rw [← integral_Ici_eq_integral_Ioi]
      have hzero : ∀ u ∈ (Ici (0 : ℝ))ᶜ, Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) • G u = 0 := by
        intro u hu
        have hlt : ¬ (0 ≤ u) := hu
        simp [G, hlt]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
      simp only [G, Set.mem_Ici.mp hu, ite_true, smul_eq_mul]
      ring
    rw [h1]
    -- Change of variable v = exp(-u) from u ∈ Ioi 0 to v ∈ Ioo 0 1
    have hinj : InjOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := fun a _ b _ h => by
      have := Real.exp_injective h; linarith
    have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) (Ioi 0) u :=
      fun u _ => ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u) |>.congr_deriv (by ring)).hasDerivWithinAt
    have himg : (fun u : ℝ => Real.exp (-u)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext v; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      · rintro ⟨hv0, hv1⟩
        refine ⟨-Real.log v, neg_pos.mpr (Real.log_neg hv0 hv1), ?_⟩
        rw [neg_neg, Real.exp_log hv0]
    let Hfun : ℝ → ℂ := fun v =>
      ((wH H v : ℝ) : ℂ) * ((v : ℂ) ^ (((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj Hfun
    rw [himg] at hsub
    have hK_Ioo : Kω H ω ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) = ∫ v in Ioo (0 : ℝ) 1, Hfun v := by
      unfold Kω Hfun
      rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [hK_Ioo, hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos (-u)), Complex.real_smul]
    dsimp only [Hfun]
    have hcpow : ((Real.exp (-u) : ℝ) : ℂ) ^ (((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) - 1) =
        ((Real.exp (-u) : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-u)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (-u)).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcpow]
    have hexp2 : ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (-u) : ℝ) : ℂ) = ((Real.exp (-(2 * u)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    symm
    calc ((Real.exp (-u) : ℝ) : ℂ) *
          (((wH H (Real.exp (-u)) : ℝ) : ℂ) *
            (((Real.exp (-u) : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ)))
        = ((wH H (Real.exp (-u)) : ℝ) : ℂ) * (((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (-u) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ω * Real.exp (-u) : ℝ) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((u * ξ : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hexp2]
  have hFG_int : Integrable (𝓕 G) := by
    have hcont_FG : Continuous (𝓕 G) := by
      have heq : 𝓕 G = fun ξ : ℝ => Kω H ω ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := funext hFG_eq
      rw [heq]
      have hline : Continuous (fun ξ : ℝ => (2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      exact (Kω_differentiableOn hH).continuousOn.comp_continuous hline fun ξ => by simp
    let M : ℝ := max 4 (840 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2)
    have hdom : Integrable (fun ξ : ℝ => M / (1 + ξ ^ 2)) := by
      have h1 : Integrable (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa only [div_eq_mul_inv] using h1.const_mul M
    refine hdom.mono' hcont_FG.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [hFG_eq ξ]
    by_cases hξ : |ξ| ≤ 1
    · have hc := norm_Kω_le_crude (H := H) (ω := ω) (σ := 2) (t := 2 * Real.pi * ξ) hH (by norm_num)
      have hsq : ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hξ]
      have hM : 4 ≤ M := le_max_left ..
      have h1 : (2 : ℝ) ≤ M / (1 + ξ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hc.trans h1
    · have hξ_gt1 : 1 < |ξ| := lt_of_not_ge hξ
      have hξ0 : ξ ≠ 0 := fun h => by subst h; simp at hξ_gt1; norm_num at hξ_gt1
      have hξsq : 1 < ξ ^ 2 := by nlinarith [sq_abs ξ]
      have ht0 : 2 * Real.pi * ξ ≠ 0 := mul_ne_zero (by positivity) hξ0
      have hh := norm_Kω_le_high (H := H) (ω := ω) (σ := 2) (t := 2 * Real.pi * ξ) hH (by norm_num) ht0
      have hM : 840 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2 ≤ M := le_max_right ..
      have h1 : 420 * (H + |ω|) ^ 2 / (2 * Real.pi * ξ) ^ 2 ≤ M / (1 + ξ ^ 2) := by
        have hrew : 420 * (H + |ω|) ^ 2 / (2 * Real.pi * ξ) ^ 2 =
            (420 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2) / ξ ^ 2 := by
          rw [mul_pow, div_div]
        rw [hrew, div_le_div_iff₀ (sq_pos_of_ne_zero hξ0) (by positivity)]
        have h2 : (420 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤
            (420 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2) * (2 * ξ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : (420 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2) * (2 * ξ ^ 2) =
            (840 * (H + |ω|) ^ 2 / (2 * Real.pi) ^ 2) * ξ ^ 2 := by ring
        exact (h2.trans_eq h3).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg ξ))
      exact hh.trans h1
  -- Apply Mathlib Fourier inversion at u = Real.log y
  have hinv := congrFun (hG_cont.fourierInv_fourier_eq hG_int hFG_int) (Real.log y)
  rw [Real.fourierInv_eq] at hinv
  have hrew_inv : ∫ v : ℝ, Real.fourierChar (inner ℝ v (Real.log y)) • 𝓕 G v =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hsub := Measure.integral_comp_mul_left (g := fun t : ℝ =>
        Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I))
      (2 * Real.pi)
    rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsub
    have hlhs : ∫ v : ℝ, Real.fourierChar (inner ℝ v (Real.log y)) • 𝓕 G v =
        ∫ ξ : ℝ, Complex.exp (Complex.I * (((2 * Real.pi * ξ) * Real.log y : ℝ) : ℂ)) *
          Kω H ω ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hFG_eq ξ, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    rw [hlhs, hsub, Complex.real_smul]
    push_cast; ring
  rw [hrew_inv] at hinv
  -- Multiply both sides of hinv by (y : ℂ) ^ (2 : ℂ)
  have hy2 : (y : ℂ) ^ (2 : ℂ) * G (Real.log y) =
      ((wH H (1 / y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)) := by
    by_cases hy1 : 1 ≤ y
    · have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy1
      simp only [G, hlogy, ite_true]
      have he1 : Real.exp (-Real.log y) = 1 / y := by rw [Real.exp_neg, Real.exp_log hy, one_div]
      have he2 : Real.exp (-(2 * Real.log y)) = (y ^ 2)⁻¹ := by
        rw [Real.exp_neg, show 2 * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num,
          Real.exp_nat_mul, Real.exp_log hy]
      rw [he1, he2]
      have hy2_eq : (y : ℂ) ^ (2 : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hy2_eq]
      have hy2_ne : ((y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hy.ne')
      have hωy : ω * (1 / y) = ω / y := by ring
      rw [hωy]
      calc ((y ^ 2 : ℝ) : ℂ) * (((wH H (1 / y) : ℝ) : ℂ) * (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)))
          = (((y ^ 2 : ℝ) : ℂ) * (((y ^ 2 : ℝ) : ℂ))⁻¹) * ((wH H (1 / y) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)) := by push_cast; ring
        _ = ((wH H (1 / y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)) := by
              rw [mul_inv_cancel₀ hy2_ne, one_mul]
    · have hy_lt1 : y < 1 := lt_of_not_ge hy1
      have hlogy : ¬ (0 ≤ Real.log y) := not_le.mpr (Real.log_neg hy hy_lt1)
      have h1y : 1 ≤ 1 / y := (one_le_div hy).mpr hy_lt1.le
      simp only [G, hlogy, ite_false, mul_zero, wH_eq_zero hH h1y, Complex.ofReal_zero, zero_mul]
  rw [← hy2, ← hinv, mul_left_comm ((y : ℂ) ^ (2 : ℂ))]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have hcpow_it : (y : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    congr 1; push_cast; ring
  have hcpow : (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) =
      (y : ℂ) ^ (2 : ℂ) * Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), hcpow_it]
  rw [hcpow]; ring

private lemma oscillatory_line2_eq {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
    {x β : ℝ} {d : ℕ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let H : ℝ := 4 * z
    let ω : ℝ := 2 * Real.pi * β * z
    (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  intro z H ω
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hH0 : 0 < H := by dsimp [H]; linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set y0 : ℝ := z / (d : ℝ)
  have hy0 : 0 < y0 := div_pos hz0 hd0
  let C_K : ℝ := max 4 (840 * (H + |ω|) ^ 2)
  have hK_bd : ∀ t : ℝ, ‖Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_K / (1 + t ^ 2) := by
    intro t
    by_cases ht : |t| ≤ 1
    · have hc := norm_Kω_le_crude (H := H) (ω := ω) (σ := 2) (t := t) hH0 (by norm_num)
      have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      have hC : 4 ≤ C_K := le_max_left ..
      exact hc.trans (by rw [le_div_iff₀ (by positivity)]; linarith)
    · have ht1 : 1 < |t| := lt_of_not_ge ht
      have ht0 : t ≠ 0 := fun h => by subst h; simp at ht1; norm_num at ht1
      have htsq : 1 < t ^ 2 := by nlinarith [sq_abs t]
      have hh := norm_Kω_le_high (H := H) (ω := ω) (σ := 2) (t := t) hH0 (by norm_num) ht0
      have hC : 840 * (H + |ω|) ^ 2 ≤ C_K := le_max_right ..
      refine hh.trans ?_
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero ht0) (by positivity)]
      nlinarith [sq_nonneg (H + |ω|), sq_nonneg t]
  let term : ℕ → ℝ → ℂ := fun m t =>
    if 1 ≤ m then
      ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))))
    else 0
  have htsum_eq : ∀ t : ℝ,
      ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) = ∑' m : ℕ, term m t := by
    intro t
    have hre : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by simp
    rw [← ApAllModuli.Fg_series_eq flag ψ hre, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    by_cases hm : 1 ≤ m
    · simp only [term, hm, ite_true]
    · simp only [term, hm, ite_false, mul_zero]
  have hterm_pt : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ,
      ‖term m t‖ ≤ (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2)) := by
    intro m hm t
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    simp only [term, hm, ite_true, norm_mul]
    have hy_norm : ‖(y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ = y0 ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
    have hm_norm : ‖(m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))‖ = ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
      simp [Real.rpow_neg hm0.le]
    have hc1 : ‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (ApAllModuli.abs_arithCoeff_le_one flag m) (ψ.norm_le_one _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [hy_norm, ← mul_assoc, hm_norm]
    have hK := hK_bd t
    have h1 : y0 ^ 2 * ‖Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        (‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N)‖ * ((m : ℝ) ^ (2 : ℝ))⁻¹) ≤
        y0 ^ 2 * (C_K / (1 + t ^ 2)) * (1 * ((m : ℝ) ^ (2 : ℝ))⁻¹) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hK (sq_nonneg y0)
      · exact mul_le_mul_of_nonneg_right hc1 (by positivity)
      · positivity
      · positivity
    have h2 : y0 ^ 2 * ‖Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ)‖ * ‖ψ (m : ZMod N)‖ * ((m : ℝ) ^ (2 : ℝ))⁻¹ ≤
        (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2)) := by
      calc y0 ^ 2 * ‖Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ)‖ * ‖ψ (m : ZMod N)‖ * ((m : ℝ) ^ (2 : ℝ))⁻¹
          = y0 ^ 2 * ‖Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            (‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N)‖ * ((m : ℝ) ^ (2 : ℝ))⁻¹) := by
              rw [norm_mul]; ring
        _ ≤ y0 ^ 2 * (C_K / (1 + t ^ 2)) * (1 * ((m : ℝ) ^ (2 : ℝ))⁻¹) := h1
        _ = (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2)) := by ring
    simpa [mul_assoc] using h2
  have hK_cont2 : Continuous (fun t : ℝ => Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (Kω_differentiableOn hH0).continuousOn.comp_continuous hline fun t => by simp
  have hterm_int : ∀ m : ℕ, Integrable (term m) := by
    intro m
    by_cases hm : 1 ≤ m
    · have hdom : Integrable (fun t : ℝ => (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2))) := by
        simpa [one_div] using integrable_inv_one_add_sq.const_mul (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹)
      have hcont : Continuous (term m) := by
        have : term m = fun t : ℝ => ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
              ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
          ext t; simp [term, hm]
        rw [this]
        have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hy_c : Continuous (fun t : ℝ => (y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
          have heq : (fun t : ℝ => (y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
              fun t : ℝ => Complex.exp (Complex.log (y0 : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
            funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') _
          rw [heq]; exact Complex.continuous_exp.comp (continuous_const.mul hline)
        have hm_c : Continuous (fun t : ℝ => (m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
          have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          have heq : (fun t : ℝ => (m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) =
              fun t : ℝ => Complex.exp (Complex.log (m : ℂ) * (-((2 : ℂ) + (t : ℂ) * Complex.I))) :=
            funext fun t => Complex.cpow_def_of_ne_zero hm_ne _
          rw [heq]; exact Complex.continuous_exp.comp (continuous_const.mul hline.neg)
        exact (hy_c.mul hK_cont2).mul (continuous_const.mul hm_c)
      exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall (hterm_pt m hm))
    · simp [term, hm]
  have hsum_int : Summable (fun m : ℕ => ∫ t : ℝ, ‖term m t‖) := by
    have hdom_sum : Summable (fun m : ℕ =>
        (y0 ^ 2 * C_K * ∫ t : ℝ, (1 : ℝ) / (1 + t ^ 2)) * ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left _
    refine hdom_sum.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) fun m => ?_
    by_cases hm : 1 ≤ m
    · have hint_dom : Integrable (fun t : ℝ => (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2))) := by
        simpa [one_div] using integrable_inv_one_add_sq.const_mul (y0 ^ 2 * C_K * ((m : ℝ) ^ (2 : ℝ))⁻¹)
      have hmono := integral_mono (hterm_int m).norm hint_dom (hterm_pt m hm)
      rw [MeasureTheory.integral_const_mul] at hmono
      refine hmono.trans_eq ?_; ring
    · simp only [term, hm, ite_false, norm_zero, integral_zero]
      have hint_nn : 0 ≤ ∫ t : ℝ, (1 : ℝ) / (1 + t ^ 2) := integral_nonneg fun _ => by positivity
      positivity
  simp_rw [htsum_eq]
  rw [MeasureTheory.integral_tsum (fun m => (hterm_int m).aestronglyMeasurable)
    (by
      have h1 : ∀ m : ℕ, ∫⁻ t : ℝ, ‖term m t‖ₑ ∂volume = ENNReal.ofReal (∫ t : ℝ, ‖term m t‖) := fun m =>
        (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int m)).symm
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top)]
  rw [← tsum_mul_left]
  have hterm_val : ∀ m : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, term m t =
      if m ∈ Finset.Icc 1 (⌊x⌋₊ / d) then
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))
      else 0 := by
    intro m
    by_cases hm : 1 ≤ m
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hym0 : 0 < y0 / (m : ℝ) := div_pos hy0 hm0
      have hpull : ∫ t : ℝ, term m t =
          (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N)) *
            ∫ t : ℝ, (((y0 / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [term, hm, ite_true]
        have hcpow : ((y0 / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) =
            ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
          have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hym0.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'),
            Complex.cpow_def_of_ne_zero hm_ne,
            ← Complex.ofReal_log hym0.le, ← Complex.ofReal_log hy0.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
            Real.log_div hy0.ne' hm0.ne', ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hcpow]; ring
      rw [hpull, mul_left_comm, Kω_mellin_inversion hH0 hym0]
      have h1y : 1 / (y0 / (m : ℝ)) = ((d * m : ℕ) : ℝ) / z := by
        dsimp [y0]; push_cast; field_simp [hz0.ne', hd0.ne', hm0.ne']
      have hωy : ω / (y0 / (m : ℝ)) = 2 * Real.pi * (((d * m : ℕ) : ℝ) * β) := by
        dsimp [ω, y0]; push_cast; field_simp [hz0.ne', hd0.ne', hm0.ne']
      rw [h1y, hωy, wH_indicator hx (show 1 ≤ d * m by nlinarith)]
      have hiff : d * m ≤ ⌊x⌋₊ ↔ m ≤ ⌊x⌋₊ / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d), mul_comm]
      by_cases hle : m ≤ ⌊x⌋₊ / d
      · have hle' : d * m ≤ ⌊x⌋₊ := hiff.mpr hle
        have hmem : m ∈ Finset.Icc 1 (⌊x⌋₊ / d) := Finset.mem_Icc.mpr ⟨hm, hle⟩
        simp only [hle', hmem, ite_true, Complex.ofReal_one, one_mul]
        congr 2; push_cast; ring
      · have hle' : ¬ (d * m ≤ ⌊x⌋₊) := fun h => hle (hiff.mp h)
        have hnot : m ∉ Finset.Icc 1 (⌊x⌋₊ / d) := fun h => hle (Finset.mem_Icc.mp h).2
        simp only [hle', hnot, ite_false, Complex.ofReal_zero, zero_mul, mul_zero]
    · have hnot : m ∉ Finset.Icc 1 (⌊x⌋₊ / d) := fun h => hm (Finset.mem_Icc.mp h).1
      simp only [term, hm, hnot, ite_false, integral_zero, mul_zero]
  simp_rw [hterm_val]
  symm
  rw [tsum_eq_sum (s := Finset.Icc 1 (⌊x⌋₊ / d)) fun m hm => by simp only [hm, ite_false]]
  exact Finset.sum_congr rfl fun m hm => by simp only [hm, ite_true]

private lemma vertical_shift_eq_of_diff_decay {G : ℂ → ℂ} {η C_tail : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hC_nn : 0 ≤ C_tail)
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_tail : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_tail * |t| ^ (-(7 / 4 : ℝ))) :
    Integrable (fun t : ℝ => G (SingleModulusHybrid.lineS η t)) ∧
    ∫ t : ℝ, G (SingleModulusHybrid.lineS η t) =
      ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hG_int_line : ∀ σ : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 →
      Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ hσ2
    have hcont : Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine hG_diff.continuousOn.comp_continuous hline fun t => ?_
      show (1 / 2 : ℝ) < ((σ : ℂ) + (t : ℂ) * Complex.I).re
      simp; linarith
    have hint_mid : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Icc (-10 : ℝ) 10) :=
      hcont.integrableOn_Icc
    have hint_pos : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Ioi (10 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => C_tail * t ^ (-(7 / 4 : ℝ))) (Ioi (10 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 10)).const_mul C_tail
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht10 : 10 ≤ |t| := by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])]; linarith [Set.mem_Ioi.mp ht]
      have hbd := hG_tail σ t hσ hσ2 ht10
      rwa [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])] at hbd
    have hint_neg : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Iio (-10 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => C_tail * (-t) ^ (-(7 / 4 : ℝ))) (Iio (-10 : ℝ)) := by
        have h1 : IntegrableOn (fun u : ℝ => C_tail * u ^ (-(7 / 4 : ℝ))) (Ioi (10 : ℝ)) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 10)).const_mul C_tail
        have h2 := h1.comp_neg
        have hneg_set : -(Ioi (10 : ℝ)) = Iio (-10 : ℝ) := by
          ext t; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
        simpa only [hneg_set, Function.comp_def] using h2
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      have ht_neg : t < 0 := by linarith [Set.mem_Iio.mp ht]
      have ht10 : 10 ≤ |t| := by rw [abs_of_neg ht_neg]; linarith [Set.mem_Iio.mp ht]
      have hbd := hG_tail σ t hσ hσ2 ht10
      rwa [abs_of_neg ht_neg] at hbd
    have hunion : (Iio (-10 : ℝ) ∪ Icc (-10 : ℝ) 10) ∪ Ioi (10 : ℝ) = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases h1 : t < -10
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t ≤ 10
        · exact Or.inl (Or.inr ⟨le_of_not_gt h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    rw [← integrableOn_univ, ← hunion]
    exact (hint_neg.union hint_mid).union hint_pos
  have hint_eta : Integrable (fun t : ℝ => G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hG_int_line (1 / 2 + η) le_rfl (by linarith)
  have hint_2 : Integrable (fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa using hG_int_line 2 (by linarith) le_rfl
  have hrect : ∀ R : ℝ, 10 ≤ R →
      ((∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I)) := by
    intro R hR
    set z1 : ℂ := ((1 / 2 + η : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set z2 : ℂ := (2 : ℂ) + (R : ℂ) * Complex.I
    have hsub_open : z1.re = 1 / 2 + η ∧ z1.im = -R ∧ z2.re = 2 ∧ z2.im = R := by
      simp [z1, z2]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z1 z2 (by
      refine hG_diff.mono fun w hw => ?_
      show (1 / 2 : ℝ) < w.re
      have hre_mem := hw.1
      rw [Set.uIcc_of_le (by rw [hsub_open.1, hsub_open.2.2.1]; linarith)] at hre_mem
      linarith [hre_mem.1, hsub_open.1])
    simp only [smul_eq_mul, hsub_open.1, hsub_open.2.1, hsub_open.2.2.1, hsub_open.2.2.2] at hcauchy
    have hre2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hre2] at hcauchy
    linear_combination -hcauchy
  have hhoriz_lim : Tendsto (fun R : ℝ =>
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I))) atTop (𝓝 0) := by
    have hbd_horiz : ∀ᶠ R : ℝ in atTop,
        ‖(∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
         (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I))‖ ≤
        4 * C_tail * R ^ (-(7 / 4 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (10 : ℝ)] with R hR
      have hR0 : 0 < R := by linarith
      have h1 : ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I)‖ ≤
          C_tail * R ^ (-(7 / 4 : ℝ)) * |(2 : ℝ) - (1 / 2 + η)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro σ hσ
        rw [Set.uIoc_of_le (by linarith)] at hσ
        have h := hG_tail σ R hσ.1.le hσ.2 (by rw [abs_of_pos hR0]; exact hR)
        rwa [abs_of_pos hR0] at h
      have h2 : ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)‖ ≤
          C_tail * R ^ (-(7 / 4 : ℝ)) * |(2 : ℝ) - (1 / 2 + η)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro σ hσ
        rw [Set.uIoc_of_le (by linarith)] at hσ
        have h := hG_tail σ (-R) hσ.1.le hσ.2 (by rw [abs_neg, abs_of_pos hR0]; exact hR)
        rwa [abs_neg, abs_of_pos hR0] at h
      have hlen : |(2 : ℝ) - (1 / 2 + η)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖(∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
            (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I))‖
          ≤ ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)‖ +
            ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ C_tail * R ^ (-(7 / 4 : ℝ)) * 2 + C_tail * R ^ (-(7 / 4 : ℝ)) * 2 := by
            exact add_le_add
              (h2.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
              (h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
        _ = 4 * C_tail * R ^ (-(7 / 4 : ℝ)) := by ring
    refine squeeze_zero_norm' hbd_horiz ?_
    have h0 : Tendsto (fun R : ℝ => (4 * C_tail) * R ^ (-(7 / 4 : ℝ))) atTop (𝓝 ((4 * C_tail) * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)).const_mul _
    simpa [mul_assoc] using h0
  have hlim_eta : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_eta tendsto_neg_atTop_atBot tendsto_id
  have hlim_2 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_2 tendsto_neg_atTop_atBot tendsto_id
  have hlim_diff : Tendsto (fun R : ℝ =>
      ((∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) atTop
      (𝓝 (((∫ t : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)) :=
    (hlim_eta.sub hlim_2).mul_const Complex.I
  have hlim_eq : Tendsto (fun R : ℝ =>
      ((∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) atTop (𝓝 0) :=
    hhoriz_lim.congr' (by filter_upwards [eventually_ge_atTop (10 : ℝ)] with R hR; exact (hrect R hR).symm)
  have hzero := tendsto_nhds_unique hlim_diff hlim_eq
  have hsub0 : (∫ t : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero
  exact ⟨hint_eta, sub_eq_zero.mp hsub0⟩

/-- Exact contour shift from `Re s = 2` to `Re s = 1/2 + η` for the oscillatory Mellin integral. -/
lemma oscillatory_contour_shift_exact
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
    {x β η : ℝ} {d : ℕ} (hx : 1 ≤ x) (hd : 1 ≤ d) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let H : ℝ := 4 * z
    let ω : ℝ := 2 * Real.pi * β * z
    Integrable (fun t : ℝ =>
        (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          Kω H ω (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) ∧
    (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          Kω H ω (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := by
  intro z H ω
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hH0 : 0 < H := by dsimp [H]; linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set y0 : ℝ := z / (d : ℝ)
  have hy0 : 0 < y0 := div_pos hz0 hd0
  set l := ψ.conductor
  have hlN : l ∣ N := ψ.conductor_dvd_level
  have : NeZero l := ⟨ψ.conductor_ne_zero⟩
  set χ : DirichletCharacter ℂ l := ψ.primitiveCharacter
  have hprim : χ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ_eq : ψ = DirichletCharacter.changeLevel hlN χ := ψ.changeLevel_primitiveCharacter.symm
  obtain ⟨M0, hM0, hpoly_χ⟩ := ApAllModuli.Fg_poly_growth_prim hGRH χ hprim flag hη0 hη_hi
  let M : ℝ := ApAllModuli.Aql N l * M0
  have hM_pos : 0 < M := mul_pos (ApAllModuli.Aql_pos N l) hM0
  have hpoly_ψ : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ (1 / 4 : ℝ) := by
    intro σ t hσ hσ2 ht10
    have hs1 : χ ≠ 1 ∨ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 :=
      Or.inr fun h => by have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10
    rw [hψ_eq]
    refine ((ApAllModuli.Fg_changeLevel_norm_le hlN flag χ (by simp; linarith) hs1).trans
      (mul_le_mul_of_nonneg_left (hpoly_χ σ t hσ hσ2 ht10) (ApAllModuli.Aql_pos N l).le)).trans_eq ?_
    dsimp [M]; ring
  let G : ℂ → ℂ := fun s => ((y0 : ℂ) ^ s) * Kω H ω s * ApAllModuli.FgExt flag ψ s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ => (y0 : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
    have hK_d : DifferentiableAt ℂ (Kω H ω) s :=
      (Kω_differentiableOn hH0).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by show (0 : ℝ) < s.re; linarith [show (1 / 2 : ℝ) < s.re from hs]))
    exact ((hpow.mul hK_d).differentiableWithinAt).mul (ApAllModuli.FgExt_differentiableOn hGRH flag ψ s hs)
  let C_tail : ℝ := max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) * (420 * (H + |ω|) ^ 2) * M * 2
  have hG_tail : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_tail * |t| ^ (-(7 / 4 : ℝ)) := by
    intro σ t hσ hσ2 ht10
    have ht_ne : t ≠ 0 := fun h => by subst h; norm_num at ht10
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
    have hs_ne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10
    have hFg_eq : ApAllModuli.FgExt flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      unfold ApAllModuli.FgExt; simp only [hs_ne1, and_false, ite_false]
    dsimp [G]
    rw [hFg_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    rw [hre]
    have hy_le : y0 ^ σ ≤ max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) := by
      by_cases hy1 : 1 ≤ y0
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ2).trans (le_max_right ..)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy0 (le_of_not_ge hy1) hσ).trans (le_max_left ..)
    have hK := norm_Kω_le_high (H := H) (ω := ω) (σ := σ) (t := t) hH0 (by linarith) ht_ne
    have hF := hpoly_ψ σ t hσ hσ2 ht10
    have h2t : (2 + |t|) ^ (1 / 4 : ℝ) ≤ 2 * |t| ^ (1 / 4 : ℝ) := by
      have h1 : 2 + |t| ≤ 2 * |t| := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (abs_nonneg t)] at h2
      have h2p : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        simpa using this
      exact h2.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (abs_nonneg t) _))
    have hpow_comb : |t| ^ (1 / 4 : ℝ) / t ^ 2 = |t| ^ (-(7 / 4 : ℝ)) := by
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
        ← Real.rpow_add ht_pos]
      congr 1; norm_num
    calc y0 ^ σ * ‖Kω H ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) * (420 * (H + |ω|) ^ 2 / t ^ 2) * (M * (2 * |t| ^ (1 / 4 : ℝ))) := by
          apply mul_le_mul
          · exact mul_le_mul hy_le hK (norm_nonneg _) (by positivity)
          · exact hF.trans (mul_le_mul_of_nonneg_left h2t hM_pos.le)
          · exact norm_nonneg _
          · positivity
      _ = C_tail * (|t| ^ (1 / 4 : ℝ) / t ^ 2) := by dsimp [C_tail]; ring
      _ = C_tail * |t| ^ (-(7 / 4 : ℝ)) := by rw [hpow_comb]
  have hFg_eq_eta : ∀ t : ℝ, G (SingleModulusHybrid.lineS η t) =
      (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) * Kω H ω (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := by
    intro t
    have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
    simp only [G, y0, ApAllModuli.FgExt, hne1, and_false, ite_false]
  have hFg_eq_2 : ∀ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) =
      (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    simp only [G, y0, ApAllModuli.FgExt, hne1, and_false, ite_false]
  obtain ⟨hint_eta_G, heq_int⟩ :=
    vertical_shift_eq_of_diff_decay hη0 hη_hi (by dsimp [C_tail]; positivity) hG_diff hG_tail
  have hint_eta : Integrable (fun t : ℝ =>
      (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) * Kω H ω (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) :=
    hint_eta_G.congr (Eventually.of_forall hFg_eq_eta)
  refine ⟨hint_eta, ?_⟩
  have hline2 : (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    oscillatory_line2_eq (β := β) flag ψ hx hd
  rw [hline2]
  refine congrArg ((1 / (2 * Real.pi : ℂ)) * ·) ?_
  have h2_eq : (∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
      ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun t => (hFg_eq_2 t).symm)
  have heta_eq : (∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
      Kω H ω (SingleModulusHybrid.lineS η t) *
      ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) =
      ∫ t : ℝ, G (SingleModulusHybrid.lineS η t) :=
    integral_congr_ae (Eventually.of_forall fun t => (hFg_eq_eta t).symm)
  exact h2_eq.trans (heq_int.symm.trans heta_eq.symm)

end ExpsumKernel


/-! ### Section 2: Sharp Single-Line Moment for `riemannZeta` (`q = 1`, `b = T`) -/

namespace ZetaSharp

open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

private lemma primSet_one_eq : primSet 1 = {(1 : DirichletCharacter ℂ 1)} := by
  have hcard_r : ((primSet 1).card : ℝ) = 1 := by
    have heq : primSet 1 = ApAllModuli.primSet 1 := rfl
    rw [heq, ApAllModuli.primSet_card_eq_primCount le_rfl]
    unfold ApAllModuli.primCount
    norm_num
  have hcard : (primSet 1).card = 1 := by exact_mod_cast hcard_r
  obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp hcard
  have hχ1 : χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1]
    simp
  rw [hχ, hχ1]

private lemma primSet_one_card : (primSet 1).card = 1 := by
  rw [primSet_one_eq, Finset.card_singleton]

private lemma zeta_gw_uniform
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ CGW : ℝ, 0 < CGW ∧
      ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
        l = 1 → b0 = T0 → 10 ≤ T0 → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log ((l : ℝ) * b0) →
        t ∈ Icc T0 (T0 + b0) →
        let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
        let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
        let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
        -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
          Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
              (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
              ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
          CGW * (1 + H1 / h + (1 + H1) / h ^ 2) := by
  have hRH := ApAllModuli.GRH_implies_RH hGRH
  obtain ⟨C0, hC0, hGW0⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality hRH
  refine ⟨3 * C0, by positivity, ?_⟩
  intro l _ χ T0 b0 η h t hl hb hT0 hη0 hη1 hh0 hh4 ht
  subst hl; rcases hb.symm with rfl
  have hχ1 : χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1]
    simp
  subst hχ1
  have ht_ge : T0 ≤ t := ht.1
  have ht_pos : 0 < t := by linarith
  have ht10 : 10 ≤ |t| := by rw [abs_of_pos ht_pos]; linarith
  have hinst := hGW0 η h t hη0 hη1 hh0 ht10
  dsimp only at hinst ⊢
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
  have hH1_nn : 0 ≤ H1 := (HLoss_pos (mul_pos hη0 hh0)).le
  have hT_le_abs : T0 ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht_ge
  have hsq_le : T0 ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) hT_le_abs 2
  have hexp_le : Real.exp (h / 2) ≤ |t| ^ 2 := by
    have hlog_eq : Real.log ((1 : ℕ) * T0) = Real.log T0 := by simp
    rw [hlog_eq] at hh4
    have h1 : h / 2 ≤ 2 * Real.log T0 := by linarith
    have h2 : Real.exp (2 * Real.log T0) = T0 ^ 2 := by
      rw [show 2 * Real.log T0 = ((2 : ℕ) : ℝ) * Real.log T0 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact ((Real.exp_le_exp.mpr h1).trans_eq h2).trans hsq_le
  have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      1 + 2 * (1 + H1) / h ^ 2 := by
    have habs_sq_pos : 0 < |t| ^ 2 := by positivity
    have habs_sq_ge : 1 ≤ |t| ^ 2 := by nlinarith [ht10]
    have hzpow : |t| ^ (-2 : ℤ) = (|t| ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_two, sq]
    rw [hzpow]
    have h1 : (|t| ^ 2)⁻¹ * 1 ≤ 1 := by
      rw [mul_one]; exact inv_le_one_of_one_le₀ habs_sq_ge
    have h2 : (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 2 * (1 + H1) / h ^ 2 := by
      have hnum : 1 + Real.exp (h / 2) ≤ 2 * |t| ^ 2 := by linarith
      have h3 : (|t| ^ 2)⁻¹ * (1 + Real.exp (h / 2)) ≤ 2 := by
        rw [inv_mul_le_iff₀ habs_sq_pos]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + H1) / h ^ 2 by positivity)
      refine le_trans ?_ (h4.trans_eq (by ring))
      apply le_of_eq; ring
    linarith [show (|t| ^ 2)⁻¹ * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) =
      (|t| ^ 2)⁻¹ * 1 + (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) by ring]
  have hL_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t) =
      riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [DirichletCharacter.LFunction_modOne_eq]; rfl
  have hDt_eq : Real.log (((1 : ℕ) : ℝ) * (2 + |t|)) = Real.log (2 + |t|) := by simp
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) *
          ∫ u in Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re =
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) *
          ∫ u in Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re := by
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ 1
      rw [hn, map_one]
    rw [h1, mul_one]
  rw [hL_eq, hDt_eq, hsum_eq]
  have herr_pos1 : 0 ≤ H1 / h := div_nonneg hH1_nn hh0.le
  have herr_pos2 : 0 ≤ (1 + H1) / h ^ 2 := by positivity
  have hbr_le : 1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      3 * (1 + H1 / h + (1 + H1) / h ^ 2) := by
    have h2eq : 2 * (1 + H1) / h ^ 2 = 2 * ((1 + H1) / h ^ 2) := by ring
    linarith only [hPt_le, herr_pos1, herr_pos2, h2eq]
  have hC_mul : C0 * (1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤
      3 * C0 * (1 + H1 / h + (1 + H1) / h ^ 2) := by
    have := mul_le_mul_of_nonneg_left hbr_le hC0.le
    linarith only [this, show C0 * (3 * (1 + H1 / h + (1 + H1) / h ^ 2)) =
      3 * C0 * (1 + H1 / h + (1 + H1) / h ^ 2) by ring]
  linarith only [hinst, hC_mul]

private lemma window_ge_quarter_zeta {u : ℝ} (hu : |u| ≤ 1) :
    (1 / 4 : ℝ) ≤ if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2 := by
  by_cases h0 : u = 0
  · simp only [h0, ite_true]; norm_num
  · simp only [h0, ite_false]
    have hne : u / 4 ≠ 0 := div_ne_zero h0 (by norm_num)
    rw [← Real.sinc_of_ne_zero hne]
    have hb : |u / 4| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.pi_gt_three]
    have hc := Real.cos_le_sinc hb
    have hh := Real.one_sub_sq_div_two_le_cos (x := u / 4)
    have hsq : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u,
        mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
    nlinarith [sq_nonneg (Real.sinc (u / 4) - 1 / 2)]

private lemma zeta_mean_value_le {T N : ℝ}
    (hT : 10 ≤ T)
    (hDb : Real.exp 100 ≤ Real.log ((1 : ℕ) * T))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((1 : ℕ) * T) -
      (8 / 10 : ℝ) * Real.log ((1 : ℕ) * T) / Real.log (Real.log ((1 : ℕ) * T)))
    (F : ℕ →₀ ℂ) (hF : DirSuppBound F N) :
    hybridAvg 1 T T (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
  classical
  have hT0 : 0 < T := by linarith
  have hNT : N ≤ T := by
    have hlogT : Real.exp 100 ≤ Real.log T := by simpa using hDb
    have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)]) hlogT
    have hloglog_pos : 0 < Real.log (Real.log T) := Real.log_pos hlogT_gt1
    have hsub_pos : 0 ≤ (8 / 10 : ℝ) * Real.log T / Real.log (Real.log T) := by positivity
    have hlog_le : Real.log N ≤ Real.log T := by
      have h1 : Real.log ((1 : ℕ) * T) = Real.log T := by simp
      rw [h1] at hNlen
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by linarith), Real.exp_log hT0] at hexp
  let S := F.support
  have hS_prop : ∀ n ∈ S, 1 ≤ n ∧ Nat.Coprime n 1 := fun n hn =>
    ⟨(hF n hn).1, Nat.coprime_one_right n⟩
  let tc : ℝ := T + T / 2
  have hfejer := Conjectures.NegMoments.FejerFourierHybridIdentity 1 T tc S F
    le_rfl (by linarith) hS_prop
  dsimp only at hfejer
  let W (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2
  let G (m n : ℕ) : ℝ := ∑ d ∈ (1 : ℕ).divisors,
    if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (1 / d) : ℝ) * (Nat.totient d : ℝ) else 0
  let M (m n : ℕ) : ℝ := max 0 (1 - 2 * T * |Real.log ((n : ℝ) / (m : ℝ))|)
  let c (n : ℕ) : ℂ := F n * dirWave n tc
  have hfejer_eq : (1 / (4 * Real.pi * T)) *
      (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / T) * ‖dirEval 1 χ t F‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, (G m n * M m n) * (c m * star (c n)).re := by
    have hsum_prim : (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / T) * ‖dirEval 1 χ t F‖ ^ 2) =
        letI := Classical.propDecidable
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
          ∫ t : ℝ, (if (t - tc) / T = 0 then 1 else (Real.sin ((t - tc) / T / 4) / ((t - tc) / T / 4)) ^ 2) *
            ‖∑ n ∈ S, F n * χ (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
      refine Finset.sum_congr (by ext χ; simp [primSet]) fun χ _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      rfl
    rw [hsum_prim]
    refine hfejer.trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [G, M, c, dirWave]
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> rfl
  have hW_nn (u : ℝ) : 0 ≤ W u := by dsimp [W]; split_ifs <;> positivity
  have hW_int (χ : DirichletCharacter ℂ 1) :
      Integrable (fun t : ℝ => W ((t - tc) / T) * ‖dirEval 1 χ t F‖ ^ 2) := by
    have hcont : Continuous (fun t : ℝ => ‖dirEval 1 χ t F‖ ^ 2) :=
      (continuous_dirEval χ (fun n hn => (hF n hn).1)).norm.pow 2
    have hW_eq (t : ℝ) : W ((t - tc) / T) = Real.sinc (((t - tc) / T) / 4) ^ 2 := by
      dsimp [W]
      by_cases h0 : (t - tc) / T = 0
      · simp [h0]
      · simp only [h0, ite_false]
        rw [Real.sinc_of_ne_zero (div_ne_zero h0 (by norm_num))]
    simp_rw [hW_eq]
    have hsinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
      apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have h1 : Real.sinc x ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
      have h2 : (Real.sinc x * x) ^ 2 ≤ 1 := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
          nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
      nlinarith
    have hw1 : Integrable (fun t : ℝ => Real.sinc (((t - tc) / T) / 4) ^ 2) := by
      have hscale : Integrable (fun t : ℝ => Real.sinc ((1 / (4 * T)) * t) ^ 2) :=
        hsinc_int.comp_mul_left' (by positivity : (1 / (4 * T) : ℝ) ≠ 0)
      have hshift := hscale.comp_sub_right tc
      refine hshift.congr (Filter.Eventually.of_forall fun t => ?_)
      congr 2; ring
    refine hw1.mul_bdd (c := (∑ n ∈ S, ‖F n‖) ^ 2) hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, norm_dirWave (hS_prop n hn).1, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hhard : (1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2) ≤
      ∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / T) * ‖dirEval 1 χ t F‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [← integral_const_mul]
    have hcont : Continuous (fun t : ℝ => ‖dirEval 1 χ t F‖ ^ 2) :=
      (continuous_dirEval χ (fun n hn => (hF n hn).1)).norm.pow 2
    refine le_trans ?_ (setIntegral_le_integral (s := Icc T (T + T)) (hW_int χ)
      (Filter.Eventually.of_forall fun t => mul_nonneg (hW_nn _) (sq_nonneg _)))
    refine setIntegral_mono_on ((continuous_const.mul hcont).integrableOn_Icc)
      (hW_int χ).integrableOn measurableSet_Icc fun t ht => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply window_ge_quarter_zeta
    rw [abs_le]
    dsimp [tc]
    constructor
    · rw [le_div_iff₀ hT0]; linarith [ht.1]
    · rw [div_le_iff₀ hT0]; linarith [ht.2]
  have hG1 (m n : ℕ) : G m n = 1 := by
    dsimp [G]; simp
  have hM_off {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) (hne : m ≠ n) : M m n = 0 := by
    dsimp [M]
    apply max_eq_left
    have hm1 := (hF m hm).1
    have hn1 := (hF n hn).1
    have hmT : (m : ℝ) ≤ T := (hF m hm).2.trans hNT
    have hnT : (n : ℝ) ≤ T := (hF n hn).2.trans hNT
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_ge : 1 / T ≤ |Real.log ((n : ℝ) / (m : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have : m + 1 ≤ n := hlt
          have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
        rw [inv_div] at h1
        have h2 : 1 / T ≤ 1 - (m : ℝ) / (n : ℝ) := by
          have heq : 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by field_simp [hn0.ne']
          rw [heq]
          exact (one_div_le_one_div_of_le hn0 hnT).trans (div_le_div_of_nonneg_right hdiff hn0.le)
        exact (h2.trans h1).trans (le_abs_self _)
      · have hdiff : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have : n + 1 ≤ m := hgt
          have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
        rw [inv_div] at h1
        have h2 : 1 / T ≤ 1 - (n : ℝ) / (m : ℝ) := by
          have heq : 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by field_simp [hm0.ne']
          rw [heq]
          exact (one_div_le_one_div_of_le hm0 hmT).trans (div_le_div_of_nonneg_right hdiff hm0.le)
        have hsym : |Real.log ((n : ℝ) / (m : ℝ))| = |Real.log ((m : ℝ) / (n : ℝ))| := by
          rw [show (n : ℝ) / (m : ℝ) = ((m : ℝ) / (n : ℝ))⁻¹ by rw [inv_div], Real.log_inv, abs_neg]
        rw [hsym]
        exact (h2.trans h1).trans (le_abs_self _)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 * T by positivity)
    have heq : 2 * T * (1 / T) = 2 := by field_simp [hT0.ne']
    linarith
  have hrhs : ∑ m ∈ S, ∑ n ∈ S, (G m n * M m n) * (c m * star (c n)).re =
      ∑ m ∈ S, ‖F m‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (hF m hm).1; omega)
      have hMmm : M m m = 1 := by simp [M, div_self hm0]
      have hcm : (c m * star (c m)).re = ‖F m‖ ^ 2 := by
        change (c m * (starRingEnd ℂ) (c m)).re = _
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        dsimp [c]
        rw [norm_mul, norm_dirWave (hF m hm).1, mul_one]
      rw [hG1, hMmm, mul_one, one_mul, hcm]
    · intro n hn hne
      rw [hM_off hm hn hne.symm, mul_zero, zero_mul]
    · intro hnot; exact absurd hm hnot
  have h1 : (1 / (4 * Real.pi * T)) *
      ((1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2)) ≤
      ∑ m ∈ S, ‖F m‖ ^ 2 := by
    calc (1 / (4 * Real.pi * T)) *
          ((1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2))
        ≤ (1 / (4 * Real.pi * T)) *
          (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / T) * ‖dirEval 1 χ t F‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hhard (by positivity)
      _ = ∑ m ∈ S, ‖F m‖ ^ 2 := hfejer_eq.trans hrhs
  have havg_eq : hybridAvg 1 T T (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) =
      (1 / T) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2) := by
    unfold hybridAvg
    rw [primSet_one_card, Nat.cast_one, mul_one]
  rw [havg_eq]
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * Real.pi by positivity)
  have heq_lhs : 16 * Real.pi * ((1 / (4 * Real.pi * T)) *
      ((1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2))) =
      (1 / T) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + T), ‖dirEval 1 χ t F‖ ^ 2) := by
    field_simp [Real.pi_ne_zero, hT0.ne']
    ring
  rw [heq_lhs] at h2
  have hsum_nn : 0 ≤ ∑ m ∈ S, ‖F m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h2.trans (by nlinarith [Real.pi_pos, hsum_nn])

private lemma hybridAvg_dirEval_le_zeta {q : ℕ} {T b N : ℝ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T)
    (_hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (F : ℕ →₀ ℂ) (hF : DirSuppBound F N) :
    hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
  subst hq; subst hb
  exact zeta_mean_value_le hT hDb hN1 hNlen F hF

private lemma finsupp_support_finset_sum_subset_zeta {ι α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union_right ih)

private lemma hybridAvg_markov_zeta {q : ℕ} {T b N τ : ℝ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T)
    (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hτ : 0 < τ) (P X : ℕ →₀ ℂ) (m : ℕ)
    (hP1 : ∀ n ∈ P.support, 1 ≤ n) (hX1 : ∀ n ∈ X.support, 1 ≤ n)
    (hF : DirSuppBound (dirMul P (dirPow X m)) N) :
    hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * (32 * Real.pi * ∑ n ∈ (dirMul P (dirPow X m)).support,
        ‖dirMul P (dirPow X m) n‖ ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hXm1_all : ∀ k, ∀ n ∈ (dirPow X k).support, 1 ≤ n := by
    intro k
    induction k with
    | zero =>
      intro n hn; have h1 : n = 1 := (by simpa [dirPow] using hn); omega
    | succ k ih =>
      intro n hn
      unfold dirPow dirMul at hn
      rw [Finsupp.sum] at hn
      obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset_zeta _ _ hn)
      rw [Finsupp.sum] at hmem
      obtain ⟨c, hc, hmem2⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset_zeta _ _ hmem)
      have heq : n = a * c := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hmem2) (Finsupp.single_eq_of_ne hne)
      have ha1 := ih a ha
      have hc1 := hX1 c hc
      rw [heq]; exact Nat.mul_pos ha1 hc1
  have hXm1 : ∀ n ∈ (dirPow X m).support, 1 ≤ n := hXm1_all m
  have hF1 : ∀ n ∈ (dirMul P (dirPow X m)).support, 1 ≤ n := fun n hn => (hF n hn).1
  have hmono : hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => (1 / τ ^ 2) ^ m * ‖dirEval q χ t (dirMul P (dirPow X m))‖ ^ 2) := by
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      have hint1 : IntegrableOn (fun t : ℝ => ‖dirEval q χ t P‖ ^ 2) (Icc T (T + b)) :=
        ((continuous_dirEval χ hP1).norm.pow 2).integrableOn_Icc
      have hms : MeasurableSet {t : ℝ | τ < ‖dirEval q χ t X‖} :=
        (isOpen_lt continuous_const (continuous_dirEval χ hX1).norm).measurableSet
      have heq : (fun t : ℝ => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) =
          Set.indicator {t : ℝ | τ < ‖dirEval q χ t X‖} (fun t : ℝ => ‖dirEval q χ t P‖ ^ 2) := by
        ext t; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [heq]
      exact hint1.indicator hms
    · intro χ _
      exact ((continuous_const.mul ((continuous_dirEval χ hF1).norm.pow 2)).continuousOn).integrableOn_compact isCompact_Icc
    · intro χ _ t _
      by_cases hgt : τ < ‖dirEval q χ t X‖
      · simp only [hgt, ite_true]
        rw [dirEval_mul χ t hP1 hXm1, dirEval_pow χ t hX1 m, norm_mul, norm_pow, mul_pow]
        have h1 : (1 : ℝ) ≤ (1 / τ ^ 2) ^ m * (‖dirEval q χ t X‖ ^ m) ^ 2 := by
          have hge1 : 1 ≤ ‖dirEval q χ t X‖ / τ := (one_le_div hτ).mpr hgt.le
          have hsq1 : 1 ≤ (‖dirEval q χ t X‖ / τ) ^ 2 := one_le_pow₀ hge1
          have hm1 : 1 ≤ ((‖dirEval q χ t X‖ / τ) ^ 2) ^ m := one_le_pow₀ hsq1
          refine hm1.trans_eq ?_
          rw [div_pow, div_eq_mul_inv, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m, pow_mul,
            mul_comm, one_div]
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖dirEval q χ t P‖)
        linarith
      · simp only [hgt, ite_false]; positivity
  refine hmono.trans ?_
  rw [hybridAvg_const_mul]
  exact mul_le_mul_of_nonneg_left (hybridAvg_dirEval_le_zeta hq hb hT hprim hDb hN1 hNlen _ hF) (by positivity)

private lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  by_cases hN2 : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [this]
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 - 1 / (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]
        push_cast
        ring
    have hle : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hcast]
      have h1 : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, hn_pos.ne']
        ring
      rw [h1]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) hn_pos) (by nlinarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith [htele, hle, div_pos one_pos hN_pos]

private lemma norm_LFunction_two_lineS_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ 1 + 1 / (2 * η) := by
  have hre : 1 < (2 * lineS η t).re := by simp [lineS]; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries (χ ^ 2) hre]
  have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re (χ ^ 2) hre
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + 2 * η))) := by
    have h1 := Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * η) < -1)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h1
    by_cases hn : n = 0
    · simp [hn]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [ite_eq_right hn]
  have hle (n : ℕ) : ‖LSeries.term (fun k => (χ ^ 2) k) (2 * lineS η t) n‖ ≤
      if n = 0 then 0 else (n : ℝ) ^ (-(1 + 2 * η)) := by
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]
    · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, norm_div]
      have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      have hre_eq : (2 * lineS η t).re = 1 + 2 * η := by simp [lineS]; ring
      rw [hre_eq, Real.rpow_neg hnp.le, ← one_div]
      exact div_le_div_of_nonneg_right ((χ ^ 2).norm_le_one _) (Real.rpow_nonneg hnp.le _)
  refine (Summable.tsum_le_tsum hle hs.norm hdom).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun N => ?_
  by_cases hN2 : N ≤ 2
  · interval_cases N <;> simp [Finset.sum_range_succ]
    · positivity
    · positivity
    · linarith
  · have hsplit : Finset.range N = {0, 1} ∪ Finset.Icc 2 (N - 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega)]
    have h01 : ∑ x ∈ ({0, 1} : Finset ℕ), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η))) = 1 := by simp
    rw [h01]
    have htail : ∑ x ∈ Finset.Icc 2 (N - 1), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η))) ≤
        1 / (2 * η) := by
      have hint_term (n : ℕ) (hn : 2 ≤ n) :
          (n : ℝ) ^ (-(1 + 2 * η)) ≤
            (((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η) := by
        have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hle_ab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hcast]; linarith
        let F (x : ℝ) := -(x ^ (-(2 * η))) / (2 * η)
        have hFd (x : ℝ) (hx : x ∈ uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :
            HasDerivAt F (x ^ (-(1 + 2 * η))) x := by
          rw [uIcc_of_le hle_ab] at hx
          have hx0 : 0 < x := lt_of_lt_of_le hnm hx.1
          have hr := Real.hasDerivAt_rpow_const (p := -(2 * η)) (Or.inl hx0.ne')
          have h1 := (hr.neg).div_const (2 * η)
          refine h1.congr_deriv ?_
          have hex : -(2 * η) - 1 = -(1 + 2 * η) := by ring
          rw [hex]
          field_simp [hη.ne']
        have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + 2 * η))) (Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
          continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hnm hx.1).ne'
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable_of_Icc hle_ab)
        have hmono : (n : ℝ) ^ (-(1 + 2 * η)) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-(1 + 2 * η)) := by
          have hconst : (n : ℝ) ^ (-(1 + 2 * η)) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-(1 + 2 * η)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hcast]; ring
          rw [hconst]
          refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
            (hcont.intervalIntegrable_of_Icc hle_ab) fun x hx => ?_
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hnm hx.1) hx.2 (by linarith)
        rw [hftc] at hmono
        refine hmono.trans_eq ?_
        dsimp [F]
        ring
      have htele : ∀ M : ℕ, 2 ≤ M →
          ∑ n ∈ Finset.Icc 2 M, ((((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η)) =
          (1 - (M : ℝ) ^ (-(2 * η))) / (2 * η) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), ihm]
          have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
          rw [hcast]
          ring
      calc ∑ x ∈ Finset.Icc 2 (N - 1), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η)))
          ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
              ((((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 := (Finset.mem_Icc.mp hn).1
            rw [ite_eq_right (by omega)]
            exact hint_term n hn2
        _ = (1 - ((N - 1 : ℕ) : ℝ) ^ (-(2 * η))) / (2 * η) := htele (N - 1) (by omega)
        _ ≤ 1 / (2 * η) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg (N - 1)) (-(2 * η))]
    linarith

private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  by_cases hN2 : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) =
        2 * Real.sqrt (N : ℝ) - 2 := by
      induction N, hN2' using Nat.le_induction with
      | base => simp; ring
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          rw [div_le_iff₀ hsn]
          have hsq1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have hsq2 : (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hnm0]
          have hprod : 2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) - 1 := by
            have hnn : 0 ≤ 2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) := by positivity
            have hrhs : 0 ≤ 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              linarith
            nlinarith [sq_nonneg (2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) - (2 * (n : ℝ) - 1)),
              hsq2, hcast]
          nlinarith [hsq1, hprod]
      _ = 2 * Real.sqrt (N : ℝ) - 2 := htele
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith

private lemma pointwise_Y_cap_threshold {c C2BS CGW : ℝ} :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ D : ℝ, Dcap ≤ D →
        let K : ℝ := Real.log (1 + 1 / c)
        Real.exp 100 ≤ D ∧
        (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
        2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
        (K + Real.log D) / D < 1 / 10 := by
  let K : ℝ := Real.log (1 + 1 / c)
  have hsqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    have h1 := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq (le_max_left 0 b)] at h1
    exact (le_max_right 0 b).trans h1
  have hlog2_atTop : Filter.Tendsto (fun D : ℝ => (Real.log D) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Real.exp (max 1 b), fun x hx => ?_⟩
    have hl : max 1 b ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have h1 : (1 : ℝ) ≤ Real.log x := (le_max_left 1 b).trans hl
    have hb : b ≤ Real.log x := (le_max_right 1 b).trans hl
    nlinarith
  have ht1 : Filter.Tendsto (fun D : ℝ => (D + 2) * (K + Real.log D) / (Real.log D * D)) Filter.atTop (𝓝 1) := by
    have ha : Filter.Tendsto (fun D : ℝ => 1 + 2 / D) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hb : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hmul := ha.mul hb
    simp only [add_zero, zero_add, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : D ≠ 0 := by linarith
    have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
    field_simp [hD0, hl0]
  have ht2 : Filter.Tendsto (fun D : ℝ => 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D) Filter.atTop (𝓝 0) := by
    have hsqrt_div : Filter.Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) Filter.atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      have h2 := h1.comp hsqrt_atTop
      have h3 : Filter.Tendsto (fun D : ℝ => 2 * ((Real.log (Real.sqrt D)) ^ 1 / (1 * Real.sqrt D + 0)))
          Filter.atTop (𝓝 (2 * 0)) := h2.const_mul 2
      simp only [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
      have hD0 : 0 < D := by linarith
      rw [pow_one, one_mul, add_zero, Real.sqrt_eq_rpow, Real.log_rpow hD0, ← Real.sqrt_eq_rpow]
      ring
    have hinv_sqrt : Filter.Tendsto (fun D : ℝ => (1 + K) / Real.sqrt D) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsum : Filter.Tendsto (fun D : ℝ => 2 * C2BS * ((1 + K) / Real.sqrt D + Real.log D / Real.sqrt D))
        Filter.atTop (𝓝 (2 * C2BS * (0 + 0))) := (hinv_sqrt.add hsqrt_div).const_mul (2 * C2BS)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    have hs0 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
    field_simp [hs0, hD0.ne']
    rw [Real.sq_sqrt hD0.le]
    ring
  have ht3 : Filter.Tendsto (fun D : ℝ => CGW * (1 + (K + Real.log D) / Real.log D +
      (1 + K + Real.log D) / (Real.log D) ^ 2) / D) Filter.atTop (𝓝 0) := by
    have htop : Filter.Tendsto (fun D : ℝ => 1 + (K + Real.log D) / Real.log D +
        (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 (1 + 1 + 0)) := by
      have ha : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
      have ha' : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / Real.log D) Filter.atTop (𝓝 1) := by
        simpa only [zero_add] using ha.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
          have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
          field_simp [hl0])
      have hb : Filter.Tendsto (fun D : ℝ => (1 + K) / (Real.log D) ^ 2 + 1 / Real.log D) Filter.atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop hlog2_atTop).add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      have hb' : Filter.Tendsto (fun D : ℝ => (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 0) := by
        simpa only [add_zero] using hb.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
          have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
          field_simp [hl0])
      exact (tendsto_const_nhds.add ha').add hb'
    simpa using (htop.const_mul CGW).div_atTop Filter.tendsto_id
  have ht4 : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / D) Filter.atTop (𝓝 0) := by
    have hlogD : Filter.Tendsto (fun D : ℝ => Real.log D / D) Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have hsum : Filter.Tendsto (fun D : ℝ => K / D + Real.log D / D) Filter.atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).add hlogD
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    ring
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
      2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
      CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
      (K + Real.log D) / D < 1 / 10 := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 100),
      ht1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with D h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Dcap, hDcap⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max (Real.exp 100) Dcap, le_max_left _ _, fun D hD => hDcap D ((le_max_right _ _).trans hD)⟩

private lemma pointwise_Y_cap_zeta
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), q = 1 → b = T → 10 ≤ T → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) →
        Dcap ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * b) := by
  obtain ⟨CGW, hCGW, hGW⟩ := zeta_gw_uniform hGRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨Dcap, hDcap_e100, hDcap_ev⟩ := pointwise_Y_cap_threshold (c := c) (C2BS := C2BS) (CGW := CGW)
  let K : ℝ := Real.log (1 + 1 / c)
  have hK_nn : 0 ≤ K := Real.log_nonneg (by have h1c : (0 : ℝ) < 1 / c := (by positivity); linarith)
  refine ⟨Dcap, hDcap_e100, ?_⟩
  intro q _ T b η hq hb hT hDt_win hD hη_lo hη_hi flag χ hprim t ht
  set D : ℝ := Real.log ((q : ℝ) * b)
  obtain ⟨hD_e100, hb1, hb2, hb3, hb4⟩ := hDcap_ev D hD
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hD1 : 1 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hlogD_ge : 100 ≤ Real.log D := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_e100
  have hlogD_pos : 0 < Real.log D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  have hlogD_le_4D : Real.log D ≤ 4 * D := by
    have := Real.log_le_sub_one_of_pos hD_pos
    linarith
  have hGW_inst := hGW q χ T b η (Real.log D) t hq hb hT hη_pos (by linarith) hlogD_pos hlogD_le_4D ht
  dsimp only at hGW_inst
  set H1 : ℝ := HLoss (η * Real.log D)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη_pos hlogD_pos)
  have hH1_le : H1 ≤ K + Real.log D := by
    refine (HLoss_le_log_one_add_inv (mul_pos hη_pos hlogD_pos)).trans ?_
    have hinv : (η * Real.log D)⁻¹ ≤ D / c := by
      have h1 : c / D ≤ η * Real.log D := by
        have h1' : 1 ≤ Real.log D := by linarith
        nlinarith [hη_lo, hη_pos]
      calc (η * Real.log D)⁻¹ ≤ (c / D)⁻¹ := inv_anti₀ (div_pos hc hD_pos) h1
        _ = D / c := inv_div c D
    have h2 : 1 + (η * Real.log D)⁻¹ ≤ (1 + 1 / c) * D := by
      have : D / c = (1 / c) * D := by ring
      nlinarith [hinv, hD1, show (0 : ℝ) < 1 / c by positivity]
    calc Real.log (1 + (η * Real.log D)⁻¹)
        ≤ Real.log ((1 + 1 / c) * D) := Real.log_le_log (by positivity) h2
      _ = K + Real.log D := Real.log_mul (by positivity) hD_pos.ne'
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + 2 := by
    have h2t : 2 + |t| ≤ 3 * b := hDt_win t ht
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hb0 : 0 < b := by linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * b)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * b) := by
          rw [show (q : ℝ) * (3 * b) = 3 * ((q : ℝ) * b) by ring, Real.log_mul (by norm_num) (by positivity)]
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (3 / 2 : ℝ) * D := by
    have hDt_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |t|)) := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      exact Real.log_nonneg (by nlinarith [abs_nonneg t])
    have h1 : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (D + 2) * (K + Real.log D) / Real.log D := by
      apply div_le_div_of_nonneg_right _ hlogD_pos.le
      exact mul_le_mul hDt_le hH1_le hH1_pos.le (by linarith)
    have h2 : (D + 2) * (K + Real.log D) / Real.log D ≤ (3 / 2 : ℝ) * D := by
      rw [div_lt_iff₀ (mul_pos hlogD_pos hD_pos)] at hb1
      rw [div_le_iff₀ hlogD_pos]
      linarith
    exact h1.trans h2
  have hBS_inst := (hBS η (Real.log D) hη_pos (by linarith) hlogD_pos).2.2.2.2
  dsimp only at hBS_inst
  have hprime_term : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
      ((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ (1 / 10 : ℝ) * D := by
    rw [Real.exp_log hD_pos]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ n ∈ Finset.Icc 2 ⌊D⌋₊,
        ‖((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤
          C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnD : (n : ℝ) ≤ D := (Nat.le_floor_iff hD_pos.le).mp (Finset.mem_Icc.mp hn).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hl_le : Real.log (n : ℝ) ≤ Real.log D := Real.log_le_log hnp hnD
      have hgw := hBS_inst (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_eq : gwWeight η (Real.log D) (Real.log (n : ℝ)) =
          Real.log (n : ℝ) * (if |Real.log (n : ℝ)| ≤ Real.log D then
            2 * Real.pi * ∫ u in Icc η 2, Real.sinh ((Real.log D - |Real.log (n : ℝ)|) * u) /
              (Real.cosh (Real.log D * u) - 1) else 0) / (2 * Real.pi) := by
        unfold gwWeight
        rw [abs_of_pos hl_pos, ite_eq_left hl_le, ite_eq_left hl_le]
        field_simp [Real.pi_ne_zero]
      have hgw_nn : 0 ≤ gwWeight η (Real.log D) (Real.log (n : ℝ)) := hgw_eq ▸ hgw.1
      have hgw_ub : gwWeight η (Real.log D) (Real.log (n : ℝ)) ≤ C2BS * (1 + H1) := by
        refine (hgw_eq ▸ hgw.2.1).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hfrac_nn : 0 ≤ Real.log (n : ℝ) / Real.log D := div_nonneg hl_pos.le hlogD_pos.le
        have hfrac_le : Real.log (n : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD_pos).mpr hl_le
        have hprod_le : (Real.log (n : ℝ) / Real.log D) * (1 - Real.log (n : ℝ) / Real.log D) ≤ 1 := by
          nlinarith only [hfrac_nn, hfrac_le]
        have hH1_eq : -Real.log (1 - Real.exp (-(η * Real.log D))) = H1 := rfl
        rw [hH1_eq]
        nlinarith only [hH1_pos, hprod_le]
      have hwave : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
        have h1 := norm_dirWave (t := t) (show 1 ≤ n by omega)
        unfold dirWave at h1
        exact h1
      rw [norm_mul, norm_mul, hwave, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hgw_nn ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl_pos.le (Real.sqrt_nonneg _)))]
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl_pos.le
      have hsplit : gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) =
          gwWeight η (Real.log D) (Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (1 / Real.sqrt (n : ℝ)) := by ring
      rw [hsplit]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right hgw_nn hvm).trans hgw_ub
    calc ∑ n ∈ Finset.Icc 2 ⌊D⌋₊,
          ‖((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = C2BS * (1 + H1) * ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, (1 / Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ C2BS * (1 + H1) * (2 * Real.sqrt (⌊D⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le ⌊D⌋₊) (by positivity)
      _ ≤ C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) := by
          have hfl : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD_pos.le
          have h1 : C2BS * (1 + H1) ≤ C2BS * (1 + K + Real.log D) :=
            mul_le_mul_of_nonneg_left (by linarith only [hH1_le]) hC2BS.le
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl) (by norm_num))
            (by positivity) (by positivity)
      _ = 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D := by ring
      _ ≤ (1 / 10 : ℝ) * D := by
          rw [div_lt_iff₀ hD_pos] at hb2
          linarith
  have herr_term : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D := by
    have h1 : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hCGW.le
      have ha : H1 / Real.log D ≤ (K + Real.log D) / Real.log D :=
        div_le_div_of_nonneg_right hH1_le hlogD_pos.le
      have hb' : (1 + H1) / (Real.log D) ^ 2 ≤ (1 + K + Real.log D) / (Real.log D) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hH1_le]) (sq_nonneg _)
      linarith only [ha, hb']
    rw [div_lt_iff₀ hD_pos] at hb3
    linarith only [h1, hb3]
  have hneg_log : -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ (17 / 10 : ℝ) * D := by
    change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D -
        (∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
          ((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) at hGW_inst
    linarith only [hGW_inst, hDt_term, hprime_term, herr_term]
  rw [YVal_eq_neg_log_add hGRH flag χ hη_pos hη_hi t]
  cases flag
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    linarith
  · simp only [ite_true]
    have hL2_pos : 0 < ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ :=
      norm_pos_iff.mpr (LFunction_two_lineS_ne_zero χ hη_pos t)
    have hnum_le : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ (1 / 10 : ℝ) * D := by
      have h1 : 1 + 1 / (2 * η) ≤ (1 + 1 / c) * D := by
        have hinv : 1 / (2 * η) ≤ D / (2 * c) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hη_lo (show (0 : ℝ) ≤ 2 * D by positivity)
          have hl : 2 * D * (c / D) = 2 * c := by field_simp [hD_pos.ne']
          linarith
        have hhalf : D / (2 * c) ≤ (1 / c) * D := by
          have : (0 : ℝ) < D / c := div_pos hD_pos hc
          linarith [show D / (2 * c) = (1 / 2) * (D / c) by ring, show (1 / c) * D = D / c by ring]
        nlinarith [hD1, hinv, hhalf]
      have h2 := (Real.log_le_log hL2_pos (norm_LFunction_two_lineS_le χ hη_pos t)).trans
        (Real.log_le_log (by positivity) h1)
      rw [Real.log_mul (by positivity) hD_pos.ne'] at h2
      rw [div_lt_iff₀ hD_pos] at hb4
      linarith
    linarith

/-! ### Prime sum helpers & `leastJ` -/


private lemma sum_inv_n_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
        2 - 2 / Real.sqrt (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base =>
        simp
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          have hsnm : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm0
          have hsn_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by rw [hcast]; linarith)
          have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
            have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
            have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Real.mul_self_sqrt hnm0.le, hcast]
            nlinarith
          have hpos_sum : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
          have hsub_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
              1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
            field_simp [hsn.ne', hsnm.ne', hpos_sum.ne']
            linarith [hdiff]
          rw [hsub_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
              2 * (n : ℝ) := by nlinarith [hsn_le, hsq]
          nlinarith [mul_le_mul_of_nonneg_left h1 hsn.le]
      _ = 2 - 2 / Real.sqrt (N : ℝ) := htele
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]

private lemma sum_higher_primePow_le (F : Finset ℕ) :
    ∑ n ∈ F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ 8 := by
  classical
  let A := F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
  by_cases hAe : A = ∅
  · simp [A, hAe]
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
  let N := A.max' hAne
  have hrepr (n : ℕ) (hn : n ∈ A) :
      ∃ z : ℕ × ℕ, z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) ∧
        z.1 ^ (z.2 + 3) = n := by
    obtain ⟨_, hn2, hpp, hnP, hnSq⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hpn, k, hkn, hp, _, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 3 ≤ k := by
      by_contra hh
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hpk; omega
      have hk1 : k ≠ 1 := by intro h1; subst h1; simp at hpk; exact hnP (hpk ▸ hp)
      have hk2 : k ≠ 2 := by intro h2; subst h2; exact hnSq p hpn hp hpk.symm
      omega
    have hnN : n ≤ N := Finset.le_max' A n hn
    refine ⟨(p, k - 3), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn.trans hnN⟩, hp⟩,
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) :
      g' n ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) := by
    simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 3) = n := by
    simpa [g', hn] using hg2 n hn
  let G (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) * Real.sqrt (z.1 : ℝ))) * (3 / 4 : ℝ) ^ z.2
  have hterm (n : ℕ) (hn : n ∈ A) :
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ G (g' n) := by
    have hpr : (g' n).1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (hmem hn)).1).2
    have hp0 : (0 : ℝ) < (g' n).1 := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (g' n).1 := by exact_mod_cast hpr.two_le
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.1
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl0.le
    have hsqrt_ge : ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (4 / 3 : ℝ) ^ (g' n).2 ≤ Real.sqrt (n : ℝ) := by
      have hnc : (n : ℝ) = ((g' n).1 : ℝ) ^ ((g' n).2 + 3) := by exact_mod_cast (hid hn).symm
      have hrhs : Real.sqrt (n : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
        rw [hnc, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        have hexp : (((g' n).2 + 3 : ℕ) : ℝ) * (1 / 2) = (3 / 2 : ℝ) + ((g' n).2 : ℝ) * (1 / 2) := by
          push_cast; ring
        rw [hexp, Real.rpow_add hp0]
        have h32 : ((g' n).1 : ℝ) ^ (3 / 2 : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, Real.sqrt_eq_rpow]
        have hk2 : ((g' n).1 : ℝ) ^ (((g' n).2 : ℝ) * (1 / 2)) = (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
          rw [mul_comm, Real.rpow_mul hp0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        rw [h32, hk2]
      rw [hrhs]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by norm_num)
      have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [Real.sqrt_nonneg 2]
      exact h43.trans (Real.sqrt_le_sqrt hp2)
    have hdiv_le : 1 / Real.sqrt (n : ℝ) ≤ G (g' n) := by
      dsimp [G]
      have h34 : (3 / 4 : ℝ) ^ (g' n).2 = 1 / (4 / 3 : ℝ) ^ (g' n).2 := by
        rw [one_div, ← inv_pow]; norm_num
      rw [h34, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt_ge
    calc (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
        = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by ring
      _ ≤ 1 * (1 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right hvm (by positivity)
      _ = 1 / Real.sqrt (n : ℝ) := one_mul _
      _ ≤ G (g' n) := hdiv_le
  have hinj : Set.InjOn g' (A : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := hid hx
    have hy' := hid hy
    rw [hxy] at hx'
    exact hx'.symm.trans hy'
  calc ∑ n ∈ A, (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
      ≤ ∑ n ∈ A, G (g' n) := Finset.sum_le_sum hterm
    _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1), G z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [G]; positivity)
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        exact hmem hn
    _ = (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) *
          (∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [G]
        rw [← Finset.mul_sum]
    _ ≤ 2 * 4 := by
        have h1 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
            (sum_inv_n_sqrt_Icc_le N)
        have h2 : ∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k ≤ 4 := by
          have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
            (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
          rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num] at H
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 8 := by norm_num


private lemma gwWeight_eq_bs (η h y : ℝ) (hy : 0 < y) (hyh : y ≤ h) :
    gwWeight η h y = y * (if |y| ≤ h then 2 * Real.pi *
      ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0) / (2 * Real.pi) := by
  unfold gwWeight
  rw [abs_of_pos hy, ite_eq_left hyh, ite_eq_left hyh]
  field_simp [Real.pi_ne_zero]

private lemma primeAmp_eq_exp_div_sqrt {η : ℝ} {p : ℕ} (hp : 0 < p) :
    primeAmp η p = Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_sub]
  congr 1; ring

private lemma primeAmp_sq_eq_exp_div {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [primeAmp_eq_exp_div_sqrt hp, div_pow, ← Real.exp_nat_mul, Real.sq_sqrt hp0.le]
  congr 2; push_cast; ring

private lemma primeAmp_sq_eq_rpow {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = (p : ℝ) ^ (-(1 + 2 * η)) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1; push_cast; ring

private lemma PLong0_disjoint_PLayer (D w : ℝ) (i : ℕ) :
    Disjoint (PLayer D i) (PLong0 D w i) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

private lemma PLongJ_disjoint_PLayer {D w : ℝ} {i j : ℕ}
    (hz_w : D / (LLayer D i) ^ 4 < w) (hj : 1 ≤ j) :
    Disjoint (PLayer D i) (PLongJ w j) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨hpr, hgt, _⟩ := mem_primeBlock.mp hp2
  have hp_le : (p : ℝ) ≤ zLayer D i :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have hlp : Real.log (p : ℝ) ≤ D / (LLayer D i) ^ 4 := by
    rw [zLayer] at hp_le
    have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
    rwa [Real.log_exp] at this
  have hw0 : 0 < w := lt_of_le_of_lt (by have := hlp; linarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)]) hz_w
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

private lemma PLongJ_pairwise_disjoint {w : ℝ} (hw : 0 < w) (J : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ) (PLongJ w) := by
  intro j1 _ j2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨_, h1l, h1r⟩ := mem_primeBlock.mp hp1
  obtain ⟨_, h2l, h2r⟩ := mem_primeBlock.mp hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (((j1 + 1 : ℕ) : ℝ)) ≤ (j2 : ℝ) := by exact_mod_cast hlt
    have : (((j1 + 1 : ℕ) : ℝ) * w) ≤ (j2 : ℝ) * w := mul_le_mul_of_nonneg_right hle hw.le
    linarith
  · have hle : (((j2 + 1 : ℕ) : ℝ)) ≤ (j1 : ℝ) := by exact_mod_cast hgt
    have : (((j2 + 1 : ℕ) : ℝ) * w) ≤ (j1 : ℝ) * w := mul_le_mul_of_nonneg_right hle hw.le
    linarith

private lemma gw_sum_split {q : ℕ} (χ : DirichletCharacter ℂ q) {D η w : ℝ}
    {i J : ℕ} (hD : 10 ≤ D) (hw : 0 < w) (hz_w : D / (LLayer D i) ^ 4 < w) (hJ : 4 ≤ J) (t : ℝ) :
    let h : ℝ := (J : ℝ) * w
    let S_sq_long : Finset ℕ := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    let S_hi : Finset ℕ := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) +
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
  intro h S_sq_long S_hi
  have hD0 : 0 < D := by linarith
  have hz_lt_ew : zLayer D i < Real.exp w := Real.exp_lt_exp.mpr hz_w
  have hew_le_eh2 : Real.exp w ≤ Real.exp (h / 2) := by
    apply Real.exp_le_exp.mpr
    dsimp [h]
    have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have heh2_le_eh : Real.exp (h / 2) ≤ Real.exp h := by
    apply Real.exp_le_exp.mpr
    dsimp [h]
    have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hfl_z_w : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp w⌋₊ := Nat.floor_mono hz_lt_ew.le
  have hfl_z_h2 : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp (h / 2)⌋₊ := Nat.floor_mono (hz_lt_ew.le.trans hew_le_eh2)
  have hfl_w_h : ⌊Real.exp w⌋₊ ≤ ⌊Real.exp h⌋₊ := Nat.floor_mono (hew_le_eh2.trans heh2_le_eh)
  have hfl_z_h : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp h⌋₊ := hfl_z_w.trans hfl_w_h
  set S_h := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hdrop : ∑ n ∈ S_h, gwTerm χ η h t n = ∑ n ∈ S_h.filter IsPrimePow, gwTerm χ η h t n := by
    rw [← Finset.sum_filter_add_sum_filter_not S_h IsPrimePow]
    have h0 : ∑ n ∈ S_h.filter (fun n => ¬ IsPrimePow n), gwTerm χ η h t n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnp : ¬ IsPrimePow n := (Finset.mem_filter.mp hn).2
      have hvm : ArithmeticFunction.vonMangoldt n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
      simp [gwTerm, hvm]
    rw [h0, add_zero]
  rw [hdrop, ← Finset.sum_filter_add_sum_filter_not (S_h.filter IsPrimePow) Nat.Prime]
  have hpr_eq : (S_h.filter IsPrimePow).filter Nat.Prime = S_h.filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.isPrimePow⟩, h3⟩⟩
  rw [hpr_eq]
  have hnp_split : ∑ n ∈ (S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime), gwTerm χ η h t n =
      (∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2),
        gwTerm χ η h t n) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime))
      (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, S_hi, S_h, Finset.mem_Icc]
    constructor
    · intro ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, hnsq⟩
      refine ⟨⟨h2, hle⟩, h2, hpp, hnp, fun p hpn hp hsq => hnsq ⟨p, hpn, hp, hsq⟩⟩
    · intro ⟨⟨h2, hle⟩, _, hpp, hnp, hnsq⟩
      refine ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, fun ⟨p, hpn, hp, hsq⟩ => hnsq p hpn hp hsq⟩
  rw [hnp_split]
  have hpr_part : ∑ p ∈ S_h.filter Nat.Prime, gwTerm χ η h t p =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_h.filter Nat.Prime) (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : (S_h.filter Nat.Prime).filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_h, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h⟩, hp⟩, hle⟩⟩
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊))
      (fun p => p ≤ ⌊Real.exp w⌋₊)]
    have h2 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => p ≤ ⌊Real.exp w⌋₊) =
        PLong0 D w i := by
      ext p; simp only [Finset.mem_filter, S_h, PLong0, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨⟨⟨_, _⟩, hpr⟩, hgt⟩, hle⟩; exact ⟨⟨by omega, hle⟩, hpr⟩
      · intro ⟨⟨hgt, hle⟩, hpr⟩; exact ⟨⟨⟨⟨hpr.two_le, hle.trans hfl_w_h⟩, hpr⟩, by omega⟩, hle⟩
    have h3 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => ¬ p ≤ ⌊Real.exp w⌋₊) =
        (Finset.Ico 1 J).biUnion (PLongJ w) := by
      ext p
      simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico,
        PLongJ, mem_primeBlock]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, hpr⟩, _⟩, hgt⟩
        have hew_lt : Real.exp w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (by omega)
        have hw_lt : w < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hew_lt; rwa [Real.log_exp] at this
        have hp_le_eh : (p : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hlp_le : Real.log (p : ℝ) ≤ h := by
          have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le_eh; rwa [Real.log_exp] at this
        have h1_lt : (1 : ℝ) < Real.log (p : ℝ) / w := (one_lt_div hw).mpr hw_lt
        have hle_J : Real.log (p : ℝ) / w ≤ (J : ℝ) := (div_le_iff₀ hw).mpr hlp_le
        let k := ⌈Real.log (p : ℝ) / w⌉₊
        have hk2 : 2 ≤ k := by
          have : 1 < k := Nat.lt_ceil.mpr (by exact_mod_cast h1_lt)
          omega
        have hkJ : k ≤ J := Nat.ceil_le.mpr hle_J
        refine ⟨k - 1, ⟨by omega, by omega⟩, hpr, ?_, ?_⟩
        · have hlt : k - 1 < k := by omega
          have := Nat.lt_ceil.mp hlt
          exact (lt_div_iff₀ hw).mp this
        · have hadd : k - 1 + 1 = k := by omega
          rw [hadd]
          exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
      · intro ⟨j, ⟨hj1, hjJ⟩, hpr, hgt, hle⟩
        have hlp_le_h : Real.log (p : ℝ) ≤ h := by
          have hleJ : (((j + 1 : ℕ) : ℝ)) ≤ (J : ℝ) := by exact_mod_cast hjJ
          exact hle.trans (mul_le_mul_of_nonneg_right hleJ hw.le)
        have hp_le_eh : (p : ℝ) ≤ Real.exp h := by
          have := Real.exp_le_exp.mpr hlp_le_h
          rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hw_lt : w < Real.log (p : ℝ) := by
          have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          nlinarith
        have hew_lt : Real.exp w < (p : ℝ) := by
          have := Real.exp_lt_exp.mpr hw_lt
          rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hgt_w : ⌊Real.exp w⌋₊ < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hew_lt
        have hgt_z : ⌊zLayer D i⌋₊ < p := lt_of_le_of_lt hfl_z_w hgt_w
        refine ⟨⟨⟨⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_le_eh⟩, hpr⟩, by omega⟩, by omega⟩
    rw [h2, h3, Finset.sum_biUnion (PLongJ_pairwise_disjoint hw J), add_assoc]
  have hsq_part : ∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2), gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) := by
    let S_sq_pr := (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    have hbij : ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2) = S_sq_pr.image (fun p => p ^ 2) := by
      ext n
      simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_image, S_sq_pr]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, _⟩, _⟩, ⟨p, _, hp, hsq⟩⟩
        subst hsq
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hp2_le : (p : ℝ) ^ 2 ≤ (Real.exp (h / 2)) ^ 2 := by
            simpa [hsq_eq] using hp2_eh
          nlinarith [Real.exp_pos (h / 2), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        exact ⟨p, ⟨⟨hp.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_eh2⟩, hp⟩, rfl⟩
      · intro ⟨p, ⟨⟨_, hle⟩, hp⟩, hsq⟩
        subst hsq
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          push_cast
          rw [← hsq_eq]
          exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_eh2 2
        have hp2_ge : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        have hnp : ¬ (p ^ 2).Prime := Nat.Prime.not_prime_pow (by norm_num)
        refine ⟨⟨⟨⟨hp2_ge, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp2_eh⟩, hp.isPrimePow.pow (by norm_num)⟩, hnp⟩,
          ⟨p, by have := hp.two_le; nlinarith, hp, rfl⟩⟩
    rw [hbij, Finset.sum_image (fun x _ y _ hxy => by
      have : x * x = y * y := by simpa [sq] using hxy
      nlinarith)]
    rw [← Finset.sum_filter_add_sum_filter_not S_sq_pr (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : S_sq_pr.filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h2⟩, hp⟩, hle⟩⟩
    have h2 : S_sq_pr.filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊) = S_sq_long := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, S_sq_long, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨⟨_, hle⟩, hp⟩, hgt⟩; exact ⟨⟨by omega, hle⟩, hp⟩
      · intro ⟨⟨hgt, hle⟩, hp⟩; exact ⟨⟨⟨hp.two_le, hle⟩, hp⟩, by omega⟩
    rw [h1, h2]
  rw [hpr_part, hsq_part]
  ring

private lemma gwTerm_prime {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t p = ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  congr 2
  exact_mod_cast (show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) = gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by
    field_simp [hl0])

private lemma gwTerm_prime_sq {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t (p ^ 2) = ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
      χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
    push_cast; exact Real.sqrt_sq hp0.le
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, hlog2, hsq]
  congr 2
  exact_mod_cast (show gwWeight η h (2 * Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (2 * Real.log (p : ℝ) * (p : ℝ)) = gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) by
    field_simp [hl0, hp0.ne'])

private lemma flag_true_num_tail {D η c : ℝ} (hD : 10 ≤ D) (hc : 0 < c)
    (hη_lo : c / D ≤ η) (hη_hi : η ≤ 1 / 4) {i : ℕ} (hLi : 10 ≤ LLayer D i)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ zLayer D i < (p : ℝ)) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ 8 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
  have hD0 : 0 < D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_pos : 0 < LLayer D i := by linarith
  have hL1 : 1 ≤ LLayer D i := by linarith
  have hlogz_pos : 0 < D / (LLayer D i) ^ 4 := by positivity
  have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr hlogz_pos
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)]
  have hpart2 : ∑ p ∈ P.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤ 2 :=
    sum_prime_tail_damped_le hη_pos hη_hi _ fun p hp => by
      obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
      exact ⟨(hP p hpP).1, lt_of_not_ge hgt⟩
  have hpart1 : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
      6 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
    by_cases hcmp : D / (LLayer D i) ^ 4 ≤ 1 / η
    · have hle_inv : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
          ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := (hP p (Finset.mem_filter.mp hp).1).1
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hlogz_eq : Real.log (zLayer D i) = D / (LLayer D i) ^ 4 := Real.log_exp _
      have h2 := sum_inv_prime_gt_le (B := 1 / η) hz1 (by rwa [hlogz_eq])
        (P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)) fun p hp => by
          obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
          exact ⟨(hP p hpP).1, (hP p hpP).2, hle⟩
      rw [hlogz_eq] at h2
      have hratio : (1 / η) / (D / (LLayer D i) ^ 4) ≤ (LLayer D i) ^ 4 / c := by
        have h1 : 1 / η ≤ D / c := by
          rw [div_le_div_iff₀ hη_pos hc]
          have hmul := mul_le_mul_of_nonneg_left hη_lo hD0.le
          rw [mul_div_cancel₀ _ hD0.ne'] at hmul
          linarith
        have h2' := div_le_div_of_nonneg_right h1 hlogz_pos.le
        refine h2'.trans_eq ?_
        field_simp [hc.ne', hD0.ne', hL_pos.ne']
      have hlog_ratio : Real.log ((1 / η) / (D / (LLayer D i) ^ 4)) ≤ 4 * Real.log (LLayer D i) + |Real.log c| := by
        have hpos_l : 0 < (1 / η) / (D / (LLayer D i) ^ 4) := div_pos (by positivity) hlogz_pos
        have hl1 := Real.log_le_log hpos_l hratio
        rw [Real.log_div (by positivity) hc.ne', Real.log_pow] at hl1
        have : -Real.log c ≤ |Real.log c| := neg_le_abs _
        push_cast at hl1
        linarith
      linarith [hle_inv.trans h2]
    · have hemp : P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
        have hgt := (hP p hpP).2
        rw [zLayer] at hgt
        have hl := Real.log_lt_log (Real.exp_pos _) hgt
        rw [Real.log_exp] at hl
        linarith
      rw [hemp, Finset.sum_empty]
      have hlogL_nn : 0 ≤ Real.log (LLayer D i) := Real.log_nonneg hL1
      linarith [abs_nonneg (Real.log c)]
  linarith

private lemma SVal_eq_sum_PLayer {q : ℕ} {D η ε : ℝ} (hD : 10 ≤ D) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
  have hB (j : ℕ) : dirEval q χ t (BPoly D η ε j) =
      ∑ p ∈ QLayer D j,
        (((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t +
          (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
    unfold BPoly layerBPoly
    rw [dirEval_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dirEval_add, dirEval_single, dirEval_single]
  have hdisj : Set.PairwiseDisjoint (Finset.range (i + 1) : Set ℕ) (QLayer D) := by
    intro j1 hj1 j2 hj2 hne
    have hpw := QLayer_pairwise_disjoint hD i
    rw [List.pairwise_map] at hpw
    have h1 := Finset.mem_range.mp hj1
    have h2 := Finset.mem_range.mp hj2
    have hlist : ∀ a b : ℕ, a < b → b < i + 1 → Disjoint (QLayer D a) (QLayer D b) := by
      intro a b hab hb
      have hm1 : a ∈ List.range (i + 1) := List.mem_range.mpr (lt_trans hab hb)
      have hm2 : b ∈ List.range (i + 1) := List.mem_range.mpr hb
      have hidx : List.Pairwise (fun x y => x < y) (List.range (i + 1)) := List.pairwise_lt_range
      -- Actually direct proof from QLayer definition is 5 lines!
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have ha0 : a ≠ 0 := fun h0 => by subst h0; rw [QLayer_zero_empty hD] at hpa; exact Finset.notMem_empty _ hpa
      have hb0 : b ≠ 0 := by omega
      unfold QLayer at hpa hpb
      rw [ite_eq_right ha0] at hpa
      rw [ite_eq_right hb0] at hpb
      have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
      have hmono : ⌊zLayer D a⌋₊ ≤ ⌊zLayer D (b - 1)⌋₊ :=
        Nat.floor_mono (zLayer_mono (by linarith) (by omega))
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlist j1 j2 hlt h2
    · exact (hlist j2 j1 hgt h1).symm
  unfold SVal
  simp_rw [hB]
  rw [← Finset.sum_biUnion hdisj, QLayer_biUnion_eq_PLayer hD i, Finset.sum_add_distrib]

private lemma residual_short_sq_le {q : ℕ} {C3BS D η V : ℝ} {i J : ℕ}
    (hC3BS : 0 < C3BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_hi : V ≤ 2 * LLayer D i) (hJ4 : 4 ≤ J) (_hη0 : 0 < η)
    (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2) (hV0 : 0 < V)
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      |gwWeight η ((J : ℝ) * (D / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (D / V))) * (1 + HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let h : ℝ := (J : ℝ) * (D / V)
    (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS := by
  intro h
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  have h1pH1_h : (1 + HLoss (η * h)) / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rw [heq]; dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [hJH, div_pos hD0 hV0]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ p ∈ PLayer D i,
      ‖(((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t‖ ≤
        (1 : ℝ) / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpz : (p : ℝ) ≤ zLayer D i :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
      rw [zLayer] at hpz; have := Real.log_le_log hp0 hpz; rwa [Real.log_exp] at this
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith [hz_w, hJ4r]
    have hbs := hBS3 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    rw [norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
    set a1 := Real.exp (-(2 * η * Real.log (p : ℝ)))
    set a2 := Real.exp (-(4 * Real.log (p : ℝ)))
    set bw := gwWeight η h (2 * Real.log (p : ℝ))
    have habs_bs : |bw - (a1 - a2)| ≤ C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have e1 : -(η * (2 * Real.log (p : ℝ))) = -(2 * η * Real.log (p : ℝ)) := by ring
      have e2 : -(2 * (2 * Real.log (p : ℝ))) = -(4 * Real.log (p : ℝ)) := by ring
      simpa only [a1, a2, bw, e1, e2] using hbs
    have habs_diff : |a1 - bw| ≤ a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have htri : |a1 - bw| ≤ |bw - (a1 - a2)| + |a2| := by
        rw [show a1 - bw = -(bw - (a1 - a2)) + a2 by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [abs_of_pos (Real.exp_pos _)] at htri
      linarith
    have hexp4 : a2 / (2 * (p : ℝ)) ≤ 1 / ((p : ℝ) ^ 2) := by
      have h1 : a2 ≤ 1 / (p : ℝ) := by
        dsimp [a2]; rw [Real.exp_neg, one_div]
        apply inv_anti₀ hp0
        simpa [Real.exp_log hp0] using Real.exp_le_exp.mpr (show Real.log (p : ℝ) ≤ 4 * Real.log (p : ℝ) by linarith)
      calc a2 / (2 * (p : ℝ)) ≤ (1 / (p : ℝ)) / (2 * (p : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (1 / ((p : ℝ) ^ 2)) := by field_simp [hp0.ne']
        _ ≤ 1 / ((p : ℝ) ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
    have hsec : C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) ≤
        (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
      have hrew : C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) =
          C3BS * ((1 + HLoss (η * h)) / h) * (Real.log (p : ℝ) / (p : ℝ)) := by field_simp [hh0.ne', hp0.ne']
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left h1pH1_h hC3BS.le
      rw [mul_one_div] at h1
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg hl0.le hp0.le)
    calc |a1 - bw| / (2 * (p : ℝ))
        ≤ (a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h))) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right habs_diff (by positivity)
      _ = a2 / (2 * (p : ℝ)) + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) := add_div _ _ _
      _ ≤ 1 / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le ⌊zLayer D i⌋₊)
  have h2 : (C3BS / w) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 10 * C3BS := by
    have hsum := sum_log_div_prime_le_z (z := zLayer D i) (Real.one_le_exp (by positivity))
    rw [zLayer, Real.log_exp] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hC3BS.le hw0.le)
    refine hm.trans ?_
    have hrew : C3BS / w * (5 * (D / L ^ 4)) = 5 * C3BS * (V / L ^ 4) := by
      dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
    rw [hrew]
    have hVL4 : V / L ^ 4 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hV_hi, hLi, hL2, hL4eq]
    nlinarith
  linarith

private lemma residual_long_sq_le {q : ℕ} {C2BS D η V : ℝ} {i J : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hη0 : 0 < η) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (((J : ℝ) * (D / V)) / 2)⌋₊).filter Nat.Prime,
      gwTerm χ η ((J : ℝ) * (D / V)) t (p ^ 2)).re ≤
      C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log (LLayer D i)) := by
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  set S_sq_long := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_w : H1 / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, heq] using hJH
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [div_pos hD0 hV0]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hterm : ∀ p ∈ S_sq_long,
      ‖gwTerm χ η h t (p ^ 2)‖ ≤
        (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by
      have := Real.log_le_log hp0 hp_eh2; rw [Real.log_exp] at this; linarith
    have hbs := hBS2 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    have hgw_ub : gwWeight η h (2 * Real.log (p : ℝ)) ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) := by
      refine hbs.2.trans ?_
      apply mul_le_mul_of_nonneg_left _ hC2BS.le
      have h1m : 1 - 2 * Real.log (p : ℝ) / h ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ 2 * Real.log (p : ℝ) by linarith) hh0.le]
      have h1 : 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤
          2 * Real.log (p : ℝ) / h * H1 := by
        have hnn : 0 ≤ 2 * Real.log (p : ℝ) / h := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn h1m) hH1_pos.le
      have h2 : 2 * Real.log (p : ℝ) / h * H1 ≤ 2 * Real.log (p : ℝ) / w := by
        rw [show 2 * Real.log (p : ℝ) / h * H1 = 2 * Real.log (p : ℝ) * (H1 / h) by ring,
          div_eq_mul_inv (2 * Real.log (p : ℝ)) w]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hH1_w) (by linarith)
      change 1 + 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤ 1 + 2 * Real.log (p : ℝ) / w
      linarith
    rw [gwTerm_prime_sq χ hpr, norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hbs.1 (by positivity))]
    calc gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ))
        ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right hgw_ub (by positivity)
      _ = (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
          field_simp [hp0.ne', hw0.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv_sum : ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ 6 + 2 * (J : ℝ) + 6 * Real.log L := by
    have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogz_le : Real.log (zLayer D i) ≤ h / 2 := by
      rw [zLayer, Real.log_exp]; dsimp [h]; nlinarith [hz_w, hJ4r]
    have h1 := sum_inv_prime_gt_le hz1 hlogz_le S_sq_long fun p hp => by
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      refine ⟨hpr, (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1, ?_⟩
      have hle := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
      have := Real.log_le_log (by exact_mod_cast hpr.pos) hle; rwa [Real.log_exp] at this
    rw [zLayer, Real.log_exp] at h1
    have hratio : (h / 2) / (D / L ^ 4) ≤ (J : ℝ) * L ^ 3 := by
      have heq : (h / 2) / (D / L ^ 4) = ((J : ℝ) * L ^ 4) / (2 * V) := by
        dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      have : (J : ℝ) * L ^ 4 = (J : ℝ) * L ^ 3 * L := by ring
      nlinarith [hV_lo, show (0 : ℝ) < (J : ℝ) * L ^ 3 by positivity]
    have hlog_r : Real.log ((h / 2) / (D / L ^ 4)) ≤ (J : ℝ) + 3 * Real.log L := by
      have h1' := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul hJ0.ne' (by positivity), Real.log_pow] at h1'
      have hlogJ : Real.log (J : ℝ) ≤ (J : ℝ) := by linarith [Real.log_le_sub_one_of_pos hJ0]
      push_cast at h1'; linarith
    linarith
  have hlog_sum : ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (h / 2) := by
    have hsub : S_sq_long ⊆ (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
      have hpr := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _)).trans
      (sum_log_div_prime_le_z (Real.one_le_exp (by linarith)))
    rwa [Real.log_exp] at h1
  have hpart1 : (C2BS / 2) * ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ C2BS * (3 + (J : ℝ) + 3 * Real.log L) := by
    have := mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ C2BS / 2); linarith
  have hpart2 : (C2BS / w) * ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ C2BS * (3 * (J : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_sum (div_nonneg hC2BS.le hw0.le)
    have heq : (C2BS / w) * (5 * (h / 2)) = C2BS * ((5 / 2 : ℝ) * (J : ℝ)) := by
      dsimp [h]; field_simp [hw0.ne']
    rw [heq] at hm; nlinarith [hC2BS, hJ0]
  linarith

private lemma residual_deterministic_le_zeta
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
      l = 1 → b0 = T0 → 10 ≤ T0 → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log ((l : ℝ) * b0) →
      t ∈ Icc T0 (T0 + b0) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V : ℝ} {i J : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJ_le_V : (J : ℝ) ≤ V) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b)) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let L : ℝ := LLayer D i
    let ε : ℝ := if flag then (1 : ℝ) else -1
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    RVal flag D η i χ t ≤
      V - 2 * V / (J : ℝ) + C_det * (1 + (J : ℝ) + Real.log L) +
      (dirEval q χ t (UOv D η h i)).re +
      (dirEval q χ t (ULong0 D η w h i)).re +
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
  intro D L ε w h C_det
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_le_2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
  have hV_le_4D : V ≤ 4 * D := by linarith
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hV0]; linarith
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hh_ge1 : 1 ≤ h := by dsimp [h]; nlinarith
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]
    rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hL4 : V < L ^ 4 := by nlinarith [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left hL4 hD0
  have hH1_eq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, hH1_eq] using hJH
  have h1pH1_h : (1 + H1) / h ≤ 1 / w := by
    dsimp [h]
    rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hw0]
    nlinarith
  have hH1_h_le_VD : H1 / h ≤ V / D := by
    dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) hD0]
    have h1 : V * ((J : ℝ) * (D / V)) = (J : ℝ) * D := by field_simp [hV0.ne']
    rw [h1]
    nlinarith [hD0, hH1_le]
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + 2 := by
    have h2t : 2 + |t| ≤ 3 * b := hDt_win t ht
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hb0 : 0 < b := by linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * b)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * b) := by
          rw [show (q : ℝ) * (3 * b) = 3 * ((q : ℝ) * b) by ring, Real.log_mul (by norm_num) (by positivity)]
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ V - 2 * V / (J : ℝ) + 8 := by
    have hD_H1 : D * H1 / h ≤ V - 2 * V / (J : ℝ) := by
      have hl : D * H1 / h = H1 * (V / (J : ℝ)) := by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hJ0.ne']
      rw [hl]
      have h1 := mul_le_mul_of_nonneg_right hH1_le (div_nonneg hV0.le hJ0.le)
      refine h1.trans_eq ?_
      field_simp [hJ0.ne']
    have h2_H1 : 2 * H1 / h ≤ 8 := by
      have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
      linarith [show 2 * H1 / h = 2 * (H1 / h) by ring]
    have hDt_split : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ D * H1 / h + 2 * H1 / h := by
      have h1 := mul_le_mul_of_nonneg_right hDt_le (div_nonneg hH1_pos.le hh0.le)
      linarith [show Real.log ((q : ℝ) * (2 + |t|)) * H1 / h = Real.log ((q : ℝ) * (2 + |t|)) * (H1 / h) by ring,
        show (D + 2) * (H1 / h) = D * H1 / h + 2 * H1 / h by ring]
    linarith
  have hCGW_term : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 9 * CGW := by
    rw [mul_comm 9 CGW]
    apply mul_le_mul_of_nonneg_left _ hCGW.le
    have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
    have h2 : (1 + H1) / h ^ 2 ≤ 4 := by
      calc (1 + H1) / h ^ 2 = ((1 + H1) / h) / h := by ring
        _ ≤ (1 / w) / 1 := div_le_div₀ (by positivity) h1pH1_h zero_lt_one hh_ge1
        _ = 1 / w := div_one _
        _ ≤ 4 := by rw [div_le_iff₀ hw0]; linarith
    linarith
  have hh_le_4D : h ≤ 4 * D := by
    have h1 : h ≤ D := by
      dsimp [h, w]
      rw [show (J : ℝ) * (D / V) = ((J : ℝ) / V) * D by ring]
      exact mul_le_of_le_one_left hD0.le ((div_le_one hV0).mpr hJ_le_V)
    linarith
  have hGW_inst := hGW q χ T b η h t hq hb hT hη0 (by linarith) hh0 hh_le_4D ht
  dsimp only at hGW_inst
  change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
    Real.log ((q : ℝ) * (2 + |t|)) * H1 / h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
      CGW * (1 + H1 / h + (1 + H1) / h ^ 2) at hGW_inst
  have hsplit := gw_sum_split χ (η := η) hD hw0 hz_w hJ4 t
  dsimp only at hsplit
  have hBS_h := hBS η h hη0 (by linarith) hh0
  dsimp only at hBS_h
  have hS_decomp : SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) :=
    SVal_eq_sum_PLayer hD i χ t
  have hlong0_eq : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p) = dirEval q χ t (ULong0 D η w h i) := by
    unfold ULong0
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, gwTerm_prime χ hpr]
    unfold dLong; push_cast; ring
  have hlongJ_eq : ∀ j ∈ Finset.Ico 1 J,
      -(∑ p ∈ PLongJ w j, gwTerm χ η h t p) = dirEval q χ t (ULongJ η w h j) := by
    intro j _
    unfold ULongJ
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_primeBlock.mp hp).1
    rw [dirEval_single, gwTerm_prime χ hpr]
    unfold dLong; push_cast; ring
  have hlin_short_eq : -(∑ p ∈ PLayer D i, gwTerm χ η h t p) -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) =
      dirEval q χ t (UOv D η h i) +
      ∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t := by
    unfold UOv
    rw [dirEval_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, gwTerm_prime χ hpr, primeAmp_eq_exp_div_sqrt hpr.pos]
    unfold dOv; push_cast; ring
  have hlin_err_le : (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ p ∈ PLayer D i, ‖((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t‖ ≤ ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      rw [norm_mul, norm_mul, norm_dirWave hpr.one_le, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-(2 * Real.log (p : ℝ))) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]
      rw [hexp]
      have hs1 : 1 ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt hp1
      exact div_le_self (by positivity) hs1
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le ⌊zLayer D i⌋₊))
  have hshort_sq_le : (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS :=
    residual_short_sq_le hC3BS hD hLi hV_hi hJ4 hη0 hJH hV0
      (fun y hy hyh => (hBS_h y hy hyh).2.2) χ t
  have hlong_sq_le : -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime,
      gwTerm χ η h t (p ^ 2)).re ≤ C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) :=
    residual_long_sq_le hC2BS hD hLi hV_lo hV_hi hJ4 hη0 hJH
      (fun y hy hyh => let h' := hBS_h y hy hyh; ⟨h'.1, h'.2.1⟩) χ t
  have hhi_le : -(∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      gwTerm χ η h t n).re ≤ 8 * C2BS * (J : ℝ) := by
    set S_hi := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm : ∀ n ∈ S_hi,
        ‖gwTerm χ η h t n‖ ≤ (C2BS * (J : ℝ)) *
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) := by
      intro n hn
      have hIcc := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_eh : (n : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln_h : Real.log (n : ℝ) ≤ h := by
        have := Real.log_le_log hnp hn_eh; rwa [Real.log_exp] at this
      have hbs := hBS_h (Real.log (n : ℝ)) hl0 hln_h
      have hgw_ub : gwWeight η h (Real.log (n : ℝ)) ≤ C2BS * (J : ℝ) := by
        refine hbs.2.1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hH1_rfl : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
        rw [hH1_rfl]
        have hf0 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hl0.le hh0.le
        have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_h
        have hpr_le : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith only [hf0, hf1]
        nlinarith only [hH1_pos, hH1_le, hpr_le]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega : 1 ≤ n), mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hbs.1 ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl0.le (Real.sqrt_nonneg _)))]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hgw_ub (by positivity)
    calc ∑ n ∈ S_hi, ‖gwTerm χ η h t n‖
        ≤ ∑ n ∈ S_hi, (C2BS * (J : ℝ)) *
            (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (C2BS * (J : ℝ)) * ∑ n ∈ S_hi,
            ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ (C2BS * (J : ℝ)) * 8 := mul_le_mul_of_nonneg_left (sum_higher_primePow_le _) (by positivity)
      _ = 8 * C2BS * (J : ℝ) := by ring
  unfold RVal
  rw [YVal_eq_neg_log_add hGRH flag χ hη0 hη_hi t]
  have hre_split : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re =
      -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re -
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime, gwTerm χ η h t (p ^ 2)).re -
      (∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
        (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2), gwTerm χ η h t n).re := by
    rw [hsplit]
    simp only [Complex.add_re]; ring
  have hre_long0 : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re = (dirEval q χ t (ULong0 D η w h i)).re := by
    rw [← Complex.neg_re, hlong0_eq]
  have hre_longJ : -(∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re =
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Complex.neg_re, hlongJ_eq j hj]
  have hre_lin : -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re =
      (dirEval q χ t (UOv D η h i)).re +
      (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t).re := by
    have := congrArg Complex.re hlin_short_eq
    simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using this
  have hS_re : (SVal D η ε i χ t).re =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
    rw [hS_decomp, Complex.add_re]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  cases flag
  · dsimp only [ε] at hS_re
    simp only [Bool.false_eq_true, ite_false, add_zero] at hS_re ⊢
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [gwTerm_prime_sq χ hpr, primeAmp_sq_eq_exp_div hpr.pos]
        push_cast; ring
      simpa only [Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    dsimp only [C_det]
    have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]
  · dsimp only [ε] at hS_re
    simp only [ite_true] at hS_re ⊢
    have hnum := log_norm_LFunction_sq_le (t := t) χ hη0 hη_hi (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D / L ^ 4))
      (flag_true_num_tail hD hc hη_lo hη_hi hLi)
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re +
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) +
          (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hχ2 : (χ (p : ZMod q)) ^ 2 = χ ((p ^ 2 : ℕ) : ZMod q) := by
          push_cast; rw [map_pow]
        have hdw2 : dirWave p (2 * t) = dirWave (p ^ 2) t := by
          unfold dirWave
          have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
          have hp0r : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hp2_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hpr.ne_zero
          rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp2_ne]
          have hlog : Complex.log ((p ^ 2 : ℕ) : ℂ) = 2 * Complex.log (p : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0r.le]
            push_cast; rw [Real.log_pow]; push_cast; ring
          rw [hlog]; congr 1; push_cast; ring
        rw [gwTerm_prime_sq χ hpr, ← primeAmp_sq_eq_rpow hpr.pos, primeAmp_sq_eq_exp_div hpr.pos, hχ2, hdw2]
        push_cast; ring
      simpa only [Complex.add_re, Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    have hnum' : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re +
        (8 + 8 * Real.log L + 2 * |Real.log c|) + 5 := by
      simpa only [lineS, PLayer, zLayer] using hnum
    dsimp only [C_det]
    have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) +
        (8 + 8 * Real.log L + 2 * |Real.log c|) + 5 ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hnum', hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]

private lemma residual_cover_zeta
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
      l = 1 → b0 = T0 → 10 ≤ T0 → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log ((l : ℝ) * b0) →
      t ∈ Icc T0 (T0 + b0) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V : ℝ} {i J : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) ≤ V / (J : ℝ))
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b))
    (hR : V < RVal flag (Real.log ((q : ℝ) * b)) η i χ t) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ := by
  intro D w h
  have hJ_le_V : (J : ℝ) ≤ V := by
    have hD0 : 0 < D := by linarith
    have hL0 : 0 < LLayer D i := by linarith
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    have hlogL : 0 ≤ Real.log (LLayer D i) := Real.log_nonneg (by linarith)
    have h1 : (1 : ℝ) ≤ V / (J : ℝ) := by
      have hC1 : (1 : ℝ) ≤ 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c| := by
        linarith [hCGW, hC3BS, hC2BS, abs_nonneg (Real.log c)]
      have hF1 : (1 : ℝ) ≤ 1 + (J : ℝ) + Real.log (LLayer D i) := by linarith
      nlinarith [hdet_small]
    exact (one_le_div hJ0).mp h1
  have hdet := residual_deterministic_le_zeta hCGW hC2BS hC3BS hGW hBS hGRH hq hb hT hDt_win hc hD hη_lo hη_hi
    hLi hV_lo hV_hi hJ4 hJ_le_V hJH flag χ hprim ht
  dsimp only at hdet
  have hsum_gt : V / (J : ℝ) <
      ‖dirEval q χ t (UOv D η h i)‖ + ‖dirEval q χ t (ULong0 D η w h i)‖ +
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ := by
    have h1 : (dirEval q χ t (UOv D η h i)).re ≤ ‖dirEval q χ t (UOv D η h i)‖ := Complex.re_le_norm _
    have h2 : (dirEval q χ t (ULong0 D η w h i)).re ≤ ‖dirEval q χ t (ULong0 D η w h i)‖ := Complex.re_le_norm _
    have h3 : ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re ≤
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ :=
      Finset.sum_le_sum fun j _ => Complex.re_le_norm _
    have h2V : 2 * V / (J : ℝ) = 2 * (V / (J : ℝ)) := by ring
    linarith only [hR, hdet, hdet_small, h1, h2, h3, h2V]
  by_contra hnone
  have h1 : ‖dirEval q χ t (UOv D η h i)‖ ≤ V / (16 * (J : ℝ)) :=
    le_of_not_gt fun hc1 => hnone (Or.inl hc1)
  have h2 : ‖dirEval q χ t (ULong0 D η w h i)‖ ≤ V / (16 * (J : ℝ)) :=
    le_of_not_gt fun hc2 => hnone (Or.inr (Or.inl hc2))
  have h3 : ∀ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤
      V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := fun j hj =>
    le_of_not_gt fun hc3 => hnone (Or.inr (Or.inr ⟨j, hj, hc3⟩))
  have hinv_d : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((d : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun j => J - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
        dsimp only at heq
        omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        refine ⟨J - d, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · dsimp only; omega
    rw [hbij]
    have hsplit_1 : Finset.Icc 1 (J - 1) = insert 1 (Finset.Icc 2 (J - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_1, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one]
    linarith [sum_inv_sq_Icc_le (J - 1)]
  have h3sum : ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤ 2 * (V / (16 * (J : ℝ))) := by
    calc ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖
        ≤ ∑ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum h3
      _ = (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (V / (16 * (J : ℝ))) * 2 := mul_le_mul_of_nonneg_left hinv_d (by
          have hV0 : 0 < V := by linarith
          have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
          positivity)
      _ = 2 * (V / (16 * (J : ℝ))) := by ring
  have hVJ_pos : 0 < V / (J : ℝ) := div_pos (by linarith) (by exact_mod_cast (show 0 < J by omega))
  have h16 : V / (16 * (J : ℝ)) = (1 / 16 : ℝ) * (V / (J : ℝ)) := by ring
  linarith


private lemma integrableOn_ite_continuous {T b : ℝ} {P : ℝ → Prop} [DecidablePred P]
    {f : ℝ → ℝ} (hf : Continuous f) (hP : MeasurableSet {t : ℝ | P t}) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc T (T + b)) := by
  have heq : (fun t => if P t then f t else 0) = Set.indicator {t | P t} f := by
    ext t; simp [Set.indicator]
  rw [heq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hP


private lemma dirSuppBound_UOv (D η h : ℝ) (i : ℕ) :
    DirSuppBound (UOv D η h i) (zLayer D i) := by
  refine dirSuppBound_finset_sum (PLayer D i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma dirSuppBound_ULong0 (D η w h : ℝ) (i : ℕ) :
    DirSuppBound (ULong0 D η w h i) (Real.exp w) := by
  refine dirSuppBound_finset_sum (PLong0 D w i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2⟩

private lemma dirSuppBound_ULongJ (η w h : ℝ) (j : ℕ) :
    DirSuppBound (ULongJ η w h j) (Real.exp (((j + 1 : ℕ) : ℝ) * w)) := by
  refine dirSuppBound_finset_sum (PLongJ w j) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hpr, _, hle⟩ := mem_primeBlock.mp hp
  refine ⟨hpr.one_le, ?_⟩
  have := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this

private lemma dirSmooth_linear_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) :
    DirSmooth (∑ p ∈ Q, Finsupp.single p (d p)) Q := by
  refine dirSmooth_finset_sum Q _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  refine ⟨(hQ p hp).one_le, fun q hq => ?_⟩
  have hqp : q = p := by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.prime_dvd_prime_iff_eq hq_pr (hQ p hp)).mp hq_dvd
  rwa [hqp]

private lemma weighted_tail_thresholds {r θ c CGW C2BS C3BS C2H V0 : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H) :
    let ρ : ℝ := r / θ
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    let Jmax (L : ℝ) : ℝ := (1 / ρ) * Real.log (2 * L)
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ L : ℝ, Ltail ≤ L →
        V0 ≤ L / 2 ∧
        C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
        26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
        28 / L ^ 3 ≤ θ / 2 ∧
        1 / Real.log (L / 2) ≤ θ / 4 ∧
        1 ≤ (θ / 4) * (L / 2) ∧
        2 ≤ (θ / 2) * (L / 2) / Jmax L ∧
        Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
        Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
        1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
        (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
  intro ρ C_det Jmax
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hlog2L_atTop : Filter.Tendsto (fun L : ℝ => Real.log (2 * L)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
  have hlogL2_atTop : Filter.Tendsto (fun L : ℝ => Real.log (L / 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id)
  have hpow_log : ∀ k : ℕ, Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ k / L) Filter.atTop (𝓝 0) := by
    intro k
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 k one_ne_zero).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun L : ℝ => 2 * ((Real.log (2 * L)) ^ k / (1 * (2 * L) + 0)))
        Filter.atTop (𝓝 (2 * 0)) := h1.const_mul 2
    simp only [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
    have hL0 : L ≠ 0 := by linarith
    rw [one_mul, add_zero]
    field_simp [hL0]
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, V0 ≤ L / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * V0)] with L hL; linarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L := by
    have ht : Filter.Tendsto (fun L : ℝ => 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) *
        ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1))
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    rw [le_div_iff₀ hJpos]
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have hinner : 1 + Jmax L + Real.log L ≤ (1 + 1 / ρ + 1) * Real.log (2 * L) := by
      dsimp [Jmax]; nlinarith [hlog2L_ge, hlogL_le]
    have hprod : C_det * (1 + Jmax L + Real.log L) * Jmax L ≤
        (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 := by
      have hC : C_det ≤ |C_det| + 1 := by linarith [le_abs_self C_det]
      have h1' : C_det * (1 + Jmax L + Real.log L) ≤ (|C_det| + 1) * ((1 + 1 / ρ + 1) * Real.log (2 * L)) := by
        have hnn : 0 ≤ 1 + Jmax L + Real.log L := by
          have : 0 ≤ Real.log L := Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hL)
          linarith
        have ha := mul_le_mul_of_nonneg_right hC hnn
        have hb := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ |C_det| + 1)
        exact ha.trans hb
      have hm := mul_le_mul_of_nonneg_right h1' hJpos.le
      refine hm.trans_eq ?_; dsimp [Jmax]; ring
    have hlt' : 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 < L := by
      have hrew : 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * ((Real.log (2 * L)) ^ 2 / L) =
          (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2) / L := by ring
      rw [hrew, div_lt_iff₀ hL0] at hlt; linarith
    linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) := by
    have ht : Filter.Tendsto (fun L : ℝ => 260 * ((Real.log (2 * L)) ^ 1 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 1).const_mul 260
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ (by positivity) hlog2L_pos]
    have hlt' : 260 * Real.log (2 * L) < L := by
      rw [pow_one, mul_div_assoc', div_lt_iff₀ hL0] at hlt; linarith
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 28 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (56 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLθ : 56 / θ ≤ L := (le_max_right ..).trans hL
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h56 : 56 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left hLθ hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, 1 / Real.log (L / 2) ≤ θ / 4 := by
    filter_upwards [(tendsto_const_nhds.div_atTop hlogL2_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < θ / 4))]
      with L hL; exact hL.le
  have h6 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ (θ / 4) * (L / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (8 / θ)] with L hL
    have := mul_le_mul_of_nonneg_left hL hθ0.le
    rw [mul_div_cancel₀ _ hθ0.ne'] at this; linarith
  have h7 : ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ (θ / 2) * (L / 2) / Jmax L := by
    have ht : Filter.Tendsto (fun L : ℝ => (8 / (θ * ρ)) * ((Real.log (2 * L)) ^ 1 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 1).const_mul (8 / (θ * ρ))
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    rw [le_div_iff₀ hJpos]
    rw [pow_one, mul_div_assoc', div_lt_iff₀ hL0] at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ θ / 4)
    have hl : (θ / 4) * (8 / (θ * ρ) * Real.log (2 * L)) = 2 * Jmax L := by
      dsimp [Jmax]; field_simp [hθ0.ne', hρ0.ne']; ring
    linarith
  have h8 : ∀ᶠ L : ℝ in Filter.atTop, Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have heq : Real.log (2 * L) * Jmax L / (L / 2) = (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L) := by
      dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne']
    linarith
  have h9 : ∀ᶠ L : ℝ in Filter.atTop, Jmax L ≤ Real.exp ((L / 2) / Jmax L) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    have hle1 : Jmax L ≤ (L / 2) / Jmax L := by
      rw [le_div_iff₀ hJpos]
      have hrew : (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L) = (Jmax L * Jmax L) / (L / 2) := by
        dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne']
      rw [hrew, div_lt_iff₀ (by positivity)] at hlt
      linarith
    exact hle1.trans (by linarith [Real.add_one_le_exp ((L / 2) / Jmax L)])
  have h10 : ∀ᶠ L : ℝ in Filter.atTop,
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 3).const_mul (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * (r + 3))))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have h86 : 8 + 6 * Real.log L ≤ 14 * Real.log (2 * L) := by linarith
    have hstep : 1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤
        (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L) := by
      have hm := mul_le_mul_of_nonneg_left h86 (by positivity : 0 ≤ 1024 * C2BS ^ 2 * (Jmax L) ^ 2)
      have hd := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ L / 2)
      refine hd.trans_eq ?_; dsimp [Jmax]; field_simp [hL0.ne']; ring
    exact hstep.trans hlt.le
  have h11 : ∀ᶠ L : ℝ in Filter.atTop,
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    have ht : Filter.Tendsto (fun L : ℝ => (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 2).const_mul (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * (r + 3))))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hL7 : L ≤ L ^ 7 := by
      have h1' : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
      have : L ^ 7 = L * L ^ 6 := by ring
      nlinarith
    have hstep : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤
        (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L) := by
      have hrew : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) =
          (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L ^ 7) := by
        dsimp [Jmax]; field_simp [hL0.ne']
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hL0 hL7
    exact hstep.trans hlt.le
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      V0 ≤ L / 2 ∧
      C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
      26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
      28 / L ^ 3 ≤ θ / 2 ∧
      1 / Real.log (L / 2) ≤ θ / 4 ∧
      1 ≤ (θ / 4) * (L / 2) ∧
      2 ≤ (θ / 2) * (L / 2) / Jmax L ∧
      Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
      Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with L p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max 100 L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩

private lemma weighted_tail_UOv {q : ℕ} {T b η V r θ C3BS C2H Mbound ε : ℝ} {i J m0 : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hθ0 : 0 < θ) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H)
    (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hm0_pos : 1 ≤ m0) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_ov : 28 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hUov_base : (1024 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ^ 2 /
      (LLayer (Real.log ((q : ℝ) * b)) i) ^ 2) * (C2H * (140 * C3BS ^ 2 / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 5)) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      |gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 + HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hl2_ov : ∑ n ∈ (dirMul (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * b)) η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) i) m0)).support,
      ‖dirMul (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * b)) η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) i) m0) n‖ ^ 2 ≤
      Mbound * (C2H * ((m0 : ℝ) * (∑ p ∈ PLayer (Real.log ((q : ℝ) * b)) i,
        ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) p‖ ^ 2) +
        (∑ p ∈ PLayer (Real.log ((q : ℝ) * b)) i,
          ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let h : ℝ := (J : ℝ) * (D / V)
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv D η h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0))
      (Real.exp (28 * D / L ^ 3)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_UOv D η h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm2L : (m0 : ℝ) ≤ 2 * L := hm0_le_V.trans hV_hi
    have hterm : (m0 : ℝ) * (D / L ^ 4) ≤ 2 * D / L ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hm2L (by positivity : 0 ≤ D / L ^ 4)
      refine hm.trans_eq ?_; field_simp [hL0.ne']
    change 26 * D / L ^ 3 + (m0 : ℝ) * (D / L ^ 4) ≤ 28 * D / L ^ 3
    linarith [show 26 * D / L ^ 3 + 2 * D / L ^ 3 = 28 * D / L ^ 3 by ring]
  have hmk := hybridAvg_markov_zeta (T := T) hq hb hT hprim hDb_e100 (Real.one_le_exp (by positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hUOv_1 hsupp
  refine hmk.trans ?_
  have hov_b := UOv_l2_bounds hC3BS hD_ge10 hη0 hη_hi hLi hV_lo hV_hi hJ4 hJH hBS3
  change (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ≤ 10 * C3BS / L ^ 3 ∧
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2) ≤ 20 * C3BS ^ 2 / L ^ 6 at hov_b
  have hinner : C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) ≤ C2H * (140 * C3BS ^ 2 / L ^ 5) := by
    apply mul_le_mul_of_nonneg_left _ hC2H.le
    have ha : (m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 40 * C3BS ^ 2 / L ^ 5 := by
      have hm := mul_le_mul (hm0_le_V.trans hV_hi) hov_b.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine hm.trans_eq ?_; field_simp [hL0.ne']; ring
    have hb' : (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 100 * C3BS ^ 2 / L ^ 5 := by
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hov_b.1 2
      refine hsq.trans ?_
      have hrew : (10 * C3BS / L ^ 3) ^ 2 = 100 * C3BS ^ 2 / L ^ 6 := by ring
      rw [hrew]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : L ^ 6 = L ^ 5 * L := by ring
      nlinarith [show (0 : ℝ) < L ^ 5 by positivity]
    linarith [show 40 * C3BS ^ 2 / L ^ 5 + 100 * C3BS ^ 2 / L ^ 5 = 140 * C3BS ^ 2 / L ^ 5 by ring]
  have htau : 1 / (V / (16 * (J : ℝ))) ^ 2 ≤ 1024 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 / L ^ 2 := by
    have hrew : 1 / (V / (16 * (J : ℝ))) ^ 2 = 256 * (J : ℝ) ^ 2 / V ^ 2 := by
      field_simp [hV0.ne', hJ0.ne']; ring
    rw [hrew]
    have hnum : (J : ℝ) ^ 2 ≤ ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 := pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2
    have hden : (L / 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV_lo 2
    have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 256))
      (by positivity) hden
    refine h1.trans_eq ?_; ring
  have hinner_nn : 0 ≤ C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) :=
    mul_nonneg hC2H.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ≤ Real.exp (-(2 / θ) * (r + 3)) :=
    (mul_le_mul htau hinner hinner_nn (by positivity)).trans hUov_base
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hinner_nn) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2_ov (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULong0 {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J m0 : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hθ0 : 0 < θ) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hm0_le : (m0 : ℝ) ≤ (θ - 1 / Real.log V) * V) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hU0_base : 1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ^ 2 *
      (8 + 6 * Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) / (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 i
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0 D η w h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0))
      (Real.exp (26 * D / L ^ 3 + (θ - 1 / Real.log V) * D)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp hw0.le) (dirSuppBound_ULong0 D η w h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hm0_le hw0.le
    have heq : (θ - 1 / Real.log V) * V * w = (θ - 1 / Real.log V) * D := by dsimp [w]; field_simp [hV0.ne']
    linarith
  have hmk := hybridAvg_markov_zeta (T := T) hq hb hT hprim hDb_e100
    (Real.one_le_exp (by have : 0 ≤ (θ - 1 / Real.log V) * D := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hULong0_1 hsupp
  refine hmk.trans ?_
  have hdisj := dirMul_l2_disjoint hP_smooth
    (dirSmooth_pow (dirSmooth_linear_sum (Q := PLong0 D w i)
      (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h)) m0)
    (PLong0_disjoint_PLayer D w i)
  have hlin := linear_pow_l2_le (Q := PLong0 D w i)
    (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h) m0
  have hl2_0 := ULong0_l2_bound hC2BS hD_ge10 hLi hV_lo hV_hi hJ4 hJH hBS2
  dsimp only at hl2_0
  have hfac_le : (m0.factorial : ℝ) ≤ V ^ m0 := by
    have h1 : (m0.factorial : ℝ) ≤ (m0 : ℝ) ^ m0 := by exact_mod_cast Nat.factorial_le_pow m0
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_V m0)
  have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
      ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2 ≤
      Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0 := by
    unfold ULong0
    rw [hdisj, mul_pow]
    have ha : ∑ n ∈ (dirPow (∑ p ∈ PLong0 D w i, Finsupp.single p (dLong η h p)) m0).support,
        ‖dirPow (∑ p ∈ PLong0 D w i, Finsupp.single p (dLong η h p)) m0 n‖ ^ 2 ≤
        V ^ m0 * (4 * C2BS ^ 2 * (8 + 6 * Real.log L)) ^ m0 :=
      hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_0 m0)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m0) (pow_nonneg hV0.le m0))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have h86_nn : 0 ≤ 8 + 6 * Real.log L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)]
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ≤
      Real.exp (-(2 / θ) * (r + 3)) := by
    have hrew : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) =
        1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) / V := by
      field_simp [hV0.ne', hJ0.ne']; ring
    rw [hrew]
    have hnum : 1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) ≤
        1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 * (8 + 6 * Real.log L) := by
      have hsq := pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) h86_nn
    exact (div_le_div₀ (by positivity) hnum (by positivity) hV_lo).trans hU0_base
  have hpow := pow_le_pow_left₀ (by positivity) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULongJ_single {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J j : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) /
        (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤ 1)
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  set s : ℝ := Real.log V
  let ρ : ℝ := r / θ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
  have hCblock_pos : 0 < C_block := lt_of_lt_of_le (Real.exp_pos 1) hCblock_ge
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
  have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
  have hκ_leρ : κ ≤ ρ / 2 := min_le_right _ _
  have hC'_pos : 0 < C' := by
    have h1 : 1 ≤ Real.log C_block := by
      have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C']; linarith only [h1, h2]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 i
  have hθms_le1 : θ - 1 / s ≤ 1 := by linarith only [hθ1, div_nonneg zero_le_one hs_pos.le]
  set d : ℝ := ((J - j : ℕ) : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
  have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  let mj : ℕ := ⌊(θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)⌋₊
  have hmj_le : (mj : ℝ) ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hmj_le_Vj : (mj : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) :=
    hmj_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hθms_le1, hV0]) hj1_pos.le)
  have hULongJ_1 : ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun n hn => (dirSuppBound_ULongJ η w h j n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj))
      (Real.exp (26 * D / L ^ 3 + (θ - 1 / s) * D)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_ULongJ η w h j) mj)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hmj_le (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * w)
    have heq : (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = (θ - 1 / s) * D := by
      dsimp [w]; field_simp [hj1_pos.ne', hV0.ne']
    change 26 * D / L ^ 3 + (mj : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 26 * D / L ^ 3 + (θ - 1 / s) * D
    linarith only [hm, heq]
  have hmk := hybridAvg_markov_zeta (T := T) hq hb hT hprim hDb_e100
    (Real.one_le_exp (by have : 0 ≤ (θ - 1 / s) * D := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ) * d ^ 2)) _ _ mj hP_1 hULongJ_1 hsupp
  refine hmk.trans ?_
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hLi]
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hL4 : V < L ^ 4 := by nlinarith only [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left hL4 hD0
  have hdisj := dirMul_l2_disjoint hP_smooth
    (dirSmooth_pow (dirSmooth_linear_sum (Q := PLongJ w j)
      (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h)) mj)
    (PLongJ_disjoint_PLayer hz_w hj1)
  have hlin := linear_pow_l2_le (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h) mj
  have hl2_j := ULongJ_l2_bound hC2BS hD_ge10 hη0 hV0 hV_le_4D hJ4 hj1 hjJ hJH hBS2
  dsimp only at hl2_j
  have hfac_le : (mj.factorial : ℝ) ≤ (V / ((j + 1 : ℕ) : ℝ)) ^ mj := by
    have h1 : (mj.factorial : ℝ) ≤ (mj : ℝ) ^ mj := by exact_mod_cast Nat.factorial_le_pow mj
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmj_le_Vj mj)
  have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj)).support,
      ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2 ≤
      Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj := by
    unfold ULongJ
    rw [hdisj, mul_pow]
    have ha : ∑ n ∈ (dirPow (∑ p ∈ PLongJ w j, Finsupp.single p (dLong η h p)) mj).support,
        ‖dirPow (∑ p ∈ PLongJ w j, Finsupp.single p (dLong η h p)) mj n‖ ^ 2 ≤
        (V / ((j + 1 : ℕ) : ℝ)) ^ mj * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2) ^ mj :=
      hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_j mj)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) mj) (by positivity))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have hbase_le : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
      ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ≤
      C_block * d ^ 6 / V := by
    have hd_ne : d ≠ 0 := by linarith only [hd1]
    have hrew : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
        ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) =
        (256 * 60 * C2BS ^ 2) * d ^ 6 / V := by
      field_simp [hV0.ne', hJ0.ne', hd_ne, hj1_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV0.le
  have h6logd : 6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) := by
    have h1 : Real.log d = Real.log ((κ / 6) * d) + Real.log (6 / κ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hκ0.ne']
    have h2 : Real.log ((κ / 6) * d) ≤ (κ / 6) * d - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith only [h1, h2, hκ_le1]
  have hslope : κ ≤ (s - C') / (J : ℝ) := by
    rw [le_div_iff₀ hJ0]
    have h12 : 0 < 12 / θ := div_pos (by norm_num) hθ0
    have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
    nlinarith only [hgap', hκ_leρ, hJ0, h12, hρ0]
  have hgap_j : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) ≤ s - 6 * Real.log d - Real.log C_block := by
    have hrel : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - (d - 1) := by rw [hd_eq]; push_cast; ring
    have hrew : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) = (s - C') - (d - 1) * ((s - C') / (J : ℝ)) := by
      rw [hrel]; field_simp [hJ0.ne']
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_left hslope (show 0 ≤ d - 1 by linarith only [hd1])
    dsimp [C'] at h6logd ⊢
    linarith only [hm, h6logd]
  have hgap_pos : 0 < s - 6 * Real.log d - Real.log C_block := by
    have hsc' : 0 < s - C' := by
      have : 0 < (J : ℝ) * κ := mul_pos hJ0 hκ0
      rw [le_div_iff₀ hJ0] at hslope; linarith only [this, hslope]
    exact lt_of_lt_of_le (div_pos (mul_pos hj1_pos hsc') hJ0) hgap_j
  have hgap_le_s : s - 6 * Real.log d - Real.log C_block ≤ s := by
    have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have h2 : 0 ≤ Real.log C_block := Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hCblock_ge)
    linarith only [h1, h2]
  have hexp_base : (C_block * d ^ 6 / V) ^ mj ≤ Real.exp (-r * V - 10 * V / (J : ℝ)) := by
    have heq_base : C_block * d ^ 6 / V = Real.exp (-(s - 6 * Real.log d - Real.log C_block)) := by
      have h1 : Real.exp (-(s - 6 * Real.log d - Real.log C_block)) =
          Real.exp (Real.log C_block) * Real.exp (6 * Real.log d) / Real.exp s := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rw [h1, Real.exp_log hCblock_pos, Real.exp_log hV0,
        show (6 : ℝ) * Real.log d = ((6 : ℕ) : ℝ) * Real.log d by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity : 0 < d ^ 6)]
    rw [heq_base, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmj_sub : (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) - 1 < (mj : ℝ) := Nat.sub_one_lt_floor _
    have hprod_lb : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') - s ≤
        (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) := by
      have h1 : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) - 1) * (s - 6 * Real.log d - Real.log C_block) ≤
          (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) :=
        mul_le_mul_of_nonneg_right hmj_sub.le hgap_pos.le
      have h2 : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) ≤
          ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (s - 6 * Real.log d - Real.log C_block) :=
        mul_le_mul_of_nonneg_left hgap_j (by positivity)
      have hrew : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) =
          ((θ - 1 / s) * V / (J : ℝ)) * (s - C') := by field_simp [hj1_pos.ne', hJ0.ne']
      rw [hrew] at h2
      linarith only [h1, h2, hgap_le_s]
    have hθ_part : r * V + 12 * V / (J : ℝ) ≤ (θ * V / (J : ℝ)) * (s - C') := by
      have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
      have h1 : ρ * (J : ℝ) + 12 / θ ≤ s - C' := by linarith only [hgap']
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ * V / (J : ℝ))
      have heq : θ * V / (J : ℝ) * (ρ * (J : ℝ) + 12 / θ) = r * V + 12 * V / (J : ℝ) := by
        dsimp [ρ]; field_simp [hθ0.ne', hJ0.ne']
      linarith only [hm, heq]
    have h1s_part : (1 / s * V / (J : ℝ)) * (s - C') ≤ V / (J : ℝ) := by
      have h1 : (s - C') / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith only [hC'_pos])
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ V / (J : ℝ))
      have heq : 1 / s * V / (J : ℝ) * (s - C') = V / (J : ℝ) * ((s - C') / s) := by ring
      linarith only [hm, heq]
    have hs_part : s ≤ V / (J : ℝ) := by
      have h1 : s * (J : ℝ) / V ≤ 1 := by
        have hlog2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hLi])
        have ha : s * (J : ℝ) ≤ Real.log (2 * L) * ((1 / ρ) * Real.log (2 * L)) :=
          mul_le_mul hs_le_log2L hJ_le_Jmax hJ0.le hlog2L_nn
        have hrhs_nn : 0 ≤ Real.log (2 * L) * ((1 / ρ) * Real.log (2 * L)) :=
          mul_nonneg hlog2L_nn (mul_nonneg (div_nonneg zero_le_one hρ0.le) hlog2L_nn)
        exact (div_le_div₀ hrhs_nn ha (by linarith only [hLi]) hV_lo).trans hsJ_le1
      rw [div_le_iff₀ hV0] at h1
      rw [le_div_iff₀ hJ0]
      linarith only [h1]
    have hsplit : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') =
        (θ * V / (J : ℝ)) * (s - C') - (1 / s * V / (J : ℝ)) * (s - C') := by ring
    have hneg_mj : (mj : ℝ) * -(s - 6 * Real.log d - Real.log C_block) =
        -((mj : ℝ) * (s - 6 * Real.log d - Real.log C_block)) := by ring
    have h10 : 12 * V / (J : ℝ) - V / (J : ℝ) - V / (J : ℝ) = 10 * V / (J : ℝ) := by ring
    linarith only [hprod_lb, hθ_part, h1s_part, hs_part, hsplit, hneg_mj, h10]
  have hpow := (pow_le_pow_left₀ (by positivity) hbase_le mj).trans hexp_base
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          (32 * Real.pi * (Mbound * ((V / ((j + 1 : ℕ) : ℝ)) *
            (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj) := by ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma weighted_tail_ULongJ {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) /
        (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤ 1)
    (hJ_exp : (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) ≤
      Real.exp ((LLayer (Real.log ((q : ℝ) * b)) i / 2) /
        ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))))
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  let ρ : ℝ := r / θ
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hterm_J : ∀ j ∈ Finset.Ico 1 J,
      hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := fun j hj => by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
    exact weighted_tail_ULongJ_single (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
      hq hb hT hprim hDb_e100 hD_ge10 hη0 hθ0 hθ1 hr0 hC2BS hM_nn hLi hV_lo hV_hi hJ4 hj1 hjJ hJH
      hs_pos hθms_nn hlen_main hJ_le_Jmax hsJ_le1 hSWA_gap hBS2 hP_l2
  refine (Finset.sum_le_sum hterm_J).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
  have hJ_le_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) := by
    have h1 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ (by positivity) hV_lo hJ0 hJ_le_Jmax
    exact (hJ_le_Jmax.trans hJ_exp).trans (Real.exp_le_exp.mpr h1)
  calc ((J - 1 : ℕ) : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)))
      ≤ (J : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hJ_le_exp (by positivity)
    _ = 32 * Real.pi * Mbound * Real.exp (-r * V - 9 * V / (J : ℝ)) := by
        have hex : Real.exp (V / (J : ℝ)) * Real.exp (-r * V - 10 * V / (J : ℝ)) =
            Real.exp (-r * V - 9 * V / (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hex]; ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ V / (J : ℝ) := by positivity
        have h9 : 9 * V / (J : ℝ) = 9 * (V / (J : ℝ)) := by ring
        have h3 : 3 * V / (J : ℝ) = 3 * (V / (J : ℝ)) := by ring
        linarith only [hnn, h9, h3]

private lemma weighted_tail_union
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
      l = 1 → b0 = T0 → 10 ≤ T0 → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log ((l : ℝ) * b0) →
      t ∈ Icc T0 (T0 + b0) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * (-Real.log (1 - Real.exp (-(η * h))))) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h) * (1 + (-Real.log (1 - Real.exp (-(η * h))))))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V r : ℝ} {i J : ℕ}
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) ≤ V / (J : ℝ))
    (flag : Bool) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let ε : ℝ := if flag then (1 : ℝ) else -1
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) := by
  intro D ε w h
  have hD0 : 0 < D := by linarith
  have hb0 : 0 < b := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n :=
    fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD hLi n hn).1
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv D η h i n hn).1
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0 D η w h i n hn).1
  have hULongJ_1 : ∀ j : ℕ, ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun j n hn => (dirSuppBound_ULongJ η w h j n hn).1
  have hcontP : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2) :=
    fun χ => (continuous_dirEval χ hP_1).norm.pow 2
  let fOv (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  let f0 (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  let fJ (j : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  have hint_L : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V < RVal flag D η i χ t then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_RVal hGRH flag hD hη0 hη_hi i χ)).measurableSet
  have hint_ov : ∀ χ ∈ primSet q, IntegrableOn (fOv χ) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ hUOv_1).norm).measurableSet
  have hint_0 : ∀ χ ∈ primSet q, IntegrableOn (f0 χ) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ hULong0_1).norm).measurableSet
  have hint_j : ∀ j ∈ Finset.Ico 1 J, ∀ χ ∈ primSet q, IntegrableOn (fJ j χ) (Icc T (T + b)) := fun j _ χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ (hULongJ_1 j)).norm).measurableSet
  have hint_sumJ : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ j ∈ Finset.Ico 1 J, fJ j χ t) (Icc T (T + b)) :=
    fun χ hχ => integrable_finsetSum (Finset.Ico 1 J) fun j hj => hint_j j hj χ hχ
  have hint_ov0 : ∀ χ ∈ primSet q, IntegrableOn (fun t => fOv χ t + f0 χ t) (Icc T (T + b)) :=
    fun χ hχ => (hint_ov χ hχ).add (hint_0 χ hχ)
  change _ ≤ hybridAvg q T b fOv + hybridAvg q T b f0 + ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fJ j)
  rw [← hybridAvg_finset_sum (Finset.Ico 1 J) fJ hint_j,
    ← hybridAvg_add hint_ov hint_0,
    ← hybridAvg_add hint_ov0 hint_sumJ]
  refine hybridAvg_mono hb0 hint_L (fun χ hχ => (hint_ov0 χ hχ).add (hint_sumJ χ hχ)) ?_
  intro χ hχ t ht
  have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
  have hnn_ov : 0 ≤ fOv χ t := by dsimp [fOv]; split_ifs <;> positivity
  have hnn_0 : 0 ≤ f0 χ t := by dsimp [f0]; split_ifs <;> positivity
  have hnn_j : ∀ j ∈ Finset.Ico 1 J, 0 ≤ fJ j χ t := fun j _ => by dsimp [fJ]; split_ifs <;> positivity
  have hnn_sumJ : 0 ≤ ∑ j ∈ Finset.Ico 1 J, fJ j χ t := Finset.sum_nonneg hnn_j
  by_cases hR : V < RVal flag D η i χ t
  · rw [ite_eq_left hR]
    have hcov := residual_cover_zeta hCGW hC2BS hC3BS hGW hBS hGRH hq hb hT hDt_win hc hD hη_lo hη_hi
      hLi hV_lo hV_hi hJ4 hJH hdet_small flag χ hprim_χ ht hR
    dsimp only at hcov
    rcases hcov with h1 | h2 | ⟨j, hj, h3⟩
    · have : fOv χ t = ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by dsimp [fOv]; rw [ite_eq_left h1]
      linarith
    · have : f0 χ t = ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by dsimp [f0]; rw [ite_eq_left h2]
      linarith
    · have hle_sum : ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 ≤ ∑ k ∈ Finset.Ico 1 J, fJ k χ t := by
        have h1 := Finset.single_le_sum hnn_j hj
        dsimp [fJ] at h1; rwa [ite_eq_left h3] at h1
      linarith
  · rw [ite_eq_right hR]; linarith

private lemma weighted_tail_m0_prep {D Db L V r θ : ℝ} {J : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hDb_e100 : Real.exp 100 ≤ Db) (hDb_le_D : Db ≤ D) (hθD_Db : θ * D ≤ Db)
    (hL100 : 100 ≤ L) (hV_lo : L / 2 ≤ V) (hV_hi : V ≤ 2 * L) (hV_le_4D : V ≤ 4 * D)
    (hJ4 : 4 ≤ J)
    (hSWA1 : (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D))
    (hlen_26 : 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L))
    (hlen_28 : 28 / L ^ 3 ≤ θ / 2)
    (h1s_le : 1 / Real.log (L / 2) ≤ θ / 4)
    (hθ4V : 1 ≤ (θ / 4) * (L / 2)) :
    let s : ℝ := Real.log V
    let m0 : ℕ := ⌊(θ - 1 / s) * V⌋₊
    0 < s ∧
    0 ≤ θ - 1 / s ∧
    26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    1 ≤ m0 ∧
    (m0 : ℝ) ≤ (θ - 1 / s) * V ∧
    (m0 : ℝ) ≤ V ∧
    (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro s m0
  have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
  have hD0 : 0 < D := lt_of_lt_of_le hDb0 hDb_le_D
  have hV0 : 0 < V := by linarith only [hL100, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hlogL2_le_s : Real.log (L / 2) ≤ s := Real.log_le_log (by linarith only [hL100]) hV_lo
  have hlogL2_pos : 0 < Real.log (L / 2) := Real.log_pos (by linarith only [hL100])
  have hs_pos : 0 < s := lt_of_lt_of_le hlogL2_pos hlogL2_le_s
  have hs_le_log4D : s ≤ Real.log (4 * D) := Real.log_le_log hV0 hV_le_4D
  have h1s_le_θ4 : 1 / s ≤ θ / 4 := (div_le_div_of_nonneg_left zero_le_one hlogL2_pos hlogL2_le_s).trans h1s_le
  have hθms_ge : θ / 2 ≤ θ - 1 / s := by linarith only [h1s_le_θ4, hθ0]
  have hθms_nn : 0 ≤ θ - 1 / s := by linarith only [hθms_ge, hθ0]
  have hlen_main : 26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have h2 : (9 / 10 : ℝ) * D / Real.log (4 * D) ≤ (9 / 10 : ℝ) * D / s :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_log4D
    have h3 : 26 * D / L ^ 3 ≤ (1 / 10 : ℝ) * D / s := by
      have ha : (1 / 10 : ℝ) / Real.log (2 * L) ≤ (1 / 10 : ℝ) / s :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le_log2L
      have hm := mul_le_mul_of_nonneg_right (hlen_26.trans ha) hD0.le
      have e1 : 26 / L ^ 3 * D = 26 * D / L ^ 3 := by ring
      have e2 : (1 / 10 : ℝ) / s * D = (1 / 10 : ℝ) * D / s := by ring
      linarith only [hm, e1, e2]
    have h4 : (θ - 1 / s) * D = θ * D - D / s := by ring
    have h5 : (9 / 10 : ℝ) * D / s + (1 / 10 : ℝ) * D / s = D / s := by ring
    linarith only [hθD_Db, hSWA1, h2, h3, h4, h5]
  have hlen_ov : 28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have hlogDb : 100 ≤ Real.log Db := by
      have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
    have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
      rw [div_le_iff₀ (by linarith only [hlogDb])]
      nlinarith only [hlogDb, hDb0]
    have h28 : 28 * D / L ^ 3 ≤ (θ / 2) * D := by
      have hm := mul_le_mul_of_nonneg_right hlen_28 hD0.le
      have e1 : 28 / L ^ 3 * D = 28 * D / L ^ 3 := by ring
      linarith only [hm, e1]
    linarith only [hθD_Db, hsmall, h28]
  have hm0_le : (m0 : ℝ) ≤ (θ - 1 / s) * V := Nat.floor_le (mul_nonneg hθms_nn hV0.le)
  have hm0_le_V : (m0 : ℝ) ≤ V := hm0_le.trans (by nlinarith only [hθ1, hV0, div_nonneg zero_le_one hs_pos.le])
  have h1_le_θ4V : 1 ≤ (θ / 4) * V := hθ4V.trans (mul_le_mul_of_nonneg_left hV_lo (by positivity))
  have hm0_ge : (θ / 2) * V ≤ (m0 : ℝ) := by
    have hsub := Nat.sub_one_lt_floor ((θ - 1 / s) * V)
    nlinarith only [hsub, h1s_le_θ4, hV0, h1_le_θ4V]
  have hm0_pos : 1 ≤ m0 := by
    have : (1 : ℝ) ≤ (m0 : ℝ) := by linarith only [hm0_ge, h1_le_θ4V, hθ0, hV0]
    exact_mod_cast this
  have hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (m0 : ℝ) * (-(2 / θ) * (r + 3)) ≤ -(r + 3) * V := by
      have hpos : 0 < (2 / θ) * (r + 3) := by positivity
      have hm := mul_le_mul_of_nonneg_right hm0_ge hpos.le
      have heq : θ / 2 * V * (2 / θ * (r + 3)) = (r + 3) * V := by field_simp [hθ0.ne']
      linarith only [hm, heq]
    have h2 : 3 * V / (J : ℝ) ≤ 3 * V := by
      rw [div_le_iff₀ hJ0]
      have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
      nlinarith only [hJ4r, hV0]
    linarith only [h1, h2]
  exact ⟨hs_pos, hθms_nn, hlen_main, hlen_ov, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩

private lemma weighted_tail_bound_zeta
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    {C1H C2H : ℝ} (hC1H : 0 < C1H) (hC2H : 0 < C2H)
    (hHTH : ∀ (η z : ℝ), 0 < η → η ≤ 1 / 4 → 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θp : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        ((((r / 2) * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ)) +
          (((r / 2) * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θp p : ℂ)))
      let Mz : ℝ := ∫ θp in torusBox P, ‖E θp‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ ((r / 2) ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θp : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ))
        (∫ θp in torusBox P, ‖E θp * (U θp) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ (q : ℕ) [NeZero q] (T b η V : ℝ) (i : ℕ) (flag : Bool),
        q = 1 → b = T → 10 ≤ T → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) → 0 < (primSet q).card →
        Real.exp 100 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        Ltail ≤ LLayer (Real.log ((q : ℝ) * b)) i →
        LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V →
        V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i →
        let D : ℝ := Real.log ((q : ℝ) * b)
        let L : ℝ := LLayer D i
        let ε : ℝ := if flag then (1 : ℝ) else -1
        let Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
        hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
          96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) := by
  obtain ⟨CGW, hCGW, hGW_raw⟩ := zeta_gw_uniform hGRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let ρ : ℝ := r / θ
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hρ1 : ρ ≤ 1 := (div_le_one hθ0).mpr hrθ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  let C1 : ℝ := C' + 12 / θ
  obtain ⟨hSWA1, hSWA2⟩ := Conjectures.NegMoments.ShortWindowStoppingAlgebra
  obtain ⟨V0, hV0_ge1, hSWA_V0⟩ := (hSWA2 r θ c C1 hr0 hθ0 hθ1 hc).1 hρ1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ :=
    weighted_tail_thresholds (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0)
      hθ0 hθ1 hr0 hrθ hc hC2BS hC3BS hC2H
  refine ⟨Ltail, hLtail_ge, ?_⟩
  intro q _ T b η V i flag hq hb hT hDt_win hprim hDb_e100 hθD_Db hη_lo hη_hi hL_ge hV_lo hV_hi
  dsimp only
  set D : ℝ := Real.log ((q : ℝ) * b)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith only [hb, hT]
  have hDb_le_D : Db ≤ D := le_rfl
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_ge100 : 100 ≤ L := hLtail_ge.trans hL_ge
  have hL_ge10 : 10 ≤ L := by linarith only [hL_ge100]
  have hL0 : 0 < L := by linarith only [hL_ge100]
  have hV0 : 0 < V := by linarith only [hL_ge100, hV_lo]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hA : 0 < η * D := mul_pos hη0 hD0
  set J : ℕ := leastJ_of hA hV0
  have hJ4 : 4 ≤ J := leastJ_ge_four hA hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2 := leastJ_H_le hA hV0
  obtain ⟨hV0_le, hdet_max, hlen_26, hlen_28, h1s_le, hθ4V, _, hsJ_le1, hJ_exp, hU0_base, hUov_base⟩ :=
    hLtail_spec L hL_ge
  have hSWA_gap : C1 ≤ Real.log V - ρ * (J : ℝ) :=
    hSWA_V0 D η V J hD_ge10 hη_lo hη_hi (hV0_le.trans hV_lo) hV_le_4D
      (leastJ_spec hA hV0) (leastJ_min hA hV0)
  have hC1_pos : 0 < C1 := by
    have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
    have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
    have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
    have h1 : 1 ≤ Real.log C_block := by
      have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    have h3 : 0 < 12 / θ := div_pos (by norm_num) hθ0
    dsimp [C1, C']; linarith only [h1, h2, h3]
  have hs_le_log2L : Real.log V ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hJ_le_Jmax : (J : ℝ) ≤ (1 / ρ) * Real.log (2 * L) := by
    have h1 : ρ * (J : ℝ) ≤ Real.log V := by linarith only [hSWA_gap, hC1_pos]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hs_le_log2L) (inv_nonneg.mpr hρ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul] at h2
    simpa [one_div] using h2
  have hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log L) ≤ V / (J : ℝ) := by
    have hCdet_nn : 0 ≤ 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c| := by
      have := abs_nonneg (Real.log c); linarith only [hCGW, hC3BS, hC2BS, this]
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 + (J : ℝ) + Real.log L ≤ 1 + (1 / ρ) * Real.log (2 * L) + Real.log L by linarith only [hJ_le_Jmax]) hCdet_nn
    have h2 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    exact (h1.trans hdet_max).trans h2
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  have hh0 : 0 < h := mul_pos hJ0 (div_pos hD0 hV0)
  have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' →
      ∀ y : ℝ, 0 < y → y ≤ h' →
        0 ≤ gwWeight η' h' y ∧
        gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * (-Real.log (1 - Real.exp (-(η' * h'))))) ∧
        |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h') * (1 + (-Real.log (1 - Real.exp (-(η' * h'))))) := by
    intro η' h' hη'0 hη'1 hh'0 y hy hyh
    have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
    rw [gwWeight_eq_bs η' h' y hy hyh]
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 := PPoly_l2_le hD_ge10 (by linarith only [hr0] : 0 < r / 2) hη0 hη_hi hε_le1 hC1H hC2H i (hHTH η · hη0 hη_hi)
  dsimp only at hP_l2
  have hM_nn : 0 ≤ Mbound := mul_nonneg (le_trans zero_le_one (le_max_left 1 C1H)) (Real.rpow_nonneg hη0.le _)
  have hunion := weighted_tail_union (r := r) hCGW hC2BS hC3BS hGW_raw hBS_conv hGRH hq hb hT hDt_win hc
    hD_ge10 hη_lo hη_hi hL_ge10 hV_lo hV_hi hJ4 hJH hdet_small flag
  dsimp only at hunion
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov_bound, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    weighted_tail_m0_prep hθ0 hθ1 hr0 hDb_e100 hDb_le_D hθD_Db hL_ge100 hV_lo hV_hi hV_le_4D hJ4
      (hSWA1 D Db hDb_e100 hDb_le_D) hlen_26 hlen_28 h1s_le hθ4V
  have hη_le1 : η ≤ 1 := by linarith only [hη_hi]
  have hB_ov := weighted_tail_UOv (T := T) (r := r) (θ := θ) (C3BS := C3BS) (C2H := C2H) (Mbound := Mbound) (ε := ε)
    hq hb hT hprim hDb_e100 hD_ge10 hη0 hη_hi hθ0 hC3BS hC2H hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hm0_pos hm0_le_V hlen_ov_bound hJ_le_Jmax hUov_base hexp_m0
    (fun y hy hyh => (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.2)
    (hP_l2.2 (dOv η h) _ hm0_pos)
  dsimp only at hB_ov
  have hB_0 := weighted_tail_ULong0 (T := T) (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hq hb hT hprim hDb_e100 hD_ge10 hθ0 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH hθms_nn hm0_le hm0_le_V
    hlen_main hJ_le_Jmax hU0_base hexp_m0
    (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    hP_l2.1
  dsimp only at hB_0
  have hB_J := weighted_tail_ULongJ (T := T) (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hq hb hT hprim hDb_e100 hD_ge10 hη0 hθ0 hθ1 hr0 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hs_pos hθms_nn hlen_main hJ_le_Jmax hsJ_le1 hJ_exp hSWA_gap
    (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    hP_l2.1
  dsimp only at hB_J
  have htot : hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    linarith only [hunion, hB_ov, hB_0, hB_J]
  refine htot.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hM_nn)
  apply Real.exp_le_exp.mpr
  have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith only [hL_ge100])
  have hstep : (3 * ρ / 2) * L / Real.log (2 * L) ≤ 3 * V / (J : ℝ) := by
    have h1 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    have e1 : 3 * ((L / 2) / ((1 / ρ) * Real.log (2 * L))) = (3 * ρ / 2) * L / Real.log (2 * L) := by
      field_simp [hρ0.ne', hlog2L_pos.ne']
    have e2 : 3 * (V / (J : ℝ)) = 3 * V / (J : ℝ) := by ring
    linarith only [h2, e1, e2]
  dsimp [ρ] at hstep
  linarith only [hstep]

/-! ### Section 4: Compact layer-cake, block & residual exits, halving tree, and final theorem -/

private lemma compact_layer_cake_single {T b a b' r : ℝ} (hr : 0 < r) (hab : a ≤ b')
    {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    IntegrableOn (fun V => Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0) (Icc a b') ∧
    (∫ t in Icc T (T + b), if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) ≤
      Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f t then w t else 0) +
      r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f t then w t else 0) := by
  let g (p : ℝ × ℝ) : ℝ := if p.2 < f p.1 then Real.exp (r * p.2) * w p.1 else 0
  let μ1 : Measure ℝ := volume.restrict (Icc T (T + b))
  let μ2 : Measure ℝ := volume.restrict (Icc a b')
  have hA : MeasurableSet {p : ℝ × ℝ | p.2 < f p.1} :=
    (isOpen_lt continuous_snd (hf.comp continuous_fst)).measurableSet
  have hcont_g : Continuous (fun p : ℝ × ℝ => Real.exp (r * p.2) * w p.1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hw.comp continuous_fst)
  have hg_int : Integrable g (μ1.prod μ2) := by
    have hprod_eq : μ1.prod μ2 = (volume : Measure (ℝ × ℝ)).restrict (Icc T (T + b) ×ˢ Icc a b') := by
      dsimp [μ1, μ2]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hprod_eq]
    change IntegrableOn g (Icc T (T + b) ×ˢ Icc a b') volume
    have heq : g = Set.indicator {p : ℝ × ℝ | p.2 < f p.1} (fun p => Real.exp (r * p.2) * w p.1) := by
      ext p; simp [g, Set.indicator]
    rw [heq]
    exact (hcont_g.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hA
  have hpull (V : ℝ) : (∫ t in Icc T (T + b), g (t, V)) =
      Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [g]
    by_cases h : V < f t
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hint_V : IntegrableOn (fun V => Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0) (Icc a b') := by
    have h1 := hg_int.integral_prod_right
    change IntegrableOn (fun V => ∫ t in Icc T (T + b), g (t, V)) (Icc a b') volume at h1
    simpa only [hpull] using h1
  refine ⟨hint_V, ?_⟩
  have hpt : ∀ t ∈ Icc T (T + b),
      (if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) ≤
        Real.exp (r * a) * (if a < f t then w t else 0) + r * ∫ V in Icc a b', g (t, V) := by
    intro t _
    by_cases hft : a < f t ∧ f t ≤ b'
    · rw [ite_eq_left hft, ite_eq_left hft.1]
      have hderiv : ∀ V ∈ uIcc a (f t), HasDerivAt (fun x => Real.exp (r * x)) (r * Real.exp (r * V)) V := by
        intro V _
        have h1 := ((hasDerivAt_id V).const_mul r).exp
        refine h1.congr_deriv ?_; dsimp only [id]; ring
      have hcont_d : Continuous (fun V : ℝ => r * Real.exp (r * V)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_d.intervalIntegrable a (f t))
      rw [intervalIntegral.integral_of_le hft.1.le, integral_const_mul, integral_Ioc_eq_integral_Ioo] at hftc
      have hmono_V : (∫ V in Ioo a (f t), Real.exp (r * V)) ≤
          ∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0 := by
        have hcongr : (∫ V in Ioo a (f t), Real.exp (r * V)) =
            ∫ V in Ioo a (f t), if V < f t then Real.exp (r * V) else 0 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
          rw [ite_eq_left hV.2]
        rw [hcongr]
        have hint_ite : IntegrableOn (fun V : ℝ => if V < f t then Real.exp (r * V) else 0) (Icc a b') := by
          have heq_i : (fun V : ℝ => if V < f t then Real.exp (r * V) else 0) =
              Set.indicator {V : ℝ | V < f t} (fun V => Real.exp (r * V)) := by ext V; simp [Set.indicator]
          rw [heq_i]
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
            isCompact_Icc).indicator (isOpen_lt continuous_id continuous_const).measurableSet
        exact setIntegral_mono_set hint_ite
          (Filter.Eventually.of_forall fun V => by simp only [Pi.zero_apply]; split_ifs <;> positivity)
          (Filter.Eventually.of_forall fun V hV => ⟨hV.1.le, hV.2.le.trans hft.2⟩)
      have hexp_le : Real.exp (r * f t) ≤ Real.exp (r * a) +
          r * ∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0 := by
        have h1 := mul_le_mul_of_nonneg_left hmono_V hr.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right hexp_le (hw_nn t)
      refine hmul.trans_eq ?_
      have hpull_w : (∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0) * w t =
          ∫ V in Icc a b', g (t, V) := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        dsimp [g]
        by_cases hV : V < f t
        · rw [ite_eq_left hV, ite_eq_left hV]
        · rw [ite_eq_right hV, ite_eq_right hV, zero_mul]
      rw [add_mul, mul_assoc, hpull_w]
    · rw [ite_eq_right hft]
      have h1 : 0 ≤ Real.exp (r * a) * (if a < f t then w t else 0) := by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (hw_nn t)
        · simp
      have h2 : 0 ≤ r * ∫ V in Icc a b', g (t, V) :=
        mul_nonneg hr.le (integral_nonneg fun V => by dsimp [g]; split_ifs; exact mul_nonneg (Real.exp_pos _).le (hw_nn t); exact le_rfl)
      linarith
  have hint_lhs : IntegrableOn (fun t => if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) (Icc T (T + b)) :=
    integrableOn_ite_continuous ((Real.continuous_exp.comp (continuous_const.mul hf)).mul hw)
      ((isOpen_lt continuous_const hf).measurableSet.inter (isClosed_le hf continuous_const).measurableSet)
  have hint_r1 : IntegrableOn (fun t => Real.exp (r * a) * (if a < f t then w t else 0)) (Icc T (T + b)) :=
    (integrableOn_ite_continuous hw (isOpen_lt continuous_const hf).measurableSet).const_mul _
  have hint_r2 : IntegrableOn (fun t => r * ∫ V in Icc a b', g (t, V)) (Icc T (T + b)) := by
    have h1 := hg_int.integral_prod_left
    exact h1.const_mul r
  have hint_mono := setIntegral_mono_on hint_lhs (hint_r1.add hint_r2) measurableSet_Icc hpt
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hint_mono
  have hswap := MeasureTheory.integral_integral_swap (f := fun t V => g (t, V)) hg_int
  change (∫ t in Icc T (T + b), ∫ V in Icc a b', g (t, V)) =
    ∫ V in Icc a b', ∫ t in Icc T (T + b), g (t, V) at hswap
  rw [hswap] at hint_mono
  simpa only [hpull] using hint_mono

private lemma compact_layer_cake {q : ℕ} {T b a b' r : ℝ} (hr : 0 < r) (hb0 : 0 < b) (hab : a ≤ b')
    {f w : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, Continuous (f χ))
    (hw : ∀ χ ∈ primSet q, Continuous (w χ))
    (hw_nn : ∀ χ ∈ primSet q, ∀ t, 0 ≤ w χ t) :
    IntegrableOn (fun V => Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') ∧
    hybridAvg q T b (fun χ t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * hybridAvg q T b (fun χ t => if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) := by
  have hsing := fun χ (hχ : χ ∈ primSet q) =>
    compact_layer_cake_single (T := T) (b := b) hr hab (hf χ hχ) (hw χ hχ) (hw_nn χ hχ)
  have hpull_avg (V : ℝ) : Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) =
      (1 / (b * ((primSet q).card : ℝ))) * ∑ χ ∈ primSet q,
        (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    unfold hybridAvg
    rw [Finset.mul_sum]; ring_nf
    simp_rw [← Finset.mul_sum]; ring
  have hint_sum : IntegrableOn (fun V => ∑ χ ∈ primSet q,
      (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0)) (Icc a b') :=
    integrable_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1
  have hint_avg : IntegrableOn (fun V => Real.exp (r * V) *
      hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') := by
    change Integrable (fun V => Real.exp (r * V) *
      hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (volume.restrict (Icc a b'))
    simpa only [hpull_avg] using hint_sum.const_mul (1 / (b * ((primSet q).card : ℝ)))
  refine ⟨hint_avg, ?_⟩
  have hsum_le : ∑ χ ∈ primSet q, (∫ t in Icc T (T + b),
        if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', ∑ χ ∈ primSet q,
        (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    calc ∑ χ ∈ primSet q, (∫ t in Icc T (T + b),
            if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0)
        ≤ ∑ χ ∈ primSet q, (Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
            r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0)) :=
          Finset.sum_le_sum fun χ hχ => (hsing χ hχ).2
      _ = Real.exp (r * a) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
          r * ∑ χ ∈ primSet q, ∫ V in Icc a b', Real.exp (r * V) *
            (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by
          rw [integral_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (b * ((primSet q).card : ℝ)))
  refine hmul.trans_eq ?_
  simp_rw [hpull_avg, integral_const_mul]
  rw [Finset.mul_sum]
  ring

private lemma section4_thresholds {r θ Ltail : ℝ} (hθ0 : 0 < θ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hLt : 100 ≤ Ltail) :
    ∃ L_star : ℝ, max 1000 Ltail ≤ L_star ∧
      ∀ L : ℝ, L_star ≤ L →
        26 / L ^ 3 ≤ θ / 2 ∧
        40 / L ≤ Real.exp (-3) ∧
        32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
        Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
          Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L)) ≤ 1 / L := by
  let α : ℝ := 3 * (r / θ) / 2
  have hα0 : 0 < α := by dsimp [α]; positivity
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (52 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLθ : 52 / θ ≤ L := (le_max_right ..).trans hL
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h52 : 52 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left hLθ hθ0.le; rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 40 / L ≤ Real.exp (-3) := by
    filter_upwards [Filter.eventually_ge_atTop (40 * Real.exp 3)] with L hL
    have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
    rw [div_le_iff₀ hL0, Real.exp_neg]
    have hm := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr (Real.exp_pos 3).le)
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 3).ne', mul_one] at hm
    linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (32 * Real.pi * Real.exp 4))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLc : 32 * Real.pi * Real.exp 4 ≤ L := (le_max_right ..).trans hL
    have hexp : L ^ 2 ≤ Real.exp (2 * L) := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * L by linarith) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      nlinarith
    have hinv : Real.exp (-2 * L) ≤ 1 / L ^ 2 := by
      rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp
    have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 32 * Real.pi * Real.exp 4)
    refine hm.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
        Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    have hlog2 : Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 2 / L) Filter.atTop (𝓝 0) := by
      have ha := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
      have hb : Filter.Tendsto (fun L : ℝ => 2 * ((Real.log (2 * L)) ^ 2 / (1 * (2 * L) + 0)))
          Filter.atTop (𝓝 (2 * 0)) := ha.const_mul 2
      simp only [mul_zero] at hb
      refine hb.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
      have hL0 : L ≠ 0 := by linarith
      rw [one_mul, add_zero]; field_simp [hL0]
    let K : ℝ := Real.exp 1 * 96 * Real.pi * 3
    filter_upwards [Filter.eventually_ge_atTop (max 10 K),
      hlog2.eventually (gt_mem_nhds (show (0 : ℝ) < α / 4 by positivity))] with L hL hlt
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLK : K ≤ L := (le_max_right ..).trans hL
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hexp_cmp : 4 * Real.log (2 * L) ≤ α * L / Real.log (2 * L) := by
      rw [le_div_iff₀ hlog2L_pos]
      rw [div_lt_iff₀ hL0] at hlt
      have : 4 * Real.log (2 * L) * Real.log (2 * L) = 4 * (Real.log (2 * L)) ^ 2 := by ring
      linarith
    have hexp_le : Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / (16 * L ^ 4) := by
      have hneg : -α * L / Real.log (2 * L) ≤ -(4 * Real.log (2 * L)) := by
        have : -α * L / Real.log (2 * L) = -(α * L / Real.log (2 * L)) := by ring
        linarith
      refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
      rw [Real.exp_neg, show (4 : ℝ) * Real.log (2 * L) = ((4 : ℕ) : ℝ) * Real.log (2 * L) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), one_div]
      ring
    have hlin : 1 + (3 / 2) * r * L ≤ 3 * L := by nlinarith
    have hprod : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * Real.exp (-α * L / Real.log (2 * L)) ≤
        K * L * (1 / (16 * L ^ 4)) := by
      have ha : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) ≤ K * L := by
        have hm := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ Real.exp 1 * 96 * Real.pi)
        refine hm.trans_eq ?_; dsimp [K]; ring
      exact mul_le_mul ha hexp_le (Real.exp_pos _).le (by positivity)
    refine hprod.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have hL4 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 4 = L ^ 3 * L := by ring
      nlinarith [show (0 : ℝ) < L ^ 3 by positivity]
    have hKL2 : K * L ^ 2 ≤ L ^ 3 := by
      have : L ^ 3 = L * L ^ 2 := by ring
      nlinarith [show (0 : ℝ) < L ^ 2 by positivity]
    have : K * L * L = K * L ^ 2 := by ring
    nlinarith
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      26 / L ^ 3 ≤ θ / 2 ∧
      40 / L ≤ Real.exp (-3) ∧
      32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
        Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    filter_upwards [h1, h2, h3, h4] with L p1 p2 p3 p4
    exact ⟨p1, p2, p3, p4⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max (max 1000 Ltail) L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩


private lemma BPoly_support_ge_one {D η ε : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := by
  intro n hn
  have hsm := layerBPoly_smooth (P := PLayer D j) (Q := QLayer D j)
    (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD le_rfl) η ε
  exact (hsm n hn).1

private lemma BPolyLin_suppBound {D η : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    DirSuppBound (BPolyLin D η j) (zLayer D j) := by
  refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  have hmem := QLayer_subset_PLayer hD le_rfl hp
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hmem
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma PLayer_pred_disjoint_QLayer {D : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    Disjoint (PLayer D (i - 1)) (QLayer D i) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  unfold QLayer at hp2
  rw [ite_eq_right (by omega : i ≠ 0)] at hp2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

private lemma measurableSet_GoodBlocks {q : ℕ} {D : ℝ} (hD : 10 ≤ D) (η ε : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) :
    MeasurableSet {t : ℝ | GoodBlocks D η ε i χ t} := by
  have heq : {t : ℝ | GoodBlocks D η ε i χ t} =
      ⋂ j ∈ Finset.range i, {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} := by
    ext t; simp [GoodBlocks]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ =>
    (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one hD j)).norm continuous_const).measurableSet

private lemma block_exit_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hq : q = 1) (hb : b = T) (hT : 10 ≤ T) (hprim : 0 < (primSet q).card)
    (hθ0 : 0 < θ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hθD_Db : θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 100 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hlen : 26 / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 ≤ θ / 2)
    (h40 : 40 / LLayer (Real.log ((q : ℝ) * b)) i ≤ Real.exp (-3))
    (hexp : 32 * Real.pi * Real.exp 4 * Real.exp (-2 * LLayer (Real.log ((q : ℝ) * b)) i) ≤
      1 / LLayer (Real.log ((q : ℝ) * b)) i)
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η (if flag then 1 else -1) (r / 2) j).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η (if flag then 1 else -1) (r / 2) j n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D
  classical
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := le_rfl
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hL10 : 10 ≤ L := by linarith
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        (if BlockExit flag D η 0 χ t then Real.exp (r * YVal flag χ η t) else 0) = 0 := by
      intro χ t
      have hfalse : ¬ BlockExit flag D η 0 χ t := by
        intro hbe
        have hB0 : BPoly D η ε 0 = 0 := by simp [BPoly, layerBPoly, QLayer_zero_empty hD_ge10]
        have hlt := hbe.2.2
        change L < ‖dirEval q χ t (BPoly D η ε 0)‖ at hlt
        rw [hB0, show dirEval q χ t 0 = 0 by simp [dirEval], norm_zero] at hlt
        linarith
      rw [ite_eq_right hfalse]
    simp_rw [hzero]
    unfold hybridAvg
    simp only [integral_zero, Finset.sum_const_zero, mul_zero]
    exact div_nonneg hM_nn hL0.le
  · have hi1 : 1 ≤ i := by omega
    have hLprev : LLayer D (i - 1) = 2 * L := by
      have heq : i = (i - 1) + 1 := by omega
      have h1 : LLayer D ((i - 1) + 1) = LLayer D (i - 1) / 2 := LLayer_succ D (i - 1)
      rw [← heq] at h1
      linarith
    have hLprev10 : 10 ≤ LLayer D (i - 1) := by linarith
    let m : ℕ := ⌊L⌋₊
    have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL0.le
    have hm_gt : L - 1 < (m : ℝ) := Nat.sub_one_lt_floor L
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) (i - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hBL_supp := BPolyLin_suppBound (η := η) hD_ge10 i
    have hBL_1 : ∀ n ∈ (BPolyLin D η i).support, 1 ≤ n := fun n hn => (hBL_supp n hn).1
    have hpt_le : hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L + 1) * hybridAvg q T b (fun χ t =>
          if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
            ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 else 0) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ _
        refine integrableOn_ite_continuous (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))) ?_
        have h1 := measurableSet_GoodBlocks hD_ge10 η ε i χ
        have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} := by
          have : {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ L} := by
            ext t; simp [hi0]
          rw [this]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
        have h3 : MeasurableSet {t : ℝ | L < ‖dirEval q χ t (BPoly D η ε i)‖} :=
          (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one hD_ge10 i)).norm).measurableSet
        unfold BlockExit; dsimp only
        exact h1.inter (h2.inter h3)
      · intro χ _
        refine (integrableOn_ite_continuous ((continuous_dirEval χ hP_1).norm.pow 2)
          (isOpen_lt continuous_const (continuous_dirEval χ hBL_1).norm).measurableSet).const_mul _
      · intro χ _ t _
        by_cases hbe : BlockExit flag D η i χ t
        · rw [ite_eq_left hbe]
          obtain ⟨hgood, hRor, hBgt⟩ := hbe
          have hR_le : RVal flag D η (i - 1) χ t ≤ L := hRor.resolve_left hi0
          have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
          have hquad := (BPoly_quad_bound hD_ge10 hη0 hε_le1 i χ t).1
          have hBL_gt : L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ := by
            have htri := norm_sub_norm_le (dirEval q χ t (BPoly D η ε i)) (dirEval q χ t (BPolyLin D η i))
            linarith
          rw [ite_eq_left hBL_gt]
          have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
            hLprev10 χ t (fun j hj => hgood j (by omega))
          have hY_eq : YVal flag χ η t = RVal flag D η (i - 1) χ t + (SVal D η ε (i - 1) χ t).re := by
            unfold RVal; ring
          rw [hY_eq, mul_add, Real.exp_add]
          have h1 : Real.exp (r * RVal flag D η (i - 1) χ t) ≤ Real.exp (r * L) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)
          have h2 : Real.exp (r * (SVal D η ε (i - 1) χ t).re) ≤
              Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 := by
            simpa only [show 2 * (r / 2) = r by ring] using hPlb
          have hm := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
          refine hm.trans_eq ?_
          rw [← mul_assoc, ← Real.exp_add]
        · rw [ite_eq_right hbe]
          split_ifs <;> positivity
    refine hpt_le.trans ?_
    have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m))
        (Real.exp (5 * D / L ^ 3)) := by
      have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) hBL_supp m)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      have hLL : LLayer D i = L := rfl
      rw [hLprev, ← Real.exp_nat_mul, ← Real.exp_add]
      simp only [hLL]
      apply Real.exp_le_exp.mpr
      have hm1 : (m : ℝ) * (D / L ^ 4) ≤ D / L ^ 3 := by
        have hm' := mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ D / L ^ 4)
        refine hm'.trans_eq ?_; field_simp [hL0.ne']
      have h26 : 26 * D / (2 * L) ^ 3 = (26 / 8 : ℝ) * (D / L ^ 3) := by ring
      have h5 : 5 * D / L ^ 3 = 5 * (D / L ^ 3) := by ring
      have hnn : 0 ≤ D / L ^ 3 := by positivity
      linarith
    have hlen_5 : 5 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by
        have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
        rw [div_le_iff₀ (by linarith only [hlogDb])]; nlinarith only [hlogDb, hDb0]
      have h5_26 : 5 * D / L ^ 3 ≤ (θ / 2) * D := by
        have h1 : 5 / L ^ 3 ≤ θ / 2 := le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hlen
        have hm := mul_le_mul_of_nonneg_right h1 hD0.le
        linarith [show 5 / L ^ 3 * D = 5 * D / L ^ 3 by ring]
      have hθD_Db' : θ * D ≤ Db := hθD_Db
      linarith only [hθD_Db', hsmall, h5_26]
    have hmk := hybridAvg_markov_zeta (T := T) hq hb hT hprim hDb_e100 (Real.one_le_exp (by positivity))
      (by rwa [Real.log_exp]) (by positivity : 0 < L / 2) _ _ m hP_1 hBL_1 hsupp
    have hdisj := dirMul_l2_disjoint (PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 (i - 1))
      (dirSmooth_pow (dirSmooth_linear_sum (Q := QLayer D i)
        (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
        (fun p => (-(primeAmp η p : ℝ) : ℂ))) m)
      (PLayer_pred_disjoint_QLayer hi1)
    have hlin := linear_pow_l2_le (Q := QLayer D i)
      (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
      (fun p => (-(primeAmp η p : ℝ) : ℂ)) m
    have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
    have hquad2 : ∑ p ∈ QLayer D i, ‖(-(primeAmp η p : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
      have hq2 := (BPoly_quad_bound hD_ge10 hη0 hε_le1 i (1 : DirichletCharacter ℂ q) 0).2
      simpa only [Complex.ofReal_neg] using hq2
    have hfac_le : (m.factorial : ℝ) ≤ L ^ m :=
      (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial : ℝ) ≤ (m : ℝ) ^ m).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le m)
    have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m)).support,
        ‖dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m) n‖ ^ 2 ≤
        Mbound * (10 * L) ^ m := by
      unfold BPolyLin
      rw [hdisj, mul_pow]
      have ha : ∑ n ∈ (dirPow (∑ p ∈ QLayer D i, Finsupp.single p ((-(primeAmp η p : ℝ) : ℂ))) m).support,
          ‖dirPow (∑ p ∈ QLayer D i, Finsupp.single p ((-(primeAmp η p : ℝ) : ℂ))) m n‖ ^ 2 ≤
          10 ^ m * L ^ m := by
        refine hlin.trans ?_
        rw [mul_comm (10 ^ m)]
        exact mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hquad2 m)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m) (pow_nonneg hL0.le m)
      exact mul_le_mul (hP_l2 (i - 1)) ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have hbase : (1 / (L / 2) ^ 2) * (10 * L) ≤ Real.exp (-3) := by
      have hrew : (1 / (L / 2) ^ 2) * (10 * L) = 40 / L := by field_simp [hL0.ne']; ring
      rw [hrew]; exact h40
    have hpow : (1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m ≤ Real.exp (3 - 3 * L) := by
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) hbase m).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      linarith
    have hfinal : Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤ Mbound / L := by
      have h1 : Real.exp (r * L + 1) * Real.exp (3 - 3 * L) ≤ Real.exp 4 * Real.exp (-2 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; nlinarith
      have h2 : Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤
          Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * Real.pi * Mbound)
        linarith
      refine h2.trans ?_
      have hm := mul_le_mul_of_nonneg_left hexp hM_nn
      refine hm.trans_eq ?_; ring
    calc Real.exp (r * L + 1) * hybridAvg q T b (fun χ t =>
            if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
              ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 else 0)
        ≤ Real.exp (r * L + 1) * ((1 / (L / 2) ^ 2) ^ m * (32 * Real.pi * (Mbound * (10 * L) ^ m))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact hmk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity))
      _ = Real.exp (r * L + 1) * (32 * Real.pi * Mbound * ((1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m)) := by ring
      _ ≤ Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ Mbound / L := hfinal

private lemma residual_exit_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hdecay : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * LLayer (Real.log ((q : ℝ) * b)) i) *
      Real.exp (-(3 * (r / θ) / 2) * LLayer (Real.log ((q : ℝ) * b)) i /
        Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ≤
      1 / LLayer (Real.log ((q : ℝ) * b)) i)
    (htail : ∀ V : ℝ, LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i →
      let D := Real.log ((q : ℝ) * b)
      let L := LLayer D i
      let ε := if flag then (1 : ℝ) else -1
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L))) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D
  classical
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hL0 : 0 < L := by linarith
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n :=
    fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi n hn).1
  have hpt : hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Real.exp 1 * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t ∧ RVal flag D η i χ t ≤ 2 * L then
          Real.exp (r * RVal flag D η i χ t) * ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      refine integrableOn_ite_continuous (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε (i + 1) χ
      have h2 : MeasurableSet {t : ℝ | L / 2 < RVal flag D η i χ t} :=
        (isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet
      have h3 : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ 2 * L} :=
        (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet
      unfold ResidExit; dsimp only
      exact h1.inter (h2.inter h3)
    · intro χ _
      have hR := continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ
      have hP := (continuous_dirEval χ hP_1).norm.pow 2
      refine (integrableOn_ite_continuous ((Real.continuous_exp.comp (continuous_const.mul hR)).mul hP)
        ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)).const_mul _
    · intro χ _ t _
      by_cases hre : ResidExit flag D η i χ t
      · rw [ite_eq_left hre]
        obtain ⟨hgood, hRlo, hRhi⟩ := hre
        rw [ite_eq_left ⟨hRlo, hRhi⟩]
        have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
          hLi χ t (fun j hj => hgood j (Nat.lt_succ_of_le hj))
        have hY_eq : YVal flag χ η t = RVal flag D η i χ t + (SVal D η ε i χ t).re := by
          unfold RVal; ring
        rw [hY_eq, mul_add, Real.exp_add]
        have h2 : Real.exp (r * (SVal D η ε i χ t).re) ≤
            Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by
          simpa only [show 2 * (r / 2) = r by ring] using hPlb
        have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (r * RVal flag D η i χ t)).le
        linarith
      · rw [ite_eq_right hre]
        split_ifs <;> positivity
  refine hpt.trans ?_
  have hlc := compact_layer_cake (q := q) (T := T) (b := b) (a := L / 2) (b' := 2 * L) hr0 hb0 (by linarith)
    (f := fun χ t => RVal flag D η i χ t)
    (w := fun χ t => ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2)
    (fun χ _ => continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)
    (fun χ _ => (continuous_dirEval χ hP_1).norm.pow 2)
    (fun _ _ _ => sq_nonneg _)
  set E_decay : ℝ := Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L))
  have hbdry : Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
      if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * E_decay := by
    have ht0 := htail (L / 2) le_rfl (by linarith)
    dsimp only at ht0
    have hm := mul_le_mul_of_nonneg_left ht0 (Real.exp_pos (r * (L / 2))).le
    refine hm.trans_eq ?_
    have hex : Real.exp (r * (L / 2)) * Real.exp (-r * (L / 2) - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
      rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
    have hLL : LLayer (Real.log ((q : ℝ) * b)) i = L := rfl
    rw [hLL, ← hex]; ring
  have hint_le : ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
      if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      (3 / 2 : ℝ) * L * (96 * Real.pi * Mbound * E_decay) := by
    have hconst_int : IntegrableOn (fun _ : ℝ => 96 * Real.pi * Mbound * E_decay) (Icc (L / 2) (2 * L)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hptV : ∀ V ∈ Icc (L / 2) (2 * L),
        Real.exp (r * V) * hybridAvg q T b (fun χ t =>
          if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * E_decay := by
      intro V hV
      have htV := htail V hV.1 hV.2
      dsimp only at htV
      have hm := mul_le_mul_of_nonneg_left htV (Real.exp_pos (r * V)).le
      refine hm.trans_eq ?_
      have hex : Real.exp (r * V) * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
        rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
      have hLL : LLayer (Real.log ((q : ℝ) * b)) i = L := rfl
      rw [hLL, ← hex]; ring
    have hmono := setIntegral_mono_on hlc.1 hconst_int measurableSet_Icc hptV
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L - L / 2)]
    ring
  have hcomb : Real.exp 1 * (Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      r * ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
        if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0)) ≤
      Mbound / L := by
    have h1 : Real.exp 1 * (Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
          if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
        r * ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
          if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0)) ≤
        Mbound * (Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * E_decay) := by
      have ha := add_le_add hbdry (mul_le_mul_of_nonneg_left hint_le hr0.le)
      have hb' := mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le
      refine hb'.trans_eq ?_; ring
    refine h1.trans ?_
    have hm := mul_le_mul_of_nonneg_left hdecay hM_nn
    refine hm.trans_eq ?_; ring
  exact (mul_le_mul_of_nonneg_left hlc.2 (Real.exp_pos 1).le).trans hcomb


private lemma surv_goodBlocks {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) :
    ∀ (i : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      Surv flag D η i χ t → GoodBlocks D η (if flag then 1 else -1) i χ t := by
  intro i
  induction i with
  | zero => intro _ _ _ j hj; omega
  | succ i ih =>
    intro χ t hs j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih χ t hs.1 j hlt
    · exact hs.2.1

private lemma surv_prev_R {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) {i : ℕ} (hi : 1 ≤ i)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : Surv flag D η i χ t) :
    RVal flag D η (i - 1) χ t ≤ LLayer D i := by
  have heq : i = (i - 1) + 1 := by omega
  have hs' : Surv flag D η ((i - 1) + 1) χ t := heq ▸ hs
  have h1 : RVal flag D η (i - 1) χ t ≤ LLayer D (i - 1) / 2 := hs'.2.2
  rw [← LLayer_succ D (i - 1), ← heq] at h1
  exact h1

private lemma measurableSet_Surv {q : ℕ} [NeZero q]
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {D η : ℝ} (hD : 10 ≤ D) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (i : ℕ) (χ : DirichletCharacter ℂ q) :
    MeasurableSet {t : ℝ | Surv flag D η i χ t} := by
  induction i with
  | zero => simp [Surv]
  | succ i ih =>
    have hB : MeasurableSet {t : ℝ | ‖dirEval q χ t (BPoly D η (if flag then 1 else -1) i)‖ ≤ LLayer D i} :=
      (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one hD i)).norm continuous_const).measurableSet
    have hR : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ LLayer D i / 2} :=
      (isClosed_le (continuous_RVal hGRH flag hD hη0 hη_hi i χ) continuous_const).measurableSet
    unfold Surv
    exact ih.inter (hB.inter hR)

private lemma halving_tree_partition {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ}
    (hD : 10 ≤ D) (χ : DirichletCharacter ℂ q) (t : ℝ) (hY_cap : YVal flag χ η t ≤ 2 * D)
    (I : ℕ) (f : ℝ) (hf_nn : 0 ≤ f) :
    letI := Classical.propDecidable
    f ≤ (if Surv flag D η I χ t then f else 0) +
      ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
  classical
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hstep : ∀ i : ℕ,
      (if Surv flag D η i χ t then f else 0) ≤
        (if Surv flag D η (i + 1) χ t then f else 0) +
        ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
    intro i
    by_cases hs : Surv flag D η i χ t
    · rw [ite_eq_left hs]
      by_cases hs1 : Surv flag D η (i + 1) χ t
      · rw [ite_eq_left hs1]
        have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_right hs1, zero_add]
        have hgood := surv_goodBlocks flag D η i χ t hs
        by_cases hB : LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖
        · have hbe : BlockExit flag D η i χ t := by
            refine ⟨hgood, ?_, hB⟩
            by_cases hi0 : i = 0
            · exact Or.inl hi0
            · exact Or.inr (surv_prev_R flag D η (by omega) χ t hs)
          rw [ite_eq_left hbe]
          have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
        · have hBle : ‖dirEval q χ t (BPoly D η ε i)‖ ≤ LLayer D i := le_of_not_gt hB
          have hRgt : LLayer D i / 2 < RVal flag D η i χ t := by
            by_contra hRle
            exact hs1 ⟨hs, hBle, le_of_not_gt hRle⟩
          have hgood1 : GoodBlocks D η ε (i + 1) χ t := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hgood j hlt
            · exact hBle
          have hRhi : RVal flag D η i χ t ≤ 2 * LLayer D i := by
            by_cases hi0 : i = 0
            · subst hi0
              have hS0 : SVal D η ε 0 χ t = 0 := by
                unfold SVal
                simp [BPoly, layerBPoly, QLayer_zero_empty hD, dirEval]
              have hL0 : LLayer D 0 = 2 * D := by simp [LLayer]
              unfold RVal; rw [hS0, Complex.zero_re, sub_zero, hL0]; linarith
            · have hprev := surv_prev_R flag D η (by omega : 1 ≤ i) χ t hs
              have hSstep : SVal D η ε i χ t = SVal D η ε (i - 1) χ t + dirEval q χ t (BPoly D η ε i) := by
                unfold SVal
                have heq : i + 1 = (i - 1 + 1) + 1 := by omega
                rw [heq, Finset.sum_range_succ, show i - 1 + 1 = i by omega]
              have hRstep : RVal flag D η i χ t =
                  RVal flag D η (i - 1) χ t - (dirEval q χ t (BPoly D η ε i)).re := by
                unfold RVal; rw [hSstep, Complex.add_re]; ring
              have hneg_re : -(dirEval q χ t (BPoly D η ε i)).re ≤ ‖dirEval q χ t (BPoly D η ε i)‖ :=
                (neg_le_abs _).trans (Complex.abs_re_le_norm _)
              linarith
          have hre : ResidExit flag D η i χ t := ⟨hgood1, hRgt, hRhi⟩
          rw [ite_eq_left hre]
          have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
    · rw [ite_eq_right hs]
      have h0 : 0 ≤ (if Surv flag D η (i + 1) χ t then f else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      linarith
  induction I with
  | zero => simp [Surv]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep k]

private lemma halving_tree_moment_zeta
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), q = 1 → b = T → 10 ≤ T → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) →
        0 < (primSet q).card → D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤ C * η ^ (-(r ^ 2 / 4)) := by
  have hr1 : r ≤ 1 := hrθ.trans hθ1
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap⟩ := pointwise_Y_cap_zeta hGRH hc
  obtain ⟨Ltail, hLtail_ge, htail_bound⟩ :=
    weighted_tail_bound_zeta hGRH hθ0 hθ1 hr0 hrθ hc hC1H hC2H hHTH_raw
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds hθ0 hr0 hr1 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max Dcap (max (Real.exp 100) L_star)
  refine ⟨C, D0, by positivity, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro q _ T b η hq hb hT hDt_win hprim hDb_D0 hθD_Db hη_lo hη_hi
  classical
  set D : ℝ := Real.log ((q : ℝ) * b)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := le_rfl
  have hDb_e100 : Real.exp 100 ≤ Db := ((le_max_left _ _).trans (le_max_right _ _)).trans hDb_D0
  have hD_Dcap : Dcap ≤ D := ((le_max_left _ _).trans hDb_D0).trans hDb_le_D
  have hD_Lstar : L_star ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans (hDb_D0.trans hDb_le_D)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0_pos) hη_lo
  have hLstar_1000 : 1000 ≤ L_star := (le_max_left _ _).trans hLstar_ge
  have hLstar_tail : Ltail ≤ L_star := (le_max_right _ _).trans hLstar_ge
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly D η ε (r / 2) j).support, ‖PPoly D η ε (r / 2) j n‖ ^ 2 ≤ Mbound := fun j =>
    (PPoly_l2_le hD_ge10 (by linarith : 0 < r / 2) hη0 hη_hi hε_le1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1
  -- Stopping depth I: least i with LLayer D i < L_star
  have hex_I : ∃ i : ℕ, LLayer D i < L_star := by
    let k : ℕ := ⌈2 * D / L_star⌉₊ + 1
    refine ⟨k, ?_⟩
    unfold LLayer
    rw [div_lt_iff₀ (by positivity)]
    have hk_gt : 2 * D / L_star < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [k]; push_cast; linarith)
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hmul := mul_lt_mul_of_pos_left (hk_gt.trans h2k) (show 0 < L_star by linarith)
    rwa [mul_div_cancel₀ _ (show L_star ≠ 0 by linarith)] at hmul
  let I : ℕ := Nat.find hex_I
  have hI_lt : LLayer D I < L_star := Nat.find_spec hex_I
  have hI_min : ∀ i < I, L_star ≤ LLayer D i := fun i hi => le_of_not_gt (Nat.find_min hex_I hi)
  have hI_pos : 1 ≤ I := by
    by_contra h0
    have hI0 : I = 0 := by omega
    rw [hI0, LLayer, pow_zero, div_one] at hI_lt
    linarith
  have hL_Iprev : L_star ≤ LLayer D (I - 1) := hI_min (I - 1) (by omega)
  -- Partition of unity integrated over hybridAvg
  have hpart : hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤
      hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) +
      ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) := by
    have hcontY : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => Real.exp (r * YVal flag χ η t)) :=
      fun χ => Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))
    have hint_Y : ∀ χ ∈ primSet q, IntegrableOn (fun t => Real.exp (r * YVal flag χ η t)) (Icc T (T + b)) :=
      fun χ _ => (hcontY χ).continuousOn.integrableOn_compact isCompact_Icc
    have hint_S : ∀ χ ∈ primSet q, IntegrableOn (fun t => if Surv flag D η I χ t then
        Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun χ _ => integrableOn_ite_continuous (hcontY χ) (measurableSet_Surv hGRH flag hD_ge10 hη0 hη_hi I χ)
    have hint_B : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous (hcontY χ) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε i χ
      have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} := by
        by_cases hi0 : i = 0
        · simp [hi0]
        · have : {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} =
              {t : ℝ | RVal flag D η (i - 1) χ t ≤ LLayer D i} := by ext t; simp [hi0]
          rw [this]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
      have h3 : MeasurableSet {t : ℝ | LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖} :=
        (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one hD_ge10 i)).norm).measurableSet
      unfold BlockExit; dsimp only
      exact h1.inter (h2.inter h3)
    have hint_R : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous (hcontY χ) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε (i + 1) χ
      have h2 : MeasurableSet {t : ℝ | LLayer D i / 2 < RVal flag D η i χ t} :=
        (isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet
      have h3 : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ 2 * LLayer D i} :=
        (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet
      unfold ResidExit; dsimp only
      exact h1.inter (h2.inter h3)
    have hint_BR : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        (if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) (Icc T (T + b)) :=
      fun i hi χ hχ => (hint_B i hi χ hχ).add (hint_R i hi χ hχ)
    have hint_sum : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) (Icc T (T + b)) :=
      fun χ hχ => integrable_finsetSum (Finset.range I) fun i hi => hint_BR i hi χ hχ
    have hrew_sum : ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) =
        hybridAvg q T b (fun χ t => ∑ i ∈ Finset.range I,
          ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
           (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) := by
      rw [hybridAvg_finset_sum (Finset.range I) _ hint_BR]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact (hybridAvg_add (hint_B i hi) (hint_R i hi)).symm
    rw [hrew_sum, ← hybridAvg_add hint_S hint_sum]
    refine hybridAvg_mono hb0 hint_Y (fun χ hχ => (hint_S χ hχ).add (hint_sum χ hχ)) ?_
    intro χ hχ t ht
    have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
    exact halving_tree_partition flag hD_ge10 χ t
      (hYcap q T b η hq hb hT hDt_win hD_Dcap hη_lo hη_hi flag χ hprim_χ t ht) I _ (Real.exp_pos _).le
  -- Term 1: Terminal survivors Surv I
  have hsurv_le : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      32 * Real.pi * Real.exp (r * L_star + 1) * Mbound := by
    have hLprev10 : 10 ≤ LLayer D (I - 1) := by linarith
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) (I - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hpt : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L_star + 1) * hybridAvg q T b (fun χ t => ‖dirEval q χ t (PPoly D η ε (r / 2) (I - 1))‖ ^ 2) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ _
        exact integrableOn_ite_continuous
          (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi)))
          (measurableSet_Surv hGRH flag hD_ge10 hη0 hη_hi I χ)
      · intro χ _
        exact (continuous_const.mul ((continuous_dirEval χ hP_1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
      · intro χ _ t _
        by_cases hs : Surv flag D η I χ t
        · rw [ite_eq_left hs]
          have hR_le : RVal flag D η (I - 1) χ t ≤ L_star := (surv_prev_R flag D η hI_pos χ t hs).trans hI_lt.le
          have hgood := surv_goodBlocks flag D η I χ t hs
          have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
            hLprev10 χ t (fun j hj => hgood j (by omega))
          have hY_eq : YVal flag χ η t = RVal flag D η (I - 1) χ t + (SVal D η ε (I - 1) χ t).re := by
            unfold RVal; ring
          rw [hY_eq, mul_add, Real.exp_add]
          have h1 : Real.exp (r * RVal flag D η (I - 1) χ t) ≤ Real.exp (r * L_star) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)
          have h2 : Real.exp (r * (SVal D η ε (I - 1) χ t).re) ≤
              Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) (I - 1))‖ ^ 2 := by
            simpa only [show 2 * (r / 2) = r by ring] using hPlb
          have hm := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
          refine hm.trans_eq ?_; rw [← mul_assoc, ← Real.exp_add]
        · rw [ite_eq_right hs]; positivity
    have hlen_term : 26 * D / (LLayer D (I - 1)) ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by
        have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
        rw [div_le_iff₀ (by linarith only [hlogDb])]; nlinarith only [hlogDb, hDb0]
      have h26 := (hLstar_spec (LLayer D (I - 1)) hL_Iprev).1
      have hm := mul_le_mul_of_nonneg_right h26 hD0_pos.le
      have hθD_Db' : θ * D ≤ Db := hθD_Db
      linarith [show 26 / LLayer D (I - 1) ^ 3 * D = 26 * D / LLayer D (I - 1) ^ 3 by ring]
    have hmv := hybridAvg_dirEval_le_zeta (T := T) hq hb hT hprim hDb_e100 (Real.one_le_exp (by positivity))
      (by rwa [Real.log_exp]) (PPoly D η ε (r / 2) (I - 1)) hP_supp
    calc hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0)
        ≤ Real.exp (r * L_star + 1) * (32 * Real.pi * Mbound) :=
          hpt.trans (mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left (hP_l2 (I - 1)) (by positivity)))
            (Real.exp_pos _).le)
      _ = 32 * Real.pi * Real.exp (r * L_star + 1) * Mbound := by ring
  -- Term 2: Sum of block and residual exits over i < I
  have hexits_le : ∑ i ∈ Finset.range I,
      (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
       hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) ≤
      Mbound := by
    have hlayer : ∀ i ∈ Finset.range I,
        hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        2 * Mbound / LLayer D i := by
      intro i hi
      have hLi_star : L_star ≤ LLayer D i := hI_min i (Finset.mem_range.mp hi)
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hLstar_spec (LLayer D i) hLi_star
      have hB := block_exit_bound hGRH (T := T) flag hq hb hT hprim hθ0 hr0 hr1 hDb_e100 hθD_Db hη0 hη_hi hM_nn
        (by linarith) hs1 hs2 hs3 hP_l2
      have hR := residual_exit_bound hGRH flag hb0 hr0 hr1 hD_ge10 hη0 hη_hi hM_nn (by linarith) hs4
        (fun V hVlo hVhi => htail_bound q T b η V i flag hq hb hT hDt_win hprim hDb_e100 hθD_Db hη_lo hη_hi
          (hLstar_tail.trans hLi_star) hVlo hVhi)
      dsimp only at hB hR
      linarith [show Mbound / LLayer D i + Mbound / LLayer D i = 2 * Mbound / LLayer D i by ring]
    have hgeo : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i ≤ 2 / L_star := by
      have hsum_pow : ∑ i ∈ Finset.range I, (2 : ℝ) ^ i = (2 : ℝ) ^ I - 1 := by
        have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) I
        linarith
      have hrew : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i = ((2 : ℝ) ^ I - 1) / (2 * D) := by
        have h1 : ∀ i : ℕ, (1 : ℝ) / LLayer D i = (2 : ℝ) ^ i / (2 * D) := fun i => by
          unfold LLayer; field_simp [hD0_pos.ne']
        simp_rw [h1, ← Finset.sum_div, hsum_pow]
      rw [hrew]
      have hLI_ge : L_star / 2 ≤ LLayer D I := by
        have heq : I = (I - 1) + 1 := by omega
        rw [heq, LLayer_succ]
        linarith
      have hLI_pos : 0 < LLayer D I := LLayer_pos hD0_pos I
      calc ((2 : ℝ) ^ I - 1) / (2 * D)
          ≤ (2 : ℝ) ^ I / (2 * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / LLayer D I := by unfold LLayer; field_simp [hD0_pos.ne']
        _ ≤ 1 / (L_star / 2) := one_div_le_one_div_of_le (by linarith) hLI_ge
        _ = 2 / L_star := by ring
    calc ∑ i ∈ Finset.range I,
          (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
           hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))
        ≤ ∑ i ∈ Finset.range I, 2 * Mbound / LLayer D i := Finset.sum_le_sum hlayer
      _ = (2 * Mbound) * ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (2 * Mbound) * (2 / L_star) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ Mbound := by
          have h4 : 4 / L_star ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hm := mul_le_mul_of_nonneg_left h4 hM_nn
          linarith [show 2 * Mbound * (2 / L_star) = Mbound * (4 / L_star) by ring]
  have hcomb := hpart.trans (add_le_add hsurv_le hexits_le)
  refine hcomb.trans_eq ?_
  dsimp [C, Mbound]
  have hexp_eq : -((r / 2) ^ 2) = -(r ^ 2 / 4) := by ring
  rw [hexp_eq]; ring


/-- Sharp single-line moment on `[T, 2T]` for `riemannZeta` (both `flag = false` and `flag = true`)
    for any `0 < r ≤ 1` and `0 < c`. -/
lemma zeta_sharp_moment
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (T η : ℝ), 10 ≤ T → D0 ≤ Real.log T → c / Real.log T ≤ η → η ≤ 1 / 4 →
        (1 / T) * ∫ t in Icc T (2 * T),
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1)
            (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ r ≤
          C * η ^ (-(r ^ 2 / 4)) := by
  obtain ⟨C, D0, hC, hD0, hM⟩ :=
    halving_tree_moment_zeta hGRH (r := r) (θ := 1) (c := c)
      zero_lt_one le_rfl hr0 hr1 hc flag
  refine ⟨C, D0, hC, hD0, fun T η hT hD hη_lo hη_hi => ?_⟩
  have hDt_win : ∀ t ∈ Icc T (T + T), 2 + |t| ≤ 3 * T := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [abs_of_nonneg ht0]
    linarith [ht.2]
  have hD_pos : 0 < Real.log T :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 100) hD0) hD
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  have hprim : 0 < (primSet 1).card := by rw [primSet_one_card]; omega
  have hlog1T : Real.log (((1 : ℕ) : ℝ) * T) = Real.log T := by simp
  have h1 := hM 1 T T η rfl rfl hT hDt_win hprim (by rwa [hlog1T]) (by linarith)
    (by rwa [hlog1T]) hη_hi
  have hI : Icc T (2 * T) = Icc T (T + T) := by congr 1; ring
  have hrew : (1 / T) * ∫ t in Icc T (2 * T),
      ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1)
        (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ r =
      hybridAvg 1 T T (fun χ t => Real.exp (r * YVal flag χ η t)) := by
    unfold hybridAvg
    rw [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, hI]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    dsimp only
    have hexp := exp_r_YVal_eq hGRH flag (1 : DirichletCharacter ℂ 1) (r := r) hη0 hη_hi t
    rw [hexp]
    cases flag <;> simp [ApAllModuli.Fg, lineS]
  rwa [hrew]

/-- Specialized `r = 1, c = 1` sharp single-line moment for `riemannZeta` on `[T, 2T]`. -/
lemma zeta_sharp_moment_flag
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (T η : ℝ), 10 ≤ T → D0 ≤ Real.log T → 1 / Real.log T ≤ η → η ≤ 1 / 4 →
        (1 / T) * ∫ t in Icc T (2 * T),
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1)
            (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, D0, hC, hD0, hM⟩ := zeta_sharp_moment hGRH zero_lt_one le_rfl zero_lt_one flag
  refine ⟨C, D0, hC, hD0, fun T η hT hD hη_lo hη_hi => ?_⟩
  simpa using hM T η hT hD hη_lo hη_hi

end ZetaSharp


/-! ### Section 3: Small-Block Pointwise Bound on `Re s = 1/2 + 100 / log x` -/

namespace SmallBlockPointwise

open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

private lemma zeta_compact_lower (rh : RiemannHypothesis) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ η t : ℝ, 0 < η → η ≤ 1 / 4 → |t| ≤ 10 →
      ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ C / η ^ k := by
  let U0 : Set ℂ := {z : ℂ | z.re < 1}
  have hU0_open : IsOpen U0 := isOpen_lt Complex.continuous_re continuous_const
  have hU0_conv : Convex ℝ U0 := by
    intro x hx y hy a b ha hb hab
    show (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re < 1 := hx
    have hy' : y.re < 1 := hy
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith
  have hU0_preconn : IsPreconnected U0 := hU0_conv.isPreconnected
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U0 := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU0_open
    have hne : z ≠ 1 := fun h => by subst h; norm_num [U0] at hz
    exact (differentiableAt_riemannZeta hne).differentiableWithinAt
  have h34_mem : ((3 / 4 : ℝ) : ℂ) ∈ U0 := by show ((3 / 4 : ℝ) : ℂ).re < 1; norm_num
  have h34_ne : riemannZeta ((3 / 4 : ℝ) : ℂ) ≠ 0 := by
    intro hz
    have htriv : ¬ ∃ n : ℕ, ((3 / 4 : ℝ) : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : ((3 / 4 : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have := rh _ hz htriv hne1
    norm_num at this
  have hzone_ne : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0 := by
    intro z h1 h2 hz
    have htriv : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : z ≠ 1 := fun h => by subst h; norm_num at h2
    have := rh z hz htriv hne1
    linarith
  let S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Icc (-10 : ℝ) 10)
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hS_sub : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 3 / 4 := by
    rintro z ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact hx
  let P : Set ℂ → Prop := fun U => ∃ (k : ℕ) (C : ℝ), 0 < C ∧
    ∀ z ∈ U, 1 / 2 < z.re → z.re ≤ 3 / 4 → (z.re - 1 / 2) ^ k ≤ C * ‖riemannZeta z‖
  have hPS : P S := by
    apply hS_comp.induction_on (p := P)
    · exact ⟨0, 1, zero_lt_one, by simp⟩
    · intro U V huv ⟨k, C, hC, H⟩
      exact ⟨k, C, hC, fun z hz => H z (huv hz)⟩
    · intro U V ⟨k, C, hC, H⟩ ⟨j, D, hD, G⟩
      refine ⟨k + j, C + D, by positivity, fun z hz hz1 hz2 => ?_⟩
      have h0 : 0 ≤ z.re - 1 / 2 := by linarith
      have h1 : z.re - 1 / 2 ≤ 1 := by linarith
      rcases hz with hz | hz
      · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right k j)).trans
          ((H z hz hz1 hz2).trans (by gcongr; linarith))
      · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_left j k)).trans
          ((G z hz hz1 hz2).trans (by gcongr; linarith))
    · intro w hw
      have hw_mem : w ∈ U0 := by
        show w.re < 1; linarith [(hS_sub w hw).2]
      have horder : analyticOrderAt riemannZeta w ≠ ⊤ :=
        hzeta_an.analyticOrderAt_ne_top_of_isPreconnected hU0_preconn h34_mem hw_mem
          (by rw [analyticOrderAt_eq_zero.mpr (.inr h34_ne)]; simp)
      let k := analyticOrderNatAt riemannZeta w
      have ht := (hzeta_an w hw_mem).isTheta_pow_sub horder
      obtain ⟨C, hC, H⟩ := ht.2.exists_pos
      have hb : ∀ᶠ z in 𝓝 w, ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖ := by
        simpa only [k, Asymptotics.IsBigOWith, norm_pow] using H
      rcases (hS_sub w hw).1.eq_or_lt with he | hl
      · refine ⟨{z : ℂ | ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖},
          mem_nhdsWithin_of_mem_nhds hb, k, C, hC, fun z hz hzr _ => ?_⟩
        apply le_trans _ hz
        apply pow_le_pow_left₀ (by linarith)
        simpa [Complex.sub_re, ← he] using (Complex.re_le_norm (z - w))
      · have hne : riemannZeta w ≠ 0 := hzone_ne w hl (by linarith [(hS_sub w hw).2])
        let δ0 := ‖riemannZeta w‖ / 2
        have hδ0 : 0 < δ0 := by dsimp [δ0]; positivity
        have hmem : ∀ᶠ z in 𝓝 w, δ0 < ‖riemannZeta z‖ :=
          (hzeta_an w hw_mem).continuousAt.norm
            (lt_mem_nhds (by dsimp [δ0]; linarith [norm_pos_iff.mpr hne] : δ0 < ‖riemannZeta w‖))
        refine ⟨{z : ℂ | δ0 < ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hmem, 0, δ0⁻¹,
          inv_pos.mpr hδ0, fun z hz _ _ => ?_⟩
        rw [pow_zero, ← div_eq_inv_mul]
        exact (one_le_div hδ0).mpr hz.le
  obtain ⟨k, C, hC, H⟩ := hPS
  refine ⟨k, C, hC, fun η t hη0 hη1 ht => ?_⟩
  have hmem : SingleModulusHybrid.lineS η t ∈ S := by
    refine ⟨(1 / 2 + η, t), ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩, rfl⟩
  have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by
    simp [SingleModulusHybrid.lineS]
  have hle := H _ hmem (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [hre, show (1 / 2 + η : ℝ) - 1 / 2 = η by ring] at hle
  have hne : riemannZeta (SingleModulusHybrid.lineS η t) ≠ 0 :=
    hzone_ne _ (by rw [hre]; linarith) (by rw [hre]; linarith)
  have hpos : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hpos (pow_pos hη0 k)]
  linarith

private lemma dirFull_bound {l : ℕ} (χ : DirichletCharacter ℂ l) {η h : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(CoarseBounds.dirFull χ η h t).re ≤ Real.exp h * (4 + 18 * SingleLineWeight.H (η * h)) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let B := 4 + 18 * SingleLineWeight.H (η * h)
  have hL : 0 ≤ SingleLineWeight.H (η * h) := (MertensRH.H_pos (mul_pos hη hh)).le
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm : ∀ n ∈ S, ‖(SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t‖ ≤ B := by
    intro n hn
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp : (0 : ℝ) < n := by linarith
    let y := Real.log (n : ℝ)
    have hy : 0 < y := Real.log_pos hn1
    have hyh : y ≤ h := (Real.log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hv := SingleLineWeight.weight_bound hh hy hyh hη hη2
    have he : Real.exp (-(η * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y / h - 1 / 2)] : y / h * (1 - y / h) ≤ 1) hL
    have hb : SingleLineWeight.weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4 * he + 18 * hcor
    have hlog : ArithmeticFunction.vonMangoldt n ≤ y := ArithmeticFunction.vonMangoldt_le_log
    have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1.le
    have hnw := SingleLineWeight.weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (Real.sqrt_nonneg _))
    have hphase : ‖SingleLinePrime.wave n t‖ = 1 :=
      SingleModulusHybrid.norm_dirWave (by omega) t
    have hχle : ‖χ (n : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    rw [norm_mul, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    have h1 : SingleLineMass.term η h n * ‖χ (n : ZMod l)‖ ≤ SingleLineMass.term η h n :=
      mul_le_of_le_one_right hpos hχle
    refine h1.trans ?_
    unfold SingleLineMass.term
    rw [div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr hp))]
    exact (mul_le_mul hb hlog ArithmeticFunction.vonMangoldt_nonneg hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le hs) hB)
  have hcard : (S.card : ℝ) ≤ Real.exp h := by
    apply le_trans _ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast (show S.card ≤ ⌊Real.exp h⌋₊ by simp [S, Nat.card_Icc])
  apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply le_trans (norm_sum_le ..)
  apply le_trans (Finset.sum_le_sum hterm)
  simpa using mul_le_mul_of_nonneg_right hcard hB

private lemma log_le_four_rpow_quarter {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX (1 / 4 : ℝ))
  rw [Real.log_rpow hX] at h1
  linarith

private lemma log_le_two_sqrt {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ 2 * Real.sqrt X := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX)
  rw [Real.log_sqrt hX.le] at h1
  linarith

private lemma primSet_two_empty : ApAllModuli.primSet 2 = ∅ := by
  have hcard_r : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
    rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]
    unfold ApAllModuli.primCount
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hd, Finset.sum_pair (by decide)]
    have hm2 : ArithmeticFunction.moebius 2 = -1 := by
      have hp : Nat.Prime 2 := by decide
      exact ArithmeticFunction.moebius_apply_prime hp
    have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    norm_num [hm1, hm2]
  have hcard : (ApAllModuli.primSet 2).card = 0 := by exact_mod_cast hcard_r
  exact Finset.card_eq_zero.mp hcard

private lemma gw_sum_eq_dirFull {l : ℕ} (χ : DirichletCharacter ℂ l) {η h t : ℝ} :
    (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
    CoarseBounds.dirFull χ η h t := by
  unfold CoarseBounds.dirFull
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn1
  have hlog' : Real.log (n : ℝ) ≤ h :=
    (Real.log_le_iff_le_exp (by linarith)).mpr
      ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
  simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]

/-- Uniform pointwise bound on `Re s = 1/2 + 100 / log x` for small `(l, t)` blocks
    with `l * (2 + |t|) ≤ 4 * x ^ (1 / 100)`. -/
private lemma small_block_pointwise_zeta
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
      ∀ (x η : ℝ), x0 ≤ x →
        let X : ℝ := Real.log x
        1 / X ≤ η → η ≤ 1 / 4 →
        ∀ (t : ℝ), 2 + |t| ≤ 4 * x ^ (1 / 100 : ℝ) →
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
            x ^ (3 / 100 : ℝ) := by
  have hRH := ApAllModuli.GRH_implies_RH hGRH
  obtain ⟨C_z, hC_z, hGW_z⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality hRH
  obtain ⟨k_comp, C_comp, hC_comp, hcomp⟩ := zeta_compact_lower hRH
  let X0 : ℝ := max (Real.exp 20)
    (max ((84000 : ℝ) ^ 4)
      (max ((5000 * (C_z + 1)) ^ 2)
        ((1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1)) ^ 2)))
  have hX0_ge_e20 : Real.exp 20 ≤ X0 := le_max_left ..
  have hX0_ge2 : (2 : ℝ) ≤ X0 := le_trans (by linarith [Real.add_one_le_exp (20 : ℝ)]) hX0_ge_e20
  refine ⟨Real.exp X0, Real.exp_le_exp.mpr hX0_ge2, ?_⟩
  intro x η hx X hη_lo hη_hi t hlt_bd
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by
    dsimp [X]
    have := Real.log_le_log (Real.exp_pos X0) hx
    rwa [Real.log_exp] at this
  have hX_e20 : Real.exp 20 ≤ X := hX0_ge_e20.trans hX_ge
  have hX_ge_84 : (84000 : ℝ) ^ 4 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_ge
  have hX_ge_GW : (5000 * (C_z + 1)) ^ 2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_ge
  have hX_ge_comp : (1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1)) ^ 2 ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_ge
  have hX_ge_4000 : (4000 : ℝ) ≤ X := by
    have : (4000 : ℝ) ≤ (84000 : ℝ) ^ 4 := by norm_num
    linarith only [this, hX_ge_84]
  have hX0_pos : 0 < X := by linarith only [hX_ge_4000]
  have hlogX_ge20 : (20 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 20) hX_e20
    rwa [Real.log_exp] at this
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hX0_pos) hη_lo
  have hfac_le_X : 1 + 1 / (2 * η) ≤ X := by
    have hinv_le : 1 / (2 * η) ≤ X / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_left hη_lo hX0_pos.le
      rw [mul_one_div_cancel hX0_pos.ne'] at h1
      linarith only [h1]
    linarith only [hinv_le, hX_ge_4000]
  have hFg_fac := CoarseBounds.norm_Fg_le_factor_mul_inv flag (1 : DirichletCharacter ℂ 1) hη0 t
  have hsqrtX_ge_GW : 5000 * (C_z + 1) ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt hX_ge_GW
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrtX_ge_comp : 1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1) ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt hX_ge_comp
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrtX_ge_4000 : (4000 : ℝ) ≤ Real.sqrt X := by linarith only [hsqrtX_ge_GW, hC_z]
  have hX_q_ge : (84000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_ge_84 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((84000 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 84000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hlogX_small : Real.log X ≤ (1 / 1000 : ℝ) * X := by
    have h1 := log_le_two_sqrt hX0_pos
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    have h2 : 2 * Real.sqrt X ≤ (1 / 1000 : ℝ) * X := by
      nlinarith only [hsqrtX_ge_4000, hsq, Real.sqrt_nonneg X]
    linarith only [h1, h2]
  have hxp_eq : x ^ (3 / 100 : ℝ) = Real.exp ((3 / 100 : ℝ) * X) := by
    rw [Real.rpow_def_of_pos hx_pos]; refine congrArg Real.exp ?_; dsimp [X]; ring
  have hL_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t) =
      riemannZeta (SingleModulusHybrid.lineS η t) := congrFun DirichletCharacter.LFunction_modOne_eq _
  by_cases ht10 : |t| ≤ 10
  · have hc := hcomp η t hη0 hη_hi ht10
    rw [hL_eq] at hFg_fac
    have hinv_le : ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ C_comp * X ^ k_comp := by
      refine hc.trans ?_
      rw [div_eq_mul_inv, ← inv_pow]
      have hηinv : η⁻¹ ≤ X := by
        have := inv_anti₀ (div_pos zero_lt_one hX0_pos) hη_lo
        rwa [one_div, inv_inv] at this
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hηinv k_comp) hC_comp.le
    have hprod : ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
        C_comp * X ^ (k_comp + 1) := by
      calc ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖
          ≤ (1 + 1 / (2 * η)) * ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ := hFg_fac
        _ ≤ X * (C_comp * X ^ k_comp) :=
            mul_le_mul hfac_le_X hinv_le (norm_nonneg _) hX0_pos.le
        _ = C_comp * X ^ (k_comp + 1) := by rw [pow_succ]; ring
    refine hprod.trans ?_
    rw [hxp_eq]
    have hpos_prod : 0 < C_comp * X ^ (k_comp + 1) := mul_pos hC_comp (pow_pos hX0_pos _)
    rw [← Real.exp_log hpos_prod]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul hC_comp.ne' (pow_ne_zero _ hX0_pos.ne'), Real.log_pow]
    push_cast
    have h1 : Real.log C_comp ≤ |Real.log C_comp| := le_abs_self _
    have h2 := log_le_two_sqrt hX0_pos
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    have h3 : |Real.log C_comp| + ((k_comp : ℝ) + 1) * (2 * Real.sqrt X) ≤ (3 / 100 : ℝ) * X := by
      have hsqrt1 : 1 ≤ Real.sqrt X := by linarith only [hsqrtX_ge_4000]
      have ha : |Real.log C_comp| ≤ |Real.log C_comp| * Real.sqrt X :=
        le_mul_of_one_le_right (abs_nonneg _) hsqrt1
      have hb : |Real.log C_comp| * Real.sqrt X + 2 * ((k_comp : ℝ) + 1) * Real.sqrt X ≤
          2 * (|Real.log C_comp| + (k_comp : ℝ) + 1) * Real.sqrt X := by
        nlinarith only [abs_nonneg (Real.log C_comp), Real.sqrt_nonneg X]
      nlinarith only [ha, hb, hsqrtX_ge_comp, hsq, Real.sqrt_nonneg X]
    have h4 : ((k_comp : ℝ) + 1) * Real.log X ≤ ((k_comp : ℝ) + 1) * (2 * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h3, h4]
  · have ht_ge10 : 10 ≤ |t| := le_of_not_ge ht10
    set h : ℝ := Real.log X / 2
    have hh_ge10 : 10 ≤ h := by dsimp [h]; linarith only [hlogX_ge20]
    have hh0 : 0 < h := by linarith only [hh_ge10]
    have hgw := hGW_z η h t hη0 (by linarith only [hη_hi]) hh0 ht_ge10
    dsimp only at hgw
    set H1 : ℝ := SingleLineWeight.H (η * h)
    have hH1_pos : 0 < H1 := MertensRH.H_pos (mul_pos hη0 hh0)
    have hηh_ge : 1 / X ≤ η * h := by
      have hh1 : (1 : ℝ) ≤ h := by linarith only [hh_ge10]
      exact hη_lo.trans (le_mul_of_one_le_right hη0.le hh1)
    have hH1_le : H1 ≤ (11 / 10 : ℝ) * Real.log X := by
      have h1 : H1 ≤ Real.log (1 + (η * h)⁻¹) := SingleModulusHybrid.HLoss_le_log_one_add_inv (mul_pos hη0 hh0)
      have hinv : (η * h)⁻¹ ≤ X := by
        have := inv_anti₀ (div_pos zero_lt_one hX0_pos) hηh_ge
        rwa [one_div, inv_inv] at this
      have h2 : Real.log (1 + (η * h)⁻¹) ≤ Real.log (2 * X) :=
        Real.log_le_log (by positivity) (by linarith only [hinv, hX_ge_4000])
      rw [Real.log_mul (by norm_num) hX0_pos.ne'] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h1, h2, hlog2, hlogX_ge20]
    have hH1_div_h : H1 / h ≤ 11 / 5 := by
      rw [div_le_iff₀ hh0]; dsimp [h]; linarith only [hH1_le]
    have h1pH1_h2 : (1 + H1) / h ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hh0)]
      have hH1_h : H1 ≤ (11 / 5 : ℝ) * h := by dsimp [h]; linarith only [hH1_le]
      nlinarith only [hH1_h, hh_ge10]
    have hDt_le : Real.log (2 + |t|) ≤ Real.log 4 + (1 / 100 : ℝ) * X := by
      have h2 := Real.log_le_log (by positivity) hlt_bd
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at h2
      exact h2
    have hDt_term : Real.log (2 + |t|) * H1 / h ≤ 5 + (11 / 500 : ℝ) * X := by
      have hlog4_2 : Real.log 4 ≤ 2 := by
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4eq, Real.log_pow]; push_cast
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1' : Real.log (2 + |t|) * (H1 / h) ≤ (2 + (1 / 100 : ℝ) * X) * (11 / 5) :=
        mul_le_mul (by linarith only [hDt_le, hlog4_2]) hH1_div_h (div_nonneg hH1_pos.le hh0.le)
          (by linarith only [hX0_pos])
      have hmul_eq : Real.log (2 + |t|) * H1 / h = Real.log (2 + |t|) * (H1 / h) := by ring
      rw [hmul_eq]; linarith only [h1']
    have hsum_z : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
        (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
            Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
          ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
        CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t := by
      rw [← gw_sum_eq_dirFull (1 : DirichletCharacter ℂ 1)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      rw [h1, mul_one]
    rw [hsum_z] at hgw
    have hdir_le : -(CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t).re ≤ (1 / 1000 : ℝ) * X := by
      have hb := dirFull_bound (1 : DirichletCharacter ℂ 1) hη0 (by linarith only [hη_hi]) hh0 t
      have hexp_h : Real.exp h = X ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hX0_pos]; refine congrArg Real.exp ?_; dsimp [h]; ring
      rw [hexp_h] at hb
      have hB_le : 4 + 18 * H1 ≤ 84 * X ^ (1 / 4 : ℝ) := by
        have hlq := log_le_four_rpow_quarter hX0_pos
        have h1 : 1 ≤ X ^ (1 / 4 : ℝ) := by linarith only [hX_q_ge]
        linarith only [hH1_le, hlq, h1]
      have hmul := mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg hX0_pos.le (1 / 2 : ℝ))
      have hcomb : X ^ (1 / 2 : ℝ) * (84 * X ^ (1 / 4 : ℝ)) = 84 * X ^ (3 / 4 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hX0_pos]; norm_num
      have hX34 : 84 * X ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * X := by
        have hmul2 := mul_le_mul_of_nonneg_right hX_q_ge (Real.rpow_nonneg hX0_pos.le (3 / 4 : ℝ))
        have hpow1 : X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X := by
          rw [← Real.rpow_add hX0_pos]; norm_num
        rw [hpow1] at hmul2
        linarith only [hmul2]
      exact hb.trans ((hmul.trans_eq hcomb).trans hX34)
    have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 3 * X ^ (1 / 4 : ℝ) := by
      have hinv_t2 : |t| ^ (-2 : ℤ) ≤ 1 := by
        rw [zpow_neg, zpow_two]
        exact inv_le_one_of_one_le₀ (by nlinarith only [ht_ge10])
      have hexp_h2 : Real.exp (h / 2) = X ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hX0_pos]; refine congrArg Real.exp ?_; dsimp [h]; ring
      rw [hexp_h2]
      have h1_le : 1 ≤ X ^ (1 / 4 : ℝ) := by linarith only [hX_q_ge]
      have hbr : 1 + (1 + X ^ (1 / 4 : ℝ)) * (1 + H1) / h ^ 2 ≤ 3 * X ^ (1 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1pH1_h2 (by positivity : 0 ≤ 1 + X ^ (1 / 4 : ℝ))
        have heq : (1 + X ^ (1 / 4 : ℝ)) * ((1 + H1) / h ^ 2) = (1 + X ^ (1 / 4 : ℝ)) * (1 + H1) / h ^ 2 := by ring
        linarith only [hmul, heq, h1_le]
      have hbr_nn : 0 ≤ 1 + (1 + X ^ (1 / 4 : ℝ)) * (1 + H1) / h ^ 2 := by positivity
      exact (mul_le_of_le_one_left hbr_nn hinv_t2).trans hbr
    have herr_le : C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤ (2 / 1000 : ℝ) * X := by
      have hsum_br : 1 + H1 / h + (1 + H1) / h ^ 2 +
          |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 8 * X ^ (1 / 4 : ℝ) := by
        have h1 : 1 ≤ X ^ (1 / 4 : ℝ) := by linarith only [hX_q_ge]
        linarith only [hH1_div_h, h1pH1_h2, hPt_le, h1]
      have h1 : C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
          |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤ 8 * C_z * X ^ (1 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_br hC_z.le
        have heq : C_z * (8 * X ^ (1 / 4 : ℝ)) = 8 * C_z * X ^ (1 / 4 : ℝ) := by ring
        linarith only [hmul, heq]
      have hXq_le_sq : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hX_ge_4000]) (by norm_num)
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
      have h2 : 8 * C_z * X ^ (1 / 4 : ℝ) ≤ (2 / 1000 : ℝ) * X := by
        have ha : 8 * C_z * X ^ (1 / 4 : ℝ) ≤ 8 * C_z * Real.sqrt X :=
          mul_le_mul_of_nonneg_left hXq_le_sq (by positivity)
        nlinarith only [ha, hsqrtX_ge_GW, hsq, Real.sqrt_nonneg X, hC_z]
      exact h1.trans h2
    have hY_le : -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤ (27 / 1000 : ℝ) * X := by
      have h5small : (5 : ℝ) ≤ (2 / 1000 : ℝ) * X := by linarith only [hX_ge_4000]
      change -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤
        Real.log (2 + |t|) * H1 / h - (CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t).re +
        C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
          |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) at hgw
      linarith only [hgw, hDt_term, hdir_le, herr_le, h5small]
    have hne : riemannZeta (SingleModulusHybrid.lineS η t) ≠ 0 := by
      rw [← hL_eq]
      have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by
        simp only [SingleModulusHybrid.lineS, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact ApAllModuli.LFunction_ne_zero_of_GRH hGRH (1 : DirichletCharacter ℂ 1)
        (by linarith only [hre, hη0])
        (Or.inr fun h => by
          have h1 := congrArg Complex.re h
          simp at h1
          linarith only [hre, hη_hi, h1])
    have hpos_z : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
    have hinv_eq : ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ =
        Real.exp (-Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖) := by
      rw [norm_inv, Real.exp_neg, Real.exp_log hpos_z]
    rw [hL_eq, hinv_eq] at hFg_fac
    calc ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖
        ≤ (1 + 1 / (2 * η)) * Real.exp (-Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖) := hFg_fac
      _ ≤ X * Real.exp ((27 / 1000 : ℝ) * X) :=
          mul_le_mul hfac_le_X (Real.exp_le_exp.mpr hY_le) (Real.exp_pos _).le hX0_pos.le
      _ = Real.exp (Real.log X + (27 / 1000 : ℝ) * X) := by
          rw [Real.exp_add, Real.exp_log hX0_pos]
      _ ≤ Real.exp ((3 / 100 : ℝ) * X) := Real.exp_le_exp.mpr (by linarith only [hlogX_small, hX0_pos])
      _ = x ^ (3 / 100 : ℝ) := hxp_eq.symm

private lemma small_block_pointwise_dir
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
      ∀ (x η : ℝ), x0 ≤ x →
        let X : ℝ := Real.log x
        1 / X ≤ η → η ≤ 1 / 4 →
        ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
          3 ≤ l → χ.IsPrimitive →
          (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) →
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤ x ^ (3 / 100 : ℝ) := by
  obtain ⟨C_dir, hC_dir, hGW_dir⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  let X0 : ℝ := max (Real.exp 20) (max ((84000 : ℝ) ^ 4) ((5000 * (C_dir + 1)) ^ 2))
  have hX0_ge_e20 : Real.exp 20 ≤ X0 := le_max_left ..
  have hX0_ge2 : (2 : ℝ) ≤ X0 := le_trans (by linarith [Real.add_one_le_exp (20 : ℝ)]) hX0_ge_e20
  refine ⟨Real.exp X0, Real.exp_le_exp.mpr hX0_ge2, ?_⟩
  intro x η hx X hη_lo hη_hi l _ χ t hl3 hprim hlt_bd
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by
    dsimp [X]
    have := Real.log_le_log (Real.exp_pos X0) hx
    rwa [Real.log_exp] at this
  have hX_e20 : Real.exp 20 ≤ X := hX0_ge_e20.trans hX_ge
  have hX_ge_84 : (84000 : ℝ) ^ 4 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_ge
  have hX_ge_GW : (5000 * (C_dir + 1)) ^ 2 ≤ X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX_ge
  have hX_ge_4000 : (4000 : ℝ) ≤ X := by
    have : (4000 : ℝ) ≤ (84000 : ℝ) ^ 4 := by norm_num
    linarith only [this, hX_ge_84]
  have hX0_pos : 0 < X := by linarith only [hX_ge_4000]
  have hlogX_ge20 : (20 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 20) hX_e20
    rwa [Real.log_exp] at this
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hX0_pos) hη_lo
  have hfac_le_X : 1 + 1 / (2 * η) ≤ X := by
    have hinv_le : 1 / (2 * η) ≤ X / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_left hη_lo hX0_pos.le
      rw [mul_one_div_cancel hX0_pos.ne'] at h1
      linarith only [h1]
    linarith only [hinv_le, hX_ge_4000]
  have hFg_fac := CoarseBounds.norm_Fg_le_factor_mul_inv flag χ hη0 t
  have hsqrtX_ge_GW : 5000 * (C_dir + 1) ≤ Real.sqrt X := by
    have h1 := Real.sqrt_le_sqrt hX_ge_GW
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrtX_ge_4000 : (4000 : ℝ) ≤ Real.sqrt X := by linarith only [hsqrtX_ge_GW, hC_dir]
  have hX_q_ge : (84000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_ge_84 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((84000 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 84000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hlogX_small : Real.log X ≤ (1 / 1000 : ℝ) * X := by
    have h1 := log_le_two_sqrt hX0_pos
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    have h2 : 2 * Real.sqrt X ≤ (1 / 1000 : ℝ) * X := by
      nlinarith only [hsqrtX_ge_4000, hsq, Real.sqrt_nonneg X]
    linarith only [h1, h2]
  have hxp_eq : x ^ (3 / 100 : ℝ) = Real.exp ((3 / 100 : ℝ) * X) := by
    rw [Real.rpow_def_of_pos hx_pos]; refine congrArg Real.exp ?_; dsimp [X]; ring
  set h : ℝ := Real.log X / 2
  have hh_ge10 : 10 ≤ h := by dsimp [h]; linarith only [hlogX_ge20]
  have hh0 : 0 < h := by linarith only [hh_ge10]
  have hgw := hGW_dir l χ η h t hl3 hprim hη0 (by linarith only [hη_hi]) hh0
  dsimp only at hgw
  set H1 : ℝ := SingleLineWeight.H (η * h)
  have hH1_pos : 0 < H1 := MertensRH.H_pos (mul_pos hη0 hh0)
  have hηh_ge : 1 / X ≤ η * h := by
    have hh1 : (1 : ℝ) ≤ h := by linarith only [hh_ge10]
    exact hη_lo.trans (le_mul_of_one_le_right hη0.le hh1)
  have hH1_le : H1 ≤ (11 / 10 : ℝ) * Real.log X := by
    have h1 : H1 ≤ Real.log (1 + (η * h)⁻¹) := SingleModulusHybrid.HLoss_le_log_one_add_inv (mul_pos hη0 hh0)
    have hinv : (η * h)⁻¹ ≤ X := by
      have := inv_anti₀ (div_pos zero_lt_one hX0_pos) hηh_ge
      rwa [one_div, inv_inv] at this
    have h2 : Real.log (1 + (η * h)⁻¹) ≤ Real.log (2 * X) :=
      Real.log_le_log (by positivity) (by linarith only [hinv, hX_ge_4000])
    rw [Real.log_mul (by norm_num) hX0_pos.ne'] at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, hlog2, hlogX_ge20]
  have hH1_div_h : H1 / h ≤ 11 / 5 := by
    rw [div_le_iff₀ hh0]; dsimp [h]; linarith only [hH1_le]
  have h1pH1_h2 : (1 + H1) / h ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hh0)]
    have hH1_h : H1 ≤ (11 / 5 : ℝ) * h := by dsimp [h]; linarith only [hH1_le]
    nlinarith only [hH1_h, hh_ge10]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hDt_le : Real.log ((l : ℝ) * (2 + |t|)) ≤ Real.log 4 + (1 / 100 : ℝ) * X := by
    have h2 := Real.log_le_log (mul_pos hl0 (by positivity)) hlt_bd
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at h2
    exact h2
  have hDt_term : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h ≤ 5 + (11 / 500 : ℝ) * X := by
    have hlog4_2 : Real.log 4 ≤ 2 := by
      have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4eq, Real.log_pow]; push_cast
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log ((l : ℝ) * (2 + |t|)) * (H1 / h) ≤ (2 + (1 / 100 : ℝ) * X) * (11 / 5) :=
      mul_le_mul (by linarith only [hDt_le, hlog4_2]) hH1_div_h (div_nonneg hH1_pos.le hh0.le)
        (by linarith only [hX0_pos])
    have hmul_eq : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h = Real.log ((l : ℝ) * (2 + |t|)) * (H1 / h) := by ring
    rw [hmul_eq]; linarith only [h1]
  rw [gw_sum_eq_dirFull χ] at hgw
  have hdir_le : -(CoarseBounds.dirFull χ η h t).re ≤ (1 / 1000 : ℝ) * X := by
    have hb := dirFull_bound χ hη0 (by linarith only [hη_hi]) hh0 t
    have hexp_h : Real.exp h = X ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0_pos]; refine congrArg Real.exp ?_; dsimp [h]; ring
    rw [hexp_h] at hb
    have hB_le : 4 + 18 * H1 ≤ 84 * X ^ (1 / 4 : ℝ) := by
      have hlq := log_le_four_rpow_quarter hX0_pos
      have h1 : 1 ≤ X ^ (1 / 4 : ℝ) := by linarith only [hX_q_ge]
      linarith only [hH1_le, hlq, h1]
    have hmul := mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg hX0_pos.le (1 / 2 : ℝ))
    have hcomb : X ^ (1 / 2 : ℝ) * (84 * X ^ (1 / 4 : ℝ)) = 84 * X ^ (3 / 4 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hX0_pos]; norm_num
    have hX34 : 84 * X ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * X := by
      have hmul2 := mul_le_mul_of_nonneg_right hX_q_ge (Real.rpow_nonneg hX0_pos.le (3 / 4 : ℝ))
      have hpow1 : X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X := by
        rw [← Real.rpow_add hX0_pos]; norm_num
      rw [hpow1] at hmul2
      linarith only [hmul2]
    exact hb.trans ((hmul.trans_eq hcomb).trans hX34)
  have herr_le : C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ (1 / 1000 : ℝ) * X := by
    have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 ≤ 5 := by linarith only [hH1_div_h, h1pH1_h2]
    have h1 : C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 5 * C_dir := by
      have hmul := mul_le_mul_of_nonneg_left hbr hC_dir.le
      linarith only [hmul]
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    have h2 : 5 * C_dir ≤ (1 / 1000 : ℝ) * X := by
      nlinarith only [hsqrtX_ge_GW, hsq, hsqrtX_ge_4000, hC_dir]
    exact h1.trans h2
  have hY_le : -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      (26 / 1000 : ℝ) * X := by
    have h5small : (5 : ℝ) ≤ (2 / 1000 : ℝ) * X := by linarith only [hX_ge_4000]
    change -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      Real.log ((l : ℝ) * (2 + |t|)) * H1 / h - (CoarseBounds.dirFull χ η h t).re +
      C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) at hgw
    linarith only [hgw, hDt_term, hdir_le, herr_le, h5small]
  have hne : DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t) ≠ 0 := by
    have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by
      simp only [SingleModulusHybrid.lineS, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact ApAllModuli.LFunction_ne_zero_of_GRH hGRH χ
      (by linarith only [hre, hη0])
      (Or.inr fun h => by
        have h1 := congrArg Complex.re h
        simp at h1
        linarith only [hre, hη_hi, h1])
  have hpos_L : 0 < ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
  have hinv_eq : ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ =
      Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖) := by
    rw [norm_inv, Real.exp_neg, Real.exp_log hpos_L]
  rw [hinv_eq] at hFg_fac
  calc ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
      ≤ (1 + 1 / (2 * η)) * Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖) := hFg_fac
    _ ≤ X * Real.exp ((26 / 1000 : ℝ) * X) :=
        mul_le_mul hfac_le_X (Real.exp_le_exp.mpr hY_le) (Real.exp_pos _).le hX0_pos.le
    _ = Real.exp (Real.log X + (26 / 1000 : ℝ) * X) := by
        rw [Real.exp_add, Real.exp_log hX0_pos]
    _ ≤ Real.exp ((3 / 100 : ℝ) * X) := Real.exp_le_exp.mpr (by linarith only [hlogX_small, hX0_pos])
    _ = x ^ (3 / 100 : ℝ) := hxp_eq.symm

lemma small_block_pointwise_any_eta
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
      ∀ (x η : ℝ), x0 ≤ x →
        let X : ℝ := Real.log x
        1 / X ≤ η → η ≤ 1 / 4 →
        ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
          χ ∈ ApAllModuli.primSet l →
          (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) →
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤ x ^ (3 / 100 : ℝ) := by
  obtain ⟨x0_z, hx0_z, hz⟩ := small_block_pointwise_zeta hGRH flag
  obtain ⟨x0_d, hx0_d, hd⟩ := small_block_pointwise_dir hGRH flag
  refine ⟨max x0_z x0_d, hx0_z.trans (le_max_left ..), ?_⟩
  intro x η hx X hη_lo hη_hi l _ χ t hχ_mem hlt_bd
  have hl_ne0 : l ≠ 0 := NeZero.ne l
  by_cases hl2 : l = 2
  · subst hl2
    rw [primSet_two_empty] at hχ_mem
    exact absurd hχ_mem (Finset.notMem_empty _)
  by_cases hl1 : l = 1
  · subst hl1
    have hχ1 : χ = 1 := by ext a; rw [Subsingleton.elim a 1]; simp
    subst hχ1
    exact hz x η ((le_max_left ..).trans hx) hη_lo hη_hi t (by simpa using hlt_bd)
  · have hl3 : 3 ≤ l := by omega
    have hprim : χ.IsPrimitive := by
      classical
      exact (Finset.mem_filter.mp hχ_mem).2
    exact hd x η ((le_max_right ..).trans hx) hη_lo hη_hi l χ t hl3 hprim hlt_bd

lemma small_block_pointwise
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
      ∀ (x : ℝ), x0 ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := 100 / X
        ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
          χ ∈ ApAllModuli.primSet l →
          (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) →
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤ x ^ (3 / 100 : ℝ) := by
  obtain ⟨x0, hx0, h⟩ := small_block_pointwise_any_eta hGRH flag
  refine ⟨max x0 (Real.exp 400), hx0.trans (le_max_left ..), ?_⟩
  intro x hx X η l _ χ t hχ hlt
  have hX400 : (400 : ℝ) ≤ X := by
    have := Real.log_le_log (Real.exp_pos 400) ((le_max_right ..).trans hx)
    rwa [Real.log_exp] at this
  have hX0 : 0 < X := by linarith only [hX400]
  have hη_lo : 1 / X ≤ η := div_le_div_of_nonneg_right (by norm_num) hX0.le
  have hη_hi : η ≤ 1 / 4 := by dsimp [η]; rw [div_le_iff₀ hX0]; linarith only [hX400]
  exact h x η ((le_max_left ..).trans hx) hη_lo hη_hi l χ t hχ hlt

end SmallBlockPointwise


/-! ### Section 4: Divisor Reduction, Dyadic Oscillatory Split, Dirichlet Approximation, and Main Closure -/

namespace ExpsumClosure

open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

lemma Aql_le_of_dvd {h q l : ℕ} (hhq : h ∣ q) (hq0 : q ≠ 0) :
    ApAllModuli.Aql h l ≤ ApAllModuli.Aql q l := by
  unfold ApAllModuli.Aql
  have hsub : h.primeFactors.filter (fun p => ¬ p ∣ l) ⊆ q.primeFactors.filter (fun p => ¬ p ∣ l) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono hhq hq0)
  have hge1 : ∀ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 : ℝ) ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have hsq_gt1 : 1 < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      exact_mod_cast (show 1 < p by omega)
    have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt1
    have hpos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
    exact (one_le_inv₀ hpos).mpr (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ))])
  rw [← Finset.prod_sdiff hsub]
  have hprod_ge1 : 1 ≤ ∏ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ l)) \
      (h.primeFactors.filter (fun p => ¬ p ∣ l)), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_induction _ (fun y => 1 ≤ y) (fun a b ha hb => by nlinarith only [ha, hb]) le_rfl
      (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
  have hprod_nn : 0 ≤ ∏ p ∈ h.primeFactors.filter (fun p => ¬ p ∣ l),
      (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub hp))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_ge1 hprod_nn

lemma changeLevel_apply_coprime {l h : ℕ} [NeZero l] [NeZero h] (hlh : l ∣ h)
    (χ : DirichletCharacter ℂ l) (n : ℕ) (hcop : Nat.Coprime n h) :
    (DirichletCharacter.changeLevel hlh χ) (n : ZMod h) = χ (n : ZMod l) := by
  have ha : IsCoprime (n : ℤ) (h : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hlh ha
  simpa using h1

lemma changeLevel_coprime_filter {d h q l : ℕ} [NeZero h] [NeZero q] [NeZero l]
    (hq_eq : d * h = q) (hlh : l ∣ h) (hlq : l ∣ q) (χ : DirichletCharacter ℂ l) (m : ℕ) :
    (if Nat.Coprime m d then (DirichletCharacter.changeLevel hlh χ) (m : ZMod h) else 0) =
      (DirichletCharacter.changeLevel hlq χ) (m : ZMod q) := by
  split_ifs with hmd
  · by_cases hmh : Nat.Coprime m h
    · have hmq : Nat.Coprime m q := hq_eq ▸ hmd.mul_right hmh
      rw [changeLevel_apply_coprime hlh χ m hmh, changeLevel_apply_coprime hlq χ m hmq]
    · have hmq : ¬ Nat.Coprime m q := fun hc => hmh (hc.coprime_dvd_right (hq_eq ▸ dvd_mul_left h d))
      have hnu_h : ¬ IsUnit (m : ZMod h) := (ZMod.isUnit_iff_coprime m h).not.mpr hmh
      have hnu_q : ¬ IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).not.mpr hmq
      rw [MulChar.map_nonunit _ hnu_h, MulChar.map_nonunit _ hnu_q]
  · have hmq : ¬ Nat.Coprime m q := fun hc => hmd (hc.coprime_dvd_right (hq_eq ▸ dvd_mul_right d h))
    have hnu_q : ¬ IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).not.mpr hmq
    rw [MulChar.map_nonunit _ hnu_q]

lemma norm_G_le_indicator_sqrt {h l : ℕ} [NeZero h] [NeZero l] {a : ℤ}
    (hl1 : 1 ≤ l) (hlh : l ∣ h) (hcop_a : Nat.Coprime a.natAbs h)
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) :
    let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
    let G : ℂ := ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star ((DirichletCharacter.changeLevel hlh χ) (b : ZMod h))
    ‖G‖ ≤ letI := Classical.propDecidable
      if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0 := by
  intro e G
  have hpart1 := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).1 h l a χ
    (DirichletCharacter.changeLevel hlh χ) hl1 hlh hcop_a hprim
    (fun n hn => changeLevel_apply_coprime hlh χ n hn)
  dsimp only at hpart1
  obtain ⟨hG_eq, hτ_norm⟩ := hpart1
  dsimp only [G, e]
  rw [hG_eq, norm_mul, norm_mul, norm_mul, hτ_norm,
    Complex.norm_real, Real.norm_eq_abs, norm_star]
  split_ifs with hcond
  · have hμ1 : |(ArithmeticFunction.moebius (h / l) : ℝ)| ≤ 1 := by
      have := ApAllModuli.abs_arithCoeff_le_one false (h / l)
      simpa [ApAllModuli.arithCoeff] using this
    have hχ1 : ‖χ ((h / l : ℕ) : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    have hχ2 : ‖χ (a : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    have hprod1 : |(ArithmeticFunction.moebius (h / l) : ℝ)| * ‖χ ((h / l : ℕ) : ZMod l)‖ * ‖χ (a : ZMod l)‖ ≤ 1 := by
      have ha : |(ArithmeticFunction.moebius (h / l) : ℝ)| * ‖χ ((h / l : ℕ) : ZMod l)‖ ≤ 1 :=
        (mul_le_mul hμ1 hχ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul ha hχ2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact mul_le_of_le_one_left (Real.sqrt_nonneg (l : ℝ)) hprod1
  · by_cases hsf : Squarefree (h / l)
    · have hncop : ¬ Nat.Coprime (h / l) l := fun hc => hcond ⟨hsf, hc⟩
      have hnu : ¬ IsUnit ((h / l : ℕ) : ZMod l) := (ZMod.isUnit_iff_coprime (h / l) l).not.mpr hncop
      rw [MulChar.map_nonunit χ hnu, norm_zero, mul_zero, zero_mul, zero_mul]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      simp

noncomputable def twistedV (q d l : ℕ) : ℝ :=
  letI := Classical.propDecidable
  let h := q / d
  if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
    ((d : ℝ) ^ (-(1 / 2 : ℝ))) * (ApAllModuli.primCount l / (Nat.totient h : ℝ)) * ApAllModuli.Aql q l
  else 0

lemma twistedV_nonneg {q d l : ℕ} (hl : 1 ≤ l) : 0 ≤ twistedV q d l := by
  dsimp only [twistedV]
  split_ifs
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (div_nonneg (ApAllModuli.primCount_nonneg hl) (Nat.cast_nonneg _)))
      (ApAllModuli.Aql_pos q l).le
  · exact le_rfl

lemma expsum_divisor_reduction_var
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {x α : ℝ} {η : ℕ → ℝ} {q : ℕ} {a : ℤ}
    (hx : Real.exp 2 ≤ x) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hη0 : ∀ l : ℕ, 1 ≤ l → 0 < η l) (hη_hi : ∀ l : ℕ, 1 ≤ l → η l ≤ 1 / 4) :
    let β : ℝ := α - (a : ℝ) / (q : ℝ)
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let H : ℝ := 4 * z
    let ω : ℝ := 2 * Real.pi * β * z
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
      (Real.sqrt z / (2 * Real.pi)) *
        ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) * z ^ (η l) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
              else 0
            else 0) := by
  intro β z H ω
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx1)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hq_ne0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq_ne0⟩
  let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
  let w (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * β : ℝ) : ℂ))
  have hsplit_exp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc (((ApAllModuli.arithCoeff flag n : ℝ) : ℂ))]
    congr 1
    dsimp only [e, w, β]
    rw [← Complex.exp_add]
    congr 1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne0
    have hreal : (a : ℝ) * (n : ℝ) / (q : ℝ) + (n : ℝ) * (α - (a : ℝ) / (q : ℝ)) = (n : ℝ) * α := by
      field_simp [hq0]; ring
    rw [← mul_add, ← Complex.ofReal_add, hreal]
  rw [hsplit_exp]
  have hgcd := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).2 q a w ⌊x⌋₊ hq hcop
  dsimp only at hgcd
  let Gfun (h : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
    ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))
  let innerSum (d : ℕ) (ψ : DirichletCharacter ℂ (q / d)) : ℂ :=
    if flag then
      ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
    else
      ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / d)).filter (fun m => Nat.Coprime m d),
        ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
  have hdecomp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) =
      ∑ d ∈ q.divisors, (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * innerSum d ψ := by
    cases flag
    · simpa only [ApAllModuli.arithCoeff, innerSum, Gfun, e, Bool.false_eq_true, ite_false] using hgcd.1
    · simpa only [ApAllModuli.arithCoeff, innerSum, Gfun, e, ite_true] using hgcd.2
  rw [hdecomp]
  -- Bound norm by sum over d, then l, then χ
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hd1 : 1 ≤ d := hd_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_pos
  set h := q / d
  have hdh_eq : d * h = q := Nat.mul_div_cancel' hd_dvd
  have hh_dvd : h ∣ q := hdh_eq ▸ dvd_mul_left h d
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd (by omega)
  have : NeZero h := ⟨hh_pos.ne'⟩
  have hcop_ah : Nat.Coprime a.natAbs h := hcop.coprime_dvd_right hh_dvd
  have hφ_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh_pos
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hcoef_le : |ApAllModuli.arithCoeff flag d| / (Nat.totient h : ℝ) ≤ 1 / (Nat.totient h : ℝ) :=
    div_le_div_of_nonneg_right (ApAllModuli.abs_arithCoeff_le_one flag d) hφ_pos.le
  -- Stratify ∑ ψ : DirichletCharacter ℂ h by primitive conductor l ∣ h
  rw [ApAllModuli.sum_all_eq_sum_divisors_prim (q := h) (F := fun ψ => Gfun h ψ * innerSum d ψ)]
  have hsum_norm : ‖∑ l ∈ h.divisors, if hlh : l ∣ h then
        ∑ χ ∈ ApAllModuli.primSet l, Gfun h (DirichletCharacter.changeLevel hlh χ) *
          innerSum d (DirichletCharacter.changeLevel hlh χ) else 0‖ ≤
      ∑ l ∈ h.divisors, (Real.sqrt z / (2 * Real.pi)) * z ^ (η l) *
        ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
        (letI := Classical.propDecidable
          if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0) *
        (if hl0 : l ≠ 0 then
          haveI : NeZero l := ⟨hl0⟩
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
        else 0) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
    have hlq : l ∣ q := hlh.trans hh_dvd
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
    have hη0_l : 0 < η l := hη0 l hl_pos
    have hη_hi_l : η l ≤ 1 / 4 := hη_hi l hl_pos
    have hl_ne0 : l ≠ 0 := hl_pos.ne'
    have : NeZero l := ⟨hl_ne0⟩
    simp only [hlh, dite_true]
    have hdite_rhs : (if hl0 : l ≠ 0 then
        haveI : NeZero l := ⟨hl0⟩
        ∑ χ ∈ ApAllModuli.primSet l,
          ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
      else 0) =
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖ := by
      split_ifs; rfl
    rw [hdite_rhs]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hprim : χ.IsPrimitive := by
      classical
      exact (Finset.mem_filter.mp hχ).2
    rw [norm_mul]
    have hG_bd := norm_G_le_indicator_sqrt hl_pos hlh hcop_ah χ hprim
    dsimp only at hG_bd
    -- Bound ‖innerSum d (changeLevel hlh χ)‖ via oscillatory_contour_shift_exact
    have hinner_bd : ‖innerSum d (DirichletCharacter.changeLevel hlh χ)‖ ≤
        (Real.sqrt z / (2 * Real.pi)) * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
          ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖ := by
      -- Unify flag = false (level q) and flag = true (level h)
      have hfactor_z : ∀ t : ℝ, ‖(((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS (η l) t))‖ ≤
          Real.sqrt z * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        intro t
        have hzd0 : 0 < z / (d : ℝ) := div_pos hz0 hd0
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hzd0]
        have hre : (SingleModulusHybrid.lineS (η l) t).re = 1 / 2 + η l := by simp [SingleModulusHybrid.lineS]
        rw [hre, Real.div_rpow hz0.le hd0.le, Real.rpow_add hz0, Real.rpow_add hd0,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd0.le]
        have hd_neg_le : ((d : ℝ) ^ (η l))⁻¹ ≤ 1 := by
          have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd1r hη0_l.le)
        calc Real.sqrt z * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * ((d : ℝ) ^ (η l))⁻¹)
            ≤ Real.sqrt z * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * 1) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_neg_le
                (Real.rpow_nonneg hd0.le _)) (by positivity)
          _ = Real.sqrt z * z ^ (η l) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      have hne1_line : ∀ t : ℝ, SingleModulusHybrid.lineS (η l) t ≠ 1 := fun t h1 => by
        have := congrArg Complex.re h1; simp [SingleModulusHybrid.lineS] at this; linarith
      have hint_χ : Integrable (fun t : ℝ =>
          ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖) := by
        have hcs_χ := (ExpsumKernel.oscillatory_contour_shift_exact hGRH flag χ (β := β) hx1 hd1 hη0_l hη_hi_l).1
        have hnorm_int := hcs_χ.norm
        have hzd0 : 0 < z / (d : ℝ) := div_pos hz0 hd0
        have hpow_const : ∀ t : ℝ, ‖(((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS (η l) t))‖ =
            (z / (d : ℝ)) ^ (1 / 2 + η l) := fun t => by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hzd0]; simp [SingleModulusHybrid.lineS]
        have hpos_c : 0 < (z / (d : ℝ)) ^ (1 / 2 + η l) := Real.rpow_pos_of_pos hzd0 _
        have heq_f : (fun t : ℝ => ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖) =
            fun t : ℝ => ((z / (d : ℝ)) ^ (1 / 2 + η l))⁻¹ *
              ‖(((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS (η l) t)) *
                ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t) *
                ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖ := by
          ext t
          rw [norm_mul, norm_mul, hpow_const t, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
        rw [heq_f]
        exact hnorm_int.const_mul _
      cases flag
      · -- flag = false: filtered sum at level h equals unfiltered sum at level q
        let ψq := DirichletCharacter.changeLevel hlq χ
        have hsum_eq : innerSum d (DirichletCharacter.changeLevel hlh χ) =
            ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
              ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψq (m : ZMod q) *
                Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ)) := by
          change (∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / d)).filter (fun m => Nat.Coprime m d),
            ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * (DirichletCharacter.changeLevel hlh χ) (m : ZMod h) *
              Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) = _
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hfilt := changeLevel_coprime_filter hdh_eq hlh hlq χ m
          dsimp only [ψq]
          rw [← hfilt]
          split_ifs
          · rfl
          · simp
        rw [hsum_eq]
        obtain ⟨hint_q, heq_q⟩ :=
          ExpsumKernel.oscillatory_contour_shift_exact hGRH false ψq (β := β) hx1 hd1 hη0_l hη_hi_l
        rw [heq_q, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hint_le : ‖∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS (η l) t)) *
            ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t) *
            ApAllModuli.Fg false ψq (SingleModulusHybrid.lineS (η l) t)‖ ≤
            (Real.sqrt z * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
                ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS (η l) t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_q.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := ApAllModuli.Fg_changeLevel_norm_le hlq false χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))
          have h1 := mul_le_mul (hfactor_z t) (le_refl ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖)
            (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 hch (norm_nonneg _) (by positivity)
          exact h2.trans_eq (by ring)
        refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
        ring
      · -- flag = true: unfiltered sum at level h, then Aql h l ≤ Aql q l
        let ψh := DirichletCharacter.changeLevel hlh χ
        have hsum_eq : innerSum d ψh =
            ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
              ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψh (m : ZMod h) *
                Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ)) := rfl
        rw [hsum_eq]
        obtain ⟨hint_h, heq_h⟩ :=
          ExpsumKernel.oscillatory_contour_shift_exact hGRH true ψh (β := β) hx1 hd1 hη0_l hη_hi_l
        rw [heq_h, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hAql_le : ApAllModuli.Aql h l ≤ ApAllModuli.Aql q l := Aql_le_of_dvd hh_dvd hq_ne0
        have hint_le : ‖∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS (η l) t)) *
            ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t) *
            ApAllModuli.Fg true ψh (SingleModulusHybrid.lineS (η l) t)‖ ≤
            (Real.sqrt z * z ^ (η l) * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
                ‖ApAllModuli.Fg true χ (SingleModulusHybrid.lineS (η l) t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_h.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := (ApAllModuli.Fg_changeLevel_norm_le hlh true χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))).trans
            (mul_le_mul_of_nonneg_right hAql_le (norm_nonneg _))
          have h1 := mul_le_mul (hfactor_z t) (le_refl ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖)
            (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 hch (norm_nonneg _) (by positivity)
          exact h2.trans_eq (by ring)
        refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
        ring
    split_ifs at hG_bd ⊢
    · exact (mul_le_mul hG_bd hinner_bd (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    · have hG0 : ‖Gfun h (DirichletCharacter.changeLevel hlh χ)‖ = 0 := le_antisymm hG_bd (norm_nonneg _)
      rw [hG0, zero_mul, mul_zero, zero_mul]
  -- Combine outer factor 1 / φ(h) with hsum_norm
  have hcomb := mul_le_mul hcoef_le hsum_norm (norm_nonneg _) (by positivity)
  refine hcomb.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
  have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
  have hl_ne0 : l ≠ 0 := hl_pos.ne'
  have : NeZero l := ⟨hl_ne0⟩
  have hdite_l1 : (if hl0 : l ≠ 0 then
      haveI : NeZero l := ⟨hl0⟩
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
    else 0) =
    ∑ χ ∈ ApAllModuli.primSet l,
      ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖ := by
    split_ifs; rfl
  have hdite_l2 : (if hl0 : l ≠ 0 then
      haveI : NeZero l := ⟨hl0⟩
      if 0 < (ApAllModuli.primSet l).card then
        (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
      else 0
    else 0) =
    if 0 < (ApAllModuli.primSet l).card then
      (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l,
          ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
    else 0 := by
    split_ifs <;> rfl
  rw [hdite_l1, hdite_l2]
  set S_int : ℝ := ∑ χ ∈ ApAllModuli.primSet l,
    ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS (η l) t)‖ *
      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η l) t)‖
  have hcard_eq : ((ApAllModuli.primSet l).card : ℝ) = ApAllModuli.primCount l :=
    ApAllModuli.primSet_card_eq_primCount hl_pos
  by_cases hcard_pos : 0 < (ApAllModuli.primSet l).card
  · simp only [hcard_pos, ite_true]
    have hcard_r_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    dsimp only [twistedV]
    split_ifs
    · apply le_of_eq
      rw [← hcard_eq]
      have hc2 : (((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
          (1 / ((ApAllModuli.primSet l).card : ℝ)) = 1 / (Nat.totient h : ℝ) := by
        rw [div_mul_eq_mul_div, mul_one_div_cancel hcard_r_pos.ne']
      calc (1 / (Nat.totient h : ℝ)) *
            (Real.sqrt z / (2 * Real.pi) * z ^ (η l) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int)
          = ((((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
              (1 / ((ApAllModuli.primSet l).card : ℝ))) *
            (Real.sqrt z / (2 * Real.pi) * z ^ (η l) * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int) := by rw [hc2]
        _ = Real.sqrt z / (2 * Real.pi) *
            ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * z ^ (η l) *
              (1 / ((ApAllModuli.primSet l).card : ℝ) * S_int)) := by ring
    · simp only [mul_zero, zero_mul, le_rfl]
  · have hcard0 : (ApAllModuli.primSet l).card = 0 := by omega
    have hemp : ApAllModuli.primSet l = ∅ := Finset.card_eq_zero.mp hcard0
    have hS0 : S_int = 0 := by dsimp [S_int]; rw [hemp, Finset.sum_empty]
    simp only [hcard_pos, ite_false, hS0, mul_zero, le_rfl]

lemma expsum_divisor_reduction
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {x α η : ℝ} {q : ℕ} {a : ℤ}
    (hx : Real.exp 2 ≤ x) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let β : ℝ := α - (a : ℝ) / (q : ℝ)
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let H : ℝ := 4 * z
    let ω : ℝ := 2 * Real.pi * β * z
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
      (Real.sqrt z / (2 * Real.pi)) * z ^ η *
        ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              else 0
            else 0) := by
  have h := expsum_divisor_reduction_var hGRH flag (α := α) (η := fun _ => η)
    hx hq hcop (fun _ _ => hη0) (fun _ _ => hη_hi)
  dsimp only at h ⊢
  refine h.trans_eq ?_
  rw [mul_assoc (((Real.sqrt ((⌊x⌋₊ : ℝ) + 1 / 2)) / (2 * Real.pi)))]
  refine congrArg (((Real.sqrt ((⌊x⌋₊ : ℝ) + 1 / 2)) / (2 * Real.pi)) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma dyadic_symmetric_cover {f : ℝ → ℝ} {B : ℝ}
    (hf_int : Integrable f) (hf_nn : ∀ t : ℝ, 0 ≤ f t)
    (hB : ∀ N : ℕ,
      (∫ t in Icc (-16 : ℝ) 16, f t) +
      ∑ k ∈ Finset.range N,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ B) :
    ∫ t : ℝ, f t ≤ B := by
  have hpart_eq : ∀ N : ℕ,
      (∫ t in (-(2 : ℝ) ^ (N + 4))..((2 : ℝ) ^ (N + 4)), f t) =
      (∫ t in Icc (-16 : ℝ) 16, f t) +
      ∑ k ∈ Finset.range N,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h16, intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      set R : ℝ := (2 : ℝ) ^ (n + 4)
      have hR0 : 0 < R := by positivity
      have hR2 : (2 : ℝ) ^ (n + 1 + 4) = 2 * R := by dsimp [R]; rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]; ring
      rw [hR2]
      have hR5 : (2 : ℝ) ^ (n + 5) = 2 * R := by dsimp [R]; rw [show n + 5 = (n + 4) + 1 by omega, pow_succ]; ring
      try rw [hR5]
      have h1 : (∫ t in (-(2 * R))..(2 * R), f t) =
          (∫ t in (-(2 * R))..(-R), f t) + (∫ t in (-R)..R, f t) + (∫ t in R..(2 * R), f t) := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hf_int.intervalIntegrable (a := -(2 * R)) (b := -R))
          (hf_int.intervalIntegrable (a := -R) (b := R))
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hf_int.intervalIntegrable (a := -(2 * R)) (b := R))
          (hf_int.intervalIntegrable (a := R) (b := 2 * R))
        linarith
      rw [h1]
      have hpos_int : (∫ t in R..(2 * R), f t) = ∫ t in Icc R (2 * R), f t := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hneg_int : (∫ t in (-(2 * R))..(-R), f t) = ∫ t in Icc (-(2 * R)) (-R), f t := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hpos_int, hneg_int]; ring
  have htend_pow : Tendsto (fun N : ℕ => (2 : ℝ) ^ (N + 4)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun N : ℕ => N + 4) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id
    exact h1.comp h2
  have htend_neg : Tendsto (fun N : ℕ => -((2 : ℝ) ^ (N + 4))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp htend_pow
  have htend_int : Tendsto (fun N : ℕ => ∫ t in (-((2 : ℝ) ^ (N + 4)))..((2 : ℝ) ^ (N + 4)), f t)
      atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hf_int htend_neg htend_pow
  exact le_of_tendsto htend_int (Eventually.of_forall fun N => by rw [hpart_eq N]; exact hB N)

private lemma small_dyadic_pow_sum_le {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < A), (2 : ℝ) ^ (k + 4) ≤ 2 * A := by
  let S := (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < A)
  by_cases hemp : S = ∅
  · simp [S, hemp]; positivity
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_lt : (2 : ℝ) ^ (m + 4) < A := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.range (m + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    have h1 : ∑ k ∈ S, (2 : ℝ) ^ (k + 4) ≤ ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 4) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 4) =
        (2 : ℝ) ^ 4 * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    have hgeom : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
      have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (m + 1)
      linarith
    have h3 : (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (m + 1) - 1) ≤ 2 * (2 : ℝ) ^ (m + 4) := by
      have heq : (2 : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (m + 4) := by
        rw [← pow_add, show 4 + (m + 1) = (m + 4) + 1 by omega, pow_succ]; ring
      linarith
    calc ∑ k ∈ S, (2 : ℝ) ^ (k + 4)
        ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (m + 1) - 1) := h1.trans (h2 ▸ hgeom ▸ le_rfl)
      _ ≤ 2 * (2 : ℝ) ^ (m + 4) := h3
      _ ≤ 2 * A := by linarith

private lemma primSet_two_empty_closure : ApAllModuli.primSet 2 = ∅ := by
  have hcard_r : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
    rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]
    unfold ApAllModuli.primCount
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hd, Finset.sum_pair (by decide)]
    have hm2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
    have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    norm_num [hm1, hm2]
  exact Finset.card_eq_zero.mp (by exact_mod_cast hcard_r)

private lemma primSet_one_eq_closure : ApAllModuli.primSet 1 = {(1 : DirichletCharacter ℂ 1)} := by
  have hcard_r : ((ApAllModuli.primSet 1).card : ℝ) = 1 := by
    rw [ApAllModuli.primSet_card_eq_primCount le_rfl]
    unfold ApAllModuli.primCount; norm_num
  obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp (show (ApAllModuli.primSet 1).card = 1 by exact_mod_cast hcard_r)
  have hχ1 : χ = 1 := by ext a; rw [Subsingleton.elim a 1]; simp
  rw [hχ, hχ1]

/-- Unified sharp moment bounds on dyadic blocks `[B, 2B]` (`l ≥ 1`) and low window `[-10, 10]` (`l ≥ 3`). -/
lemma expsum_sharp_blocks
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_sharp D0 : ℝ, 0 < C_sharp ∧ Real.exp 100 ≤ D0 ∧
      (∀ (l : ℕ) [NeZero l] (B η : ℝ), 0 < (ApAllModuli.primSet l).card → 10 ≤ B →
        D0 ≤ Real.log ((l : ℝ) * B) → 1 / Real.log ((l : ℝ) * B) ≤ η → η ≤ 1 / 4 →
        ∫ t in Icc B (2 * B),
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          B * C_sharp * η ^ (-(1 / 4 : ℝ))) ∧
      (∀ (l : ℕ) [NeZero l] (η : ℝ), 3 ≤ l → 0 < (ApAllModuli.primSet l).card →
        D0 ≤ Real.log ((l : ℝ) * 20) → 1 / Real.log ((l : ℝ) * 20) ≤ η → η ≤ 1 / 4 →
        ∫ t in Icc (-10 : ℝ) 10,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          20 * C_sharp * η ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_low, D0_low, hC_low, hD0_low, hLow⟩ := SharpLow.sharp_moment_low hGRH flag
  obtain ⟨C_hyb, D0_hyb, hC_hyb, hD0_hyb, hHyb⟩ :=
    Conjectures.NegMoments.SingleModulusHybridMoment hGRH 1 1 1 zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one
  obtain ⟨C_zeta, D0_zeta, hC_zeta, hD0_zeta, hZeta⟩ := ZetaSharp.zeta_sharp_moment_flag hGRH flag
  let D0 : ℝ := max D0_low (max D0_hyb D0_zeta)
  let C_sharp : ℝ := max C_low (max C_hyb C_zeta)
  have hC_sharp : 0 < C_sharp := lt_of_lt_of_le hC_low (le_max_left ..)
  have hD0_e100 : Real.exp 100 ≤ D0 := hD0_low.trans (le_max_left ..)
  refine ⟨C_sharp, D0, hC_sharp, hD0_e100, ?_, ?_⟩
  · intro l _ B η hcard_pos hB10 hD0_le hη_lo hη_hi
    have hB0 : 0 < B := by linarith only [hB10]
    have hD0_pos : 0 < D0 := lt_of_lt_of_le (Real.exp_pos 100) hD0_e100
    have hlog_pos : 0 < Real.log ((l : ℝ) * B) := lt_of_lt_of_le hD0_pos hD0_le
    have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hlog_pos) hη_lo
    have h2B_eq : B + B = 2 * B := by ring
    by_cases hl2 : l = 2
    · subst hl2
      rw [primSet_two_empty_closure] at hcard_pos
      simp at hcard_pos
    by_cases hl1 : l = 1
    · subst hl1
      have hlogB_eq : Real.log (((1 : ℕ) : ℝ) * B) = Real.log B := by simp
      rw [hlogB_eq] at hD0_le hη_lo
      have hz_bd := hZeta B η hB10 ((le_max_right _ _).trans (le_max_right _ _) |>.trans hD0_le) hη_lo hη_hi
      have hg_eq : (1 / B) * ∫ t in Icc B (2 * B),
            ((1 / ((ApAllModuli.primSet 1).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet 1, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
          (1 / B) * ∫ t in Icc B (2 * B),
            ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        refine congrArg ((1 / B) * ·) ?_
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [primSet_one_eq_closure, Finset.card_singleton, Finset.sum_singleton]
        simp [SingleModulusHybrid.lineS]
      rw [← hg_eq] at hz_bd
      have h1 : ∫ t in Icc B (2 * B),
            ((1 / ((ApAllModuli.primSet 1).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet 1, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          B * C_zeta * η ^ (-(1 / 4 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hz_bd hB0.le
        set I0 : ℝ := ∫ t in Icc B (2 * B),
          ((1 / ((ApAllModuli.primSet 1).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet 1, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
        refine (le_of_eq ?_).trans (hm.trans_eq (by ring))
        field_simp [hB0.ne']
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hB0.le)
        (Real.rpow_nonneg hη0.le _))
    · have hl_ne0 : l ≠ 0 := NeZero.ne l
      have hl3 : 3 ≤ l := by omega
      have hprims_eq : (letI := Classical.propDecidable
          (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (fun χ => χ.IsPrimitive)) =
          ApAllModuli.primSet l := by
        ext χ; simp [ApAllModuli.primSet, SingleModulusHybrid.primSet]
      have hhyb_bd := hHyb l B B η hl3 hB10 (by linarith only [hB10]) le_rfl (by rwa [hprims_eq])
        (((le_max_left _ _).trans (le_max_right _ _)).trans hD0_le) (by linarith only [hlog_pos]) hη_lo hη_hi
      have havg_hyb : (1 / (B * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B),
            ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_hyb * η ^ (-(1 / 4 : ℝ)) := by
        cases flag
        · have h1 := hhyb_bd.1
          simp only [Real.rpow_one, one_pow] at h1
          simpa only [ApAllModuli.Fg, Bool.false_eq_true, ite_false, hprims_eq] using h1
        · have h2 := hhyb_bd.2
          simp only [Real.rpow_one, one_pow] at h2
          simpa only [ApAllModuli.Fg, ite_true, hprims_eq] using h2
      have hsum_int_eq : (∫ t in Icc B (2 * B),
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)) =
          (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B),
              ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have hint_on : ∀ χ ∈ ApAllModuli.primSet l,
            IntegrableOn (fun t : ℝ =>
              ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) (Icc B (B + B)) :=
          fun χ _ => by
            simpa only [SingleModulusHybrid.lineS] using
              (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc (a := B) (b := B + B)
        rw [← h2B_eq, ← MeasureTheory.integral_finsetSum (ApAllModuli.primSet l) hint_on,
          ← MeasureTheory.integral_const_mul]
        rfl
      rw [hsum_int_eq]
      have h1 : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B),
            ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B * C_hyb * η ^ (-(1 / 4 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left havg_hyb hB0.le
        set S_hyb : ℝ := ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B),
          ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        have hmul_id : (1 / ((ApAllModuli.primSet l).card : ℝ)) * S_hyb =
            B * ((1 / (B * ((ApAllModuli.primSet l).card : ℝ))) * S_hyb) := by
          rw [show (1 / (B * ((ApAllModuli.primSet l).card : ℝ))) =
            (1 / B) * (1 / ((ApAllModuli.primSet l).card : ℝ)) by rw [one_div_mul_one_div]]
          rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hB0.ne', one_mul]
        rw [hmul_id]
        exact hm.trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hB0.le)
        (Real.rpow_nonneg hη0.le _))
  · intro l _ η hl3 hcard_pos hD0_20 hη_20 hη_hi
    have hD0_pos : 0 < D0 := lt_of_lt_of_le (Real.exp_pos 100) hD0_e100
    have hlog_pos : 0 < Real.log ((l : ℝ) * 20) := lt_of_lt_of_le hD0_pos hD0_20
    have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hlog_pos) hη_20
    have hlo := hLow l η hl3 hcard_pos ((le_max_left ..).trans hD0_20) hη_20 hη_hi
    have hrew : (∫ t in Icc (-10 : ℝ) 10,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)) =
        (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10,
            ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have hint_on : ∀ χ ∈ ApAllModuli.primSet l,
          IntegrableOn (fun t : ℝ =>
            ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) (Icc (-10 : ℝ) 10) :=
        fun χ _ => by
          simpa only [SingleModulusHybrid.lineS] using
            (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc (a := -10) (b := 10)
      rw [← MeasureTheory.integral_finsetSum (ApAllModuli.primSet l) hint_on,
        ← MeasureTheory.integral_const_mul]
      rfl
    rw [hrew]
    have h1 : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10,
          ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        20 * C_low * η ^ (-(1 / 4 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 20)
      set S_lo : ℝ := ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10,
        ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      have hmul_id : (1 / ((ApAllModuli.primSet l).card : ℝ)) * S_lo =
          20 * ((1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) * S_lo) := by
        rw [show (1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) =
          (1 / 20) * (1 / ((ApAllModuli.primSet l).card : ℝ)) by rw [one_div_mul_one_div]]
        ring
      rw [hmul_id]
      exact hm.trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
      (Real.rpow_nonneg hη0.le _))

/-- Combined dyadic vertical split for a single conductor `l` at contour scale `u ≤ x`:
    small blocks bounded pointwise by `72 u^{4/100}` and large blocks bounded by
    `√l * C_big * X^{1/4} * (√(1 + |ω|) + X)`. -/
lemma expsum_vertical_split_at_scale
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_big x0_v : ℝ, 0 < C_big ∧ Real.exp 2 ≤ x0_v ∧
      ∀ (x u ω : ℝ), x0_v ≤ u → u ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := 100 / Real.log u
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let H : ℝ := 4 * z
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          Real.sqrt (l : ℝ) *
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l,
                ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          72 * u ^ (4 / 100 : ℝ) +
            Real.sqrt (l : ℝ) * C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
  obtain ⟨C_sharp, D0, hC_sharp, _hD0_e100, hBlock, hLowBlk⟩ := expsum_sharp_blocks hGRH flag
  obtain ⟨C_osc, hC_osc, hOsc⟩ := Conjectures.NegMoments.OscillatoryMellinKernelDecay
    ExpsumKernel.f0 ExpsumKernel.f0_contDiff ExpsumKernel.f0_nonneg ExpsumKernel.f0_support ExpsumKernel.f0_integral
  obtain ⟨x0_sm, hx0_sm_e2, hSmall⟩ := SmallBlockPointwise.small_block_pointwise hGRH flag
  let C_big : ℝ := (2 * C_osc + 80) * C_sharp
  have hC_big : 0 < C_big := by positivity
  let X0 : ℝ := max 400 (100 * D0)
  let x0_v : ℝ := max x0_sm (Real.exp X0)
  have hx0_v_e2 : Real.exp 2 ≤ x0_v := hx0_sm_e2.trans (le_max_left ..)
  refine ⟨C_big, x0_v, hC_big, hx0_v_e2, ?_⟩
  intro x u ω hu hux X η z H l _ hcard_pos
  have hx := hu.trans hux
  have hu_e2 := hx0_v_e2.trans hu
  have hu1 : 1 ≤ u := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hu_e2
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  let Y := Real.log u
  have hx_sm : x0_sm ≤ u := (le_max_left ..).trans hu
  have hx_e2 : Real.exp 2 ≤ x := hx0_v_e2.trans hx
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hX_ge : X0 ≤ Y := by
    dsimp [Y]
    have h1 := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hu)
    rwa [Real.log_exp] at h1
  have hX_400 : (400 : ℝ) ≤ Y := (le_max_left ..).trans hX_ge
  have hX_D0 : 100 * D0 ≤ Y := (le_max_right ..).trans hX_ge
  have hY_le_X : Y ≤ X := Real.log_le_log hu_pos hux
  have hX_ge400 : 400 ≤ X := hX_400.trans hY_le_X
  have hY0_pos : 0 < Y := by linarith only [hX_400]
  have hη0 : 0 < η := div_pos (by norm_num) hY0_pos
  have hη_hi : η ≤ 1 / 4 := by change 100 / Y ≤ 1 / 4; rw [div_le_iff₀ hY0_pos]; linarith only [hX_400]
  have hσ_lo : 1 / 2 ≤ 1 / 2 + η := by linarith only [hη0]
  have hσ_hi : 1 / 2 + η ≤ 3 / 4 := by linarith only [hη_hi]
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx1)
    dsimp [z]; linarith only [hfl]
  have hz0 : 0 < z := by linarith only [hz_ge]
  have hH0 : 0 < H := by dsimp [H]; linarith only [hz0]
  have hl_ne0 : l ≠ 0 := NeZero.ne l
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hcard_r_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
  have hη_pow : η ^ (-(1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) := by
    change (100 / Y) ^ (-(1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ)
    rw [Real.div_rpow (by norm_num) hY0_pos.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hY0_pos.le, div_inv_eq_mul, inv_mul_eq_div]
    exact (div_le_self (Real.rpow_nonneg hY0_pos.le _) (Real.one_le_rpow (by norm_num) (by norm_num))).trans
      (Real.rpow_le_rpow hY0_pos.le hY_le_X (by norm_num))
  -- Define averaged integrand g(t) and kernel K(t)
  let K : ℝ → ℂ := fun t => ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)
  let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
    ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  have hK_crude : ∀ t : ℝ, ‖K t‖ ≤ 2 := fun t =>
    ExpsumKernel.norm_Kω_le_crude hH0 hσ_lo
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
        (Or.inr fun h => by
          have hre := congrArg Complex.re h
          simp at hre
          linarith only [hη_hi, hre])
      simpa [SingleModulusHybrid.lineS] using this
    simp_rw [h1]
    exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hg_cont : Continuous g := by
    refine continuous_const.mul (continuous_finsetSum (ApAllModuli.primSet l) fun χ _ => ?_)
    exact CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi
  have hK_cont : Continuous K := by
    have hline : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by
      unfold SingleModulusHybrid.lineS; fun_prop
    exact (ExpsumKernel.Kω_differentiableOn hH0).continuousOn.comp_continuous hline
      (fun t => by simp [SingleModulusHybrid.lineS]; linarith only [hη0])
  have hint_each : ∀ χ ∈ ApAllModuli.primSet l,
      Integrable (fun t : ℝ => ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    intro χ _
    have hcs := (ExpsumKernel.oscillatory_contour_shift_exact hGRH flag χ (β := ω / (2 * Real.pi * z))
      hx1 le_rfl hη0 hη_hi).1
    have hω_eq : 2 * Real.pi * (ω / (2 * Real.pi * z)) * z = ω := by
      field_simp [Real.pi_ne_zero, hz0.ne']
    rw [hω_eq] at hcs
    have hnorm := hcs.norm
    have hpos_c : 0 < (z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos (by simp; exact hz0) _
    have heq : (fun t : ℝ => ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        fun t : ℝ => ((z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η))⁻¹ *
          ‖(((z / ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
      ext t
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by simp; exact hz0)]
      have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
      rw [hre, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
    rw [heq]
    exact hnorm.const_mul _
  -- Rewrite average of integrals as integral of ‖K t‖ * g t
  have havg_eq : ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖K t‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
      ∫ t : ℝ, ‖K t‖ * g t := by
    rw [← MeasureTheory.integral_finsetSum (ApAllModuli.primSet l) hint_each,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => by ring
  rw [havg_eq]
  have hint_Kg : Integrable (fun t : ℝ => ‖K t‖ * g t) := by
    have h1 := (MeasureTheory.integrable_finsetSum (ApAllModuli.primSet l) hint_each).const_mul
      (1 / ((ApAllModuli.primSet l).card : ℝ))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => by ring
  -- Apply OscillatoryMellinKernelDecay to get dyadic sSup sum bound
  have hOsc_inst := (hOsc x ω (1 / 2 + η) hx_e2 hσ_lo hσ_hi).2
  dsimp only at hOsc_inst
  let Sband (m : ℕ) : ℝ :=
    sSup {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t‖}
  have hSband_eq : ∀ m : ℕ, Sband m =
      sSup {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧
        y = ‖∫ v in Icc (0 : ℝ) 1,
          (((∫ u in Icc (0 : ℝ) 1, if v ≤ 1 - u / (4 * ((⌊x⌋₊ : ℝ) + 1 / 2)) then ExpsumKernel.f0 u else 0) *
              v ^ (1 / 2 + η - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ω * v + t * Real.log v : ℝ) : ℂ))‖} := fun m => by
    dsimp [Sband, K]
    refine congrArg sSup ?_
    ext y; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, h1, h2, rfl⟩ <;> refine ⟨t, h1, h2, ?_⟩
    · change ‖ExpsumKernel.Kω H ω (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ = _
      rw [ExpsumKernel.Kω_eq_Icc_osc]; rfl
    · change _ = ‖ExpsumKernel.Kω H ω (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      rw [ExpsumKernel.Kω_eq_Icc_osc]; rfl
  have hSband_le_2 : ∀ m : ℕ, Sband m ≤ 2 := fun m => by
    refine csSup_le ?_ ?_
    · refine ⟨‖K ((2 : ℝ) ^ m)‖, (2 : ℝ) ^ m, ?_, ?_, rfl⟩
      · rw [abs_of_pos (by positivity)]
      · rw [abs_of_pos (by positivity), pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    · rintro y ⟨t, _, _, rfl⟩; exact hK_crude t
  have hSband_nn : ∀ m : ℕ, 0 ≤ Sband m := fun m => by
    have hbdd : BddAbove {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t‖} :=
      ⟨2, by rintro y ⟨t, _, _, rfl⟩; exact hK_crude t⟩
    exact (norm_nonneg (K ((2 : ℝ) ^ m))).trans (le_csSup hbdd ⟨(2 : ℝ) ^ m,
      by rw [abs_of_pos (by positivity)],
      by rw [abs_of_pos (by positivity), pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ m by positivity], rfl⟩)
  have hK_le_Sband : ∀ m : ℕ, ∀ t : ℝ, (2 : ℝ) ^ m ≤ |t| → |t| ≤ (2 : ℝ) ^ (m + 1) → ‖K t‖ ≤ Sband m := by
    intro m t h1 h2
    have hbdd : BddAbove {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ m ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (m + 1) ∧ y = ‖K t‖} :=
      ⟨2, by rintro y ⟨t', _, _, rfl⟩; exact hK_crude t'⟩
    exact le_csSup hbdd ⟨t, h1, h2, rfl⟩
  have hOsc_sum : ∀ M : ℕ, ∑ m ∈ Finset.range M, (2 : ℝ) ^ m * Sband m ≤
      C_osc * (Real.sqrt (1 + |ω|) + X) := fun M => by
    simp_rw [hSband_eq]
    exact hOsc_inst M
  -- Helper: integral of g over [-b, -a] equals integral over [a, b]
  have hg_neg_Icc : ∀ a b : ℝ, a ≤ b → ∫ t in Icc (-b) (-a), g t = ∫ t in Icc a b, g t := by
    intro a b hab
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hab] : -b ≤ -a),
      ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := a) (b := b)
    have hcongr : ∫ t in a..b, g (-t) = ∫ t in a..b, g t :=
      intervalIntegral.integral_congr fun t _ => hg_even t
    rw [hcongr] at hcomp
    exact hcomp.symm
  -- Helper: small-block pointwise bound on g(t)
  have hg_small_pt : ∀ t : ℝ, (l : ℝ) * (2 + |t|) ≤ 4 * u ^ (1 / 100 : ℝ) → g t ≤ u ^ (3 / 100 : ℝ) := by
    intro t hlt
    dsimp [g]
    have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        ∑ _χ ∈ ApAllModuli.primSet l, u ^ (3 / 100 : ℝ) :=
      Finset.sum_le_sum fun χ hχ => hSmall u hx_sm l χ t hχ hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / ((ApAllModuli.primSet l).card : ℝ) by positivity)
    refine hmul.trans_eq ?_
    field_simp [hcard_r_pos.ne']
  -- Helper: large-block sharp moment bound on ∫_{Icc B (2*B)} g(t) for B ≥ 10 and l * B ≥ x^{1/100}
  have hg_large_block : ∀ B : ℝ, 10 ≤ B → u ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B →
      ∫ t in Icc B (2 * B), g t ≤ B * C_sharp * X ^ (1 / 4 : ℝ) := by
    intro B hB10 hlB
    have hB0 : 0 < B := by linarith only [hB10]
    have hlog_lB : (1 / 100 : ℝ) * Y ≤ Real.log ((l : ℝ) * B) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hu_pos _) hlB
      rwa [Real.log_rpow hu_pos] at h1
    have hD0_le : D0 ≤ Real.log ((l : ℝ) * B) := by linarith only [hX_D0, hlog_lB]
    have hη_lo : 1 / Real.log ((l : ℝ) * B) ≤ η := by
      change 1 / Real.log ((l : ℝ) * B) ≤ 100 / Y
      have hlog_pos : 0 < Real.log ((l : ℝ) * B) := by linarith only [hlog_lB, hY0_pos]
      rw [div_le_div_iff₀ hlog_pos hY0_pos]; linarith only [hlog_lB]
    exact (hBlock l B η hcard_pos hB10 hD0_le hη_lo hη_hi).trans
      (mul_le_mul_of_nonneg_left hη_pow (by positivity))
  -- Bound the center piece ∫_{Icc (-16) 16} ‖K t‖ * g t
  have hcenter_bd : Real.sqrt (l : ℝ) * (∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t) ≤
      64 * u ^ (4 / 100 : ℝ) +
      Real.sqrt (l : ℝ) * (80 * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
    have hcrude_int : ∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t ≤ 2 * ∫ t in Icc (-16 : ℝ) 16, g t := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((hK_cont.norm.mul hg_cont).integrableOn_Icc)
        ((continuous_const.mul hg_cont).integrableOn_Icc) measurableSet_Icc fun t _ => ?_
      exact mul_le_mul_of_nonneg_right (hK_crude t) (hg_nn t)
    by_cases hsm : (l : ℝ) * 10 < u ^ (1 / 100 : ℝ)
    · have hpt : ∀ t ∈ Icc (-16 : ℝ) 16, g t ≤ u ^ (3 / 100 : ℝ) := fun t ht => by
        apply hg_small_pt
        have habs : |t| ≤ 16 := abs_le.mpr ht
        nlinarith only [hl0, habs, hsm]
      have hint_le : ∫ t in Icc (-16 : ℝ) 16, g t ≤ 32 * u ^ (3 / 100 : ℝ) := by
        have h1 : ∫ t in Icc (-16 : ℝ) 16, g t ≤ ∫ _t in Icc (-16 : ℝ) 16, u ^ (3 / 100 : ℝ) :=
          setIntegral_mono_on hg_cont.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc hpt
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
        linarith only [h1]
      have hsql_le : Real.sqrt (l : ℝ) ≤ u ^ (1 / 100 : ℝ) := by
        have hl_le : (l : ℝ) ≤ u ^ (1 / 100 : ℝ) := by linarith only [hsm, hl0]
        have h1 : Real.sqrt (l : ℝ) ≤ (l : ℝ) := by
          have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
          exact Real.sqrt_le_iff.mpr ⟨by linarith only [hl1r], by nlinarith only [hl1r]⟩
        exact h1.trans hl_le
      have hprod : Real.sqrt (l : ℝ) * (2 * (32 * u ^ (3 / 100 : ℝ))) ≤ 64 * u ^ (4 / 100 : ℝ) := by
        have h1 : Real.sqrt (l : ℝ) * u ^ (3 / 100 : ℝ) ≤ u ^ (1 / 100 : ℝ) * u ^ (3 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hsql_le (Real.rpow_nonneg hu_pos.le _)
        have h2 : u ^ (1 / 100 : ℝ) * u ^ (3 / 100 : ℝ) = u ^ (4 / 100 : ℝ) := by
          rw [← Real.rpow_add hu_pos]; norm_num
        linarith only [h1, h2]
      have hterm2_nn : 0 ≤ Real.sqrt (l : ℝ) * (80 * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left (hcrude_int.trans (mul_le_mul_of_nonneg_left hint_le (by norm_num)))
        (Real.sqrt_nonneg (l : ℝ))
      linarith only [hmul, hprod, hterm2_nn]
    · have hlg : u ^ (1 / 100 : ℝ) ≤ (l : ℝ) * 10 := le_of_not_gt hsm
      have hl3 : 3 ≤ l := by
        by_contra hlt3
        have hle2 : l ≤ 2 := by omega
        by_cases hl2 : l = 2
        · subst hl2; rw [primSet_two_empty_closure] at hcard_pos; simp at hcard_pos
        · have hl1 : l = 1 := by omega
          subst hl1
          have h10_lt : (10 : ℝ) < u ^ (1 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos hu_pos]
            have h4 : (4 : ℝ) ≤ Y * (1 / 100 : ℝ) := by linarith only [hX_400]
            have he4 : (10 : ℝ) < Real.exp 4 := by
              have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have heq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
              have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
              nlinarith only [h2, heq]
            exact he4.trans_le (Real.exp_le_exp.mpr h4)
          simp at hlg; linarith only [h10_lt, hlg]
      have hsplit_c : ∫ t in Icc (-16 : ℝ) 16, g t =
          (∫ t in Icc (-16 : ℝ) (-10), g t) + (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 16, g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
          ← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ -10),
          ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
          ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 16)]
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) (-16) (-10))
          (hg_cont.intervalIntegrable (μ := volume) (-10) 10)
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) (-16) 10)
          (hg_cont.intervalIntegrable (μ := volume) 10 16)
        linarith only [ha, hb]
      have hneg_eq : ∫ t in Icc (-16 : ℝ) (-10), g t = ∫ t in Icc (10 : ℝ) 16, g t :=
        hg_neg_Icc 10 16 (by norm_num)
      have h1016_le : ∫ t in Icc (10 : ℝ) 16, g t ≤ ∫ t in Icc (10 : ℝ) 20, g t :=
        setIntegral_mono_set hg_cont.integrableOn_Icc (Eventually.of_forall hg_nn)
          (Eventually.of_forall fun t ht => ⟨ht.1, by linarith only [ht.2]⟩)
      have h1020_bd : ∫ t in Icc (10 : ℝ) 20, g t ≤ 10 * C_sharp * X ^ (1 / 4 : ℝ) := by
        have h := hg_large_block 10 le_rfl hlg
        simpa [show (2 : ℝ) * 10 = 20 by norm_num] using h
      have hlow_bd : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * C_sharp * X ^ (1 / 4 : ℝ) := by
        have hlog20 : (1 / 100 : ℝ) * Y ≤ Real.log ((l : ℝ) * 20) := by
          have h1 := Real.log_le_log (Real.rpow_pos_of_pos hu_pos _)
            (hlg.trans (by linarith only [hl0] : (l : ℝ) * 10 ≤ (l : ℝ) * 20))
          rwa [Real.log_rpow hu_pos] at h1
        have hD0_20 : D0 ≤ Real.log ((l : ℝ) * 20) := by linarith only [hX_D0, hlog20]
        have hη_20 : 1 / Real.log ((l : ℝ) * 20) ≤ η := by
          change 1 / Real.log ((l : ℝ) * 20) ≤ 100 / Y
          rw [div_le_div_iff₀ (by linarith only [hlog20, hY0_pos]) hY0_pos]; linarith only [hlog20]
        exact (hLowBlk l η hl3 hcard_pos hD0_20 hη_20 hη_hi).trans
          (mul_le_mul_of_nonneg_left hη_pow (by positivity))
      have htot_c : ∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t ≤
          80 * C_sharp * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
        have h1 : ∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t ≤ 80 * C_sharp * X ^ (1 / 4 : ℝ) := by
          linarith only [hcrude_int, hsplit_c, hneg_eq, h1016_le, h1020_bd, hlow_bd]
        have h2 : 1 ≤ Real.sqrt (1 + |ω|) + X := by linarith only [Real.sqrt_nonneg (1 + |ω|), hX_ge400]
        exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
      have hmul := mul_le_mul_of_nonneg_left htot_c (Real.sqrt_nonneg (l : ℝ))
      have hsm_nn : 0 ≤ 64 * u ^ (4 / 100 : ℝ) := by positivity
      linarith only [hmul, hsm_nn, show Real.sqrt (l : ℝ) * (80 * C_sharp * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) =
        Real.sqrt (l : ℝ) * (80 * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) by ring]
  -- Apply dyadic_symmetric_cover to ‖K t‖ * g t (multiplied by √l)
  have hcover := dyadic_symmetric_cover
    (f := fun t => Real.sqrt (l : ℝ) * (‖K t‖ * g t))
    (B := 72 * u ^ (4 / 100 : ℝ) + Real.sqrt (l : ℝ) * C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X))
    (hint_Kg.const_mul _) (fun t => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (hg_nn t)))
    (fun N => by
      classical
      simp_rw [MeasureTheory.integral_const_mul]
      -- Split range N into small bands (l * 2^(k+4) < x^{1/100}) and large bands
      let Psmall : ℕ → Prop := fun k => (l : ℝ) * (2 : ℝ) ^ (k + 4) < u ^ (1 / 100 : ℝ)
      have hband_le : ∀ k : ℕ,
          Real.sqrt (l : ℝ) * (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), ‖K t‖ * g t) +
          Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), ‖K t‖ * g t) ≤
          if Psmall k then
            4 * (Real.sqrt (l : ℝ))⁻¹ * (2 : ℝ) ^ (k + 4) * (l : ℝ) * u ^ (3 / 100 : ℝ)
          else
            Real.sqrt (l : ℝ) * (2 * C_sharp * X ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (k + 4) * Sband (k + 4)) := by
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
          refine setIntegral_mono_on ((hK_cont.norm.mul hg_cont).integrableOn_Icc)
            ((continuous_const.mul hg_cont).integrableOn_Icc) measurableSet_Icc fun t ht => ?_
          apply mul_le_mul_of_nonneg_right _ (hg_nn t)
          have habs : |t| = t := abs_of_pos (by linarith only [ht.1, hB0])
          exact hK_le_Sband (k + 4) t (by rw [habs]; exact ht.1)
            (by rw [habs, show k + 4 + 1 = k + 5 by omega, h2B]; exact ht.2)
        have hneg_le : ∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t ≤ Sband (k + 4) * ∫ t in Icc B (2 * B), g t := by
          rw [← hg_neg_Icc B (2 * B) (by linarith only [hB0]), ← MeasureTheory.integral_const_mul]
          refine setIntegral_mono_on ((hK_cont.norm.mul hg_cont).integrableOn_Icc)
            ((continuous_const.mul hg_cont).integrableOn_Icc) measurableSet_Icc fun t ht => ?_
          apply mul_le_mul_of_nonneg_right _ (hg_nn t)
          have habs : |t| = -t := abs_of_neg (by linarith only [ht.2, hB0])
          exact hK_le_Sband (k + 4) t (by rw [habs]; linarith only [ht.2])
            (by rw [habs, show k + 4 + 1 = k + 5 by omega, h2B]; linarith only [ht.1])
        by_cases hsm : Psmall k
        · simp only [hsm, ite_true]
          have hpt : ∀ t ∈ Icc B (2 * B), g t ≤ u ^ (3 / 100 : ℝ) := fun t ht => by
            apply hg_small_pt
            have habs : |t| = t := abs_of_pos (by linarith only [ht.1, hB0])
            rw [habs]
            have h2t : 2 + t ≤ 4 * B := by linarith only [ht.2, hB16]
            have hsm' : (l : ℝ) * B < u ^ (1 / 100 : ℝ) := hsm
            nlinarith only [hl0, h2t, hsm']
          have hint_g : ∫ t in Icc B (2 * B), g t ≤ B * u ^ (3 / 100 : ℝ) := by
            have h1 : ∫ t in Icc B (2 * B), g t ≤ ∫ _t in Icc B (2 * B), u ^ (3 / 100 : ℝ) :=
              setIntegral_mono_on hg_cont.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc hpt
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
            linarith only [h1]
          have hboth : (∫ t in Icc B (2 * B), ‖K t‖ * g t) + (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t) ≤
              4 * B * u ^ (3 / 100 : ℝ) := by
            have hS2 : Sband (k + 4) ≤ 2 := hSband_le_2 (k + 4)
            have hint_nn : 0 ≤ ∫ t in Icc B (2 * B), g t := setIntegral_nonneg measurableSet_Icc fun t _ => hg_nn t
            have h1 : Sband (k + 4) * ∫ t in Icc B (2 * B), g t ≤ 2 * (B * u ^ (3 / 100 : ℝ)) :=
              mul_le_mul hS2 hint_g hint_nn (by norm_num)
            linarith only [hpos_le, hneg_le, h1]
          have hsq_id : Real.sqrt (l : ℝ) = (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) := by
            have hne : Real.sqrt (l : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl0).ne'
            symm
            rw [inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt hl0.le]
          calc Real.sqrt (l : ℝ) * (∫ t in Icc B (2 * B), ‖K t‖ * g t) +
                Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t)
              = Real.sqrt (l : ℝ) * ((∫ t in Icc B (2 * B), ‖K t‖ * g t) +
                  (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t)) := by ring
            _ ≤ Real.sqrt (l : ℝ) * (4 * B * u ^ (3 / 100 : ℝ)) :=
                mul_le_mul_of_nonneg_left hboth (Real.sqrt_nonneg _)
            _ = 4 * (Real.sqrt (l : ℝ))⁻¹ * B * (l : ℝ) * u ^ (3 / 100 : ℝ) := by
                conv_lhs => rw [hsq_id]
                ring
        · simp only [hsm, ite_false]
          have hlg : u ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B := le_of_not_gt hsm
          have hbg := hg_large_block B (by linarith only [hB16]) hlg
          have h1 : Sband (k + 4) * ∫ t in Icc B (2 * B), g t ≤
              Sband (k + 4) * (B * C_sharp * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hbg (hSband_nn (k + 4))
          have hboth : (∫ t in Icc B (2 * B), ‖K t‖ * g t) + (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t) ≤
              (2 * C_sharp * X ^ (1 / 4 : ℝ)) * (B * Sband (k + 4)) := by
            linarith only [hpos_le, hneg_le, h1, show 2 * (Sband (k + 4) * (B * C_sharp * X ^ (1 / 4 : ℝ))) =
              (2 * C_sharp * X ^ (1 / 4 : ℝ)) * (B * Sband (k + 4)) by ring]
          calc Real.sqrt (l : ℝ) * (∫ t in Icc B (2 * B), ‖K t‖ * g t) +
                Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t)
              = Real.sqrt (l : ℝ) * ((∫ t in Icc B (2 * B), ‖K t‖ * g t) +
                  (∫ t in Icc (-(2 * B)) (-B), ‖K t‖ * g t)) := by ring
            _ ≤ Real.sqrt (l : ℝ) * ((2 * C_sharp * X ^ (1 / 4 : ℝ)) * (B * Sband (k + 4))) :=
                mul_le_mul_of_nonneg_left hboth (Real.sqrt_nonneg _)
            _ = Real.sqrt (l : ℝ) * (2 * C_sharp * X ^ (1 / 4 : ℝ)) * (B * Sband (k + 4)) := by ring
      have hsum_split : ∑ k ∈ Finset.range N,
            (Real.sqrt (l : ℝ) * (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), ‖K t‖ * g t) +
             Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), ‖K t‖ * g t)) ≤
          (∑ k ∈ (Finset.range N).filter Psmall,
            4 * (Real.sqrt (l : ℝ))⁻¹ * (2 : ℝ) ^ (k + 4) * (l : ℝ) * u ^ (3 / 100 : ℝ)) +
          (∑ k ∈ (Finset.range N).filter (fun k => ¬ Psmall k),
            Real.sqrt (l : ℝ) * (2 * C_sharp * X ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (k + 4) * Sband (k + 4))) := by
        refine (Finset.sum_le_sum fun k _ => hband_le k).trans_eq ?_
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) Psmall]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => by simp only [(Finset.mem_filter.mp hk).2, ite_true]
        · refine Finset.sum_congr rfl fun k hk => by simp only [(Finset.mem_filter.mp hk).2, ite_false]
      -- Bound small band sum ≤ 8 * x^{4/100}
      have hsmall_sum_le : ∑ k ∈ (Finset.range N).filter Psmall,
            4 * (Real.sqrt (l : ℝ))⁻¹ * (2 : ℝ) ^ (k + 4) * (l : ℝ) * u ^ (3 / 100 : ℝ) ≤
          8 * u ^ (4 / 100 : ℝ) := by
        have hfilt_eq : (Finset.range N).filter Psmall =
            (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < u ^ (1 / 100 : ℝ) / (l : ℝ)) := by
          ext k; simp only [Finset.mem_filter, Psmall, lt_div_iff₀ hl0, mul_comm]
        rw [hfilt_eq]
        have hfactor : ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < u ^ (1 / 100 : ℝ) / (l : ℝ)),
              4 * (Real.sqrt (l : ℝ))⁻¹ * (2 : ℝ) ^ (k + 4) * (l : ℝ) * u ^ (3 / 100 : ℝ) =
            (4 * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * u ^ (3 / 100 : ℝ)) *
              ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < u ^ (1 / 100 : ℝ) / (l : ℝ)),
                (2 : ℝ) ^ (k + 4) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfactor]
        have hpow_le := small_dyadic_pow_sum_le (div_pos (Real.rpow_pos_of_pos hu_pos (1 / 100 : ℝ)) hl0) N
        have h1 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * u ^ (3 / 100 : ℝ))
        have hsimp : 4 * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * u ^ (3 / 100 : ℝ) * (2 * (u ^ (1 / 100 : ℝ) / (l : ℝ))) =
            8 * (Real.sqrt (l : ℝ))⁻¹ * (u ^ (3 / 100 : ℝ) * u ^ (1 / 100 : ℝ)) := by
          field_simp [hl0.ne']; ring
        rw [hsimp, ← Real.rpow_add hu_pos] at h1
        have hinv_le1 : (Real.sqrt (l : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hl1))
        have hnorm_e : (3 / 100 : ℝ) + 1 / 100 = 4 / 100 := by norm_num
        rw [hnorm_e] at h1
        exact h1.trans (by nlinarith only [hinv_le1, Real.rpow_nonneg hu_pos.le (4 / 100 : ℝ)])
      -- Bound large band sum ≤ √l * (2 * C_osc * C_sharp) * X^{1/4} * (√(1 + |ω|) + X)
      have hlarge_sum_le : ∑ k ∈ (Finset.range N).filter (fun k => ¬ Psmall k),
            Real.sqrt (l : ℝ) * (2 * C_sharp * X ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (k + 4) * Sband (k + 4)) ≤
          Real.sqrt (l : ℝ) * (2 * C_osc * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
        rw [← Finset.mul_sum]
        have hsub_le : ∑ k ∈ (Finset.range N).filter (fun k => ¬ Psmall k), (2 : ℝ) ^ (k + 4) * Sband (k + 4) ≤
            ∑ m ∈ Finset.range (N + 4), (2 : ℝ) ^ m * Sband m := by
          have h1 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ Psmall k), (2 : ℝ) ^ (k + 4) * Sband (k + 4) ≤
              ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 4) * Sband (k + 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
              (fun k _ _ => mul_nonneg (by positivity) (hSband_nn (k + 4)))
          refine h1.trans ?_
          have hshift : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 4) * Sband (k + 4) =
              ∑ m ∈ (Finset.range N).image (· + 4), (2 : ℝ) ^ m * Sband m := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
          rw [hshift]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => mul_nonneg (by positivity) (hSband_nn m))
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
        have hosc := hsub_le.trans (hOsc_sum (N + 4))
        have hmul := mul_le_mul_of_nonneg_left hosc (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2 * C_sharp * X ^ (1 / 4 : ℝ)))
        exact hmul.trans_eq (by ring)
      have hcomb_N : Real.sqrt (l : ℝ) * (∫ t in Icc (-16 : ℝ) 16, ‖K t‖ * g t) +
          ∑ k ∈ Finset.range N,
            (Real.sqrt (l : ℝ) * (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), ‖K t‖ * g t) +
             Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), ‖K t‖ * g t)) ≤
          72 * u ^ (4 / 100 : ℝ) + Real.sqrt (l : ℝ) * C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
        have hCbig_eq : Real.sqrt (l : ℝ) * (80 * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) +
            Real.sqrt (l : ℝ) * (2 * C_osc * C_sharp) * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) =
            Real.sqrt (l : ℝ) * C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
          dsimp [C_big]; ring
        linarith only [hcenter_bd, hsum_split, hsmall_sum_le, hlarge_sum_le, hCbig_eq]
      exact hcomb_N)
  rw [MeasureTheory.integral_const_mul] at hcover
  exact hcover

private lemma expsum_vertical_split
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_big x0_v : ℝ, 0 < C_big ∧ Real.exp 2 ≤ x0_v ∧
      ∀ (x ω : ℝ), x0_v ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := 100 / X
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let H : ℝ := 4 * z
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          Real.sqrt (l : ℝ) *
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l,
                ∫ t : ℝ, ‖ExpsumKernel.Kω H ω (SingleModulusHybrid.lineS η t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          72 * x ^ (4 / 100 : ℝ) +
            Real.sqrt (l : ℝ) * C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X) := by
  obtain ⟨C, x0, hC, hx0, h⟩ := expsum_vertical_split_at_scale hGRH flag
  exact ⟨C, x0, hC, hx0, fun x ω hx => h x x ω hx le_rfl⟩

/-- Elementary parameter bounds for `√q * (√(1 + |ω|) + X)` and `(√z / (2π)) * z^η`. -/
private lemma expsum_dirichlet_param_bounds {x : ℝ} {q : ℕ} {β : ℝ}
    (hx_pos : 0 < x) (hX_400 : (400 : ℝ) ≤ Real.log x)
    (hq0 : (0 : ℝ) < q) (hq_le_sqrt : (q : ℝ) ≤ Real.sqrt x / Real.log x)
    (hβ_le : |β| ≤ Real.log x / (Real.sqrt x * (q : ℝ)))
    {z : ℝ} (hz0 : 0 < z) (hz_le_2x : z ≤ 2 * x) :
    let X : ℝ := Real.log x
    let η : ℝ := 100 / X
    let ω : ℝ := 2 * Real.pi * β * z
    Real.sqrt (q : ℝ) * (Real.sqrt (1 + |ω|) + X) ≤ 5 * x ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) ∧
    (Real.sqrt z / (2 * Real.pi)) * z ^ η ≤ ((2 * Real.exp 100) / (2 * Real.pi)) * x ^ (1 / 2 : ℝ) := by
  intro X η ω
  have hX0_pos : 0 < X := by linarith only [hX_400]
  have hη0 : 0 < η := div_pos (by norm_num) hX0_pos
  have hη_hi : η ≤ 1 / 4 := by dsimp [η]; rw [div_le_iff₀ hX0_pos]; linarith only [hX_400]
  constructor
  · have hω_le : |ω| ≤ 4 * Real.pi * Real.sqrt x * X / (q : ℝ) := by
      dsimp [ω]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hz0, mul_assoc]
      have h1 := mul_le_mul hβ_le hz_le_2x hz0.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)
      refine h2.trans_eq ?_
      field_simp [(Real.sqrt_pos.mpr hx_pos).ne', hq0.ne']
      rw [Real.sq_sqrt hx_pos.le]
      dsimp [X]; ring
    have hq_abs_ω : (q : ℝ) * |ω| ≤ 4 * Real.pi * Real.sqrt x * X := by
      have hm := mul_le_mul_of_nonneg_left hω_le hq0.le
      rwa [mul_div_cancel₀ _ hq0.ne'] at hm
    have hq_1_le : (q : ℝ) + (q : ℝ) * |ω| ≤ 16 * Real.sqrt x * X := by
      have hq_le_sqX : (q : ℝ) ≤ Real.sqrt x * X := by
        have : Real.sqrt x / X ≤ Real.sqrt x * X := by
          rw [div_le_iff₀ hX0_pos, mul_assoc]
          have hX1 : 1 ≤ X * X := by nlinarith only [hX_400]
          exact le_mul_of_one_le_right (Real.sqrt_nonneg x) hX1
        exact hq_le_sqrt.trans this
      have hpi4 : 4 * Real.pi ≤ 15 := by linarith only [Real.pi_lt_d2]
      have h1 : 4 * Real.pi * Real.sqrt x * X ≤ 15 * Real.sqrt x * X := by
        have hm := mul_le_mul_of_nonneg_right hpi4 (mul_nonneg (Real.sqrt_nonneg x) hX0_pos.le)
        linarith only [hm, show (4 * Real.pi) * (Real.sqrt x * X) = 4 * Real.pi * Real.sqrt x * X by ring,
          show (15 : ℝ) * (Real.sqrt x * X) = 15 * Real.sqrt x * X by ring]
      linarith only [hq_le_sqX, hq_abs_ω, h1]
    have hpart1 : Real.sqrt (q : ℝ) * Real.sqrt (1 + |ω|) ≤ 4 * x ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_mul hq0.le, mul_add, mul_one]
      have h1 := Real.sqrt_le_sqrt hq_1_le
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.sqrt x),
        Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow X] at h1
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16] at h1
      have hexp : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hexp] at h1
      exact h1
    have hpart2 : Real.sqrt (q : ℝ) * X ≤ x ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hq_le_sqrt
      rw [Real.sqrt_div (Real.sqrt_nonneg x), Real.sqrt_eq_rpow (Real.sqrt x),
        Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hX0_pos.le
      refine h2.trans_eq ?_
      have hexp : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hexp, Real.sqrt_eq_rpow X]
      have hX_split : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX0_pos]; norm_num
      have hX_ne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX0_pos _).ne'
      calc x ^ (1 / 4 : ℝ) / X ^ (1 / 2 : ℝ) * X
          = x ^ (1 / 4 : ℝ) / X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by rw [← hX_split]
        _ = x ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by field_simp [hX_ne]
    linarith only [hpart1, hpart2, show Real.sqrt (q : ℝ) * (Real.sqrt (1 + |ω|) + X) =
      Real.sqrt (q : ℝ) * Real.sqrt (1 + |ω|) + Real.sqrt (q : ℝ) * X by ring]
  · have hsqz : Real.sqrt z ≤ Real.sqrt 2 * x ^ (1 / 2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hz_le_2x
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x] at h1
    have hzη : z ^ η ≤ 2 ^ (1 / 4 : ℝ) * Real.exp 100 := by
      have h1 := Real.rpow_le_rpow hz0.le hz_le_2x hη0.le
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
      have h2p : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hη_hi
      have hxη : x ^ η = Real.exp 100 := by
        rw [Real.rpow_def_of_pos hx_pos]
        change Real.exp (X * (100 / X)) = Real.exp 100
        rw [mul_div_cancel₀ _ hX0_pos.ne']
      rw [hxη] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.exp_pos 100).le)
    have h2comb : Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)
      simpa using h1
    have hprod := mul_le_mul hsqz hzη (Real.rpow_nonneg hz0.le _) (by positivity)
    have hprod2 : Real.sqrt z * z ^ η ≤ 2 * Real.exp 100 * x ^ (1 / 2 : ℝ) := by
      calc Real.sqrt z * z ^ η
          ≤ (Real.sqrt 2 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp 100) := hprod
        _ = (Real.sqrt 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.exp 100 * x ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 * (Real.exp 100 * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h2comb (by positivity)
        _ = 2 * Real.exp 100 * x ^ (1 / 2 : ℝ) := by ring
    have hdiv := div_le_div_of_nonneg_right hprod2 (by positivity : 0 ≤ 2 * Real.pi)
    refine (le_of_eq (by ring)).trans (hdiv.trans_eq (by ring))

/-- Uniform exponential-sum bound `≪ x^{3/4} (log x)^{3/4}` for a single `flag : Bool`. -/
private lemma expsum_flag_closure
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x α : ℝ, x0 ≤ x →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
          C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) := by
  obtain ⟨C_big, x0_v, hC_big, hx0_v_e2, hVert⟩ := expsum_vertical_split hGRH flag
  obtain ⟨hRat1, hRat2⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  obtain ⟨C_v_raw, hCv_raw⟩ := hRat1
  obtain ⟨C_tau_raw, hCtau_raw⟩ := hRat2 (1 / 2) le_rfl (by norm_num)
  let C_v : ℝ := max 1 C_v_raw
  let C_tau : ℝ := max 1 C_tau_raw
  have hCv_pos : 0 < C_v := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hCtau_pos : 0 < C_tau := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let X0 : ℝ := max 400 ((100 * C_tau) ^ 2)
  let x0 : ℝ := max x0_v (Real.exp X0)
  have hx0_e2 : Real.exp 2 ≤ x0 := hx0_v_e2.trans (le_max_left ..)
  let C_pref : ℝ := (2 * Real.exp 100) / (2 * Real.pi)
  let C : ℝ := C_pref * (72 + 5 * C_v * C_big)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, x0, hC_pos, hx0_e2, ?_⟩
  intro x α hx
  have hx_v : x0_v ≤ x := (le_max_left ..).trans hx
  have hx_e2 : Real.exp 2 ≤ x := hx0_e2.trans hx
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hx_pos : 0 < x := by linarith
  set X : ℝ := Real.log x
  have hX_ge : X0 ≤ X := by
    dsimp [X]
    have h1 := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx)
    rwa [Real.log_exp] at h1
  have hX_400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hX_Ctau : (100 * C_tau) ^ 2 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith
  set η : ℝ := 100 / X
  have hη0 : 0 < η := div_pos (by norm_num) hX0_pos
  have hη_hi : η ≤ 1 / 4 := by dsimp [η]; rw [div_le_iff₀ hX0_pos]; linarith
  -- Dirichlet approximation with cutoff J = ⌊√x / X⌋₊
  have hsqrt_div_ge1 : (1 : ℝ) ≤ Real.sqrt x / X := by
    rw [le_div_iff₀ hX0_pos, one_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    have h1 : Real.log X ≤ (1 / 2 : ℝ) * X := by
      have hlog_sq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX0_pos)
      rw [Real.log_sqrt hX0_pos.le] at hlog_sq
      have hsq20 : (20 : ℝ) ≤ Real.sqrt X := by
        have := Real.sqrt_le_sqrt hX_400
        rwa [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
      nlinarith only [hlog_sq, hsq20, hsq, Real.sqrt_nonneg X]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hX0_pos] at h2
    refine h2.trans_eq ?_
    congr 1; dsimp [X]; ring
  set J : ℕ := ⌊Real.sqrt x / X⌋₊
  have hJ_pos : 0 < J := Nat.floor_pos.mpr hsqrt_div_ge1
  obtain ⟨r, hr_approx, hr_den⟩ := exists_rat_abs_sub_le_and_den_le α hJ_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hq_le_J : (q : ℝ) ≤ (J : ℝ) := by exact_mod_cast hr_den
  have hJ_le : (J : ℝ) ≤ Real.sqrt x / X := Nat.floor_le (by positivity)
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt x / X := hq_le_J.trans hJ_le
  have hq_le_x : (q : ℝ) ≤ x := by
    have hsq : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_iff]; exact ⟨hx_pos.le, by nlinarith⟩
    have hdiv : Real.sqrt x / X ≤ Real.sqrt x := div_le_self (Real.sqrt_nonneg x) (by linarith)
    exact (hq_le_sqrt.trans hdiv).trans hsq
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ X / (Real.sqrt x * (q : ℝ)) := by
    have hr_cast : (r : ℝ) = (a : ℝ) / (q : ℝ) := by dsimp [a, q]; exact Rat.cast_def r
    rw [hr_cast] at hr_approx
    have hJ1_gt : Real.sqrt x / X < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdenom_le : (Real.sqrt x / X) * (q : ℝ) ≤ ((J : ℝ) + 1) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hJ1_gt.le hq0.le
    refine hr_approx.trans ?_
    have h1 : 1 / (((J : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((Real.sqrt x / X) * (q : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hdenom_le
    refine h1.trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr hx_pos).ne', hX0_pos.ne', hq0.ne']
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set H : ℝ := 4 * z
  set ω : ℝ := 2 * Real.pi * β * z
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    dsimp [z]; linarith
  have hz0 : 0 < z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx1)
    dsimp [z]; linarith
  -- Apply divisor reduction
  have hred := expsum_divisor_reduction hGRH flag (α := α) hx_e2 hq1 hcop hη0 hη_hi
  dsimp only at hred
  refine hred.trans ?_
  -- Bound inner sum for each (d, l) using expsum_vertical_split
  have hinner_sum_le :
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
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * (72 * x ^ (4 / 100 : ℝ)) +
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
        (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) := by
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
      have hvs := hVert x ω hx_v l hcp
      have h1 := mul_le_mul_of_nonneg_left hvs hv_nn
      refine (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    · simp only [hcp, ite_false, mul_zero]
      have h1 : 0 ≤ twistedV q d l * (72 * x ^ (4 / 100 : ℝ)) := by positivity
      have h2 : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) * (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) := by
        positivity
      linarith only [h1, h2]
  -- Match twistedV with RationalArcTwistedWeight's v q d l
  have hv_eq_rat : ∀ d l : ℕ, twistedV q d l =
      (letI := Classical.propDecidable
       let h := q / d
       if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
         ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
           ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
             (Nat.totient h : ℝ)) *
           (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
       else 0) := fun d l => by
    unfold twistedV ApAllModuli.primCount ApAllModuli.Aql
    dsimp only
    split_ifs
    · congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p; simp
    · rfl
  -- Bound ∑ v q d l ≤ x^{1/100} via RationalArcTwistedWeight.2 at τ = 1/2
  have hsum_v_le : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤ x ^ (1 / 100 : ℝ) := by
    have h2 := hCtau_raw x hx_e2 q hq1 hq_le_x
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
      rw [sub_self, Real.rpow_zero, mul_one, hv_eq_rat d l]
    rw [hrew]
    refine h2.trans ?_
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have hlogX_ge1 : 1 ≤ Real.log X := by
      have h1 : Real.exp 1 ≤ X := le_trans (by linarith only [Real.exp_one_lt_d9]) hX_400
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hX12 : X ^ (1 - (1 / 2 : ℝ)) = Real.sqrt X := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    change C_tau_raw * X ^ (1 - (1 / 2 : ℝ)) / Real.log X ≤ X * (1 / 100)
    rw [hX12]
    have hdiv_le : C_tau_raw * Real.sqrt X / Real.log X ≤ C_tau * Real.sqrt X := by
      have h1 : C_tau_raw * Real.sqrt X ≤ C_tau * Real.sqrt X :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg X)
      exact (div_le_self (by positivity) hlogX_ge1).trans'
        (div_le_div_of_nonneg_right h1 (by linarith only [hlogX_ge1]))
    have hsq_ge : 100 * C_tau ≤ Real.sqrt X := by
      have h1 := Real.sqrt_le_sqrt hX_Ctau
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    have hfinal : C_tau * Real.sqrt X ≤ X * (1 / 100) := by
      nlinarith only [hsq_ge, hsq, Real.sqrt_nonneg X, hCtau_pos]
    exact hdiv_le.trans hfinal
  -- Bound ∑ v q d l * √l ≤ C_v * √q via RationalArcTwistedWeight.1
  have hsum_vsqrt_le : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ) ≤
      C_v * Real.sqrt (q : ℝ) := by
    have h1 := hCv_raw q hq1
    dsimp only at h1
    have hrew : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) =
        Real.sqrt (q : ℝ) * (letI := Classical.propDecidable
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
      rw [hv_eq_rat d l, Real.sqrt_div (Nat.cast_nonneg l)]
      field_simp [(Real.sqrt_pos.mpr hq0).ne']
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (le_max_right 1 C_v_raw)) (Real.sqrt_nonneg (q : ℝ))
    exact h2.trans_eq (by ring)
  -- Parameter bounds for √q * (√(1 + |ω|) + X) and prefactor (√z / (2π)) * z^η
  obtain ⟨hq_ω_bd, hpref_le⟩ :=
    expsum_dirichlet_param_bounds hx_pos hX_400 hq0 hq_le_sqrt hβ_le hz0 hz_le_2x
  -- Combine everything into C * x^{3/4} * X^{3/4}
  have hsmall_term : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * (72 * x ^ (4 / 100 : ℝ)) ≤
      72 * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hsum_v_le (by positivity : 0 ≤ 72 * x ^ (4 / 100 : ℝ))
    have hcomb : x ^ (1 / 100 : ℝ) * (72 * x ^ (4 / 100 : ℝ)) = 72 * x ^ (5 / 100 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
    have hx5_le : x ^ (5 / 100 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hX34_ge1 : (1 : ℝ) ≤ X ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hX_400]) (by norm_num)
    have h2 : 72 * x ^ (5 / 100 : ℝ) ≤ 72 * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
      calc 72 * x ^ (5 / 100 : ℝ)
          ≤ 72 * x ^ (1 / 4 : ℝ) := by linarith only [hx5_le]
        _ ≤ 72 * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := le_mul_of_one_le_right (by positivity) hX34_ge1
    exact h1.trans (hcomb ▸ h2)
  have hlarge_term : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
        (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) ≤
      (5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hsum_vsqrt_le (by positivity : 0 ≤ C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X))
    calc (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) *
          (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X))
        ≤ C_v * Real.sqrt (q : ℝ) * (C_big * X ^ (1 / 4 : ℝ) * (Real.sqrt (1 + |ω|) + X)) := h1
      _ = (C_v * C_big * X ^ (1 / 4 : ℝ)) * (Real.sqrt (q : ℝ) * (Real.sqrt (1 + |ω|) + X)) := by ring
      _ ≤ (C_v * C_big * X ^ (1 / 4 : ℝ)) * (5 * x ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_ω_bd (by positivity)
      _ = (5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = (5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hX0_pos]; norm_num
  have htot_inner :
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
      (72 + 5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
    have hsplit_eq : (72 + 5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) =
        72 * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) + (5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by ring
    linarith only [hinner_sum_le, hsmall_term, hlarge_term, hsplit_eq]
  have hfinal := mul_le_mul hpref_le htot_inner (by
    refine Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
    refine mul_nonneg (mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)) ?_
    split_ifs
    · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · exact le_rfl
    · exact le_rfl)
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 100).le) (mul_nonneg (by norm_num) Real.pi_pos.le))
      (Real.rpow_nonneg hx_pos.le _))
  refine hfinal.trans_eq ?_
  dsimp [C]
  calc C_pref * x ^ (1 / 2 : ℝ) * ((72 + 5 * C_v * C_big) * x ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ))
      = (C_pref * (72 + 5 * C_v * C_big)) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) * X ^ (3 / 4 : ℝ) := by ring
    _ = (C_pref * (72 + 5 * C_v * C_big)) * x ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num

end ExpsumClosure

theorem Conjectures.NegMoments.ExpsumUniformGrhClosure : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x α : ℝ, x0 ≤ x → ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) ∧ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.liouville n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ)) := by
  intro hGRH
  obtain ⟨C1, x1, hC1, hx1, hM⟩ := ExpsumClosure.expsum_flag_closure hGRH false
  obtain ⟨C2, x2, hC2, hx2, hL⟩ := ExpsumClosure.expsum_flag_closure hGRH true
  refine ⟨max C1 C2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..), hx1.trans (le_max_left ..), ?_⟩
  intro x α hx
  have hx_ge1 : x1 ≤ x := (le_max_left ..).trans hx
  have hx_ge2 : x2 ≤ x := (le_max_right ..).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) (hx1.trans hx_ge1)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans (hx1.trans hx_ge1))
  constructor
  · have h1 := hM x α hx_ge1
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hx_pos.le _))
      (Real.rpow_nonneg hlog_nn _))
  · have h2 := hL x α hx_ge2
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hx_pos.le _))
      (Real.rpow_nonneg hlog_nn _))
