import MertensRH.RightEdgeChord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Scalar right-edge integration and its square-root-scale decay.
These are estimates for the displayed real profile, not assumptions about L-functions. -/
namespace MertensRH
open Filter

noncomputable def rightEdgeFactor (C X : ℝ) : ℝ :=
  Real.exp (C * Real.log (2 + Real.log X)) / X

noncomputable def rightEdgeScalarCost (x X T C : ℝ) : ℝ :=
  x * Real.exp (C * Real.log (2 + Real.log X)) / (T * X)

/-- The logarithmic factor divided by X tends to zero for every fixed C >= 0. -/
theorem rightEdgeFactor_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (rightEdgeFactor C) atTop (nhds 0) := by
  have hh := Real.tendsto_log_atTop.eventually
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1 / 2) C (C * Real.log 2))
  have he : ∀ᶠ X : ℝ in atTop,
      C * Real.log (2 + Real.log X) - Real.log X ≤ -(Real.log X / 2) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, hh] with X hX h
    have hL : 0 < Real.log X := by linarith only [hX]
    have hl := Real.log_le_log (by linarith only [hX] : 0 < 2 + Real.log X)
      (show 2 + Real.log X ≤ 2 * Real.log X by linarith only [hX])
    rw [Real.log_mul (by norm_num) hL.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hC
    linarith only [hm, h]
  have ht : Tendsto (fun X : ℝ => -(Real.log X / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atTop he ht)
  apply hexp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  change Real.exp (C * Real.log (2 + Real.log X) - Real.log X) = _
  unfold rightEdgeFactor
  rw [Real.exp_sub, Real.exp_log hX]

/-- The integrated decaying exponential supplies the essential 1/X. -/
theorem right_edge_exp_integral {X : ℝ} (hX : 0 < X) :
    (∫ u : ℝ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (-u * X / 2)) ≤ 2 / X := by
  have hk : -X / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hX.ne') (by norm_num)
  have he : (∫ u : ℝ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (-u * X / 2)) =
      (1 - Real.exp (-X / 8)) * (2 / X) := by
    calc
      _ = ∫ u : ℝ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (u * (-X / 2)) := by
        congr 1
        ext u
        congr 1
        ring
      _ = (-X / 2)⁻¹ * (Real.exp ((1 / 4) * (-X / 2)) - Real.exp (0 * (-X / 2))) := by
        rw [intervalIntegral.integral_comp_mul_right Real.exp hk,
          integral_exp, smul_eq_mul]
      _ = (1 - Real.exp (-X / 8)) * (2 / X) := by
        rw [zero_mul, Real.exp_zero, show (1 / 4 : ℝ) * (-X / 2) = -X / 8 by ring]
        field_simp
        ring
  rw [he]
  have hpos := Real.exp_nonneg (-X / 8)
  have hm := mul_nonneg hpos (show 0 ≤ 2 / X by positivity)
  nlinarith only [hm]

/-- An actual integral bound for the scalar profile for 3/4 <= real part <= 1. -/
theorem right_edge_profile_integral {x X C : ℝ} (hx : 0 < x) (hX : 1 ≤ X)
    (hlog : Real.log x = X) (hC : 0 ≤ C)
    (hbudget : 4 * C * (Real.sqrt X - 1) * Real.log (2 + Real.log X) ≤ X / 2) :
    (∫ u : ℝ in (0 : ℝ)..(1 / 4 : ℝ),
      x ^ (1 - u) * Real.exp (C * X ^ (2 * u) * Real.log (2 + Real.log X))) ≤
      2 * x * Real.exp (C * Real.log (2 + Real.log X)) / X := by
  have hXp : 0 < X := by linarith only [hX]
  have hf : Continuous (fun u : ℝ =>
      x ^ (1 - u) * Real.exp (C * X ^ (2 * u) * Real.log (2 + Real.log X))) := by
    fun_prop (disch := positivity)
  have hg : Continuous (fun u : ℝ =>
      x * Real.exp (C * Real.log (2 + Real.log X)) * Real.exp (-u * X / 2)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun u hu => right_edge_decay hx hX hlog hC hu.1 hu.2 hbudget)
  rw [intervalIntegral.integral_const_mul] at hi
  have hm := mul_le_mul_of_nonneg_left (right_edge_exp_integral hXp)
    (show 0 ≤ x * Real.exp (C * Real.log (2 + Real.log X)) by positivity)
  calc
    _ ≤ (x * Real.exp (C * Real.log (2 + Real.log X))) *
        (∫ u : ℝ in (0 : ℝ)..(1 / 4 : ℝ), Real.exp (-u * X / 2)) := hi
    _ ≤ (x * Real.exp (C * Real.log (2 + Real.log X))) * (2 / X) := hm
    _ = _ := by ring

/-- Exact cancellation of the square-root Perron denominator. -/
theorem rightEdgeScalarCost_ratio {x : ℝ} (hx : 0 < x) (X k C : ℝ) :
    rightEdgeScalarCost x X (Real.sqrt x * k) C / Real.sqrt x =
      rightEdgeFactor C X / k := by
  have hd : (Real.sqrt x * k * X) * Real.sqrt x = x * (X * k) := by
    calc
      _ = (Real.sqrt x) ^ 2 * (X * k) := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  unfold rightEdgeScalarCost rightEdgeFactor
  rw [div_div, hd, mul_div_mul_left _ _ hx.ne', div_div]

/-- The integrated scalar cost at T=sqrt(x) is o(sqrt(x)). -/
theorem rightEdgeScalarCost_sqrt_isLittleO {C : ℝ} (hC : 0 ≤ C) :
    (fun x : ℝ => rightEdgeScalarCost x (Real.log x) (Real.sqrt x) C)
      =o[atTop] fun x => Real.sqrt x := by
  apply Asymptotics.isLittleO_of_tendsto'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx hz =>
      False.elim ((Real.sqrt_pos.mpr hx).ne' hz))
  have ht := (rightEdgeFactor_tendsto_zero hC).comp Real.tendsto_log_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change rightEdgeFactor C (Real.log x) = _
  simpa using (rightEdgeScalarCost_ratio hx (Real.log x) 1 C).symm

/-- The same conclusion at the enlarged truncation T=sqrt(x)(log x)^2. -/
theorem rightEdgeScalarCost_sqrt_log_sq_isLittleO {C : ℝ} (hC : 0 ≤ C) :
    (fun x : ℝ => rightEdgeScalarCost x (Real.log x)
      (Real.sqrt x * (Real.log x) ^ 2) C) =o[atTop] fun x => Real.sqrt x := by
  apply Asymptotics.isLittleO_of_tendsto'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx hz =>
      False.elim ((Real.sqrt_pos.mpr hx).ne' hz))
  have ht := ((rightEdgeFactor_tendsto_zero hC).comp Real.tendsto_log_atTop).mul
    ((Real.tendsto_log_atTop.const_div_atTop 1).pow 2)
  have ht' : Tendsto (fun x : ℝ => rightEdgeFactor C (Real.log x) *
      (1 / Real.log x) ^ 2) atTop (nhds 0) := by simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [rightEdgeScalarCost_ratio hx]
  simp [div_eq_mul_inv]

end MertensRH
