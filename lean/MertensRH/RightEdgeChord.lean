import MertensRH.ContourBalance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MertensRH.DynamicBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Exact right-edge chord and exponential decay. -/
namespace MertensRH

/-- The chord joins exponents zero and one half. -/
theorem right_edge_chord {X u : ℝ} (hX : 1 ≤ X) (hu : 0 ≤ u)
    (hu4 : u ≤ 1 / 4) :
    X ^ (2 * u) ≤ 1 + 4 * u * (Real.sqrt X - 1) := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have h := (convexOn_rpow_left hXp).2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 / 2 : ℝ))
    (show 0 ≤ 1 - 4 * u by linarith only [hu4])
    (show 0 ≤ 4 * u by positivity)
    (show 1 - 4 * u + 4 * u = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one] at h
  rw [show 4 * u * (1 / 2 : ℝ) = 2 * u by ring, ← Real.sqrt_eq_rpow] at h
  linarith only [h]

/-- The exact numerical budget needed for the whole right segment. -/
theorem right_edge_decay {x X C u : ℝ} (hx : 0 < x) (hX : 1 ≤ X)
    (hlog : Real.log x = X) (hC : 0 ≤ C) (hu : 0 ≤ u) (hu4 : u ≤ 1 / 4)
    (hbudget : 4 * C * (Real.sqrt X - 1) * Real.log (2 + Real.log X) ≤ X / 2) :
    x ^ (1 - u) * Real.exp (C * X ^ (2 * u) * Real.log (2 + Real.log X)) ≤
      x * Real.exp (C * Real.log (2 + Real.log X)) * Real.exp (-u * X / 2) := by
  have hL : 0 ≤ Real.log (2 + Real.log X) :=
    Real.log_nonneg (by linarith only [Real.log_nonneg hX])
  have hch := mul_le_mul_of_nonneg_right (right_edge_chord hX hu hu4)
    (mul_nonneg hC hL)
  have hb := mul_le_mul_of_nonneg_left hbudget hu
  rw [Real.rpow_def_of_pos hx, hlog, ← Real.exp_log hx]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hch, hb, hlog]

/-- For each fixed nonnegative C, the right-edge budget eventually holds. -/
theorem right_edge_budget_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in Filter.atTop,
      4 * C * (Real.sqrt X - 1) * Real.log (2 + Real.log X) ≤ X / 2 := by
  have ht : Filter.Tendsto (fun X : ℝ => 4 * C * (Real.log X / Real.sqrt X))
      Filter.atTop (nhds 0) := by
    have hh := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa only [← Real.sqrt_eq_rpow, mul_zero] using hh.const_mul (4 * C)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_linear_log (by norm_num : (0 : ℝ) < 1 / 2) 1 2,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX hlog hh
  have hinner : 2 + Real.log X ≤ X := by linarith only [hX, hlog]
  have hL : Real.log (2 + Real.log X) ≤ Real.log X :=
    Real.log_le_log (by linarith only [Real.log_nonneg hX]) hinner
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith only [hX])
  have hs1 : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) (by linarith only [hX])).mpr
    (by simpa using hX)
  have hsmall : 4 * C * Real.log X ≤ Real.sqrt X / 2 := by
    have hh' : (4 * C * Real.log X) / Real.sqrt X ≤ 1 / 2 := by
      convert hh.le using 1; ring
    have hm := (div_le_iff₀ hs).mp hh'
    linarith only [hm]
  have hm := mul_le_mul_of_nonneg_right hsmall hs.le
  have hpre : 4 * C * (Real.sqrt X - 1) * Real.log (2 + Real.log X) ≤
      4 * C * Real.sqrt X * Real.log X := by
      have hLp : 0 ≤ Real.log (2 + Real.log X) :=
        Real.log_nonneg (by linarith only [Real.log_nonneg hX])
      gcongr
      linarith only [hs1]
  have hsq := Real.sq_sqrt (show 0 ≤ X by linarith only [hX])
  nlinarith only [hpre, hm, hsq]

end MertensRH
