import MertensRH.ContourGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000

/-! Author: Anon. A pointwise truncation bound that retains the exponential saving. -/
namespace MertensRH
open Filter

noncomputable def hankelExponent : ℝ := 1 / 2 + (1 / 2) * Real.log (2 / 3 : ℝ)

theorem hankel_pointwise {X u : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hu1 : u ≤ 1 / 2) :
    Real.exp X * Real.exp (-X * u) *
      (4 * u / 3) ^ ((Nat.floor (X / 2) + 1 : ℕ) : ℝ) ≤ Real.exp (hankelExponent * X) := by
  have hbase : 0 < 4 * u / 3 := by positivity
  have hbase1 : 4 * u / 3 ≤ 1 := by linarith only [hu1]
  have hn : X / 2 ≤ ((Nat.floor (X / 2) + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (X / 2)).le
  have hpow : (4 * u / 3) ^ ((Nat.floor (X / 2) + 1 : ℕ) : ℝ) ≤
      (4 * u / 3) ^ (X / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hn
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * u)
  have hid : Real.log (4 * u / 3) = Real.log (2 * u) + Real.log (2 / 3 : ℝ) := by
    rw [← Real.log_mul (by positivity : (2 * u : ℝ) ≠ 0) (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    congr 1; ring
  calc
    _ ≤ Real.exp X * Real.exp (-X * u) * (4 * u / 3) ^ (X / 2) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.exp (X - X * u + Real.log (4 * u / 3) * (X / 2)) := by
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    _ ≤ Real.exp (hankelExponent * X) := by
      apply Real.exp_le_exp.mpr
      rw [hid]
      unfold hankelExponent
      have hm := mul_le_mul_of_nonneg_right hlog (div_nonneg hX (by norm_num : (0 : ℝ) ≤ 2))
      nlinarith only [hm]

theorem hankel_majorant_littleO :
    (fun X : ℝ => Real.exp (hankelExponent * X)) =o[atTop]
      (fun X => Real.exp (X / 2)) := by
  rw [Real.isLittleO_exp_comp_exp_comp]
  have hc : 0 < (1 / 2 : ℝ) - hankelExponent := by
    unfold hankelExponent
    linarith only [hankel_exponent_lt]
  have ht : Tendsto (fun X : ℝ => ((1 / 2 : ℝ) - hankelExponent) * X) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  convert ht using 1; ext X; ring

end MertensRH
