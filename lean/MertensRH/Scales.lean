import MertensRH.DynamicBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Positive scales, with exact logarithmic normalization. -/
namespace MertensRH

noncomputable def U (r a : ℝ) : ℝ := Real.exp (r * a - r * Real.log a)
noncomputable def E (r a : ℝ) : ℝ := Real.exp (r * a - (r + 1) * Real.log a)

lemma E_pos (r a : ℝ) : 0 < E r a := Real.exp_pos _
lemma U_pos (r a : ℝ) : 0 < U r a := Real.exp_pos _

theorem E_eq_U_div {r a : ℝ} (ha : 0 < a) : E r a = U r a / a := by
  unfold E U
  rw [← Real.exp_log ha, ← Real.exp_sub]
  congr 1
  rw [Real.log_exp]
  ring

theorem U_eq_exp_div_rpow {r a : ℝ} (ha : 0 < a) :
    U r a = Real.exp (r * a) / a ^ r := by
  unfold U
  rw [Real.rpow_def_of_pos ha, ← Real.exp_sub]
  congr 1; ring

theorem E_eq_exp_div_rpow {r a : ℝ} (ha : 0 < a) :
    E r a = Real.exp (r * a) / a ^ (r + 1) := by
  unfold E
  rw [Real.rpow_def_of_pos ha, ← Real.exp_sub]
  congr 1; ring

theorem log_E (r a : ℝ) : Real.log (E r a) = r * a - (r + 1) * Real.log a :=
  Real.log_exp _

theorem log_U (r a : ℝ) : Real.log (U r a) = r * a - r * Real.log a :=
  Real.log_exp _

theorem E_mono {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hthreshold : r + 1 ≤ r * a) : E r a ≤ E r b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hl
  have hmul := mul_le_mul_of_nonneg_left hl (by linarith only [hr] : 0 ≤ r + 1)
  have hcoef : (r + 1) / a ≤ r := (div_le_iff₀ ha).mpr hthreshold
  have hm := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hab)
  have hid : (r + 1) * (b / a - 1) = ((r + 1) / a) * (b - a) := by field_simp
  rw [hid] at hmul
  unfold E
  apply Real.exp_le_exp.mpr
  nlinarith only [hm, hmul]

end MertensRH
