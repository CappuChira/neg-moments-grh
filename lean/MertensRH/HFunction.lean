import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Exact elementary properties of the bandwidth involution. -/
namespace MertensRH

noncomputable def H (b : ℝ) : ℝ := -Real.log (1 - Real.exp (-b))

lemma exp_neg_mem {b : ℝ} (hb : 0 < b) :
    0 < Real.exp (-b) ∧ Real.exp (-b) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)⟩

theorem H_pos {b : ℝ} (hb : 0 < b) : 0 < H b := by
  obtain ⟨hu, hu1⟩ := exp_neg_mem hb
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

theorem H_strictAnti : StrictAntiOn H (Set.Ioi 0) := by
  intro b hb c hc hbc
  unfold H
  have hb0 := (exp_neg_mem hb).2
  have hc0 := (exp_neg_mem hc).2
  have he : Real.exp (-c) < Real.exp (-b) := Real.exp_lt_exp.mpr (neg_lt_neg hbc)
  have hl := Real.log_lt_log (by linarith : 0 < 1 - Real.exp (-b))
    (by linarith : 1 - Real.exp (-b) < 1 - Real.exp (-c))
  linarith only [hl]

lemma exp_neg_H {b : ℝ} (hb : 0 < b) :
    Real.exp (-H b) = 1 - Real.exp (-b) := by
  unfold H
  rw [neg_neg, Real.exp_log (sub_pos.mpr (exp_neg_mem hb).2)]

theorem H_involutive {b : ℝ} (hb : 0 < b) : H (H b) = b := by
  unfold H
  rw [show - -Real.log (1 - Real.exp (-b)) = -H b from rfl, exp_neg_H hb]
  simp only [sub_sub_cancel, Real.log_exp, neg_neg]

theorem H_le_exp_div {b : ℝ} (hb : 0 < b) :
    H b ≤ Real.exp (-b) / (1 - Real.exp (-b)) := by
  have hp : 0 < 1 - Real.exp (-b) := sub_pos.mpr (exp_neg_mem hb).2
  have h := Real.one_sub_inv_le_log_of_pos hp
  unfold H
  have heq : (1 - Real.exp (-b))⁻¹ - 1 =
      Real.exp (-b) / (1 - Real.exp (-b)) := by field_simp; ring
  linarith only [h, heq]

theorem exp_neg_lt_H {b : ℝ} (hb : 0 < b) : Real.exp (-b) < H b := by
  obtain ⟨hu, hu1⟩ := exp_neg_mem hb
  have h := Real.log_lt_sub_one_of_pos
    (by linarith : 0 < 1 - Real.exp (-b)) (by linarith : 1 - Real.exp (-b) ≠ 1)
  unfold H
  linarith only [h]

theorem H_four_lt : H 4 < (0.02 : ℝ) := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 9
  norm_num [Finset.sum_range_succ] at hs
  have he : 51 < Real.exp 4 := by linarith only [hs]
  have hp : 0 < Real.exp 4 - 1 := by linarith only [he]
  have hq : Real.exp (-4) / (1 - Real.exp (-4)) = 1 / (Real.exp 4 - 1) := by
    rw [Real.exp_neg]; field_simp
  calc
    H 4 ≤ Real.exp (-4) / (1 - Real.exp (-4)) := H_le_exp_div (by norm_num)
    _ = 1 / (Real.exp 4 - 1) := hq
    _ < 0.02 := (div_lt_iff₀ hp).mpr (by linarith only [he])

theorem four_sub_H_four : (3.98 : ℝ) < 4 - H 4 := by
  linarith only [H_four_lt]

end MertensRH
