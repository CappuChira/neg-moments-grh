import MertensRH.Scales
import MertensRH.ContourGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Upper and matching lower bounds for the two positive costs. -/
namespace MertensRH

noncomputable def optimalA (r X : ℝ) : ℝ :=
  Real.log X / (r + 1) + Real.log (Real.log X)
noncomputable def contourScale (r X : ℝ) : ℝ := X ^ (r / (r + 1)) / Real.log X

lemma contourScale_pos {r X : ℝ} (hX : 1 < X) : 0 < contourScale r X := by
  unfold contourScale
  exact div_pos (Real.rpow_pos_of_pos (by linarith only [hX]) _) (Real.log_pos hX)

lemma contourScale_eq_exp {r X : ℝ} (hX : 1 < X) :
    contourScale r X = Real.exp ((r / (r + 1)) * Real.log X - Real.log (Real.log X)) := by
  unfold contourScale
  rw [Real.rpow_def_of_pos (by linarith only [hX]), Real.exp_sub,
    Real.exp_log (Real.log_pos hX)]
  congr 2; ring

theorem contour_balance_first {r X : ℝ} (hr : 0 < r) (hX : 1 < X) :
    X * Real.exp (-optimalA r X) = contourScale r X := by
  rw [contourScale_eq_exp hX, ← Real.exp_log (by linarith only [hX] : 0 < X),
    ← Real.exp_add]
  congr 1
  unfold optimalA
  rw [Real.log_exp]
  field_simp
  ring

lemma optimalA_bounds {r X : ℝ} (hr : 0 < r) (hX : 1 ≤ Real.log X) :
    0 < optimalA r X ∧ Real.log X / (r + 1) ≤ optimalA r X ∧
      optimalA r X ≤ 2 * Real.log X := by
  have hp : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hX
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hl := Real.log_nonneg hX
  have hlog := Real.log_le_sub_one_of_pos hp
  have hd : Real.log X / (r + 1) ≤ Real.log X := by
    apply (div_le_iff₀ hr1).mpr
    nlinarith only [mul_nonneg hr.le hp.le]
  unfold optimalA
  exact ⟨by positivity, by linarith only [hl], by linarith only [hlog, hd]⟩

theorem contour_balance_upper {r X : ℝ} (hr : 0 < r) (hX1 : 1 < X) (hX : 1 ≤ Real.log X) :
    E r (optimalA r X) ≤ (r + 1) ^ (r + 1) * contourScale r X := by
  obtain ⟨ha, hlow, _⟩ := optimalA_bounds hr hX
  have hXp : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hX
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hl := Real.log_le_log (div_pos hXp hr1) hlow
  rw [Real.log_div hXp.ne' hr1.ne'] at hl
  rw [contourScale_eq_exp hX1, Real.rpow_def_of_pos hr1, ← Real.exp_add]
  unfold E optimalA
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hl hr1.le
  have he : r * (Real.log X / (r + 1)) = r / (r + 1) * Real.log X := by ring
  dsimp only [optimalA] at hm
  nlinarith only [hm, he]

theorem contour_balance_optimal_lower {r X : ℝ} (hr : 0 < r)
    (hX1 : 1 < X) (hX : 1 ≤ Real.log X) :
    (2 : ℝ) ^ (-(r + 1)) * contourScale r X ≤ E r (optimalA r X) := by
  obtain ⟨ha, _, hhigh⟩ := optimalA_bounds hr hX
  have hXp : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hX
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hl := Real.log_le_log ha hhigh
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXp.ne'] at hl
  rw [contourScale_eq_exp hX1, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add]
  unfold E optimalA
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hl hr1.le
  have he : r * (Real.log X / (r + 1)) = r / (r + 1) * Real.log X := by ring
  dsimp only [optimalA] at hm
  nlinarith only [hm, he]

theorem contour_balance_lower {r X a a0 : ℝ} (hr : 0 < r)
    (hX1 : 1 < X) (hX : 1 ≤ Real.log X) (_ha0 : 0 < a0) (_ha : a0 ≤ a)
    (hastar : a0 ≤ optimalA r X) (hthreshold : r + 1 ≤ r * a0) :
    (2 : ℝ) ^ (-(r + 1)) * contourScale r X ≤ X * Real.exp (-a) + E r a := by
  have hXp : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hX
  by_cases hleft : a ≤ optimalA r X
  · have he : contourScale r X ≤ X * Real.exp (-a) := by
      rw [← contour_balance_first hr hX1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hleft))
        (by linarith only [hX1])
    have hc : (2 : ℝ) ^ (-(r + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hr])
    have hm := mul_le_mul_of_nonneg_right hc (contourScale_pos (r := r) hX1).le
    nlinarith only [hm, he, (E_pos r a).le]
  · have hm : E r (optimalA r X) ≤ E r a :=
      E_mono hr (optimalA_bounds hr hX).1 (le_of_not_ge hleft)
        (hthreshold.trans (mul_le_mul_of_nonneg_left hastar hr.le))
    have he := contour_balance_optimal_lower hr hX1 hX
    have hp : 0 ≤ X * Real.exp (-a) := by positivity
    linarith only [he, hm, hp]

end MertensRH
