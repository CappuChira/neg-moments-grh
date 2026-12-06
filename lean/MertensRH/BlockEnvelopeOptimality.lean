import MertensRH.BlockDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. A lower bound on the Markov envelope, not on tail probability. -/
namespace MertensRH

theorem last_qBlock_le {V s : ℝ} {J : ℕ} (hV : 0 ≤ V) (hs : 1 < s)
    (hJ : 0 < J) : (qBlock V s (J - 1) : ℝ) ≤ V / J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj : (J - 1 : ℕ) + 1 = J := by omega
  have he : ((J - 1 : ℕ) : ℝ) + 1 = J := by exact_mod_cast hj
  unfold qBlock
  rw [he]
  have hf : 0 ≤ 1 - 1 / s := by
    have ht := (div_le_one (by linarith only [hs] : 0 < s)).mpr hs.le
    linarith only [ht]
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hf hV) hJr.le)
  have hsmall : (1 - 1 / s) * V / J ≤ V / J := by
    have hp : 0 ≤ 1 / s := by positivity
    have ht := mul_nonneg hp hV
    apply (div_le_div_iff_of_pos_right hJr).mpr
    nlinarith only [ht]
  exact hfloor.trans hsmall

theorem last_block_envelope {r V s C : ℝ} {J : ℕ} (hV : 0 ≤ V) (hs : 1 < s)
    (hJ : 0 < J) (hlog : Real.log C ≤ s) :
    (V / J) * (r * J - s + Real.log C) ≤
      r * V - (qBlock V s (J - 1) : ℝ) * (s - Real.log C) := by
  have ht := mul_le_mul_of_nonneg_right (last_qBlock_le hV hs hJ) (sub_nonneg.mpr hlog)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have he : (V / J) * (r * J) = r * V := by field_simp
  linear_combination ht + he

theorem bad_scale_lower {r a c K V s C : ℝ} {J : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) (hJ : 0 < J)
    (hV : V = c * U r a) (hJupper : (J : ℝ) ≤ K * a)
    (hgap : 2 ≤ r * J - s) (hC : 1 ≤ Real.log C) :
    (3 * c / K) * E r a ≤ (V / J) * (r * J - s + Real.log C) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hVp : 0 < V := by rw [hV]; exact mul_pos hc (U_pos r a)
  have hmargin : 3 ≤ r * J - s + Real.log C := by linarith only [hgap, hC]
  have hm := mul_le_mul_of_nonneg_left hmargin (div_nonneg hVp.le hJr.le)
  have hratio : V / (K * a) ≤ V / J :=
    div_le_div_of_nonneg_left hVp.le hJr hJupper
  have hm2 := mul_le_mul_of_nonneg_right hratio (by norm_num : (0 : ℝ) ≤ 3)
  rw [E_eq_U_div ha, hV] at *
  calc
    _ = (c * U r a / (K * a)) * 3 := by field_simp
    _ ≤ _ := hm2.trans hm

end MertensRH
