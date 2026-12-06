import MertensRH.BlockEnvelopeOptimality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Fixed-b bad scales exist throughout a nonempty final interval. -/
namespace MertensRH
open Filter

theorem successful_bandwidth_lower {a b : ℝ} {J : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hJ : 4 ≤ J) (hupper : (J : ℝ) ≤ 2 * a)
    (hsuccess : 2 ≤ (J : ℝ) - H (Real.exp (-a) * b * J)) :
    a - Real.log a + 2 - Real.log (2 * b) ≤ (J : ℝ) := by
  have hJr : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJp : (0 : ℝ) < J := by linarith only [hJr]
  have hu : 0 < Real.exp (-a) * b * J := by positivity
  have hH : H (Real.exp (-a) * b * J) ≤ (J : ℝ) - 2 := by linarith only [hsuccess]
  have hh : H ((J : ℝ) - 2) ≤ H (H (Real.exp (-a) * b * J)) :=
    H_strictAnti.antitoneOn (H_pos hu) (show 0 < (J : ℝ) - 2 by linarith only [hJr]) hH
  rw [H_involutive hu] at hh
  have hex : Real.exp (2 - (J : ℝ)) < Real.exp (-a) * b * J := by
    have he := exp_neg_lt_H (show 0 < (J : ℝ) - 2 by linarith only [hJr])
    convert he.trans_le hh using 1; congr 1; ring
  have hl := Real.log_lt_log (Real.exp_pos (2 - (J : ℝ))) hex
  rw [Real.log_exp, Real.log_mul (mul_pos (Real.exp_pos _) hb).ne' hJp.ne',
    Real.log_mul (Real.exp_ne_zero _) hb.ne', Real.log_exp] at hl
  have hlogJ := Real.log_le_log hJp hupper
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne'] at hlogJ
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hb.ne']
  linarith only [hl, hlogJ]

noncomputable def badScaleConstant (r b : ℝ) : ℝ :=
  Real.exp (r * (2 - Real.log (2 * b)) - 2)
noncomputable def badScaleV (r b a : ℝ) : ℝ := badScaleConstant r b * U r a
lemma badScaleV_pos (r b a : ℝ) : 0 < badScaleV r b a :=
  mul_pos (Real.exp_pos _) (U_pos _ _)
noncomputable def badScaleJ (r b a : ℝ) (hb : 0 < b) : ℕ :=
  leastJ a (b * badScaleV r b a) (badScaleV r b a)
    (mul_pos hb (badScaleV_pos _ _ _)) (badScaleV_pos _ _ _)

theorem exists_bad_scale_threshold {r b C : ℝ} (hr : 0 < r) (hb : 1 < b)
    (hC : Real.exp 1 ≤ C) :
    ∃ a0 > 0, ∀ a ≥ a0,
      let V := badScaleV r b a
      let J := badScaleJ r b a (by linarith only [hb])
      2 ≤ r * J - Real.log V ∧
        (3 * badScaleConstant r b / 2) * E r a ≤
          r * V - (qBlock V (Real.log V) (J - 1) : ℝ) * (Real.log V - Real.log C) := by
  have hbp : 0 < b := by linarith only [hb]
  let c := badScaleConstant r b
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨a1, _, h1⟩ := exists_dynamic_log_threshold (by norm_num : (0 : ℝ) < 1)
  have hall : ∀ᶠ a : ℝ in atTop,
      1 ≤ a ∧ a1 ≤ a ∧ Real.log (2 * bandwidthConstant 1) ≤ a ∧
      C / c ≤ a ∧ Real.exp 2 / c ≤ a ∧ (r + 2) * Real.log a ≤ r * a := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop a1,
      eventually_ge_atTop (Real.log (2 * bandwidthConstant 1)), eventually_ge_atTop (C / c),
      eventually_ge_atTop (Real.exp 2 / c), eventually_linear_log hr (r + 2) 0]
      with a ha h1a hba hCa hea hlog
    exact ⟨ha, h1a, hba, hCa, hea, by linarith only [hlog]⟩
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hall
  refine ⟨max 1 a0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha
  obtain ⟨ha1, haa1, hba, hCa, hea, hlog⟩ := ha0 a ((le_max_right _ _).trans ha)
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  let V := badScaleV r b a
  have hV : 0 < V := badScaleV_pos _ _ _
  let J := badScaleJ r b a hbp
  have hJ4 : 4 ≤ J := (leastJ_spec a (mul_pos hbp hV) hV).1
  have hJp : 0 < J := by omega
  have hmax : V ≤ 2 * 1 * (b * V) := by nlinarith only [hV, mul_pos hV (by linarith only [hb] : 0 < b - 1)]
  have hJu := h1 a haa1 (b * V) V (mul_pos hbp hV) hV hmax
  have hJ2a : (J : ℝ) ≤ 2 * a := by
    have hl := Real.log_nonneg ha1
    change (J : ℝ) ≤ _ at hJu
    linarith only [hJu, hba, hl]
  have hsuccess : 2 ≤ (J : ℝ) - H (Real.exp (-a) * b * J) := by
    have hs := (leastJ_spec a (mul_pos hbp hV) hV).2
    have he : Real.exp (-a) * (b * V) * J / V = Real.exp (-a) * b * J := by field_simp
    change 2 ≤ (J : ℝ) - H (Real.exp (-a) * (b * V) * J / V) at hs
    rwa [he] at hs
  have hJlower := successful_bandwidth_lower hap hbp hJ4 hJ2a hsuccess
  have hlogV : Real.log V = r * (2 - Real.log (2 * b)) - 2 + r * a - r * Real.log a := by
    rw [show V = c * U r a from rfl, Real.log_mul hc.ne' (U_pos r a).ne', log_U]
    dsimp [c, badScaleConstant]
    rw [Real.log_exp]
    ring
  have hgap : 2 ≤ r * J - Real.log V := by
    rw [hlogV]
    have hm := mul_le_mul_of_nonneg_left hJlower hr.le
    nlinarith only [hm]
  have haE : a ≤ E r a := calc
    a = Real.exp (Real.log a) := (Real.exp_log hap).symm
    _ ≤ E r a := Real.exp_le_exp.mpr (by linarith only [hlog])
  have haU : a ≤ U r a := by
    have he : U r a = a * E r a := by rw [E_eq_U_div hap]; field_simp
    rw [he]
    have he1 : 1 ≤ E r a := ha1.trans haE
    nlinarith only [mul_le_mul_of_nonneg_left he1 hap.le]
  have hVC : C ≤ V := by
    have ht := (div_le_iff₀ hc).mp hCa
    have hu := mul_le_mul_of_nonneg_left haU hc.le
    change C ≤ c * U r a
    nlinarith only [ht, hu]
  have hVe : Real.exp 2 ≤ V := by
    have ht := (div_le_iff₀ hc).mp hea
    have hu := mul_le_mul_of_nonneg_left haU hc.le
    change Real.exp 2 ≤ c * U r a
    nlinarith only [ht, hu]
  have hs2 : 2 ≤ Real.log V := by
    have ht := Real.log_le_log (Real.exp_pos 2) hVe
    simpa only [Real.log_exp] using ht
  have hCp : 0 < C := (Real.exp_pos 1).trans_le hC
  have hlogC : 1 ≤ Real.log C := by
    have ht := Real.log_le_log (Real.exp_pos 1) hC
    simpa only [Real.log_exp] using ht
  have hlast := last_block_envelope (r := r) hV.le (by linarith only [hs2]) hJp
    (Real.log_le_log hCp hVC)
  have hopt := bad_scale_lower (r := r) (s := Real.log V) hap hc (by norm_num : (0 : ℝ) < 2)
    hJp (show V = c * U r a from rfl) hJ2a hgap hlogC
  exact ⟨hgap, hopt.trans hlast⟩

end MertensRH
