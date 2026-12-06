import MertensRH.DynamicBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Arithmetic compliance of the simultaneous rare-set envelope. -/
namespace MertensRH

/-- Every successful integer bandwidth satisfies the exact logarithmic lower bound. -/
theorem blockCriterion_log_lower {a y V : ℝ} {J : ℕ}
    (hy : 0 < y) (hV : 0 < V) (hJ : blockCriterion a y V J) :
    a + Real.log V - Real.log y + 2 ≤ (J : ℝ) + Real.log J := by
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ.1
  have hJp : (0 : ℝ) < J := by linarith only [hJ4]
  have hz : 0 < Real.exp (-a) * y * J / V := by positivity
  have hh : H ((J : ℝ) - 2) ≤ H (H (Real.exp (-a) * y * J / V)) :=
    H_strictAnti.antitoneOn (H_pos hz)
    (show 0 < (J : ℝ) - 2 by linarith only [hJ4])
    (show H (Real.exp (-a) * y * J / V) ≤ (J : ℝ) - 2 by
      linarith only [hJ.2])
  rw [H_involutive hz] at hh
  have he := (exp_neg_lt_H (show 0 < (J : ℝ) - 2 by linarith only [hJ4])).le.trans hh
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_div (by positivity) hV.ne',
    Real.log_mul (by positivity) hJp.ne',
    Real.log_mul (Real.exp_ne_zero _) hy.ne', Real.log_exp] at hl
  linarith only [hl]

private lemma log_two_le_one : Real.log 2 ≤ (1 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith only [h]

private lemma log_sixteen_le_four : Real.log 16 ≤ (4 : ℝ) := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [log_two_le_one]

private lemma envelope_bandwidth_half {A W a y V : ℝ} {J : ℕ}
    (hA : 2 ≤ A) (hW : 0 < W) (hy : 0 < y) (hV : 0 < V)
    (hscale : 3 * Real.log A + 8 ≤ A / 2)
    (ha : A - Real.log A ≤ a) (hymax : y ≤ 16 * W)
    (hVmin : W / A ≤ V) (hJ : blockCriterion a y V J) : A / 2 ≤ J := by
  have hAp : 0 < A := by linarith only [hA]
  have hlogV := Real.log_le_log (div_pos hW hAp) hVmin
  rw [Real.log_div hW.ne' hAp.ne'] at hlogV
  have hlogy := Real.log_le_log hy hymax
  rw [Real.log_mul (by norm_num) hW.ne'] at hlogy
  have hl := blockCriterion_log_lower hy hV hJ
  have hJp : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hJ.1)
  by_contra! hn
  have hlogJ := Real.log_le_log hJp (show (J : ℝ) ≤ A by linarith only [hn, hA])
  linarith only [hl, hlogV, hlogy, log_sixteen_le_four, hlogJ, hn, ha, hscale]

private lemma envelope_bandwidth_large {A W a y V u : ℝ} {J : ℕ}
    (hW : 0 < W) (hy : 0 < y) (hV : 0 < V) (hu : 0 ≤ u)
    (hlogA : 0 ≤ Real.log A) (hlogW : Real.log W = A - Real.log A - 16)
    (ha : A - u ≤ a) (hymax : y ≤ 16 * W) (hVmin : W / 2 ≤ V)
    (hJ : blockCriterion a y V J) : Real.log W + 8 - u ≤ J := by
  have hlogV := Real.log_le_log (by positivity : 0 < W / 2) hVmin
  rw [Real.log_div hW.ne' (by norm_num)] at hlogV
  have hlogy := Real.log_le_log hy hymax
  rw [Real.log_mul (by norm_num) hW.ne'] at hlogy
  have hl := blockCriterion_log_lower hy hV hJ
  have hJp : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hJ.1)
  by_contra! hn
  have hJA : (J : ℝ) ≤ A := by linarith only [hn, hlogW, hu, hlogA]
  have hlogJ := Real.log_le_log hJp hJA
  linarith only [hl, hlogV, hlogy, log_two_le_one, log_sixteen_le_four,
    hlogJ, hn, hlogW, ha]

/-- A finite, explicit parameter criterion for all shifts and all positive thresholds.
The only input about the integer bandwidth is its proved success criterion. -/
theorem curved_envelope_arithmetic {A W F a y V : ℝ} {J : ℕ}
    (hA : 2 ≤ A) (hscale : 3 * Real.log A + 8 ≤ A / 2)
    (hW : 0 < W) (hF : 20 * (W / A) ≤ F)
    (hlogW : Real.log W = A - Real.log A - 16)
    (hy : 0 < y) (hymax : y ≤ 16 * W) (hV : 0 < V)
    (hVmax : V ≤ max 0 (W + W / A - F * Real.exp (A - a)))
    (hJ : blockCriterion a y V J) : V * Real.log V / J ≤ W := by
  have hAp : 0 < A := by linarith only [hA]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [hA])
  have hD : 0 < W / A := div_pos hW hAp
  have hDA : W / A * A = W := div_mul_cancel₀ W hAp.ne'
  have hDhalf : W / A ≤ W / 2 := div_le_div_of_nonneg_left hW.le (by norm_num) hA
  have hDleW : W / A ≤ W := by linarith only [hDhalf, hW]
  have hFp : 0 < F := lt_of_lt_of_le (by positivity : 0 < 20 * (W / A)) hF
  have hthr : V ≤ W + W / A - F * Real.exp (A - a) := by
    exact (le_max_iff.mp hVmax).resolve_left (not_le_of_gt hV)
  have hVupper : V ≤ W + W / A := by
    linarith only [hthr, mul_pos hFp (Real.exp_pos (A - a))]
  have hlogV : Real.log V ≤ Real.log W + 1 / A := by
    have hl := Real.log_le_log hV hVupper
    have heq : W + W / A = W * (1 + 1 / A) := by ring
    rw [heq, Real.log_mul hW.ne' (by positivity)] at hl
    have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / A)
    linarith only [hl, hb]
  have hlogVA : Real.log V ≤ A := by
    have hinv : 1 / A ≤ 1 := (div_le_one hAp).mpr (by linarith only [hA])
    linarith only [hlogV, hlogW, hlogA, hinv]
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ.1
  have hJp : (0 : ℝ) < J := by linarith only [hJ4]
  apply (div_le_iff₀ hJp).mpr
  by_cases hsmall : V ≤ W / A
  · calc
      V * Real.log V ≤ V * A := mul_le_mul_of_nonneg_left hlogVA hV.le
      _ ≤ W := by nlinarith only [mul_le_mul_of_nonneg_right hsmall hAp.le, hDA]
      _ ≤ W * J := by nlinarith only [hW, hJ4]
  have ha : A - Real.log A ≤ a := by
    have hmul := mul_le_mul_of_nonneg_right hF (Real.exp_nonneg (A - a))
    have he : Real.exp (A - a) ≤ A := by
      by_contra! hn
      have hh := mul_lt_mul_of_pos_left hn hD
      rw [hDA] at hh
      linarith only [hmul, hthr, hV, hDleW, hh, hW]
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    linarith only [hl]
  have hhalf := envelope_bandwidth_half hA hW hy hV hscale ha hymax
    (le_of_not_ge hsmall) hJ
  by_cases hmiddle : V ≤ W / 2
  · calc
      V * Real.log V ≤ V * A := mul_le_mul_of_nonneg_left hlogVA hV.le
      _ ≤ W * (A / 2) := by nlinarith only [mul_le_mul_of_nonneg_right hmiddle hAp.le]
      _ ≤ W * J := mul_le_mul_of_nonneg_left hhalf hW.le
  have hlarge : W / 2 ≤ V := le_of_not_ge hmiddle
  by_cases haA : A ≤ a
  · have hlargeJ := envelope_bandwidth_large hW hy hV (le_refl (0 : ℝ))
      hlogA hlogW (by simpa using haA) hymax hlarge hJ
    have hprod : (W + W / A) * (Real.log W + 1 / A) ≤ W * (Real.log W + 2) := by
      have hinv : 0 < 1 / A := by positivity
      have hinvle : 1 / A ≤ 1 := (div_le_one hAp).mpr (by linarith only [hA])
      have hs : Real.log W ≤ A - 16 := by linarith only [hlogW, hlogA]
      have hh := mul_le_mul_of_nonneg_right hs (div_nonneg hW.le hAp.le)
      have heq : W / A * (1 / A) ≤ W / A := mul_le_of_le_one_right hD.le hinvle
      rw [sub_mul, mul_comm A (W / A), hDA] at hh
      nlinarith only [hh, heq, hW, hD]
    have hspos : 0 ≤ Real.log W + 1 / A := by
      have hs : 0 ≤ A - Real.log A - 16 := by linarith only [hscale, hlogA, hA]
      rw [hlogW]
      positivity
    calc
      V * Real.log V ≤ V * (Real.log W + 1 / A) := mul_le_mul_of_nonneg_left hlogV hV.le
      _ ≤ (W + W / A) * (Real.log W + 1 / A) := mul_le_mul_of_nonneg_right hVupper hspos
      _ ≤ W * (Real.log W + 2) := hprod
      _ ≤ W * J := by nlinarith only [hlargeJ, hW]
  · have hu : 0 ≤ A - a := by linarith only [haA]
    have hlargeJ := envelope_bandwidth_large hW hy hV hu hlogA hlogW
      (by linarith) hymax hlarge hJ
    have hinv : 1 / A ≤ 1 := (div_le_one hAp).mpr (by linarith only [hA])
    have hgap : Real.log V ≤ (J : ℝ) + (A - a + 1) := by
      linarith only [hlogV, hlargeJ, hinv]
    have hratio : V ≤ 3 * (W / A) * J := by
      have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 3 * (W / A))
      nlinarith only [hm, hDA, hVupper, hDhalf]
    have he := Real.add_one_le_exp (A - a)
    have hcost : V + 3 * (W / A) * (A - a + 1) ≤ W := by
      have hm := mul_le_mul_of_nonneg_right hF (Real.exp_nonneg (A - a))
      have he' := mul_le_mul_of_nonneg_left he hD.le
      nlinarith only [hm, he', hthr, hD, hu]
    calc
      V * Real.log V ≤ V * J + V * (A - a + 1) := by
        nlinarith only [mul_le_mul_of_nonneg_left hgap hV.le]
      _ ≤ V * J + (3 * (W / A) * J) * (A - a + 1) := by gcongr
      _ = (V + 3 * (W / A) * (A - a + 1)) * J := by ring
      _ ≤ W * J := mul_le_mul_of_nonneg_right hcost hJp.le

end MertensRH
