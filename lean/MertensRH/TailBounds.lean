import MertensRH.BlockDeficit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Finite union bound from the exact block exponents. -/
namespace MertensRH
open Finset

noncomputable def fejerEnvelope (r B V s C : ℝ) (J : ℕ) : ℝ :=
  B * Real.exp (-2 * V) + ∑ j ∈ Ico 1 J,
    B * Real.exp (r * V - (qBlock V s j : ℝ) * blockLog s C J j)

lemma fejerEnvelope_nonneg {r B V s C : ℝ} {J : ℕ} (hB : 0 ≤ B) :
    0 ≤ fejerEnvelope r B V s C J := by
  exact add_nonneg (mul_nonneg hB (Real.exp_nonneg _))
    (sum_nonneg (fun _ _ => mul_nonneg hB (Real.exp_nonneg _)))

theorem fejer_envelope_le {r B V s C M : ℝ} {J : ℕ} (hB : 0 ≤ B)
    (hfirst : -2 * V ≤ M)
    (hblocks : ∀ j ∈ Ico 1 J, r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ M) :
    fejerEnvelope r B V s C J ≤ B * ((J : ℝ) + 1) * Real.exp M := by
  have h0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfirst) hB
  have h1 := sum_le_sum (s := Ico 1 J) (fun j hj =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hblocks j hj)) hB)
  have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast (show (Ico 1 J).card ≤ J by simp)
  simp only [sum_const, nsmul_eq_mul] at h1
  have hm := mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (Real.exp_nonneg M))
  unfold fejerEnvelope
  nlinarith only [h0, h1, hm]

theorem high_fejer_envelope {r B V s C : ℝ} {J : ℕ} (hB : 0 ≤ B)
    (hV : 1 ≤ V) (hJ : 0 < J) (hJsqrt : (J : ℝ) ≤ Real.sqrt V)
    (hblocks : ∀ j ∈ Ico 1 J,
      8 * (V / J) ≤ (qBlock V s j : ℝ) * blockLog s C J j - r * V) :
    fejerEnvelope r B V s C J ≤ 2 * B * Real.exp (-Real.sqrt V) := by
  have hVp : 0 ≤ V := le_trans zero_le_one hV
  have hroot := Real.sqrt_nonneg V
  have hsquare := Real.sq_sqrt hVp
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hratio : Real.sqrt V ≤ V / J := by
    apply (le_div_iff₀ hJr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hJsqrt hroot, hsquare]
  have hfirst : Real.exp (-2 * V) ≤ Real.exp (-Real.sqrt V) := by
    apply Real.exp_le_exp.mpr
    have hrootle : Real.sqrt V ≤ V := by
      nlinarith only [sq_nonneg (Real.sqrt V - 1), hsquare, hV]
    linarith only [hrootle, hV]
  have hexp : (J : ℝ) ≤ Real.exp (Real.sqrt V) := by
    have ht := Real.add_one_le_exp (Real.sqrt V)
    linarith only [hJsqrt, ht]
  have hb : ∑ j ∈ Ico 1 J, B * Real.exp (r * V - (qBlock V s j : ℝ) * blockLog s C J j) ≤
      (J : ℝ) * B * Real.exp (-8 * Real.sqrt V) := by
    have ht := sum_le_sum (s := Ico 1 J) fun j hj => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hblocks j hj, hratio] :
        r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ -8 * Real.sqrt V)) hB
    have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (show (Ico 1 J).card ≤ J by simp)
    simp only [sum_const, nsmul_eq_mul] at ht
    have hm := mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (Real.exp_nonneg (-8 * Real.sqrt V)))
    nlinarith only [ht, hm]
  have hprod : (J : ℝ) * Real.exp (-8 * Real.sqrt V) ≤ Real.exp (-Real.sqrt V) := by
    calc
      _ ≤ Real.exp (Real.sqrt V) * Real.exp (-8 * Real.sqrt V) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = Real.exp (-7 * Real.sqrt V) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hroot])
  have hb' := mul_le_mul_of_nonneg_left hprod hB
  have hf := mul_le_mul_of_nonneg_left hfirst hB
  unfold fejerEnvelope
  nlinarith only [hb, hb', hf]

end MertensRH
