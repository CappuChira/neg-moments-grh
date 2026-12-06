import MertensRH.MomentParameters
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. An integrable high-tail majorant and absorption of finite prefactors. -/
namespace MertensRH
open MeasureTheory Set

noncomputable def highKernel : ℝ → ℝ :=
  (Ioi 0).indicator (fun V => Real.exp (-Real.sqrt V))
noncomputable def highTailMass : ℝ := ∫ V : ℝ, highKernel V

theorem highKernel_integrable : Integrable highKernel := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  simpa only [Real.rpow_zero, one_mul, Real.sqrt_eq_rpow] using
    (integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))

lemma highKernel_nonneg (V : ℝ) : 0 ≤ highKernel V := by
  exact indicator_nonneg (fun _ _ => (Real.exp_nonneg _)) _
lemma highTailMass_nonneg : 0 ≤ highTailMass :=
  integral_nonneg highKernel_nonneg

theorem layered_integral_bound {f : ℝ → ℝ} {A B M : ℝ}
    (hf : Integrable f) (hM : 0 ≤ M)
    (hdom : ∀ V, f V ≤ (Icc 0 M).indicator (fun _ => A) V + 2 * B * highKernel V) :
    (∫ V : ℝ, f V) ≤ A * M + 2 * B * highTailMass := by
  have hmid : Integrable ((Icc 0 M).indicator (fun _ : ℝ => A)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hhigh := highKernel_integrable.const_mul (2 * B)
  have hm := integral_mono hf (hmid.add hhigh) hdom
  simp only [Pi.add_apply] at hm
  rw [integral_add hmid hhigh, integral_indicator_const _ measurableSet_Icc,
    integral_const_mul, Real.volume_real_Icc_of_le hM] at hm
  simpa only [sub_zero, smul_eq_mul, mul_comm M A, highTailMass] using hm

theorem absorb_layered_cost {r a B K D m : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (ha : 1 ≤ a) (haE : a ≤ E r a)
    (hm : m ≤ Real.exp (r * E r a) + r *
      (B * (2 * a + 1) * Real.exp (D * E r a) * (K * U r a) + 2 * B * highTailMass)) :
    m ≤ Real.exp ((r + D + 6 + r * B * K + 2 * r * B * highTailMass) * E r a) := by
  let e := E r a
  let P := r * B * K
  let Q := 2 * r * B * highTailMass
  let W := r + D + 3 + P + Q
  have he : 1 ≤ e := ha.trans haE
  have hep : 0 ≤ e := zero_le_one.trans he
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; exact mul_nonneg (by positivity) highTailMass_nonneg
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcoeff (v : ℝ) (hv : 0 ≤ v) : v ≤ Real.exp (v * e) := by
    have h0 := Real.add_one_le_exp v
    have h1 := Real.exp_le_exp.mpr (le_mul_of_one_le_right hv he)
    linarith only [h0, h1]
  have haexp : 2 * a + 1 ≤ Real.exp (2 * e) := by
    have h := Real.add_one_le_exp (2 * e)
    change a ≤ e at haE
    linarith only [haE, h]
  have hU : U r a ≤ Real.exp (r * e) := by
    unfold U
    apply Real.exp_le_exp.mpr
    have hlog := mul_nonneg hr.le (Real.log_nonneg ha)
    have hm' := mul_le_mul_of_nonneg_left haE hr.le
    linarith only [hlog, hm']
  have hproduct : P * (2 * a + 1) * U r a * Real.exp (D * e) ≤
      Real.exp ((P + 2 + r + D) * e) := by
    calc
      _ ≤ Real.exp (P * e) * Real.exp (2 * e) * Real.exp (r * e) * Real.exp (D * e) := by
        have h1 := mul_le_mul (hcoeff P hP) haexp
          (by linarith only [ha] : 0 ≤ 2 * a + 1) (Real.exp_nonneg _)
        have h2 := mul_le_mul h1 hU (U_pos r a).le
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hPexp : P * (2 * a + 1) * U r a * Real.exp (D * e) ≤ Real.exp (W * e) := by
    apply hproduct.trans
    apply Real.exp_le_exp.mpr
    dsimp [W]
    nlinarith only [mul_nonneg hQ hep, hep]
  have hQexp : Q ≤ Real.exp (W * e) := by
    apply (hcoeff Q hQ).trans
    apply Real.exp_le_exp.mpr
    dsimp [W]
    have hpos : 0 ≤ r + D + 3 + P := by positivity
    nlinarith only [mul_nonneg hpos hep]
  have hrExp : Real.exp (r * e) ≤ Real.exp (W * e) := by
    apply Real.exp_le_exp.mpr
    dsimp [W]
    have hpos : 0 ≤ D + 3 + P + Q := by positivity
    nlinarith only [mul_nonneg hpos hep]
  have hm' : m ≤ 3 * Real.exp (W * e) := by
    dsimp [P, Q] at hPexp hQexp
    change m ≤ Real.exp (r * e) + r *
      (B * (2 * a + 1) * Real.exp (D * e) * (K * U r a) + 2 * B * highTailMass) at hm
    nlinarith only [hm, hPexp, hQexp, hrExp]
  have hthree : (3 : ℝ) ≤ Real.exp (3 * e) := by
    have hh := Real.add_one_le_exp (3 * e)
    linarith only [hh, he]
  calc
    m ≤ 3 * Real.exp (W * e) := hm'
    _ ≤ Real.exp (3 * e) * Real.exp (W * e) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [W, P, Q, e]; ring

end MertensRH
