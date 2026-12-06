import MertensRH.DynamicBlocks
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Common rare set and arbitrary-curve lower bounds.
The real integral requires integrability; the extended integral does not. -/
namespace MertensRH
open MeasureTheory Set

noncomputable def Y_model (S : Set ℝ) (W0 Dstar F A a t : ℝ) : ℝ :=
  by
    classical
    exact if t ∈ S then max 0 (W0 + Dstar - F * Real.exp (A - a)) else 0

noncomputable def rareA (X : ℝ) : ℝ := Real.log X / 2 + Real.log (Real.log X)
noncomputable def rareF (X : ℝ) : ℝ := X * Real.exp (-rareA X)
noncomputable def rareW (X : ℝ) : ℝ := Real.exp (-16) * Real.exp (rareA X) / rareA X
noncomputable def rareD (X : ℝ) : ℝ := rareW X / rareA X

/-- No regularity or advance independence of the selected shift is needed. -/
theorem curved_model_pointwise {S : Set ℝ} {X W D A t : ℝ}
    (ht : t ∈ S) (a : ℝ → ℝ) :
    W + D ≤ X * Real.exp (-a t) +
      Y_model S W D (X * Real.exp (-A)) A (a t) t := by
  have he : (X * Real.exp (-A)) * Real.exp (A - a t) = X * Real.exp (-a t) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Y_model, ite_eq_left ht, he]
  linarith only [le_max_right 0 (W + D - X * Real.exp (-a t))]

theorem Y_model_nonneg (S : Set ℝ) (W D F A a t : ℝ) :
    0 ≤ Y_model S W D F A a t := by
  unfold Y_model
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The unnormalized extended integral version remains valid if the integral is infinite. -/
theorem curved_model_lintegral {S : Set ℝ} {X W D A T : ℝ}
    (hS : S ⊆ Icc T (2 * T)) (hmeas : MeasurableSet S) (a : ℝ → ℝ) :
    ENNReal.ofReal (Real.exp (W + D)) * volume S ≤
      ∫⁻ t in Icc T (2 * T), ENNReal.ofReal (Real.exp
        (X * Real.exp (-a t) + Y_model S W D (X * Real.exp (-A)) A (a t) t)) := by
  calc
    _ = ∫⁻ _t in S, ENNReal.ofReal (Real.exp (W + D)) := by simp
    _ ≤ ∫⁻ t in S, ENNReal.ofReal (Real.exp
        (X * Real.exp (-a t) + Y_model S W D (X * Real.exp (-A)) A (a t) t)) := by
      apply setLIntegral_mono' hmeas
      exact fun t ht => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (curved_model_pointwise ht a))
    _ ≤ _ := lintegral_mono_set hS

/-- Z12-3b with the indispensable Bochner integrability hypothesis made explicit. -/
theorem curved_model_integral {S : Set ℝ} {X W D A T : ℝ}
    (hT : 0 < T) (hS : MeasurableSet S) (hSI : S ⊆ Icc T (2 * T))
    (hvol : volume S = ENNReal.ofReal (T * Real.exp (-W) / 4))
    (a : ℝ → ℝ)
    (hint : IntegrableOn (fun t => Real.exp (X * Real.exp (-a t) +
      Y_model S W D (X * Real.exp (-A)) A (a t) t)) (Icc T (2 * T))) :
    (1 / 4 : ℝ) * Real.exp D ≤ (1 / T) *
      (∫ t in Icc T (2 * T), Real.exp (X * Real.exp (-a t) +
        Y_model S W D (X * Real.exp (-A)) A (a t) t)) := by
  have hv : volume S ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hl := setIntegral_ge_of_const_le_real hS hv
    (fun t ht => Real.exp_le_exp.mpr (curved_model_pointwise ht a))
    (hint.mono_set hSI)
  have hu := setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall hSI)
  have hreal : volume.real S = T * Real.exp (-W) / 4 := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal] at hl
  have he : Real.exp (W + D) * (T * Real.exp (-W) / 4) =
      T * ((1 / 4 : ℝ) * Real.exp D) := by
    rw [Real.exp_add, Real.exp_neg]
    field_simp
  rw [he] at hl
  have hh := hl.trans hu
  have hm := mul_le_mul_of_nonneg_left hh (inv_pos.mpr hT).le
  simpa only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, one_div] using hm

end MertensRH
