import MertensRH.LayeredIntegration
import MertensRH.MomentPointwise

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The analytic boundary is the Fejer tail estimate and layer representation. -/
namespace MertensRH
open MeasureTheory Set

noncomputable def negativeMoment (ζ : ℂ → ℂ) (r a T : ℝ) : ℝ :=
  (∫ t : ℝ in Icc T (2 * T),
    ‖ζ ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-r)) / T

noncomputable def weightedProbability (ζ : ℂ → ℂ) (r a T V : ℝ) : ℝ :=
  if E r a ≤ V then Real.exp (r * V) / T *
    (volume {t : ℝ | t ∈ Icc T (2 * T) ∧
      V < -Real.log ‖ζ ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I)‖}).toReal
  else 0

/-- Quantified analytic inputs. No moment conclusion is a field of this structure.
`weightedTail` represents e^(rV) Pr(Y>V), cut off below E. The explicit-formula
and Fejer arguments are exposed at precisely their weighted version of (3). -/
structure SingleLineMomentInputs (r : ℝ) where
  constants : MomentConstants r
  zeta : ℂ → ℂ
  zero_free : ∀ a ≥ goodThreshold constants, ∀ t : ℝ,
    zeta ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I) ≠ 0
  weightedTail : ℝ → ℝ → ℝ → ℝ
  identification : ∀ a T V, weightedTail a T V = weightedProbability zeta r a T V
  integrable : ∀ a ≥ goodThreshold constants, ∀ T ≥ 10, E r a ≤ Real.log T →
    Integrable (weightedTail a T)
  nonneg : ∀ a T V, 0 ≤ weightedTail a T V
  cutoff : ∀ a ≥ goodThreshold constants, ∀ T ≥ 10, E r a ≤ Real.log T →
    ∀ V, V < E r a ∨ constants.C0 * Real.log T < V → weightedTail a T V = 0
  fejer : ∀ a ≥ goodThreshold constants, ∀ T : ℝ, ∀ hT : 10 ≤ T, E r a ≤ Real.log T →
    ∀ V : ℝ, ∀ hV : 0 < V, E r a ≤ V → V ≤ constants.C0 * Real.log T →
    weightedTail a T V ≤ fejerEnvelope r constants.B V (Real.log V) constants.C
      (leastJ a (Real.log T) V (Real.log_pos (by linarith only [hT])) hV)
  layered : ∀ a ≥ goodThreshold constants, ∀ T ≥ 10, E r a ≤ Real.log T →
    negativeMoment zeta r a T ≤ Real.exp (r * E r a) + r * (∫ V : ℝ, weightedTail a T V)

noncomputable def momentConstant {r : ℝ} (c : MomentConstants r) : ℝ :=
  r + middleD c + 6 + r * c.B * middleK c + 2 * r * c.B * highTailMass

lemma momentConstant_nonneg {r : ℝ} (c : MomentConstants r) : 0 ≤ momentConstant c := by
  have hr := c.r_pos
  have hB := c.B_pos
  have hD := middleD_nonneg c
  have hK : 0 ≤ middleK c := (Real.exp_nonneg _)
  have hH := highTailMass_nonneg
  unfold momentConstant
  positivity

theorem z11_single_line_negative_moment {r a T : ℝ} (h : SingleLineMomentInputs r)
    (ha : goodThreshold h.constants ≤ a) (hT : 10 ≤ T) (hy : E r a ≤ Real.log T) :
    negativeMoment h.zeta r a T ≤ Real.exp (momentConstant h.constants * E r a) := by
  let c := h.constants
  have hp := goodThreshold_spec c ha
  have hB := c.B_pos
  have ha0 : 0 ≤ a := zero_le_one.trans hp.one_le
  have hA : 0 ≤ c.B * (2 * a + 1) * Real.exp (middleD c * E r a) := by positivity
  have hM : 0 ≤ middleK c * U r a := mul_nonneg (Real.exp_nonneg _) (U_pos r a).le
  have hdom (V : ℝ) : h.weightedTail a T V ≤
      (Icc 0 (middleK c * U r a)).indicator
        (fun _ => c.B * (2 * a + 1) * Real.exp (middleD c * E r a)) V +
        2 * c.B * highKernel V := by
    by_cases hEV : E r a ≤ V
    · have hVp : 0 < V := (E_pos r a).trans_le hEV
      by_cases hcut : V ≤ c.C0 * Real.log T
      · have hf := h.fejer a ha T hT hy V hVp hEV hcut
        have hmax : V ≤ 2 * c.C0 * Real.log T := by
          have ht : 0 ≤ c.C0 * Real.log T := by
            exact mul_nonneg c.C0_pos.le (Real.log_pos (by linarith only [hT] : 1 < T)).le
          linarith only [hcut, ht]
        have hb := block_tail_controls c hp (Real.log_pos (by linarith only [hT] : 1 < T)) hVp hEV hmax
        have ht := hf.trans hb
        by_cases hVM : V ≤ middleK c * U r a
        · simpa only [ite_eq_left hVM, indicator_of_mem (show V ∈ Icc 0 (middleK c * U r a) from ⟨hVp.le, hVM⟩),
            highKernel, indicator_of_mem (show V ∈ Ioi 0 from hVp)] using ht
        · simpa only [ite_eq_right hVM, indicator_of_notMem (show V ∉ Icc 0 (middleK c * U r a) from
            fun hv => hVM hv.2), highKernel, indicator_of_mem (show V ∈ Ioi 0 from hVp)] using ht
      · rw [h.cutoff a ha T hT hy V (Or.inr (lt_of_not_ge hcut))]
        exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
          (mul_nonneg (by positivity) (highKernel_nonneg V))
    · rw [h.cutoff a ha T hT hy V (Or.inl (lt_of_not_ge hEV))]
      exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
        (mul_nonneg (by positivity) (highKernel_nonneg V))
  have hi := layered_integral_bound (h.integrable a ha T hT hy) hM hdom
  have hm := h.layered a ha T hT hy
  have hraw : negativeMoment h.zeta r a T ≤ Real.exp (r * E r a) + r *
      (c.B * (2 * a + 1) * Real.exp (middleD c * E r a) * (middleK c * U r a) +
        2 * c.B * highTailMass) := by
    have ht := mul_le_mul_of_nonneg_left hi c.r_pos.le
    linarith only [hm, ht]
  exact absorb_layered_cost c.r_pos c.B_pos.le (Real.exp_nonneg _) (middleD_nonneg c)
    hp.one_le hp.le_scale hraw

end MertensRH
