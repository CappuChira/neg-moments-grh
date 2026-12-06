import MertensRH.CurvedEnvelope
import MertensRH.CurvedContourCeiling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Actual large-X specialization of the universal envelope bound. -/
namespace MertensRH
open Filter

theorem rareA_tendsto_atTop : Tendsto rareA atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX
  dsimp [rareA]
  have h := Real.log_nonneg hX
  linarith only [h]

theorem rareW_pos {X : ℝ} (hA : 0 < rareA X) : 0 < rareW X := by
  unfold rareW
  positivity

theorem log_rareW {X : ℝ} (hA : 0 < rareA X) :
    Real.log (rareW X) = rareA X - Real.log (rareA X) - 16 := by
  unfold rareW
  rw [Real.log_div (by positivity) hA.ne',
    Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

theorem exp_twice_rareA {X : ℝ} (hXp : 0 < X) (hX : 1 ≤ Real.log X) :
    Real.exp (2 * rareA X) = X * (Real.log X) ^ 2 := by
  have hL : 0 < Real.log X := by linarith only [hX]
  have he : 2 * rareA X = Real.log X + 2 * Real.log (Real.log X) := by
    unfold rareA
    ring
  rw [he, Real.exp_add, Real.exp_log hXp, show (2 : ℝ) * Real.log (Real.log X) = Real.log (Real.log X) + Real.log (Real.log X) by ring,
    Real.exp_add, Real.exp_log hL]
  ring

private lemma rare_small_constant : 20 * Real.exp (-16) ≤ (1 / 4 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16) 3
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos 16)).mpr
  linarith only [h]

/-- The fixed choice exp(-16) gives the explicit reserve F >= 20 D. -/
theorem rareF_ge_twenty_D {X : ℝ} (hXp : 0 < X) (hX : 1 ≤ Real.log X) :
    20 * rareD X ≤ rareF X := by
  have hL : 0 < Real.log X := by linarith only [hX]
  have hlogL : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hX
  have hAh : Real.log X / 2 ≤ rareA X := by
    unfold rareA
    linarith only [hlogL]
  have hA : 0 < rareA X := lt_of_lt_of_le (by positivity : 0 < Real.log X / 2) hAh
  have hsq : (Real.log X) ^ 2 / 4 ≤ (rareA X) ^ 2 := by
    nlinarith only [hAh, hL, hA]
  have hexp := exp_twice_rareA hXp hX
  have hbound : 20 * Real.exp (-16) * (X * (Real.log X) ^ 2) ≤ X * (rareA X) ^ 2 := by
    have hc := mul_le_mul_of_nonneg_right rare_small_constant
      (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
    have hs := mul_le_mul_of_nonneg_left hsq hXp.le
    nlinarith only [hc, hs]
  have hleft : rareD X * ((rareA X) ^ 2 * Real.exp (rareA X)) =
      Real.exp (-16) * (X * (Real.log X) ^ 2) := by
    unfold rareD rareW
    have hh : Real.exp (rareA X) * Real.exp (rareA X) = X * (Real.log X) ^ 2 := by
      rw [← Real.exp_add, ← two_mul]
      exact hexp
    field_simp
    nlinarith only [hh]
  have hright : rareF X * ((rareA X) ^ 2 * Real.exp (rareA X)) =
      X * (rareA X) ^ 2 := by
    unfold rareF
    rw [Real.exp_neg]
    field_simp
  apply (mul_le_mul_iff_of_pos_right (show 0 < (rareA X) ^ 2 * Real.exp (rareA X) by positivity)).mp
  rw [mul_assoc, hleft, hright]
  simpa only [mul_assoc] using hbound

/-- A genuine eventual theorem in X; no analytic input or stored target assumption. -/
theorem eventually_curved_envelope :
    ∀ᶠ X : ℝ in atTop, 0 < rareW X ∧
      ∀ a y V : ℝ, ∀ hy : 0 < y, y ≤ 16 * rareW X → ∀ hV : 0 < V,
        V ≤ max 0 (rareW X + rareD X - rareF X * Real.exp (rareA X - a)) →
        V * Real.log V / (leastJ a y V hy hV : ℝ) ≤ rareW X := by
  have hscale := rareA_tendsto_atTop.eventually
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1 / 2) 3 8)
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    rareA_tendsto_atTop.eventually_ge_atTop 2, hscale] with X hXp hX hA hs
  have hAp : 0 < rareA X := by linarith only [hA]
  have hW := rareW_pos hAp
  refine ⟨hW, ?_⟩
  intro a y V hy hymax hV hVmax
  exact curved_envelope_arithmetic hA (by linarith only [hs])
    hW (rareF_ge_twenty_D hXp hX) (log_rareW hAp) hy hymax hV hVmax
    (leastJ_spec a hy hV)

/-- Threshold form of the fully uniform Z12-3a envelope compliance. -/
theorem exists_curved_envelope_threshold :
    ∃ X0 : ℝ, ∀ X ≥ X0, 0 < rareW X ∧
      ∀ a y V : ℝ, ∀ hy : 0 < y, y ≤ 16 * rareW X → ∀ hV : 0 < V,
        V ≤ max 0 (rareW X + rareD X - rareF X * Real.exp (rareA X - a)) →
        V * Real.log V / (leastJ a y V hy hV : ℝ) ≤ rareW X :=
  eventually_atTop.mp eventually_curved_envelope

end MertensRH
