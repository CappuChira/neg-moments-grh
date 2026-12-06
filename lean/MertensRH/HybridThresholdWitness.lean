import MertensRH.HybridFejerKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. A fixed-small-conductor positive model satisfying every threshold. -/
namespace MertensRH

/-- The explicit block B=exp(exp(100)) makes the density-free theorem nonvacuous
at q=7, N=1, S={1}, with a positive-energy actual-multiplier identity. -/
theorem hybrid_threshold_positive_witness :
    ∃ (B : ℝ) (meanSquare : (ℕ → ℂ) → ℝ),
      B = Real.exp (Real.exp 100) ∧ 1 ≤ B ∧
      100 ≤ Real.log (Real.log (7 * B)) ∧
      Real.log (1 : ℝ) ≤ Real.log (7 * B) -
        (4 / 5 : ℝ) * Real.log (7 * B) / Real.log (Real.log (7 * B)) ∧
      HybridFejerIdentityInputs 7 B {1} meanSquare ∧
      ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 ∧ 0 < meanSquare (fun _ => 1) ∧
      ∀ a, meanSquare a ≤ 2 * ∑ n ∈ ({1} : Finset ℕ), ‖a n‖ ^ 2 := by
  let B : ℝ := Real.exp (Real.exp 100)
  have hB : 1 ≤ B := Real.one_le_exp_iff.mpr (Real.exp_nonneg 100)
  have he : Real.log (7 * B) = Real.log 7 + Real.exp 100 := by
    dsimp [B]
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hDpos : 0 < Real.log (7 * B) := by
    rw [he]
    exact add_pos_of_nonneg_of_pos h7 (Real.exp_pos 100)
  have hD : 100 ≤ Real.log (Real.log (7 * B)) := by
    have hh := Real.log_le_log (Real.exp_pos 100)
      (show Real.exp 100 ≤ Real.log (7 * B) by rw [he]; linarith only [h7])
    rw [Real.log_exp] at hh
    exact hh
  have hfrac : (4 / 5 : ℝ) * Real.log (7 * B) /
      Real.log (Real.log (7 * B)) ≤ Real.log (7 * B) := by
    apply (div_le_iff₀ (show 0 < Real.log (Real.log (7 * B)) by linarith only [hD])).mpr
    have hm := mul_nonneg hDpos.le
      (show 0 ≤ Real.log (Real.log (7 * B)) - 4 / 5 by linarith only [hD])
    nlinarith only [hm]
  have hN : Real.log (1 : ℝ) ≤ Real.log (7 * B) -
      (4 / 5 : ℝ) * Real.log (7 * B) / Real.log (Real.log (7 * B)) := by
    rw [Real.log_one]
    exact sub_nonneg.mpr hfrac
  obtain ⟨meanSquare, hi, hS, hpos⟩ := hybridFejer_positive_singleton_model B
  refine ⟨B, meanSquare, rfl, hB, hD, hN, hi, hS, hpos, ?_⟩
  intro a
  exact hybrid_fejer_density_free hi (by norm_num : 3 ≤ (7 : ℕ)) hB hS
    (by rw [primitiveCount_seven]; norm_num) hD hN a

end MertensRH
