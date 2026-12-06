import MertensRH.HybridFejerSchur
import MertensRH.HybridDensityThreshold
import MertensRH.FiniteModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The explicit normal-length hybrid Schur estimate. -/
namespace MertensRH

/-- The arithmetic budget is unconditional; the logarithmic threshold applies also to
fixed small conductors and large height blocks. -/
theorem hybrid_normal_length_budget {q N : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hP : 0 < primitiveCount q) (hB : 1 ≤ B)
    (hD : 100 ≤ Real.log (Real.log ((q : ℝ) * B)))
    (hN : Real.log (N : ℝ) ≤ Real.log ((q : ℝ) * B) -
      (4 : ℝ) / 5 * Real.log ((q : ℝ) * B) /
        Real.log (Real.log ((q : ℝ) * B))) :
    (N : ℝ) * squarefreeMass q / B ≤ primitiveCount q := by
  by_cases hN0 : N = 0
  · subst N
    simpa using hP.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hBpos : 0 < B := by linarith only [hB]
  have hMpos : 0 < squarefreeMass q := by unfold squarefreeMass; positivity
  have hdensity := (hybrid_density_explicit hq hP hB hD).2.2.2
  have hlog : Real.log ((N : ℝ) * ((q : ℝ) * squarefreeMass q / primitiveCount q)) <
      Real.log ((q : ℝ) * B) := by
    rw [Real.log_mul hNpos.ne' (div_pos (mul_pos hqpos hMpos) hP).ne']
    linarith only [hN, hdensity]
  have hlt := (Real.log_lt_log_iff
    (mul_pos hNpos (div_pos (mul_pos hqpos hMpos) hP))
    (mul_pos hqpos hBpos)).mp hlog
  rw [← mul_div_assoc] at hlt
  have hh := (div_lt_iff₀ hP).mp hlt
  have hh' : (q : ℝ) * ((N : ℝ) * squarefreeMass q) <
      (q : ℝ) * (B * primitiveCount q) := by
    convert hh using 1 <;> ring
  have hs := (mul_lt_mul_iff_right₀ hqpos).mp hh'
  exact (div_le_iff₀ hBpos).mpr (by linarith only [hs])

/-- Density-free consequence for the normalized Fejer quadratic form.
The weighted character identity and the finite kernel row estimate remain the
explicit fields of `HybridFejerGramInputs`. -/
theorem hybrid_single_conductor_density_free {q N : ℕ} {B : ℝ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} (h : HybridFejerGramInputs q N B S meanSquare)
    (hq : 3 ≤ q) (hP : 0 < primitiveCount q) (hB : 1 ≤ B)
    (hD : 100 ≤ Real.log (Real.log ((q : ℝ) * B)))
    (hN : Real.log (N : ℝ) ≤ Real.log ((q : ℝ) * B) -
      (4 : ℝ) / 5 * Real.log ((q : ℝ) * B) /
        Real.log (Real.log ((q : ℝ) * B))) (a : ℕ → ℂ) :
    meanSquare a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 :=
  hybrid_single_conductor_exact_budget h hP
    (hybrid_normal_length_budget hq hP hB hD hN) a

/-- A nonempty, positive-energy singleton model for every positive block height. -/
theorem hybridGram_inputs_inhabited {B : ℝ} (hB : 0 < B) :
    Nonempty (HybridFejerGramInputs 7 1 B {1} (fun a => ‖a 1‖ ^ 2)) := by
  refine ⟨⟨gramEntry 7, gram_symmetric 7, ?_, ?_⟩⟩
  · intro a
    rw [Finset.sum_singleton, Finset.sum_singleton, gram_diagonal, primitiveCount_seven]
    rw [← Complex.normSq_eq_norm_sq]
    have he : a 1 * star (a 1) = (Complex.normSq (a 1) : ℂ) := Complex.mul_conj (a 1)
    rw [he, Complex.ofReal_re]
    ring
  · intro n hn
    have hn1 : n = 1 := Finset.mem_singleton.mp hn
    subst n
    rw [Finset.sum_singleton, gram_diagonal, primitiveCount_seven, squarefreeMass_seven]
    norm_num only [Nat.cast_ofNat, one_mul]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) hB.le)

end MertensRH
