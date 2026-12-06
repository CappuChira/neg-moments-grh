import MertensRH.GramOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Nonempty finite Gram and positive-length budget witnesses. -/
namespace MertensRH
open Finset

theorem primitiveCount_seven : primitiveCount 7 = 5 := by
  have hp : Nat.Prime 7 := by norm_num
  norm_num [primitiveCount, hp.divisors, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]

theorem primitiveGram_model :
    PrimitiveGramInputs 7 {1} (fun a => ‖a 1‖ ^ 2) := by
  constructor
  · intro n hn
    have he : n = 1 := mem_singleton.mp hn
    subst n
    simp
  · intro a; exact sq_nonneg _
  · intro a
    rw [sum_singleton, sum_singleton, gram_diagonal, primitiveCount_seven]
    rw [← Complex.normSq_eq_norm_sq]
    have he : a 1 * star (a 1) = (Complex.normSq (a 1) : ℂ) := Complex.mul_conj (a 1)
    rw [he, Complex.ofReal_re]
    ring

/-- A genuinely positive column length, rather than an empty-matrix witness. -/
theorem divisor_budget_model :
    (1 : ℝ) * divisorMass 7 ≤ primitiveCount 7 := by
  have hp : Nat.Prime 7 := by norm_num
  norm_num [divisorMass, hp.divisors, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, primitiveCount_seven]

theorem squarefreeMass_seven : squarefreeMass 7 = 2 := by
  have hp : Nat.Prime 7 := by norm_num
  unfold squarefreeMass
  rw [← squarefree_divisor_mass (by norm_num : (7 : ℕ) ≠ 0)]
  norm_num [hp.divisors, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp]

theorem conductor_length_model : ∃ ell > 0, ConductorLengthInput 7 ell ∧
    (1 : ℝ) ≤ 7 * Real.exp (-((4 / 5 : ℝ) * Real.log 7 / ell)) := by
  let ell := ((4 / 5 : ℝ) * Real.log 7) / Real.log 3
  have hl7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hell : 0 < ell := by dsimp [ell]; positivity
  have he : (4 / 5 : ℝ) * Real.log 7 / ell = Real.log 3 := by
    dsimp [ell]; field_simp
  refine ⟨ell, hell, ⟨?_⟩, ?_⟩
  · norm_num only [Nat.cast_ofNat]
    rw [squarefreeMass_seven, primitiveCount_seven, he, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  · rw [he, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num

theorem normalizedGram_model :
    NormalizedGramOperatorInputs {1} (fun a => ‖a 1‖ ^ 2)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ({1} : Finset ℕ))) := by
  constructor
  · intro v w; rfl
  · intro v
    change (inner ℂ v v).re = ‖extendColumns v 1‖ ^ 2
    have hh : ‖v‖ ^ 2 = (inner ℂ v v).re := norm_sq_eq_re_inner (𝕜 := ℂ) v
    rw [← hh]
    have he := extension_energy v
    simpa only [sum_singleton] using he.symm

theorem normalizedGram_model_bound :
    ‖(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ({1} : Finset ℕ)))‖ ≤ 2 := by
  exact normalized_primitive_gram_norm_le_two primitiveGram_model normalizedGram_model
    (by norm_num : (3 : ℕ) ≤ 7) (by simp : ({1} : Finset ℕ) ⊆ Icc 1 1)
    (by rw [primitiveCount_seven]; norm_num)
    (by rw [squarefreeMass_seven, primitiveCount_seven]; norm_num)

end MertensRH
