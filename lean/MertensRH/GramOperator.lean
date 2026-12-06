import MertensRH.SchurGramDensityFree
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The genuine Hilbert-space operator norm, not a renamed row bound. -/
namespace MertensRH
open Finset
open scoped InnerProductSpace

noncomputable def extendColumns {S : Finset ℕ} (v : EuclideanSpace ℂ S) (n : ℕ) : ℂ :=
  if hn : n ∈ S then v ⟨n, hn⟩ else 0

theorem extension_energy {S : Finset ℕ} (v : EuclideanSpace ℂ S) :
    ∑ n ∈ S, ‖extendColumns v n‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort S]
  apply sum_congr rfl
  intro n _
  simp only [extendColumns, dite_eq_left n.property]

/-- The operator formulation of the same character Gram identity. -/
structure NormalizedGramOperatorInputs (S : Finset ℕ) (meanSquare : (ℕ → ℂ) → ℝ)
    (G : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) : Prop where
  symmetric : G.IsSymmetric
  quadratic : ∀ v, (inner ℂ (G v) v).re = meanSquare (extendColumns v)

theorem normalized_primitive_gram_norm_le_two {q N : ℕ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} {G : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S}
    (h : PrimitiveGramInputs q S meanSquare) (hG : NormalizedGramOperatorInputs S meanSquare G)
    (hq : 3 ≤ q) (hS : S ⊆ Icc 1 N) (hphi : 0 < primitiveCount q)
    (hshort : (N : ℝ) * squarefreeMass q ≤ primitiveCount q) : ‖G‖ ≤ 2 := by
  rw [G.norm_eq_iSup_rayleighQuotient hG.symmetric]
  apply ciSup_le
  intro v
  by_cases hv : v = 0
  · simp [hv, ContinuousLinearMap.rayleighQuotient_apply_zero]
  · have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hb := single_conductor_density_free h hq hS hphi hshort (extendColumns v)
    rw [extension_energy] at hb
    change |(inner ℂ (G v) v).re / ‖v‖ ^ 2| ≤ 2
    rw [hG.quadratic, abs_of_nonneg (div_nonneg (h.nonnegative _) hnorm.le)]
    exact (div_le_iff₀ hnorm).mpr hb

theorem normalized_primitive_gram_log_length {q N : ℕ} {ell : ℝ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} {G : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S}
    (h : PrimitiveGramInputs q S meanSquare) (hG : NormalizedGramOperatorInputs S meanSquare G)
    (hq : 3 ≤ q) (hS : S ⊆ Icc 1 N) (hphi : 0 < primitiveCount q)
    (harith : ConductorLengthInput q ell)
    (hN : (N : ℝ) ≤ (q : ℝ) * Real.exp (-((4 / 5 : ℝ) * Real.log q / ell))) : ‖G‖ ≤ 2 :=
  normalized_primitive_gram_norm_le_two h hG hq hS hphi
    (logarithmic_length_budget (by omega : 0 < q) hphi harith hN)

end MertensRH
