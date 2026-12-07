import Conjectures.NegMoments.ExceptionalModuliSharpCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: nap. Exceptional-modulus bounds in Theorem 1.2(1). -/

namespace MertensRH

/-- Hölder count for exceptional nonempty conductors, for each positive integer moment order. -/
theorem thm1_2_exceptional_moduli_holder_grh (hGRH : DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ExceptionalModuli.CountBound k c
      (fun Q b ↦ A * Q * b ^ (-((m : ℝ) / (m + 1)))) :=
  Conjectures.NegMoments.ExceptionalModuliSharpCount hGRH k c hk hk₁ hc m hm

/-- The square-root exceptional-modulus count of Theorem 1.2(1). -/
theorem thm1_2_exceptional_moduli_count_grh (hGRH : DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ExceptionalModuli.CountBound k c
      (fun Q b ↦ A * Q / Real.sqrt b) := by
  obtain ⟨A, hA, hcount⟩ :=
    thm1_2_exceptional_moduli_holder_grh hGRH k c hk hk₁ hc 1 le_rfl
  refine ⟨A, hA, ?_⟩
  unfold ExceptionalModuli.CountBound at hcount ⊢
  obtain ⟨C, Q₀, hC, hQ₀, h⟩ := hcount
  refine ⟨C, Q₀, hC, hQ₀, fun Q η t b hQ hη hη₁ ht hb ↦ ?_⟩
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have heq : b ^ (-((1 : ℝ) / (1 + 1))) = (Real.sqrt b)⁻¹ := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_neg hb₀, ← Real.sqrt_eq_rpow]
  have hcut := h Q η t b hQ hη hη₁ ht hb
  dsimp only at hcut
  rw [Nat.cast_one, heq, ← div_eq_mul_inv] at hcut
  exact hcut

/-- Mertens count for exceptional nonempty conductors at the same fixed height. -/
theorem thm1_2_exceptional_moduli_mertens_grh (hGRH : DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ExceptionalModuli.CountBound k c
      (fun Q b ↦ A * (Q / b) * (Real.log (Real.log (3 * Q))) ^ 2) :=
  ExceptionalModuli.mertens hGRH k c hk hk₁ hc

end MertensRH
