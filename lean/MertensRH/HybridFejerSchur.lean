import MertensRH.SchurGramDensityFree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The exact logarithmic Fejer support and hybrid Schur algebra. -/
namespace MertensRH
open Finset

/-- Support of the triangular Fourier multiplier, including B = 1. -/
theorem fejer_support_step {m n N : ℕ} {B : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ N) (hB : 1 ≤ B)
    (hlog : |Real.log ((n : ℝ) / m)| ≤ 1 / (2 * B)) :
    (n : ℝ) - m ≤ (N : ℝ) / (2 * B) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < (n : ℝ) / m := div_pos hn0 hm0
  have ht := Real.one_sub_inv_le_log_of_pos hpos
  have hu := (le_abs_self (Real.log ((n : ℝ) / m))).trans hlog
  have hh := mul_le_mul_of_nonneg_left (ht.trans hu) hn0.le
  have he : (n : ℝ) * (1 - ((n : ℝ) / m)⁻¹) = (n : ℝ) - m := by
    field_simp
  rw [he] at hh
  have hNN : (n : ℝ) ≤ N := by exact_mod_cast hn
  calc
    (n : ℝ) - m ≤ (n : ℝ) * (1 / (2 * B)) := hh
    _ ≤ (N : ℝ) * (1 / (2 * B)) := mul_le_mul_of_nonneg_right hNN (by positivity)
    _ = _ := by ring

/-- Only the weighted character identity and its finite row estimate are external here.
The row estimate is exposed explicitly; it is not the large-scale arithmetic theorem. -/
structure HybridFejerGramInputs (q N : ℕ) (B : ℝ) (S : Finset ℕ)
    (meanSquare : (ℕ → ℂ) → ℝ) where
  kernel : ℕ → ℕ → ℝ
  symmetric : ∀ m n, kernel m n = kernel n m
  identity : ∀ a, meanSquare a = (∑ m ∈ S, ∑ n ∈ S,
    kernel m n * (a m * star (a n)).re) / primitiveCount q
  row : ∀ n ∈ S, ∑ m ∈ S, |kernel m n| ≤
    primitiveCount q + (N : ℝ) * squarefreeMass q / B

/-- Exact hybrid budget; this does not assume a density ratio or lose one in the conclusion. -/
theorem hybrid_single_conductor_exact_budget {q N : ℕ} {B : ℝ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} (h : HybridFejerGramInputs q N B S meanSquare)
    (hphi : 0 < primitiveCount q)
    (hshort : (N : ℝ) * squarefreeMass q / B ≤ primitiveCount q) (a : ℕ → ℂ) :
    meanSquare a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hp (m n : ℕ) : h.kernel m n * (a m * star (a n)).re ≤
      |h.kernel m n| * ‖a m‖ * ‖a n‖ := by
    calc
      _ ≤ |h.kernel m n * (a m * star (a n)).re| := le_abs_self _
      _ = |h.kernel m n| * |(a m * star (a n)).re| := abs_mul _ _
      _ ≤ |h.kernel m n| * ‖a m * star (a n)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ = _ := by rw [norm_mul, norm_star]; ring
  have hrows (n : ℕ) (hn : n ∈ S) : ∑ m ∈ S, |h.kernel n m| ≤ 2 * primitiveCount q := by
    have hh := h.row n hn
    simp_rw [h.symmetric n] at hh ⊢
    linarith only [hh, hshort]
  have hschur := schur_quadratic_on S (fun m n => |h.kernel m n|)
    (fun n => ‖a n‖) (2 * primitiveCount q) (fun _ _ => abs_nonneg _)
    (fun m n => by rw [h.symmetric m n]) hrows
  have hpoint := sum_le_sum (s := S) fun m _ => sum_le_sum (s := S) fun n _ => hp m n
  rw [h.identity]
  apply (div_le_iff₀ hphi).mpr
  convert hpoint.trans hschur using 1; ring

end MertensRH
