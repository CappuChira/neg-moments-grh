import MertensRH.HybridWindowRows
import MertensRH.HybridFejerThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The actual triangular Fejer kernel and its arithmetic row bound. -/
namespace MertensRH
open Finset

noncomputable def fejerMultiplier (B : ℝ) (m n : ℕ) : ℝ :=
  max 0 (1 - 2 * B * |Real.log ((n : ℝ) / m)|)

private theorem multiplier_nonneg (B : ℝ) (m n : ℕ) : 0 ≤ fejerMultiplier B m n :=
  le_max_left _ _

private theorem multiplier_le_one {B : ℝ} (hB : 0 ≤ B) (m n : ℕ) :
    fejerMultiplier B m n ≤ 1 := by
  apply max_le zero_le_one
  have hh := mul_nonneg (show 0 ≤ 2 * B by positivity) (abs_nonneg (Real.log ((n : ℝ) / m)))
  linarith only [hh]

private theorem multiplier_symmetric {B : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    fejerMultiplier B m n = fejerMultiplier B n m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [fejerMultiplier, Real.log_div hnR hmR, Real.log_div hmR hnR, abs_sub_comm]

private theorem multiplier_diagonal {B : ℝ} {n : ℕ} (hn : 0 < n) :
    fejerMultiplier B n n = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [fejerMultiplier, hnR]

theorem fejer_support_distance {m n N : ℕ} {B : ℝ}
    (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N) (hB : 1 ≤ B)
    (hw : fejerMultiplier B m n ≠ 0) :
    (Nat.dist m n : ℝ) ≤ (N : ℝ) / (2 * B) := by
  have hB0 : 0 < 2 * B := by linarith only [hB]
  have hlog : |Real.log ((n : ℝ) / m)| ≤ 1 / (2 * B) := by
    have hpos : 0 < fejerMultiplier B m n :=
      lt_of_le_of_ne (multiplier_nonneg B m n) (Ne.symm hw)
    have hh : 0 < 1 - 2 * B * |Real.log ((n : ℝ) / m)| := by
      exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
    apply (le_div_iff₀ hB0).mpr
    linarith only [hh]
  obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  by_cases hmn : m ≤ n
  · rw [Nat.dist_eq_sub_of_le hmn, Nat.cast_sub hmn]
    exact fejer_support_step hm1 hmn hnN hB hlog
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hlog' : |Real.log ((m : ℝ) / n)| ≤ 1 / (2 * B) := by
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simpa only [Real.log_div hmR hnR, Real.log_div hnR hmR, abs_sub_comm] using hlog
    rw [Nat.dist_eq_sub_of_le_right hnm, Nat.cast_sub hnm]
    exact fejer_support_step hn1 hnm hmN hB hlog'

/-- The Fejer row estimate is proved from finite window counting, not assumed. -/
theorem fejer_kernel_row {q N n : ℕ} {B : ℝ} {S : Finset ℕ}
    (hq : q ≠ 0) (hB : 1 ≤ B) (hS : S ⊆ Icc 1 N) (hn : n ∈ S)
    (hphi : 0 < primitiveCount q) :
    ∑ m ∈ S, |gramEntry q m n * fejerMultiplier B m n| ≤
      primitiveCount q + (N : ℝ) * squarefreeMass q / B := by
  have hB0 : 0 < B := by linarith only [hB]
  have hrow := gram_window_offdiag_row (S := S) (q := q) (n := n)
    (R := (N : ℝ) / (2 * B)) (by positivity) (fun m => fejerMultiplier B m n)
    (multiplier_le_one hB0.le · n) (by
      intro m hm hw
      exact fejer_support_distance (hS (mem_of_mem_erase hm)) (hS hn) hB hw)
  have hn0 : 0 < n := (mem_Icc.mp (hS hn)).1
  have hdiag : |gramEntry q n n * fejerMultiplier B n n| = primitiveCount q := by
    rw [multiplier_diagonal hn0, mul_one, gram_diagonal, abs_of_pos hphi]
  have he : (∑ m ∈ S.erase n, |gramEntry q m n| * fejerMultiplier B m n) +
      primitiveCount q = ∑ m ∈ S, |gramEntry q m n * fejerMultiplier B m n| := by
    have hh := sum_erase_add S (fun m => |gramEntry q m n * fejerMultiplier B m n|) hn
    rw [hdiag] at hh
    rw [← hh]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [abs_mul, abs_of_nonneg (multiplier_nonneg B m n)]
  have hmass := mul_le_mul_of_nonneg_left (divisorMass_le_squarefreeMass hq)
    (show 0 ≤ (N : ℝ) / B by positivity)
  have hid : 2 * ((N : ℝ) / (2 * B)) * divisorMass q = (N : ℝ) / B * divisorMass q := by
    field_simp
  rw [hid] at hrow
  have hbound := add_le_add_right (hrow.trans hmass) (primitiveCount q)
  rw [add_comm (primitiveCount q), he] at hbound
  convert hbound using 1
  ring

/-- The sole external input is the normalized Fejer mean-value / character identity.
The center phase may be absorbed into the coefficients without changing their energy. -/
structure HybridFejerIdentityInputs (q : ℕ) (B : ℝ) (S : Finset ℕ)
    (meanSquare : (ℕ → ℂ) → ℝ) : Prop where
  units : ∀ n ∈ S, Nat.Coprime n q
  identity : ∀ a, meanSquare a = (∑ m ∈ S, ∑ n ∈ S,
    (gramEntry q m n * fejerMultiplier B m n) * (a m * star (a n)).re) / primitiveCount q

/-- Actual Fejer identity plus the explicit unconditional arithmetic threshold suffices. -/
theorem hybrid_fejer_density_free {q N : ℕ} {B : ℝ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} (h : HybridFejerIdentityInputs q B S meanSquare)
    (hq : 3 ≤ q) (hB : 1 ≤ B) (hS : S ⊆ Icc 1 N) (hphi : 0 < primitiveCount q)
    (hD : 100 ≤ Real.log (Real.log ((q : ℝ) * B)))
    (hN : Real.log N ≤ Real.log ((q : ℝ) * B) -
      (4 / 5 : ℝ) * Real.log ((q : ℝ) * B) / Real.log (Real.log ((q : ℝ) * B)))
    (a : ℕ → ℂ) : meanSquare a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let K : ℕ → ℕ → ℝ := fun m n =>
    if m ∈ S ∧ n ∈ S then gramEntry q m n * fejerMultiplier B m n else 0
  have hK (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) :
      K m n = gramEntry q m n * fejerMultiplier B m n := by simp [K, hm, hn]
  have hi : HybridFejerGramInputs q N B S meanSquare := by
    refine ⟨K, ?_, ?_, ?_⟩
    · intro m n
      by_cases hm : m ∈ S <;> by_cases hn : n ∈ S
      · rw [hK m n hm hn, hK n m hn hm, gram_symmetric q m n,
          multiplier_symmetric (show 0 < m by have := (mem_Icc.mp (hS hm)).1; omega)
            (show 0 < n by have := (mem_Icc.mp (hS hn)).1; omega)]
      all_goals simp [K, hm, hn]
    · intro v
      rw [h.identity]
      congr 1
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [hK m n hm hn]
    · intro n hn
      calc
        _ = ∑ m ∈ S, |gramEntry q m n * fejerMultiplier B m n| := by
          apply sum_congr rfl
          intro m hm
          rw [hK m n hm hn]
        _ ≤ _ := fejer_kernel_row (by omega : q ≠ 0) hB hS hn hphi
  exact hybrid_single_conductor_density_free hi hq hphi hB hD hN a

/-- A nonempty singleton realization of the actual multiplier identity at q=7.
The coefficient supported at 1 with value 1 has positive energy. -/
theorem hybridFejer_identity_inputs_inhabited (B : ℝ) :
    Nonempty (HybridFejerIdentityInputs 7 B {1} (fun a => ‖a 1‖ ^ 2)) := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro n hn
    have hn1 : n = 1 := mem_singleton.mp hn
    subst n
    norm_num
  · intro a
    rw [sum_singleton, sum_singleton, gram_diagonal,
      multiplier_diagonal (by norm_num : 0 < (1 : ℕ)), mul_one, primitiveCount_seven]
    rw [← Complex.normSq_eq_norm_sq]
    have he : a 1 * star (a 1) = (Complex.normSq (a 1) : ℂ) := Complex.mul_conj (a 1)
    rw [he, Complex.ofReal_re]
    ring

theorem hybridFejer_singleton_energy_pos :
    0 < ∑ n ∈ ({1} : Finset ℕ), ‖(fun _ : ℕ => (1 : ℂ)) n‖ ^ 2 := by
  simp

/-- The identity interface has a positive model with N=1 and S={1}. -/
theorem hybridFejer_positive_singleton_model (B : ℝ) :
    ∃ meanSquare : (ℕ → ℂ) → ℝ,
      HybridFejerIdentityInputs 7 B {1} meanSquare ∧
      ({1} : Finset ℕ) ⊆ Icc 1 1 ∧ 0 < meanSquare (fun _ => 1) := by
  obtain ⟨h⟩ := hybridFejer_identity_inputs_inhabited B
  refine ⟨(fun a => ‖a 1‖ ^ 2), h, ?_, ?_⟩ <;> simp

end MertensRH
