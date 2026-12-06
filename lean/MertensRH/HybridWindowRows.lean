import MertensRH.HybridFejerSchur
import Mathlib.Algebra.Order.Floor.Semifield

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Exact finite counting inside a symmetric Fejer support window. -/
namespace MertensRH
open Finset

private theorem divisible_window_count {S : Finset ℕ} {d : ℕ} {R : ℝ}
    (f : ℕ → ℕ) (hd : 0 < d) (hR : 0 ≤ R)
    (hinj : Set.InjOn f S) (hpos : ∀ m ∈ S, 0 < f m)
    (hdiv : ∀ m ∈ S, d ∣ f m) (hbound : ∀ m ∈ S, (f m : ℝ) ≤ R) :
    (S.card : ℝ) ≤ R / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : S.card ≤ (Icc 1 (Nat.floor (R / d))).card := by
    apply card_le_card_of_injOn (fun m => f m / d)
    · intro m hm
      apply mem_Icc.mpr
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (hpos m hm) (hdiv m hm)) hd
      · apply Nat.le_floor
        apply (le_div_iff₀ hdR).mpr
        have he : ((f m / d : ℕ) : ℝ) * d = f m := by
          exact_mod_cast Nat.div_mul_cancel (hdiv m hm)
        rw [he]
        exact hbound m hm
    · intro m hm n hn he
      apply hinj hm hn
      have h1 := Nat.div_mul_cancel (hdiv m hm)
      have h2 := Nat.div_mul_cancel (hdiv n hn)
      dsimp only at he
      rw [he] at h1
      omega
  have hh : (S.card : ℝ) ≤ Nat.floor (R / d) := by
    have he : (Icc 1 (Nat.floor (R / d))).card = Nat.floor (R / d) := by simp
    rw [he] at hc
    exact_mod_cast hc
  exact hh.trans (Nat.floor_le (div_nonneg hR hdR.le))

noncomputable def windowResidues (S : Finset ℕ) (n d : ℕ) (R : ℝ) : Finset ℕ :=
  (S.erase n).filter (fun m => d ∣ Nat.dist m n ∧ (Nat.dist m n : ℝ) ≤ R)

/-- Positive and negative nonzero multiples are counted separately. -/
theorem window_residues_card {S : Finset ℕ} {n d : ℕ} {R : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R) :
    ((windowResidues S n d R).card : ℝ) ≤ 2 * R / d := by
  classical
  let W := windowResidues S n d R
  have hw (m : ℕ) (hm : m ∈ W) : m ≠ n ∧ d ∣ Nat.dist m n ∧ (Nat.dist m n : ℝ) ≤ R := by
    obtain ⟨hmS, hdiv, hb⟩ := mem_filter.mp hm
    exact ⟨(mem_erase.mp hmS).1, hdiv, hb⟩
  have hl : ((W.filter (fun m => m < n)).card : ℝ) ≤ R / d := by
    apply divisible_window_count (fun m => Nat.dist m n) hd hR
    · intro m hm k hk he
      have hm' := (mem_filter.mp hm).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he
      rw [Nat.dist_eq_sub_of_le hm'.le, Nat.dist_eq_sub_of_le hk'.le] at he
      omega
    · intro m hm; exact Nat.dist_pos_of_ne (hw m (mem_filter.mp hm).1).1
    · intro m hm; exact (hw m (mem_filter.mp hm).1).2.1
    · intro m hm; exact (hw m (mem_filter.mp hm).1).2.2
  have hr : ((W.filter (fun m => ¬m < n)).card : ℝ) ≤ R / d := by
    apply divisible_window_count (fun m => Nat.dist m n) hd hR
    · intro m hm k hk he
      have hm' : n ≤ m := Nat.le_of_not_gt (mem_filter.mp hm).2
      have hk' : n ≤ k := Nat.le_of_not_gt (mem_filter.mp hk).2
      dsimp only at he
      rw [Nat.dist_eq_sub_of_le_right hm', Nat.dist_eq_sub_of_le_right hk'] at he
      omega
    · intro m hm; exact Nat.dist_pos_of_ne (hw m (mem_filter.mp hm).1).1
    · intro m hm; exact (hw m (mem_filter.mp hm).1).2.1
    · intro m hm; exact (hw m (mem_filter.mp hm).1).2.2
  have he : ((W.filter (fun m => m < n)).card : ℝ) +
      ((W.filter (fun m => ¬m < n)).card : ℝ) = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := W) (p := fun m => m < n)
  change (W.card : ℝ) ≤ _
  calc
    (W.card : ℝ) ≤ R / d + R / d := by linarith only [hl, hr, he]
    _ = _ := by ring

/-- Any multiplier bounded by one and supported in the window has the exact hybrid row cost. -/
theorem gram_window_offdiag_row {S : Finset ℕ} {q n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (w : ℕ → ℝ) (hw1 : ∀ m, w m ≤ 1)
    (hsupp : ∀ m ∈ S.erase n, w m ≠ 0 → (Nat.dist m n : ℝ) ≤ R) :
    ∑ m ∈ S.erase n, |gramEntry q m n| * w m ≤ 2 * R * divisorMass q := by
  classical
  let c := fun d : ℕ => |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ)
  have hc (d : ℕ) : 0 ≤ c d := by dsimp [c]; positivity
  have hpoint (m : ℕ) (hm : m ∈ S.erase n) :
      |gramEntry q m n| * w m ≤ ∑ d ∈ q.divisors,
        if d ∣ Nat.dist m n ∧ (Nat.dist m n : ℝ) ≤ R then c d else 0 := by
    by_cases hw : w m = 0
    · rw [hw, mul_zero]
      apply sum_nonneg
      intro d _
      split_ifs <;> positivity
    · have hs := hsupp m hm hw
      calc
        _ ≤ |gramEntry q m n| := mul_le_of_le_one_right (abs_nonneg _) (hw1 m)
        _ ≤ _ := by
          have hh := gram_abs_le q m n
          simpa only [hs, and_true, c] using hh
  calc
    _ ≤ ∑ m ∈ S.erase n, ∑ d ∈ q.divisors,
        if d ∣ Nat.dist m n ∧ (Nat.dist m n : ℝ) ≤ R then c d else 0 :=
      sum_le_sum hpoint
    _ = ∑ d ∈ q.divisors, ∑ m ∈ S.erase n,
        if d ∣ Nat.dist m n ∧ (Nat.dist m n : ℝ) ≤ R then c d else 0 := sum_comm
    _ ≤ ∑ d ∈ q.divisors, (2 * R / d) * c d := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (window_residues_card (Nat.pos_of_mem_divisors hd) hR) (hc d)
    _ = _ := by
      unfold divisorMass
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      dsimp [c]
      ring

end MertensRH
