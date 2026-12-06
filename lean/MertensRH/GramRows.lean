import MertensRH.ResidueRows
import Mathlib.Data.Nat.Dist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The exact divisor Gram kernel and its density-free row estimate. -/
namespace MertensRH
open Finset

noncomputable def primitiveCount (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ)
noncomputable def gramEntry (q m n : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
    (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) else 0
noncomputable def divisorMass (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) / d
noncomputable def squarefreeMass (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors q).toFinset.card

lemma gram_diagonal (q n : ℕ) : gramEntry q n n = primitiveCount q := by
  simp [gramEntry, primitiveCount]
lemma gram_symmetric (q m n : ℕ) : gramEntry q m n = gramEntry q n m := by
  simp only [gramEntry, Nat.dist_comm m n]

lemma gram_abs_le (q m n : ℕ) : |gramEntry q m n| ≤
    ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
      |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0 := by
  unfold gramEntry
  refine (abs_sum_le_sum_abs (fun d => if d ∣ Nat.dist m n then
    (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) else 0) q.divisors).trans_eq ?_
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp [abs_mul]

lemma residue_filter_subset {N n d : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    ((S.erase n).filter (fun m => d ∣ Nat.dist m n)) ⊆ offResidues N n d := by
  intro m hm
  obtain ⟨hmS, hd⟩ := mem_filter.mp hm
  obtain ⟨hmn, hmS⟩ := mem_erase.mp hmS
  have hmI := hS hmS
  by_cases hlt : m < n
  · apply mem_union.mpr; left
    apply mem_filter.mpr
    exact ⟨hmI, hlt, by simpa only [Nat.dist_eq_sub_of_le hlt.le] using hd⟩
  · have hgt : n < m := by omega
    apply mem_union.mpr; right
    apply mem_filter.mpr
    exact ⟨hmI, hgt, by simpa only [Nat.dist_eq_sub_of_le_right hgt.le] using hd⟩

theorem gram_offdiag_row {q N n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hn : n ∈ S) :
    ∑ m ∈ S.erase n, |gramEntry q m n| ≤ (N : ℝ) * divisorMass q := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp (hS hn)
  calc
    _ ≤ ∑ m ∈ S.erase n, ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
        |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0 :=
      sum_le_sum (fun m _ => gram_abs_le q m n)
    _ = ∑ d ∈ q.divisors, ∑ m ∈ S.erase n, if d ∣ Nat.dist m n then
        |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0 := sum_comm
    _ ≤ ∑ d ∈ q.divisors, ((N : ℝ) / d) *
        (|(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hc := (by exact_mod_cast card_le_card (residue_filter_subset hS) :
        ((((S.erase n).filter (fun m => d ∣ Nat.dist m n)).card) : ℝ) ≤
          ((offResidues N n d).card : ℝ)).trans (offResidues_card hn1 hnN hd1)
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (N : ℝ) * divisorMass q := by
      unfold divisorMass
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring

theorem divisorMass_le_squarefreeMass {q : ℕ} (hq : q ≠ 0) :
    divisorMass q ≤ squarefreeMass q := by
  unfold divisorMass squarefreeMass
  calc
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius (q / d) : ℝ)| := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      apply (div_le_iff₀ hd0).mpr
      have hphi : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      exact mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
    _ = ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| := Nat.sum_div_divisors q (fun d => |(ArithmeticFunction.moebius d : ℝ)|)
    _ = _ := squarefree_divisor_mass hq

theorem gram_row_budget {q N n : ℕ} {S : Finset ℕ} (hq : q ≠ 0)
    (hS : S ⊆ Icc 1 N) (hn : n ∈ S) :
    ∑ m ∈ S.erase n, |gramEntry q m n| ≤ (N : ℝ) * squarefreeMass q :=
  (gram_offdiag_row hS hn).trans
    (mul_le_mul_of_nonneg_left (divisorMass_le_squarefreeMass hq) (Nat.cast_nonneg _))

end MertensRH
