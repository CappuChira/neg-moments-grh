import MertensRH.SchurHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Exact off-diagonal residue counts in an integer interval. -/
namespace MertensRH
open Finset

def leftResidues (N n d : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun m => m < n ∧ d ∣ n - m)
def rightResidues (N n d : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun m => n < m ∧ d ∣ m - n)
def offResidues (N n d : ℕ) : Finset ℕ := leftResidues N n d ∪ rightResidues N n d

theorem leftResidues_card (N n : ℕ) {d : ℕ} (_hd : 0 < d) :
    (leftResidues N n d).card ≤ (n - 1) / d := by
  have hc := card_le_card_of_injOn (s := leftResidues N n d) (t := Icc 1 ((n - 1) / d))
    (fun m => (n - m) / d) (by
      intro m hm
      obtain ⟨hmN, hmn, hdiv⟩ := mem_filter.mp hm
      have hm1 := (mem_Icc.mp hmN).1
      have he := Nat.div_mul_cancel hdiv
      apply mem_Icc.mpr
      constructor
      · by_contra! hh
        have hz : (n - m) / d = 0 := by
          have hh0 : (n - m) / d < (1 : ℕ) := hh
          exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh0)
        rw [hz] at he
        omega
      · exact Nat.div_le_div_right (by omega : n - m ≤ n - 1)) (by
      intro m hm k hk heq
      obtain ⟨_, hmn, hdivm⟩ := mem_filter.mp hm
      obtain ⟨_, hkn, hdivk⟩ := mem_filter.mp hk
      have he1 := Nat.div_mul_cancel hdivm
      have he2 := Nat.div_mul_cancel hdivk
      dsimp only at heq
      rw [heq] at he1
      omega)
  simpa using hc

theorem rightResidues_card {N n d : ℕ} (_hn : 1 ≤ n) (_hd : 0 < d) :
    (rightResidues N n d).card ≤ (N - n) / d := by
  have hc := card_le_card_of_injOn (s := rightResidues N n d) (t := Icc 1 ((N - n) / d))
    (fun m => (m - n) / d) (by
      intro m hm
      obtain ⟨hmN, hmn, hdiv⟩ := mem_filter.mp hm
      have hmN' := (mem_Icc.mp hmN).2
      have he := Nat.div_mul_cancel hdiv
      apply mem_Icc.mpr
      constructor
      · by_contra! hh
        have hz : (m - n) / d = 0 := by
          have hh0 : (m - n) / d < (1 : ℕ) := hh
          exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh0)
        rw [hz] at he
        omega
      · exact Nat.div_le_div_right (by omega : m - n ≤ N - n)) (by
      intro m hm k hk heq
      obtain ⟨_, hmn, hdivm⟩ := mem_filter.mp hm
      obtain ⟨_, hkn, hdivk⟩ := mem_filter.mp hk
      have he1 := Nat.div_mul_cancel hdivm
      have he2 := Nat.div_mul_cancel hdivk
      dsimp only at heq
      rw [heq] at he1
      omega)
  simpa using hc

theorem offResidues_card {N n d : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d) :
    ((offResidues N n d).card : ℝ) ≤ (N : ℝ) / d := by
  have hd0 : 0 < d := by omega
  have hc : (offResidues N n d).card ≤ (n - 1) / d + (N - n) / d :=
    (card_union_le _ _).trans (Nat.add_le_add (leftResidues_card N n hd0)
      (rightResidues_card hn hd0))
  exact (by exact_mod_cast hc : ((offResidues N n d).card : ℝ) ≤
    (((n - 1) / d + (N - n) / d : ℕ) : ℝ)).trans (floor_row_budget hn hnN hd)

end MertensRH
