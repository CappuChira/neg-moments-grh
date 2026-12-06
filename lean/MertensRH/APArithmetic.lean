import MertensRH.ArithmeticCoefficients
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semifield

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Finite arithmetic-progression sums and their elementary bound. -/
namespace MertensRH
open Finset

noncomputable def apSum (coeff : ℕ → ℝ) (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n % q = a % q), coeff n

/-- The number of terms is at most one plus the quotient of the endpoint. -/
theorem apSum_card_le (N q a : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n % q = a % q)).card ≤ N / q + 1 := by
  let s := (Finset.Icc 1 N).filter (fun n => n % q = a % q)
  calc
    s.card ≤ (Finset.range (N / q + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => n / q)
      · intro n hn
        have hn' := (Finset.mem_filter.mp hn).1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Finset.mem_Icc.mp hn').2))
      · intro m hm n hn hmn
        exact Nat.ext_div_modEq hmn
          ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm)
    _ = N / q + 1 := Finset.card_range _

/-- A unit-bounded coefficient has the unconditional progression bound. -/
theorem abs_apSum_le (coeff : ℕ → ℝ) (x : ℝ) (q a : ℕ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hcoeff : ∀ n, |coeff n| ≤ 1) :
    |apSum coeff x q a| ≤ 1 + x / q := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold apSum
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n % q = a % q),
        |coeff n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n % q = a % q),
        (1 : ℝ) := Finset.sum_le_sum (fun n _ => hcoeff n)
    _ = (((Finset.Icc 1 (Nat.floor x)).filter
        (fun n => n % q = a % q)).card : ℝ) := by simp
    _ ≤ ((Nat.floor x / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast apSum_card_le (Nat.floor x) q a
    _ = (Nat.floor x / q : ℕ) + (1 : ℝ) := by push_cast; rfl
    _ ≤ x / q + 1 := add_le_add
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx0) hq0.le)) le_rfl
    _ = 1 + x / q := add_comm _ _

end MertensRH
