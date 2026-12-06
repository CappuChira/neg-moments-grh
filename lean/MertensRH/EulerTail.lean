import MertensRH.EulerSmallPrimes
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. A telescoping, integer-majorized Euler-product tail. -/
namespace MertensRH
open Finset

private theorem increment_telescope {n : ℕ} (hn : 1024 < n) :
    eulerIncrement n ≤ (17 / 8 : ℝ) *
      (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n) := by
  let s := Real.sqrt ((n : ℝ) - 1)
  let t := Real.sqrt (n : ℝ)
  have hnr : (1025 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : s ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith only [hnr])
  have ht : t ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith only [hnr])
  have ht32 : 32 ≤ t := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num only [show (32 : ℝ) ^ 2 = 1024 by norm_num]; linarith only [hnr])
  have ht1 : 0 < t - 1 := by linarith only [ht32]
  have hratio : t ≤ (65 / 64 : ℝ) * s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hs, ht, hnr]
  have hb : t * (t + s) ≤ (17 / 8 : ℝ) * s * (t - 1) := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ t by positivity)
    have hh' := mul_nonneg hs0.le (show 0 ≤ 7 * t - 136 by linarith only [ht32])
    nlinarith only [hh, hh']
  have hid : 1 / s - 1 / t = 1 / (s * t * (t + s)) := by
    have ht0 : t ≠ 0 := ne_of_gt (by linarith only [ht32])
    have hts : t + s ≠ 0 := ne_of_gt (by positivity)
    field_simp
    nlinarith only [hs, ht]
  change 1 / (((n : ℝ) - 1) * (t - 1)) ≤ (17 / 8 : ℝ) * (1 / s - 1 / t)
  rw [hid, ← hs, mul_one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < s ^ 2 * (t - 1))
    (by positivity : 0 < s * t * (t + s))).mpr
  have hh := mul_le_mul_of_nonneg_left hb hs0.le
  convert hh using 1 <;> ring

private theorem telescope_sum {S : Finset ℕ} (hS : ∀ n ∈ S, 1024 < n) :
    ∑ n ∈ S, (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n) ≤ 1 / 32 := by
  let M := max 1024 (S.sup id)
  have hM : 1024 ≤ M := le_max_left _ _
  have hsub : S ⊆ Ico 1025 (M + 1) := by
    intro n hn
    exact mem_Ico.mpr ⟨hS n hn, Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hn).trans (le_max_right _ _))⟩
  have hnonneg (n : ℕ) (hn : n ∈ Ico 1025 (M + 1)) :
      0 ≤ 1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n := by
    have hn0 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by have := (mem_Ico.mp hn).1; omega)
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith only [hn0]))
      (Real.sqrt_le_sqrt (by linarith))
  have he : (∑ n ∈ Ico 1025 (M + 1),
      (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n)) =
      1 / 32 - 1 / Real.sqrt M := by
    have hh := Finset.sum_Ico_sub (M := ℝ) (f := fun n : ℕ => -(1 / Real.sqrt ((n : ℝ) - 1)))
      (show 1025 ≤ M + 1 by omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_sub_neg] at hh
    norm_num only [Nat.cast_ofNat, show Real.sqrt (1025 - 1 : ℝ) = 32 by norm_num] at hh
    exact hh
  calc
    _ ≤ ∑ n ∈ Ico 1025 (M + 1),
        (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnonneg n hn)
    _ = 1 / 32 - 1 / Real.sqrt M := he
    _ ≤ _ := sub_le_self _ (by positivity)

/-- All integers, rather than only primes, majorize the tail beyond 1024. -/
theorem euler_increment_tail {S : Finset ℕ} (hS : ∀ n ∈ S, 1024 < n) :
    ∑ n ∈ S, eulerIncrement n ≤ (17 / 256 : ℝ) := by
  calc
    _ ≤ ∑ n ∈ S, (17 / 8 : ℝ) *
        (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n) :=
      sum_le_sum (fun n hn => increment_telescope (hS n hn))
    _ = (17 / 8 : ℝ) * ∑ n ∈ S,
        (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt n) := (mul_sum _ _ _).symm
    _ ≤ (17 / 8 : ℝ) * (1 / 32) := by gcongr; exact telescope_sum hS
    _ = _ := by norm_num

/-- An unconditional bound for every finite set of primes. -/
theorem prime_euler_product_lt_ten {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (1 + eulerIncrement p) < 10 := by
  have hp (p : ℕ) (hp : p ∈ S) : 0 ≤ eulerIncrement p := by
    have hr : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
    have hs : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hr)
    unfold eulerIncrement
    positivity
  have hsmall := small_euler_product_bound (S := S.filter (fun p => p ≤ 1024))
    (fun p hp => ⟨hS p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have htail := euler_increment_tail (S := S.filter (fun p => ¬p ≤ 1024))
    (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have hg (p : ℕ) : 0 ≤ eulerIncrement p := by
    rcases p with _ | (_ | p)
    · norm_num [eulerIncrement]
    · norm_num [eulerIncrement]
    · have hpr : (1 : ℝ) < (p + 2 : ℕ) := by exact_mod_cast (show 1 < p + 2 by omega)
      have hs : 1 < Real.sqrt (p + 2 : ℕ) :=
        (Real.lt_sqrt (by norm_num)).mpr (by simpa using hpr)
      unfold eulerIncrement
      positivity
  have hprod := Real.prod_one_add_le_exp_sum
    (S.filter (fun p => ¬p ≤ 1024)) hg
  have hex : Real.exp (17 / 256 : ℝ) < (256 / 239 : ℝ) := by
    have hh := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 17 / 256)
      (by norm_num : (17 / 256 : ℝ) < 1)
    norm_num at hh ⊢
    exact hh
  have htailprod : ∏ p ∈ S.filter (fun p => ¬p ≤ 1024), (1 + eulerIncrement p) < 256 / 239 :=
    (hprod.trans (Real.exp_le_exp.mpr htail)).trans_lt hex
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ 1024)]
  calc
    _ < (28 / 3 : ℝ) * (256 / 239) :=
      mul_lt_mul hsmall htailprod.le
        (prod_pos fun p _ => by linarith only [hg p])
        (by norm_num)
    _ < 10 := by norm_num

end MertensRH
