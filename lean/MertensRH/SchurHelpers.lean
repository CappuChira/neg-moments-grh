import MertensRH.HFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Finite Schur algebra and the exact squarefree divisor count. -/
namespace MertensRH
open Finset

theorem log_two_lt_four_fifths : Real.log 2 < (4 / 5 : ℝ) := by
  linarith only [Real.log_two_lt_d9]

theorem schur_quadratic {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (b : ι → ℝ)
    (R : ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsym : ∀ i j, W i j = W j i)
    (hrow : ∀ i, ∑ j, W i j ≤ R) :
    ∑ i, ∑ j, W i j * b i * b j ≤ R * ∑ i, (b i) ^ 2 := by
  have hpoint (i j : ι) : W i j * b i * b j ≤
      (W i j * (b i) ^ 2 + W i j * (b j) ^ 2) / 2 := by
    nlinarith only [mul_nonneg (hW i j) (sq_nonneg (b i - b j))]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hpoint i j
  have hfirst : (∑ i, ∑ j, W i j * (b i) ^ 2) ≤ R * ∑ i, (b i) ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hsecond : (∑ i, ∑ j, W i j * (b j) ^ 2) = ∑ i, ∑ j, W i j * (b i) ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hsym j i]
  simp only [add_div, sum_add_distrib, ← sum_div] at hh
  rw [hsecond] at hh
  linarith only [hh, hfirst]

theorem schur_quadratic_on {ι : Type*} (S : Finset ι) (W : ι → ι → ℝ) (b : ι → ℝ)
    (R : ℝ) (hW : ∀ i j, 0 ≤ W i j) (hsym : ∀ i j, W i j = W j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, W i j ≤ R) :
    ∑ i ∈ S, ∑ j ∈ S, W i j * b i * b j ≤ R * ∑ i ∈ S, (b i) ^ 2 := by
  have hpoint (i j : ι) : W i j * b i * b j ≤
      (W i j * (b i) ^ 2 + W i j * (b j) ^ 2) / 2 := by
    nlinarith only [mul_nonneg (hW i j) (sq_nonneg (b i - b j))]
  have hh := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => hpoint i j
  have hfirst : (∑ i ∈ S, ∑ j ∈ S, W i j * (b i) ^ 2) ≤ R * ∑ i ∈ S, (b i) ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have hsecond : (∑ i ∈ S, ∑ j ∈ S, W i j * (b j) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, W i j * (b i) ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hsym j i]
  simp only [add_div, sum_add_distrib, ← sum_div] at hh
  rw [hsecond] at hh
  linarith only [hh, hfirst]

theorem squarefree_divisor_mass {q : ℕ} (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| =
      (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors q).toFinset.card := by
  have he (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| =
      if Squarefree d then (1 : ℝ) else 0 := by
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
    split_ifs <;> norm_num
  simp_rw [he]
  rw [← sum_filter, Nat.sum_divisors_filter_squarefree hq]
  simp

theorem floor_row_budget {N n d : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d) :
    (((n - 1) / d + (N - n) / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (le_div_iff₀ hd0).mpr
  have h1 := Nat.div_mul_le_self (n - 1) d
  have h2 := Nat.div_mul_le_self (N - n) d
  have hn' : n - 1 + (N - n) ≤ N := by omega
  have hh : ((n - 1) / d + (N - n) / d) * d ≤ N := by
    nlinarith only [h1, h2, hn']
  exact_mod_cast hh

end MertensRH
