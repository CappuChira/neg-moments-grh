import MertensRH.SchurHelpers
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum.NatSqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-! Author: Anon. Exact rational certification of the small Euler factors. -/
namespace MertensRH
open Finset

private def smallPrimeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
    109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
    269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
    353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
    523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
    709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
    811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
    907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
    1009, 1013, 1019, 1021]
private theorem smallPrimeList_nodup : smallPrimeList.Nodup := by decide +kernel
private def smallPrimes : Finset ℕ := ⟨smallPrimeList, smallPrimeList_nodup⟩
private def sqrtLower (p : ℕ) : ℚ := (Nat.sqrt (p * 1000000) : ℚ) / 1000
private def smallFactor (p : ℕ) : ℚ :=
  1 + 1 / (((p : ℚ) - 1) * (sqrtLower p - 1))

private theorem smallPrimes_complete :
    ∀ p : Fin 1025, p.val.Prime → p.val ∈ smallPrimes := by
  intro ⟨p, hp⟩
  dsimp
  interval_cases p <;> (solve | (intro h; norm_num at h) | norm_num [smallPrimes, smallPrimeList])
private theorem smallPrimes_brackets :
    ∀ p ∈ smallPrimes, 1 < sqrtLower p ∧ (sqrtLower p) ^ 2 ≤ (p : ℚ) := by
  norm_num [smallPrimes, smallPrimeList, sqrtLower]
private theorem smallPrimes_product :
    (∏ p ∈ smallPrimes, smallFactor p) < (28 / 3 : ℚ) := by
  norm_num [smallPrimes, smallPrimeList, smallFactor, sqrtLower]

/-- The common positive increment in the unconditional Euler majorant. -/
noncomputable def eulerIncrement (p : ℕ) : ℝ :=
  1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))

/-- A finite exact certificate; no numerical approximation enters the proof. -/
theorem small_euler_product_bound {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 1024) :
    ∏ p ∈ S, (1 + eulerIncrement p) < (28 / 3 : ℝ) := by
  have hsub : S ⊆ smallPrimes := by
    intro p hp
    exact smallPrimes_complete ⟨p, by have h := (hS p hp).2; omega⟩ (hS p hp).1
  have hrat (p : ℕ) (hp : p ∈ smallPrimes) :
      1 ≤ (smallFactor p : ℝ) ∧ 1 + eulerIncrement p ≤ (smallFactor p : ℝ) := by
    obtain ⟨hl, hs⟩ := smallPrimes_brackets p hp
    have hlr : (1 : ℝ) < (sqrtLower p : ℝ) := by exact_mod_cast hl
    have hsr : (sqrtLower p : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hs
    have hp1 : (1 : ℝ) < p := by nlinarith only [hlr, hsr]
    have hsqrt : (sqrtLower p : ℝ) ≤ Real.sqrt p :=
      (Real.le_sqrt (by linarith only [hlr]) (by positivity)).mpr hsr
    have hd : 0 < ((p : ℝ) - 1) * ((sqrtLower p : ℝ) - 1) := by positivity
    have hcast : (smallFactor p : ℝ) =
        1 + 1 / (((p : ℝ) - 1) * ((sqrtLower p : ℝ) - 1)) := by
      simp only [smallFactor, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_mul,
        Rat.cast_sub, Rat.cast_natCast]
    rw [hcast]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · unfold eulerIncrement
      gcongr
  calc
    _ ≤ ∏ p ∈ S, (smallFactor p : ℝ) :=
      Finset.prod_le_prod₀ (fun p hp => by
        have hpr : (1 : ℝ) < p := by exact_mod_cast (hS p hp).1.one_lt
        have hs : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hpr)
        unfold eulerIncrement
        positivity) (fun p hp => (hrat p (hsub hp)).2)
    _ ≤ ∏ p ∈ smallPrimes, (smallFactor p : ℝ) :=
      prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p hp => ((hrat p (hsub hp)).1).trans' zero_le_one)
        (fun p hp _ => (hrat p hp).1)
    _ < _ := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr smallPrimes_product
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_prod] at hh
      exact hh

end MertensRH
