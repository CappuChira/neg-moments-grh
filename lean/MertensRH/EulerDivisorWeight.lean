import MertensRH.EulerConductorAlgebra
import MertensRH.EulerTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Track Z13 (13): the uniform, unconditional conductor-grouped bound. -/
namespace MertensRH
open Finset

/-- Higher prime powers can only decrease the positive Euler increment. -/
theorem euler_divisor_weight_le_prime_product {q : ℕ} (hq : 1 ≤ q) :
    (∑ l ∈ q.divisors, (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) ≤
      ∏ p ∈ q.primeFactors, (1 + eulerIncrement p) := by
  rw [euler_divisor_weight_identity hq]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpr : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hs : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hpr)
    positivity
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hm : 0 < q.factorization p := by
      apply Nat.pos_of_ne_zero
      apply Finsupp.mem_support_iff.mp
      rwa [Nat.support_factorization]
    have hphi : (p - 1 : ℕ) ≤ Nat.totient (p ^ q.factorization p) := by
      rw [Nat.totient_prime_pow hprime hm]
      exact Nat.le_mul_of_pos_left _ (pow_pos hprime.pos _)
    have hpr : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hphi' : (p : ℝ) - 1 ≤ (Nat.totient (p ^ q.factorization p) : ℝ) := by
      have hh : ((p - 1 : ℕ) : ℝ) ≤ (Nat.totient (p ^ q.factorization p) : ℝ) := by
        exact_mod_cast hphi
      simpa only [Nat.cast_sub hprime.one_le, Nat.cast_one] using hh
    have hs : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hpr)
    unfold eulerIncrement
    gcongr

/-- There is no log-log loss, even along primorials or when twice an odd number is the modulus. -/
theorem euler_divisor_weight_lt_ten {q : ℕ} (hq : 1 ≤ q) :
    (∑ l ∈ q.divisors, (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) < 10 :=
  (euler_divisor_weight_le_prime_product hq).trans_lt
    (prime_euler_product_lt_ten (fun _ hp => Nat.prime_of_mem_primeFactors hp))

end MertensRH
