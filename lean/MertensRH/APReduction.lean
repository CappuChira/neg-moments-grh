import MertensRH.APArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Exact divisor and gcd reduction for completely multiplicative sums. -/
namespace MertensRH
open Finset

private theorem ap_mod_mul_iff (d q a m : ℕ) (hd : d ≠ 0)
    (hdq : d ∣ q) (hda : d ∣ a) :
    (d * m) % q = a % q ↔ m % (q / d) = (a / d) % (q / d) := by
  change Nat.ModEq q (d * m) a ↔ Nat.ModEq (q / d) m (a / d)
  simpa only [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hda] using
    (Nat.ModEq.mul_left_cancel_iff' (a := m) (b := a / d) (m := q / d) hd)

/-- Dividing a progression by any common positive divisor is exact. -/
theorem apSum_divisor_reduction (coeff : ℕ → ℝ)
    (hmul : ∀ m n, coeff (m * n) = coeff m * coeff n)
    (x : ℝ) (q a d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (hda : d ∣ a) :
    apSum coeff x q a = coeff d * apSum coeff (x / d) (q / d) (a / d) := by
  unfold apSum
  rw [Nat.floor_div_natCast, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun m _ => d * m)
  · intro m hm
    obtain ⟨hmI, hmR⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
      · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmN
    · exact (ap_mod_mul_iff d q a m hd.ne' hdq hda).mpr hmR
  · intro m _ n _ hmn
    exact Nat.eq_of_mul_eq_mul_left hd hmn
  · intro n hn
    obtain ⟨hnI, hnR⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    have hdn : d ∣ n := (show Nat.ModEq q n a from hnR).dvd_iff hdq |>.mpr hda
    have hnEq : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨n / d, ?_, hnEq⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd
      · exact Nat.div_le_div_right hnN
    · apply (ap_mod_mul_iff d q a (n / d) hd.ne' hdq hda).mp
      simpa only [hnEq] using hnR
  · intro m _
    exact (hmul d m).symm

/-- Gcd reduction holds for all real cutoffs, hence also for nonnegative cutoffs. -/
theorem apSum_gcd_reduction (coeff : ℕ → ℝ)
    (hmul : ∀ m n, coeff (m * n) = coeff m * coeff n)
    (x : ℝ) (q a : ℕ) (hq : 1 ≤ q) :
    apSum coeff x q a = coeff (Nat.gcd a q) *
      apSum coeff (x / Nat.gcd a q) (q / Nat.gcd a q) (a / Nat.gcd a q) := by
  apply apSum_divisor_reduction coeff hmul
  · exact Nat.gcd_pos_of_pos_right a (by omega)
  · exact Nat.gcd_dvd_right a q
  · exact Nat.gcd_dvd_left a q

/-- Liouville is completely multiplicative, so its gcd factor is exact. -/
theorem liouville_apSum_gcd_reduction (x : ℝ) (q a : ℕ) (hq : 1 ≤ q) :
    apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a =
      (ArithmeticFunction.liouville (Nat.gcd a q) : ℝ) *
      apSum (fun n => (ArithmeticFunction.liouville n : ℝ))
        (x / Nat.gcd a q) (q / Nat.gcd a q) (a / Nat.gcd a q) := by
  apply apSum_gcd_reduction _ _ x q a hq
  intro m n
  push_cast [ArithmeticFunction.liouville_apply_mul]
  rfl

end MertensRH
