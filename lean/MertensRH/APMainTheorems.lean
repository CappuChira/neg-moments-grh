import MertensRH.APReduction
import MertensRH.EulerDivisorWeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Conditional Track Z13 progression bounds.

The analytic field below is a conductor-grouped absolute Perron estimate for a
single modulus. No implication from GRH to this field is asserted or formalized.
The theorems assemble this explicit input with unconditional conductor algebra
and a finite counting bound. In particular, they do not construct the input for
the actual Möbius coefficients.
-/
namespace MertensRH
open Finset

/-- The analytic input retains the complete conductor sum, rather than storing
its final uniform progression consequence. -/
structure APCharacterPerronInputs (g : ℕ → ℝ) : Prop where
  coefficient_bound : ∀ n, |g n| ≤ 1
  conductor_perron : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧
    ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ,
      1 ≤ q → x ^ δ ≤ (q : ℝ) → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
      |apSum g x q a| ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        (1 + ∑ l ∈ q.divisors,
          (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l)

/-- The zero coefficient supplies an explicit model of the generic interface.
This makes no assertion that the Möbius specialization is inhabited. -/
theorem zero_apCharacterPerronInputs : APCharacterPerronInputs (fun _ => 0) := by
  constructor
  · intro n
    norm_num
  · intro δ _
    refine ⟨0, le_rfl, 3, le_rfl, ?_⟩
    intro x _ q a _ _ _ _
    simp [apSum]

/-- The conductor estimate handles q ≤ √x; the counting estimate handles q > √x. -/
theorem ap_unit_polylog_of_weight_bound (g : ℕ → ℝ) (p : APCharacterPerronInputs g)
    (hweight : ∀ q : ℕ, 1 ≤ q →
      (∑ l ∈ q.divisors,
        (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) < 10)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) → Nat.Coprime a q →
        |apSum g x q a| ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  obtain ⟨K, hK, x0, hx0, hP⟩ := p.conductor_perron δ hδ
  refine ⟨11 * K + 2, by linarith only [hK], max x0 (Real.exp 1),
    hx0.trans (le_max_left _ _), ?_⟩
  intro x hx q a hxq hcop
  have hxbase : x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hx0, hxbase]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxnonneg : 0 ≤ x := hxpos.le
  have hqpos : (0 : ℝ) < q := (Real.rpow_pos_of_pos hxpos δ).trans_le hxq
  have hq : 1 ≤ q := by
    have ht : 0 < q := by exact_mod_cast hqpos
    omega
  have hS : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hx)
  have hL : 1 ≤ (Real.log x) ^ (5 / 4 : ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlog
        (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hscale : 0 ≤ Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
    mul_nonneg hS (zero_le_one.trans hL)
  by_cases hsmall : (q : ℝ) ≤ Real.sqrt x
  · have hW := hweight q hq
    calc
      |apSum g x q a| ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          (1 + ∑ l ∈ q.divisors,
            (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) :=
        hP x hxbase q a hq hxq hsmall hcop
      _ ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * 11 :=
        mul_le_mul_of_nonneg_left (by linarith only [hW]) (by positivity)
      _ = (11 * K) * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) := by ring
      _ ≤ (11 * K + 2) * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale
      _ = _ := by ring
  · have hlarge : Real.sqrt x < (q : ℝ) := lt_of_not_ge hsmall
    have hdiv : x / q ≤ Real.sqrt x := by
      apply (div_le_iff₀ hqpos).mpr
      calc
        x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxnonneg).symm
        _ ≤ Real.sqrt x * q := mul_le_mul_of_nonneg_left hlarge.le hS
    have hS1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
    have hC : 2 ≤ 11 * K + 2 := by linarith only [hK]
    have hCS : 0 ≤ (11 * K + 2) * Real.sqrt x := by positivity
    calc
      |apSum g x q a| ≤ 1 + x / q := abs_apSum_le g x q a hx1 hq p.coefficient_bound
      _ ≤ 2 * Real.sqrt x := by linarith only [hdiv, hS1]
      _ ≤ (11 * K + 2) * Real.sqrt x := mul_le_mul_of_nonneg_right hC hS
      _ ≤ (11 * K + 2) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hCS

/-- The unconditional Euler weight removes the entire conductor loss. -/
theorem ap_unit_polylog (g : ℕ → ℝ) (p : APCharacterPerronInputs g)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) → Nat.Coprime a q →
        |apSum g x q a| ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  exact ap_unit_polylog_of_weight_bound g p
    (fun _ hq => euler_divisor_weight_lt_ten hq) δ hδ

/-- Conditional Möbius conclusion. The actual analytic input remains a premise. -/
theorem z13_ap_mobius_polylog
    (p : APCharacterPerronInputs (fun n => (ArithmeticFunction.moebius n : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) → Nat.Coprime a q →
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  exact ap_unit_polylog _ p δ hδ

end MertensRH
