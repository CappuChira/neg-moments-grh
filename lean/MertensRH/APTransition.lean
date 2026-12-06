import MertensRH.APMainTheorems

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Conditional conductor-grouped Perron transition estimates.
The nonnegative absolute Perron budget, its domination of unit-class sums, and
its two quantitative conductor bounds are analytic assumptions. This module
neither derives them from GRH nor constructs them for actual Möbius or Liouville
coefficients. The unconditional Euler bound and counting bound assemble them. -/
namespace MertensRH
open Finset

/-- A typed absolute Perron budget with both quantitative conductor-grouped
estimates. The complete conductor sum remains visible in each analytic bound. -/
structure APTransitionInputs (g : ℕ → ℝ) where
  absolutePerron : ℝ → ℕ → ℝ
  absolutePerron_nonneg : ∀ x q, 0 ≤ absolutePerron x q
  K : ℝ
  K_nonneg : 0 ≤ K
  B : ℝ
  B_nonneg : 0 ≤ B
  x0 : ℝ
  x0_ge_three : 3 ≤ x0
  coefficient_bound : ∀ n, |g n| ≤ 1
  ap_le_absolutePerron : ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
      |apSum g x q a| ≤ absolutePerron x q
  conductor_grouped_coarse : ∀ x : ℝ, x0 ≤ x → ∀ q : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.sqrt x →
      absolutePerron x q ≤ K * Real.sqrt x *
        Real.exp (B * Real.sqrt (Real.log x) / Real.log (Real.log x)) *
        (1 + ∑ l ∈ q.divisors,
          (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l)
  conductor_grouped_sharp : ∀ x : ℝ, x0 ≤ x → ∀ q : ℕ,
    1 ≤ q → (q : ℝ) ≤ Real.sqrt x →
      absolutePerron x q ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (B * Real.log x / Real.log (2 * (q : ℝ))) *
        (1 + ∑ l ∈ q.divisors,
          (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l)

/-- An explicit zero-budget model; no actual arithmetic input is asserted. -/
noncomputable def zero_apTransitionInputs : APTransitionInputs (fun _ => 0) where
  absolutePerron := fun _ _ => 0
  absolutePerron_nonneg := by intros; exact le_rfl
  K := 0
  K_nonneg := le_rfl
  B := 0
  B_nonneg := le_rfl
  x0 := 3
  x0_ge_three := le_rfl
  coefficient_bound := by intro n; norm_num
  ap_le_absolutePerron := by intros; simp [apSum]
  conductor_grouped_coarse := by intros; simp
  conductor_grouped_sharp := by intros; simp

theorem apTransition_inputs_inhabited : Nonempty (APTransitionInputs (fun _ => 0)) :=
  ⟨zero_apTransitionInputs⟩

private theorem conductor_weight_absorb (q : ℕ) (hq : 1 ≤ q)
    (A : ℝ) (hA : 0 ≤ A) :
    A * (1 + ∑ l ∈ q.divisors,
      (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) ≤ 11 * A := by
  have hw := euler_divisor_weight_lt_ten hq
  calc
    _ ≤ A * 11 := mul_le_mul_of_nonneg_left (by linarith only [hw]) hA
    _ = 11 * A := mul_comm _ _

theorem ap_transition_analytic_bounds (g : ℕ → ℝ) (p : APTransitionInputs g)
    (x : ℝ) (hx : p.x0 ≤ x) (q a : ℕ) (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ Real.sqrt x) (hcop : Nat.Coprime a q) :
    |apSum g x q a| ≤ 11 * p.K * Real.sqrt x *
      Real.exp (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x)) ∧
    |apSum g x q a| ≤ 11 * p.K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
      Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ))) := by
  have hK := p.K_nonneg
  have hx1 : 1 ≤ x := by linarith only [p.x0_ge_three, hx]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hbridge := p.ap_le_absolutePerron x hx q a hq hqx hcop
  constructor
  · calc
      _ ≤ p.absolutePerron x q := hbridge
      _ ≤ _ := p.conductor_grouped_coarse x hx q hq hqx
      _ ≤ 11 * (p.K * Real.sqrt x *
          Real.exp (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x))) :=
        conductor_weight_absorb q hq _ (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ p.absolutePerron x q := hbridge
      _ ≤ _ := p.conductor_grouped_sharp x hx q hq hqx
      _ ≤ 11 * (p.K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ)))) :=
        conductor_weight_absorb q hq _ (by positivity)
      _ = _ := by ring

/-- The three bounds are combined without discarding the exact counting bound. -/
theorem ap_transition_min (g : ℕ → ℝ) (p : APTransitionInputs g)
    (x : ℝ) (hx : p.x0 ≤ x) (q a : ℕ) (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ Real.sqrt x) (hcop : Nat.Coprime a q) :
    |apSum g x q a| ≤ min (1 + x / q)
      (min (11 * p.K * Real.sqrt x *
        Real.exp (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x)))
      (11 * p.K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ))))) := by
  have hx1 : 1 ≤ x := by linarith only [p.x0_ge_three, hx]
  obtain ⟨hcoarse, hsharp⟩ := ap_transition_analytic_bounds g p x hx q a hq hqx hcop
  exact le_min (abs_apSum_le g x q a hx1 hq p.coefficient_bound) (le_min hcoarse hsharp)

/-- The same envelope includes the entire large-modulus counting range. -/
theorem ap_transition_all_moduli (g : ℕ → ℝ) (p : APTransitionInputs g)
    (x : ℝ) (hx : p.x0 ≤ x) (q a : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    |apSum g x q a| ≤ if (q : ℝ) ≤ Real.sqrt x then
      min (1 + x / q) (min (11 * p.K * Real.sqrt x *
        Real.exp (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x)))
      (11 * p.K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ)))))
      else 1 + x / q := by
  split_ifs with hqx
  · exact ap_transition_min g p x hx q a hq hqx hcop
  · exact abs_apSum_le g x q a (by linarith only [p.x0_ge_three, hx]) hq p.coefficient_bound

/-- A single minimum is valid for every modulus: beyond √x both analytic
expressions dominate the counting estimate after the harmless constant increase. -/
theorem ap_transition_unified_min (g : ℕ → ℝ) (p : APTransitionInputs g)
    (x : ℝ) (hx : max p.x0 (Real.exp 1) ≤ x) (q a : ℕ)
    (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    |apSum g x q a| ≤ min (1 + x / q)
      (min ((11 * p.K + 2) * Real.sqrt x *
        Real.exp (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x)))
      ((11 * p.K + 2) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ))))) := by
  have hK := p.K_nonneg
  have hB := p.B_nonneg
  have hxbase : p.x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [p.x0_ge_three, hxbase]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hX1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr
    ((le_max_right _ _).trans hx)
  have hS : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hL : 1 ≤ (Real.log x) ^ (5 / 4 : ℝ) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by norm_num : (0 : ℝ) ≤ 1) hX1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hL0 := zero_le_one.trans hL
  have hC : 2 ≤ 11 * p.K + 2 := by linarith only [hK]
  have hCS : 0 ≤ (11 * p.K + 2) * Real.sqrt x := by positivity
  have hcount := abs_apSum_le g x q a hx1 hq p.coefficient_bound
  apply le_min hcount
  by_cases hsmall : (q : ℝ) ≤ Real.sqrt x
  · obtain ⟨hc, hs⟩ := ap_transition_analytic_bounds g p x hxbase q a hq hsmall hcop
    have hm : 11 * p.K * Real.sqrt x ≤ (11 * p.K + 2) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    apply le_min
    · exact hc.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    · exact hs.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm hL0) (Real.exp_pos _).le)
  · have hlarge : Real.sqrt x < (q : ℝ) := lt_of_not_ge hsmall
    have hqpos : (0 : ℝ) < q := lt_of_le_of_lt hS hlarge
    have hdiv : x / q ≤ Real.sqrt x := by
      apply (div_le_iff₀ hqpos).mpr
      calc
        x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxpos.le).symm
        _ ≤ Real.sqrt x * q := mul_le_mul_of_nonneg_left hlarge.le hS
    have hbase : |apSum g x q a| ≤ (11 * p.K + 2) * Real.sqrt x := by
      calc
        _ ≤ 1 + x / q := hcount
        _ ≤ 2 * Real.sqrt x := by linarith only [hdiv, Real.one_le_sqrt.mpr hx1]
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hS
    have hec : 1 ≤ Real.exp
        (p.B * Real.sqrt (Real.log x) / Real.log (Real.log x)) :=
      Real.one_le_exp_iff.mpr (div_nonneg
        (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.log_nonneg hX1))
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have heS : 1 ≤ Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ))) :=
      Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg hB (zero_le_one.trans hX1))
        (Real.log_nonneg (by linarith only [hq1])))
    apply le_min
    · exact hbase.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hec hCS)
    · apply hbase.trans
      calc
        _ ≤ (11 * p.K + 2) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hCS
        _ ≤ _ := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left heS (mul_nonneg hCS hL0)

/-- A quantitative absorption of the polylogarithm, valid already for X ≥ 1. -/
theorem polylog_conductor_exponential_bound (X γ c B Q : ℝ) (hX : 1 ≤ X)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hQ : c * X ^ γ ≤ Q) :
    X ^ (5 / 4 : ℝ) * Real.exp (B * X / Q) ≤
      Real.exp (((5 / 4 : ℝ) / (1 - γ) + B / c) * X ^ (1 - γ)) := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hβ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow1 : 1 ≤ X ^ γ := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX hγ0
  have hden : 0 < c * X ^ γ :=
    lt_of_lt_of_le hc (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hc.le)
  have hdiv : B * X / Q ≤ (B / c) * X ^ (1 - γ) := by
    calc
      _ ≤ B * X / (c * X ^ γ) :=
        div_le_div_of_nonneg_left (mul_nonneg hB hXp.le) hden hQ
      _ = (B / c) * (X / X ^ γ) := by field_simp
      _ = (B / c) * X ^ (1 - γ) := by rw [Real.rpow_sub hXp, Real.rpow_one]
  have hlog : Real.log X * (5 / 4 : ℝ) ≤
      ((5 / 4 : ℝ) / (1 - γ)) * X ^ (1 - γ) := by
    calc
      _ ≤ (X ^ (1 - γ) / (1 - γ)) * (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hXp.le hβ) (by norm_num)
      _ = _ := by ring
  rw [Real.rpow_def_of_pos hXp (5 / 4 : ℝ), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ((5 / 4 : ℝ) / (1 - γ)) * X ^ (1 - γ) +
        (B / c) * X ^ (1 - γ) := add_le_add hlog hdiv
    _ = _ := by ring

/-- If log(2q) ≥ c (log x)^γ with 1/2 < γ < 1, the conductor exponent and
polylogarithm combine into exp(C (log x)^(1-γ)); q > √x is counted directly. -/
theorem z13_ap_subpolynomial_transition (g : ℕ → ℝ) (p : APTransitionInputs g)
    (γ : ℝ) (hγ0 : (1 / 2 : ℝ) < γ) (hγ1 : γ < 1) (c : ℝ) (hc : 0 < c) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q →
        c * (Real.log x) ^ γ ≤ Real.log (2 * (q : ℝ)) → Nat.Coprime a q →
          |apSum g x q a| ≤ C0 * Real.sqrt x *
            Real.exp (C * (Real.log x) ^ (1 - γ)) := by
  have hK := p.K_nonneg
  have hB := p.B_nonneg
  let E := (5 / 4 : ℝ) / (1 - γ) + p.B / c
  have hE : 0 < E := add_pos_of_pos_of_nonneg
    (div_pos (by norm_num) (sub_pos.mpr hγ1)) (div_nonneg hB hc.le)
  refine ⟨11 * p.K + 2, by linarith only [hK], E, hE,
    max p.x0 (Real.exp 1), p.x0_ge_three.trans (le_max_left _ _), ?_⟩
  intro x hx q a hq hQ hcop
  have hxbase : p.x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [p.x0_ge_three, hxbase]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hX1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr
    ((le_max_right _ _).trans hx)
  have hS : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  by_cases hsmall : (q : ℝ) ≤ Real.sqrt x
  · have hb := (ap_transition_analytic_bounds g p x hxbase q a hq hsmall hcop).2
    have he := polylog_conductor_exponential_bound (Real.log x) γ c p.B
      (Real.log (2 * (q : ℝ))) hX1 (by linarith only [hγ0]) hγ1 hc hB hQ
    calc
      _ ≤ 11 * p.K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ))) := hb
      _ = (11 * p.K * Real.sqrt x) * ((Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (p.B * Real.log x / Real.log (2 * (q : ℝ)))) := by ring
      _ ≤ (11 * p.K * Real.sqrt x) * Real.exp (E * (Real.log x) ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ (11 * p.K + 2) * Real.sqrt x * Real.exp (E * (Real.log x) ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS)
          (Real.exp_pos _).le
  · have hlarge : Real.sqrt x < (q : ℝ) := lt_of_not_ge hsmall
    have hqpos : (0 : ℝ) < q := lt_of_le_of_lt hS hlarge
    have hdiv : x / q ≤ Real.sqrt x := by
      apply (div_le_iff₀ hqpos).mpr
      calc
        x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxpos.le).symm
        _ ≤ Real.sqrt x * q := mul_le_mul_of_nonneg_left hlarge.le hS
    have hExp : 1 ≤ Real.exp (E * (Real.log x) ^ (1 - γ)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hE.le (Real.rpow_nonneg (zero_le_one.trans hX1) _))
    calc
      _ ≤ 1 + x / q := abs_apSum_le g x q a hx1 hq p.coefficient_bound
      _ ≤ 2 * Real.sqrt x := by linarith only [hdiv, Real.one_le_sqrt.mpr hx1]
      _ ≤ (11 * p.K + 2) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (by linarith only [hK]) hS
      _ ≤ (11 * p.K + 2) * Real.sqrt x * Real.exp (E * (Real.log x) ^ (1 - γ)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (by positivity)

end MertensRH
