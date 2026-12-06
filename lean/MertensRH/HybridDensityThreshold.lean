import MertensRH.HybridDensityArithmetic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Explicit large-parameter estimates for primitive-family density. -/
namespace MertensRH

private lemma log_two_lt_seven_tenths : Real.log 2 < (7 : ℝ) / 10 :=
  Real.log_two_lt_d9.trans (by norm_num)

private lemma log_hundred_lt_five : Real.log 100 < (5 : ℝ) := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 100)
    (by norm_num : (100 : ℝ) < 2 ^ 7)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_two_lt_seven_tenths]

private lemma log_large_le {s : ℝ} (hs : 100 ≤ s) :
    Real.log s + 1 ≤ (3 : ℝ) / 50 * s := by
  have hs0 : 0 < s := by linarith only [hs]
  have h := Real.log_le_sub_one_of_pos (div_pos hs0 (by norm_num : (0 : ℝ) < 100))
  rw [Real.log_div hs0.ne' (by norm_num)] at h
  linarith only [h, log_hundred_lt_five, hs]

private lemma factorial_log_lower (r : ℕ) :
    (r : ℝ) * (Real.log r - 1) ≤ Real.log (r.factorial : ℝ) := by
  by_cases hr : r = 0
  · subst r; norm_num
  have h := Stirling.le_log_factorial_stirling hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hlog := Real.log_nonneg hr1
  have hpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith only [Real.two_le_pi])
  linarith only [h, hlog, hpi]

/-- The factorial obstruction gives the explicit `1.1 D / log D` bound. -/
theorem omega_lt_explicit_threshold {q r : ℕ} {D : ℝ}
    (hq : 0 < q) (hfactorial : r.factorial ≤ q)
    (hqD : Real.log q ≤ D) (hD : 100 ≤ Real.log D) :
    (r : ℝ) < (11 : ℝ) / 10 * D / Real.log D := by
  have hD0 : 0 < D := by
    by_contra h
    have hDn : 0 ≤ D := (Real.log_nonneg (by exact_mod_cast hq)).trans hqD
    have heq : D = 0 := le_antisymm (le_of_not_gt h) hDn
    simp only [heq, Real.log_zero] at hD
    linarith only [hD]
  have hs0 : 0 < Real.log D := by linarith only [hD]
  have hsmall := log_large_le hD
  have hfac : (r : ℝ) * (Real.log r - 1) ≤ D :=
    (factorial_log_lower r).trans ((Real.log_le_log (by positivity)
      (by exact_mod_cast hfactorial)).trans hqD)
  by_contra h
  have hr : (11 : ℝ) / 10 * D / Real.log D ≤ r := le_of_not_gt h
  have hr0 : (0 : ℝ) < r := (div_pos (by positivity) hs0).trans_le hr
  have hDr : D / Real.log D ≤ (r : ℝ) := by
    have hpos : 0 ≤ D / Real.log D := (div_pos hD0 hs0).le
    have heq : (11 : ℝ) / 10 * D / Real.log D = (11 : ℝ) / 10 * (D / Real.log D) := by ring
    rw [heq] at hr
    nlinarith only [hr, hpos]
  have hlr := Real.log_le_log (div_pos hD0 hs0) hDr
  rw [Real.log_div hD0.ne' hs0.ne'] at hlr
  have hbase : 0 ≤ Real.log D - Real.log (Real.log D) - 1 := by
    linarith only [hsmall, hD]
  have hm := mul_le_mul_of_nonneg_left
    (show Real.log D - Real.log (Real.log D) - 1 ≤ Real.log r - 1 by
      linarith only [hlr]) hr0.le
  have hm' := mul_le_mul_of_nonneg_right hr hbase
  have he1 : D * Real.log D < (11 : ℝ) / 10 * D *
      (Real.log D - Real.log (Real.log D) - 1) := by
    nlinarith only [mul_nonneg hD0.le
      (sub_nonneg.mpr hsmall), mul_pos hD0 hs0]
  have he : D < ((11 : ℝ) / 10 * D / Real.log D) *
      (Real.log D - Real.log (Real.log D) - 1) := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hs0).mpr he1
  linarith only [hfac, hm, hm', he]

private lemma log_twelve_lt_three : Real.log 12 < (3 : ℝ) := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 12)
    (by norm_num : (12 : ℝ) < 2 ^ 4)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_two_lt_seven_tenths]

private lemma log_overhead {D : ℝ} (hD0 : 0 < D) (hD : 100 ≤ Real.log D) :
    Real.log D + 3 ≤ (1 : ℝ) / 50 * D / Real.log D := by
  let s := Real.log D
  have hs : 100 ≤ s := hD
  have hs0 : 0 < s := by linarith only [hs]
  have he := Real.pow_div_factorial_le_exp s hs0.le 4
  norm_num only [Nat.factorial, Nat.cast_ofNat] at he
  rw [Real.exp_log hD0] at he
  have hs2 : 10000 ≤ s ^ 2 := by nlinarith only [hs]
  have hp : 1200 * (s + 3) * s ≤ s ^ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg s),
      mul_nonneg (sub_nonneg.mpr hs) hs0.le, sq_nonneg s]
  apply (le_div_iff₀ hs0).mpr
  nlinarith only [he, hp]

/-- The density overhead and `2^r` cost are below `0.8 D / log D`. -/
theorem density_log_lt_explicit_threshold {q r : ℕ} {P D : ℝ}
    (hq : 0 < q) (hP : 0 < P) (hD0 : 0 < D)
    (hD : 100 ≤ Real.log D)
    (hr : (r : ℝ) < (11 : ℝ) / 10 * D / Real.log D)
    (hratio : (q : ℝ) / P ≤ 4 * (2 * r + 1)) :
    Real.log ((q : ℝ) * 2 ^ r / P) < (4 : ℝ) / 5 * D / Real.log D := by
  have hs0 : 0 < Real.log D := by linarith only [hD]
  have hD1 : 1 ≤ D := (Real.log_nonneg_iff hD0).mp hs0.le
  have hrD : (r : ℝ) ≤ D := by
    have hh : (11 : ℝ) / 10 * D < D * Real.log D := by
      nlinarith only [mul_pos hD0
        (show 0 < Real.log D - (11 : ℝ) / 10 by linarith only [hD])]
    exact hr.le.trans ((div_le_iff₀ hs0).mpr hh.le)
  have hpoly : 4 * (2 * (r : ℝ) + 1) ≤ 12 * D := by
    linarith only [hrD, hD1]
  have hlog : Real.log ((q : ℝ) / P) ≤ Real.log D + 3 := by
    have hh := Real.log_le_log (div_pos (by exact_mod_cast hq) hP)
      (hratio.trans hpoly)
    rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) hD0.ne'] at hh
    linarith only [hh, log_twelve_lt_three]
  have he := log_overhead hD0 hD
  have hcost : (r : ℝ) * Real.log 2 < (77 : ℝ) / 100 * D / Real.log D := by
    have hh := mul_lt_mul_of_pos_right hr (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hh' := mul_lt_mul_of_pos_left log_two_lt_seven_tenths
      (div_pos (by positivity : (0 : ℝ) < (11 : ℝ) / 10 * D) hs0)
    convert hh.trans hh' using 1; ring
  have heq : Real.log ((q : ℝ) * 2 ^ r / P) =
      Real.log ((q : ℝ) / P) + (r : ℝ) * Real.log 2 := by
    rw [show (q : ℝ) * 2 ^ r / P = ((q : ℝ) / P) * 2 ^ r by ring,
      Real.log_mul (div_pos (by exact_mod_cast hq) hP).ne' (by positivity), Real.log_pow]
  rw [heq]
  have hpos : 0 < D / Real.log D := div_pos hD0 hs0
  ring_nf at hlog he hcost hpos ⊢
  nlinarith only [hlog, he, hcost, hpos]

/-- Track Z13's explicit arithmetic density estimate at `D = log (q B)`. -/
theorem hybrid_density_explicit {q : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hP : 0 < primitiveCount q) (hB : 1 ≤ B)
    (hD : 100 ≤ Real.log (Real.log ((q : ℝ) * B))) :
    (q : ℝ) / primitiveCount q ≤ 4 * (2 * q.primeFactors.card + 1) ∧
    q.primeFactors.card.factorial ≤ q ∧
    (q.primeFactors.card : ℝ) < (11 : ℝ) / 10 * Real.log ((q : ℝ) * B) /
      Real.log (Real.log ((q : ℝ) * B)) ∧
    Real.log ((q : ℝ) * squarefreeMass q / primitiveCount q) <
      (4 : ℝ) / 5 * Real.log ((q : ℝ) * B) /
        Real.log (Real.log ((q : ℝ) * B)) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hprod : (q : ℝ) ≤ (q : ℝ) * B := le_mul_of_one_le_right hqR.le hB
  have hD0 : 0 < Real.log ((q : ℝ) * B) :=
    Real.log_pos (by linarith only [hprod, hq3])
  have hqD := Real.log_le_log hqR hprod
  have hfact := omega_factorial_le hq0
  have hratio := primitive_density_le hq0 hP
  have hr := omega_lt_explicit_threshold hqpos hfact hqD hD
  refine ⟨hratio, hfact, hr, ?_⟩
  rw [squarefreeMass_eq_primeFactors]
  exact density_log_lt_explicit_threshold hqpos hP hD0 hD hr hratio

end MertensRH
