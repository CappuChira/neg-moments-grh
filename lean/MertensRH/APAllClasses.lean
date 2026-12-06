import MertensRH.APMainTheorems

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Conditional gcd assembly for all progression classes.
The coarse analytic input is separate from the conductor-grouped input. Neither
input is derived here from GRH or asserted for the actual Liouville function. -/
namespace MertensRH
open Finset

/-- A coarse unit-class Perron estimate, uniform in the modulus. -/
structure APCoarsePerronInputs (g : ℕ → ℝ) : Prop where
  coarse_perron : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ y : ℝ, 1 ≤ y → ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
      |apSum g y q a| ≤ K * y ^ (1 / 2 + ε)

theorem zero_apCoarsePerronInputs : APCoarsePerronInputs (fun _ => 0) := by
  constructor
  intro ε _
  refine ⟨0, le_rfl, ?_⟩
  intro y _ q a _ _
  simp [apSum]

private theorem abs_apSum_le_endpoint (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (q a : ℕ) : |apSum g y q a| ≤ y := by
  unfold apSum
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => n % q = a % q),
        |g n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => n % q = a % q),
        (1 : ℝ) := Finset.sum_le_sum (fun n _ => hg n)
    _ = (((Finset.Icc 1 (Nat.floor y)).filter
        (fun n => n % q = a % q)).card : ℝ) := by simp
    _ ≤ ((Finset.Icc 1 (Nat.floor y)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (Finset.Icc 1 (Nat.floor y))
        (fun n => n % q = a % q)
    _ = (Nat.floor y : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

private theorem ap_polylog_scale_mono {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    Real.sqrt y * (Real.log y) ^ (5 / 4 : ℝ) ≤
      Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  apply mul_le_mul (Real.sqrt_le_sqrt hyx)
    (Real.rpow_le_rpow (Real.log_nonneg hy)
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one hy) hyx) (by norm_num))
    (Real.rpow_nonneg (Real.log_nonneg hy) _) (Real.sqrt_nonneg x)

/-- Complete multiplicativity and both analytic estimates give all residue classes. -/
theorem ap_all_polylog_of_weight_bound (g : ℕ → ℝ) (p : APCharacterPerronInputs g)
    (coarse : APCoarsePerronInputs g)
    (hmul : ∀ m n, g (m * n) = g m * g n)
    (hweight : ∀ q : ℕ, 1 ≤ q →
      (∑ l ∈ q.divisors,
        (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) < 10)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum g x q a| ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  obtain ⟨Cu, hCu, U, hU, hunit⟩ :=
    ap_unit_polylog_of_weight_bound g p hweight (δ / 2) (by linarith only [hδ])
  obtain ⟨K, hK, hcoarse⟩ := coarse.coarse_perron (δ / 8) (by linarith only [hδ])
  let C := Cu + K + U + 1
  have hC : 0 < C := by dsimp [C]; linarith only [hCu, hK, hU]
  refine ⟨C, hC, max U (Real.exp 1), hU.trans (le_max_left _ _), ?_⟩
  intro x hx q a hxq
  have hxU : U ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hU, hxU]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hqreal : (0 : ℝ) < q := (Real.rpow_pos_of_pos hxpos δ).trans_le hxq
  have hq : 1 ≤ q := by
    have ht : 0 < q := by exact_mod_cast hqreal
    omega
  let d := Nat.gcd a q
  let y := x / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hypos : 0 < y := div_pos hxpos hdreal
  have hyx : y ≤ x := div_le_self hxpos.le hd1
  have hdq : d ∣ q := Nat.gcd_dvd_right a q
  have hqr : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd
  have hcop : Nat.Coprime (a / d) (q / d) := Nat.coprime_div_gcd_div_gcd hd
  have hqcast : ((q / d : ℕ) : ℝ) = q / d := Nat.cast_div hdq hdreal.ne'
  have hred : |apSum g x q a| ≤ |apSum g y (q / d) (a / d)| := by
    rw [apSum_gcd_reduction g hmul x q a hq, abs_mul]
    calc
      _ ≤ 1 * |apSum g y (q / d) (a / d)| :=
        mul_le_mul_of_nonneg_right (p.coefficient_bound d) (abs_nonneg _)
      _ = _ := one_mul _
  have hS : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hL : 1 ≤ (Real.log x) ^ (5 / 4 : ℝ) := by
    have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr
      ((le_max_right _ _).trans hx)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by norm_num : (0 : ℝ) ≤ 1) hlog (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hscale1 : 1 ≤ Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
    apply (Real.one_le_sqrt.mpr hx1).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hS
  have hscale0 := zero_le_one.trans hscale1
  by_cases hyU : y ≤ U
  · calc
      _ ≤ |apSum g y (q / d) (a / d)| := hred
      _ ≤ y := abs_apSum_le_endpoint g p.coefficient_bound y hypos.le _ _
      _ ≤ U := hyU
      _ ≤ C := by dsimp [C]; linarith only [hCu, hK]
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale1 hC.le
      _ = _ := by ring
  have hyU' : U ≤ y := (lt_of_not_ge hyU).le
  have hy1 : 1 ≤ y := by linarith only [hU, hyU']
  by_cases hdsmall : (d : ℝ) ≤ x ^ (δ / 2)
  · have hpow : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    have hquot : x ^ (δ / 2) ≤ ((q / d : ℕ) : ℝ) := by
      rw [hqcast]
      apply (le_div_iff₀ hdreal).mpr
      calc
        x ^ (δ / 2) * d ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hdsmall (Real.rpow_pos_of_pos hxpos _).le
        _ = x ^ δ := hpow.symm
        _ ≤ q := hxq
    have hyq : y ^ (δ / 2) ≤ ((q / d : ℕ) : ℝ) :=
      (Real.rpow_le_rpow hypos.le hyx (by linarith only [hδ])).trans hquot
    calc
      _ ≤ |apSum g y (q / d) (a / d)| := hred
      _ ≤ Cu * Real.sqrt y * (Real.log y) ^ (5 / 4 : ℝ) :=
        hunit y hyU' (q / d) (a / d) hyq hcop
      _ ≤ Cu * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ap_polylog_scale_mono hy1 hyx) hCu.le
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hK, hU]) hscale0
      _ = _ := by ring
  · have hdlarge : x ^ (δ / 2) ≤ (d : ℝ) := (lt_of_not_ge hdsmall).le
    have hycap : y ≤ x / x ^ (δ / 2) :=
      div_le_div_of_nonneg_left hxpos.le (Real.rpow_pos_of_pos hxpos _) hdlarge
    have hpower : y ^ (1 / 2 + δ / 8) ≤ Real.sqrt x := by
      calc
        _ ≤ (x / x ^ (δ / 2)) ^ (1 / 2 + δ / 8) :=
          Real.rpow_le_rpow hypos.le hycap (by linarith only [hδ])
        _ = (x ^ (1 - δ / 2)) ^ (1 / 2 + δ / 8) := by
          rw [Real.rpow_sub hxpos, Real.rpow_one]
        _ = x ^ ((1 - δ / 2) * (1 / 2 + δ / 8)) :=
          (Real.rpow_mul hxpos.le _ _).symm
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1
          (by nlinarith only [hδ, sq_nonneg δ])
        _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    calc
      _ ≤ |apSum g y (q / d) (a / d)| := hred
      _ ≤ K * y ^ (1 / 2 + δ / 8) := hcoarse y hy1 (q / d) (a / d) hqr hcop
      _ ≤ K * Real.sqrt x := mul_le_mul_of_nonneg_left hpower hK
      _ ≤ K * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hS
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hCu, hU]) hscale0
      _ = _ := by ring

/-- Uniform all-class assembly after the unconditional Euler weight estimate. -/
theorem ap_all_polylog (g : ℕ → ℝ) (p : APCharacterPerronInputs g)
    (coarse : APCoarsePerronInputs g)
    (hmul : ∀ m n, g (m * n) = g m * g n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum g x q a| ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  exact ap_all_polylog_of_weight_bound g p coarse hmul
    (fun _ hq => euler_divisor_weight_lt_ten hq) δ hδ

/-- Conditional Liouville conclusion for every residue class, including nonunits.
The coarse Perron premise supplies the additional control needed for large gcd. -/
theorem z13_ap_liouville_all_classes_polylog
    (p : APCharacterPerronInputs (fun n => (ArithmeticFunction.liouville n : ℝ)))
    (coarse : APCoarsePerronInputs (fun n => (ArithmeticFunction.liouville n : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  apply ap_all_polylog _ p coarse _ δ hδ
  intro m n
  push_cast [ArithmeticFunction.liouville_apply_mul]
  rfl

end MertensRH
