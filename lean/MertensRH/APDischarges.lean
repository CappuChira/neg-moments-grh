import MertensRH.APAllClasses
import MertensRH.APTransition
import MertensRH.HybridDensityArithmetic
import MertensRH.EndToEndClosures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Discharges `APCharacterPerronInputs`, `APCoarsePerronInputs`, and
`APTransitionInputs` for the actual Möbius and Liouville functions from
`DirichletGRH`, yielding interface-free Theorem 1.5 corollaries for all moduli,
every residue class (including non-coprime classes) for `λ`, and the
subpolynomial transition regime.
-/
namespace MertensRH
open Finset

private lemma abs_moebius_le_one (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    norm_num

private lemma abs_liouville_le_one (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma A_ql_nonneg (q l : ℕ) : 0 ≤ A_ql q l := by
  unfold A_ql
  refine Finset.prod_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hsq : (1 : ℝ) < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hinv : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  exact inv_nonneg.mpr (by linarith)

private lemma one_le_one_add_euler_weight (q : ℕ) :
    1 ≤ 1 + ∑ l ∈ q.divisors,
      (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => ?_)
  exact mul_nonneg (div_nonneg (primitiveCount_nonneg l) (Nat.cast_nonneg _)) (A_ql_nonneg q l)

private lemma three_le_exp_two : (3 : ℝ) ≤ Real.exp 2 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma ap_transition_of_spectrum (g : ℕ → ℝ) (hcoeff : ∀ n, |g n| ≤ 1)
    (hspec : ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
        |apSum g x q a| ≤ K * min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))) :
    Nonempty (APTransitionInputs g) := by
  obtain ⟨C, K, x0, hC, hK, hx0, hbound⟩ := hspec
  have hx0_ge : 3 ≤ x0 := three_le_exp_two.trans hx0
  let absP : ℝ → ℕ → ℝ := fun x q =>
    max 0 (K * min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
      (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))
  refine ⟨⟨absP, fun _ _ => le_max_left _ _, K, hK.le, C, hC.le, x0, hx0_ge, hcoeff, ?_, ?_, ?_⟩⟩
  · intro x hx q a hq hqx hcop
    exact ((hbound x hx q a hq hqx hcop).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)).trans (le_max_right _ _)
  · intro x _ q _ _
    have hw := one_le_one_add_euler_weight q
    have h1 : 0 ≤ K * Real.sqrt x *
        Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by positivity
    have hle : K * min (Real.sqrt x *
          Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
        (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))) ≤
        K * Real.sqrt x *
          Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
      calc
        _ ≤ K * (Real.sqrt x *
              Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
        _ = _ := by ring
    exact (max_le h1 hle).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw h1)
  · intro x hx q _ _
    have hw := one_le_one_add_euler_weight q
    have hx1 : 1 ≤ x := by linarith only [hx0_ge, hx]
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h2 : 0 ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))) := by positivity
    have hle : K * min (Real.sqrt x *
          Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
        (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))) ≤
        K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
          Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))) := by
      calc
        _ ≤ K * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = _ := by ring
    exact (max_le h2 hle).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw h2)

private lemma ap_character_perron_of_spectrum (g : ℕ → ℝ) (hcoeff : ∀ n, |g n| ≤ 1)
    (hspec : ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
        |apSum g x q a| ≤ K * min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))) :
    APCharacterPerronInputs g := by
  obtain ⟨C, K, x0, hC, hK, hx0, hbound⟩ := hspec
  have hx0_ge : 3 ≤ x0 := three_le_exp_two.trans hx0
  refine ⟨hcoeff, fun δ hδ => ?_⟩
  refine ⟨K * Real.exp (C / δ), by positivity, x0, hx0_ge, ?_⟩
  intro x hx q a hq hxq hqx hcop
  have hx1 : 1 ≤ x := by linarith only [hx0_ge, hx]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlogx : 0 < Real.log x := by
    have : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr (hx0.trans hx)
    linarith
  have h2q : x ^ δ ≤ 2 * (q : ℝ) := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hlog2q : δ * Real.log x ≤ Real.log (2 * (q : ℝ)) := by
    calc
      δ * Real.log x = Real.log (x ^ δ) := (Real.log_rpow hxpos δ).symm
      _ ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log (Real.rpow_pos_of_pos hxpos δ) h2q
  have hdiv : C * Real.log x / Real.log (2 * (q : ℝ)) ≤ C / δ := by
    have hden : 0 < δ * Real.log x := mul_pos hδ hlogx
    calc
      C * Real.log x / Real.log (2 * (q : ℝ)) ≤ C * Real.log x / (δ * Real.log x) :=
        div_le_div_of_nonneg_left (mul_nonneg hC.le hlogx.le) hden hlog2q
      _ = C / δ := by field_simp
  have hexp : Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))) ≤ Real.exp (C / δ) :=
    Real.exp_le_exp.mpr hdiv
  have hsharp : |apSum g x q a| ≤
      K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
        Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))) := by
    have hb := (hbound x hx q a hq hqx hcop).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hK.le)
    linarith only [hb]
  have hbase : |apSum g x q a| ≤
      K * Real.exp (C / δ) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
    have hfac : 0 ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by positivity
    calc
      |apSum g x q a| ≤ K * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * Real.exp (C / δ) :=
        hsharp.trans (mul_le_mul_of_nonneg_left hexp hfac)
      _ = _ := by ring
  have hw := one_le_one_add_euler_weight q
  have hpos : 0 ≤ K * Real.exp (C / δ) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
    positivity
  exact hbase.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hpos)

private lemma ap_coarse_perron_of_spectrum (g : ℕ → ℝ) (hcoeff : ∀ n, |g n| ≤ 1)
    (hspec : ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
        |apSum g x q a| ≤ K * min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))) :
    APCoarsePerronInputs g := by
  obtain ⟨C, K, x0, hC, hK, hx0, hbound⟩ := hspec
  refine ⟨fun ε hε => ?_⟩
  let u0 : ℝ := max (Real.exp 1) ((C / ε) ^ 2)
  let Y0 : ℝ := max x0 (Real.exp u0)
  have hY0_pos : 0 < Y0 := lt_of_lt_of_le (Real.exp_pos 2) (hx0.trans (le_max_left _ _))
  let Kc : ℝ := max (max K 2) Y0
  refine ⟨Kc, le_trans hY0_pos.le (le_max_right _ _), ?_⟩
  intro y hy q a hq hcop
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hypow1 : 1 ≤ y ^ (1 / 2 + ε) := Real.one_le_rpow hy (by linarith)
  by_cases hyY : y ≤ Y0
  · have htriv : |apSum g y q a| ≤ y := by
      unfold apSum
      calc
        _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), |g n| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hcoeff n
        _ = (((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (⌊y⌋₊ : ℝ) := by simp
        _ ≤ y := Nat.floor_le hypos.le
    calc
      |apSum g y q a| ≤ Y0 := htriv.trans hyY
      _ ≤ Kc := le_max_right _ _
      _ ≤ Kc * y ^ (1 / 2 + ε) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hypow1
          (le_trans hY0_pos.le (le_max_right _ _))
  · have hyY' : Y0 ≤ y := (lt_of_not_ge hyY).le
    have hyx0 : x0 ≤ y := (le_max_left _ _).trans hyY'
    have hlogy_ge : u0 ≤ Real.log y :=
      (Real.le_log_iff_exp_le hypos).mpr ((le_max_right _ _).trans hyY')
    have hloglog : 1 ≤ Real.log (Real.log y) := by
      have hu_pos : 0 < Real.log y :=
        lt_of_lt_of_le (Real.exp_pos 1) ((le_max_left _ _).trans hlogy_ge)
      exact (Real.le_log_iff_exp_le hu_pos).mpr ((le_max_left _ _).trans hlogy_ge)
    have hsqrt_ge : C / ε ≤ Real.sqrt (Real.log y) := by
      have hsq : (C / ε) ^ 2 ≤ Real.log y := (le_max_right _ _).trans hlogy_ge
      rw [← Real.sqrt_sq (div_nonneg hC.le hε.le)]
      exact Real.sqrt_le_sqrt hsq
    have hexp_arg : C * Real.sqrt (Real.log y) / Real.log (Real.log y) ≤ ε * Real.log y := by
      have h1 : C * Real.sqrt (Real.log y) / Real.log (Real.log y) ≤
          C * Real.sqrt (Real.log y) :=
        div_le_self (mul_nonneg hC.le (Real.sqrt_nonneg _)) hloglog
      have h2 : C * Real.sqrt (Real.log y) ≤ ε * Real.log y := by
        have h3 : C ≤ ε * Real.sqrt (Real.log y) := by
          linarith [(div_le_iff₀ hε).mp hsqrt_ge]
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (Real.log y))
        rw [mul_assoc, Real.mul_self_sqrt (Real.log_nonneg hy)] at h4
        exact h4
      exact h1.trans h2
    have hpow_split : Real.sqrt y * Real.exp (ε * Real.log y) = y ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow, mul_comm ε (Real.log y), ← Real.rpow_def_of_pos hypos ε,
        ← Real.rpow_add hypos]
    by_cases hqy : (q : ℝ) ≤ Real.sqrt y
    · have hc := (hbound y hyx0 q a hq hqy hcop).trans
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hK.le)
      have hK_le : K ≤ Kc := (le_max_left K 2).trans (le_max_left _ _)
      calc
        |apSum g y q a| ≤ K * (Real.sqrt y * Real.exp (ε * Real.log y)) :=
          hc.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (Real.sqrt_nonneg y)) hK.le)
        _ = K * y ^ (1 / 2 + ε) := by rw [hpow_split]
        _ ≤ Kc * y ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hypos.le _)
    · have hlarge : Real.sqrt y < (q : ℝ) := lt_of_not_ge hqy
      have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg y) hlarge
      have hdiv : y / (q : ℝ) ≤ Real.sqrt y := by
        refine (div_le_iff₀ hqpos).mpr ?_
        calc
          y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hypos.le).symm
          _ ≤ Real.sqrt y * (q : ℝ) := mul_le_mul_of_nonneg_left hlarge.le (Real.sqrt_nonneg y)
      have hsqrt_le : Real.sqrt y ≤ y ^ (1 / 2 + ε) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
      have h2_le : (2 : ℝ) ≤ Kc := (le_max_right K 2).trans (le_max_left _ _)
      calc
        |apSum g y q a| ≤ 1 + y / (q : ℝ) := abs_apSum_le g y q a hy hq hcoeff
        _ ≤ 2 * Real.sqrt y := by linarith only [hdiv, Real.one_le_sqrt.mpr hy]
        _ ≤ 2 * y ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
        _ ≤ Kc * y ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hypos.le _)

/-- Conditional discharge of `APCharacterPerronInputs` for `μ` under `DirichletGRH`. -/
theorem mobius_apCharacterPerronInputs (hGRH : DirichletGRH) :
    APCharacterPerronInputs (fun n => (ArithmeticFunction.moebius n : ℝ)) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_character_perron_of_spectrum _ abs_moebius_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).1⟩

/-- Conditional discharge of `APCharacterPerronInputs` for `λ` under `DirichletGRH`. -/
theorem liouville_apCharacterPerronInputs (hGRH : DirichletGRH) :
    APCharacterPerronInputs (fun n => (ArithmeticFunction.liouville n : ℝ)) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_character_perron_of_spectrum _ abs_liouville_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).2⟩

/-- Conditional discharge of `APCoarsePerronInputs` for `μ` under `DirichletGRH`. -/
theorem mobius_apCoarsePerronInputs (hGRH : DirichletGRH) :
    APCoarsePerronInputs (fun n => (ArithmeticFunction.moebius n : ℝ)) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_coarse_perron_of_spectrum _ abs_moebius_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).1⟩

/-- Conditional discharge of `APCoarsePerronInputs` for `λ` under `DirichletGRH`. -/
theorem liouville_apCoarsePerronInputs (hGRH : DirichletGRH) :
    APCoarsePerronInputs (fun n => (ArithmeticFunction.liouville n : ℝ)) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_coarse_perron_of_spectrum _ abs_liouville_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).2⟩

/-- Conditional discharge of `APTransitionInputs` for `μ` under `DirichletGRH`. -/
theorem mobius_apTransitionInputs_nonempty (hGRH : DirichletGRH) :
    Nonempty (APTransitionInputs (fun n => (ArithmeticFunction.moebius n : ℝ))) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_transition_of_spectrum _ abs_moebius_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).1⟩

/-- Conditional discharge of `APTransitionInputs` for `λ` under `DirichletGRH`. -/
theorem liouville_apTransitionInputs_nonempty (hGRH : DirichletGRH) :
    Nonempty (APTransitionInputs (fun n => (ArithmeticFunction.liouville n : ℝ))) := by
  obtain ⟨C, K, x0, hC, hK, hx0, h⟩ := thm1_5_ap_all_moduli_grh hGRH
  exact ap_transition_of_spectrum _ abs_liouville_le_one
    ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqx hcop => (h x hx q a hq hqx hcop).2⟩

/-- Theorem 1.5 (Dirichlet GRH): polylogarithmic bound `O_δ(√x (log x)^{5/4})`
for `μ` on all coprime classes `q ≥ x^δ` (including `q > √x`). -/
theorem thm1_5_mobius_unit_polylog_grh (hGRH : DirichletGRH) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) → Nat.Coprime a q →
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
  z13_ap_mobius_polylog (mobius_apCharacterPerronInputs hGRH) δ hδ

/-- Theorem 1.5 (Dirichlet GRH): polylogarithmic bound `O_δ(√x (log x)^{5/4})`
for `λ` on every residue class `a mod q` (coprime or non-coprime) with `q ≥ x^δ`. -/
theorem thm1_5_liouville_all_classes_polylog_grh (hGRH : DirichletGRH) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
  z13_ap_liouville_all_classes_polylog
    (liouville_apCharacterPerronInputs hGRH) (liouville_apCoarsePerronInputs hGRH) δ hδ

/-- Theorem 1.5 (Dirichlet GRH): subpolynomial transition `O(√x exp(C (log x)^{1-γ}))`
for `μ` and `λ` whenever `log(2q) ≥ c (log x)^γ` with `1/2 < γ < 1`. -/
theorem thm1_5_subpolynomial_transition_grh (hGRH : DirichletGRH)
    (γ : ℝ) (hγ0 : (1 / 2 : ℝ) < γ) (hγ1 : γ < 1) (c : ℝ) (hc : 0 < c) :
    (∃ C0 : ℝ, 0 < C0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q →
        c * (Real.log x) ^ γ ≤ Real.log (2 * (q : ℝ)) → Nat.Coprime a q →
          |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
            C0 * Real.sqrt x * Real.exp (C * (Real.log x) ^ (1 - γ))) ∧
    (∃ C0 : ℝ, 0 < C0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q →
        c * (Real.log x) ^ γ ≤ Real.log (2 * (q : ℝ)) → Nat.Coprime a q →
          |apSum (fun n => (ArithmeticFunction.liouville n : ℝ)) x q a| ≤
            C0 * Real.sqrt x * Real.exp (C * (Real.log x) ^ (1 - γ))) := by
  obtain ⟨pm⟩ := mobius_apTransitionInputs_nonempty hGRH
  obtain ⟨pl⟩ := liouville_apTransitionInputs_nonempty hGRH
  exact ⟨z13_ap_subpolynomial_transition _ pm γ hγ0 hγ1 c hc,
    z13_ap_subpolynomial_transition _ pl γ hγ0 hγ1 c hc⟩

end MertensRH
