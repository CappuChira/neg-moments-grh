import Conjectures.NegMoments.SingleModulusHybridMoment
import Mathlib.Analysis.SumIntegralComparisons

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: nap. Reciprocal moments of the density of primitive characters. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace ExceptionalModuliDensity

noncomputable def localTerm (m p : ℕ) : ℝ :=
  if 2 < p then (1 + 2 / ((p : ℝ) - 2)) ^ m - 1 else 0

noncomputable def squarefreeWeight (m : ℕ) : ArithmeticFunction ℝ where
  toFun d := if Squarefree d then ∏ p ∈ d.primeFactors, localTerm m p else 0
  map_zero' := by simp

noncomputable def densityInverse (q : ℕ) : ℝ :=
  (q : ℝ) / ((SingleModulusHybrid.primSet q).card : ℝ)

theorem localTerm_bounds (m p : ℕ) :
    0 ≤ localTerm m p ∧ localTerm m p ≤ (6 * (4 : ℝ) ^ m) / (p : ℝ) := by
  unfold localTerm
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hden : 0 < (p : ℝ) - 2 := by linarith
    have hx : 0 ≤ 2 / ((p : ℝ) - 2) := by positivity
    have h3 : 1 + 2 / ((p : ℝ) - 2) ≤ 3 := by
      have := (div_le_iff₀ hden).mpr (show (2 : ℝ) ≤ 2 * ((p : ℝ) - 2) by linarith)
      linarith
    have h6 : 2 / ((p : ℝ) - 2) ≤ 6 / (p : ℝ) := by
      rw [div_le_div_iff₀ hden (by linarith : (0 : ℝ) < p)]
      linarith
    have h1 : ∀ j : ℕ, (1 : ℝ) ≤ (1 + 2 / ((p : ℝ) - 2)) ^ j :=
      fun j ↦ one_le_pow₀ (by linarith)
    constructor
    · exact sub_nonneg.mpr (h1 m)
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have hc : 1 ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hp₀ : 0 < (p : ℝ) := by linarith
      rw [pow_succ, pow_succ]
      calc
        _ = ((1 + 2 / ((p : ℝ) - 2)) ^ m - 1) * (1 + 2 / ((p : ℝ) - 2)) +
            2 / ((p : ℝ) - 2) := by ring
        _ ≤ (6 * (4 : ℝ) ^ m / p) * 3 + 6 / p :=
          add_le_add (mul_le_mul ih h3 (by positivity) (by positivity)) h6
        _ ≤ _ := (le_div_iff₀ hp₀).mpr (by
          have hmul : 6 * (4 : ℝ) ^ m / p * (p : ℝ) = 6 * (4 : ℝ) ^ m :=
            div_mul_cancel₀ _ hp₀.ne'
          have hsix : 6 / (p : ℝ) * (p : ℝ) = 6 := div_mul_cancel₀ _ hp₀.ne'
          nlinarith only [hc, hmul, hsix])
  · exact ⟨le_rfl, by positivity⟩

theorem squarefreeWeight_nonneg (m d : ℕ) : 0 ≤ squarefreeWeight m d := by
  classical
  change 0 ≤ if Squarefree d then _ else _
  split_ifs
  · exact Finset.prod_nonneg fun p _ ↦ (localTerm_bounds m p).1
  · exact le_rfl

theorem divisor_expansion (m n : ℕ) (hn : n ≠ 0) :
    ((squarefreeWeight m) * ζ) n = ∏ p ∈ n.primeFactors, (1 + localTerm m p) := by
  classical
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [squarefreeWeight, ArithmeticFunction.coe_mk]
  rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hn, Finset.prod_one_add]
  rw [Nat.factors_eq]
  rw [List.toFinset_coe, Nat.toFinset_factors]
  apply Finset.sum_congr rfl
  intro S hS
  have hp : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
  have hprod : S.val.prod = ∏ p ∈ S, p := S.prod_val
  rw [hprod, Nat.primeFactors_prod hp]

theorem reciprocal_moment (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ,
      (∑ q ∈ (Finset.Ioc 0 N).filter (fun q ↦ 0 < (SingleModulusHybrid.primSet q).card),
        densityInverse q ^ m) ≤ D * (N : ℝ) := by
  classical
  let A : ℝ := 6 * 4 ^ m
  have hs : Summable (fun p : ℕ ↦ A * ((p : ℝ) ^ (2 : ℕ))⁻¹) := by
    exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left A
  let D : ℝ := Real.exp (∑' p : ℕ, A * ((p : ℝ) ^ (2 : ℕ))⁻¹)
  refine ⟨4 ^ m * D, by positivity, fun N ↦ ?_⟩
  let T := Finset.Ioc 0 N
  have hmain : (∑ q ∈ T, ((squarefreeWeight m) * ζ) q) ≤ (N : ℝ) * D := by
    rw [show T = Finset.Ioc 0 N from rfl, sum_Ioc_mul_zeta_eq_sum]
    calc
      _ ≤ ∑ d ∈ T, squarefreeWeight m d * ((N : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_left Nat.cast_div_le (squarefreeWeight_nonneg m d)
      _ = (N : ℝ) * ∑ d ∈ T, squarefreeWeight m d / (d : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ ≤ _ := by
        gcongr
        let n := ∏ p ∈ T.filter Nat.Prime, p
        have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
          (Finset.mem_filter.mp hp).2.ne_zero
        have hprime : n.primeFactors = T.filter Nat.Prime :=
          Nat.primeFactors_prod fun p hp ↦ (Finset.mem_filter.mp hp).2
        calc
          _ = ∑ d ∈ T.filter Squarefree, squarefreeWeight m d / (d : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            by_cases hd : Squarefree d <;> simp [squarefreeWeight, hd]
          _ ≤ ∑ d ∈ n.divisors.filter Squarefree, squarefreeWeight m d / (d : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦
              div_nonneg (squarefreeWeight_nonneg m d) (Nat.cast_nonneg _)
            intro d hd
            obtain ⟨hdT, hds⟩ := Finset.mem_filter.mp hd
            have hdle := (Finset.mem_Ioc.mp hdT).2
            have hsub : d.primeFactors ⊆ T.filter Nat.Prime := by
              intro p hp
              have hp' := Nat.mem_primeFactors.mp hp
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨hp'.1.pos,
                  (Nat.le_of_dvd (Finset.mem_Ioc.mp hdT).1 hp'.2.1).trans hdle⟩, hp'.1⟩
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
              ⟨by rw [← Nat.prod_primeFactors_of_squarefree hds]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub, hn⟩, hds⟩
          _ = ∏ p ∈ T.filter Nat.Prime, (1 + localTerm m p / (p : ℝ)) := by
            rw [Nat.sum_divisors_filter_squarefree hn, Finset.prod_one_add]
            rw [Nat.factors_eq]
            rw [List.toFinset_coe, Nat.toFinset_factors]
            rw [hprime]
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hp : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp
              (Finset.mem_powerset.mp hS hp)).2
            have hsf : Squarefree (∏ p ∈ S, p) :=
              squarefree_prod_of_pairwise_isCoprime
                (fun p hp' q hq' hne ↦ Nat.coprime_iff_isRelPrime.mp
                  ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne))
                (fun p hp' ↦ (hp p hp').squarefree)
            have hprod : S.val.prod = ∏ p ∈ S, p := S.prod_val
            rw [hprod]
            simp only [squarefreeWeight, ArithmeticFunction.coe_mk, hsf, ite_true,
              Nat.primeFactors_prod hp, Nat.cast_prod, Finset.prod_div_distrib]
          _ ≤ _ := by
            calc
              _ ≤ ∏ p ∈ T.filter Nat.Prime, Real.exp (A * ((p : ℝ) ^ (2 : ℕ))⁻¹) := by
                refine Finset.prod_le_prod₀ (fun p _ ↦ by
                  have := div_nonneg (localTerm_bounds m p).1 (Nat.cast_nonneg p)
                  linarith) fun p hp ↦ ?_
                have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
                have h := div_le_div_of_nonneg_right (localTerm_bounds m p).2 hp₀.le
                refine (add_le_add_right h 1).trans ?_
                rw [div_div, ← pow_two, div_eq_mul_inv]
                simpa [A, add_comm] using Real.add_one_le_exp (A * ((p : ℝ) ^ (2 : ℕ))⁻¹)
              _ ≤ _ := by
                rw [← Real.exp_sum]
                exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun _ _ ↦ by positivity)
  calc
    _ ≤ ∑ q ∈ T.filter (fun q ↦ 0 < (SingleModulusHybrid.primSet q).card),
          (4 : ℝ) ^ m * ((squarefreeWeight m) * ζ) q := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      obtain ⟨hqT, hqprim⟩ := Finset.mem_filter.mp hq
      have hq₀ := (Finset.mem_Ioc.mp hqT).1
      have h := SingleModulusHybrid.q_div_primSet_le_odd_prime_product hq₀ hqprim
      refine (pow_le_pow_left₀ (by positivity) h m).trans_eq ?_
      rw [mul_pow, divisor_expansion m q hq₀.ne', ← Finset.prod_pow]
      congr 1
      by_cases h2 : 2 ∈ q.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2]
        simp only [localTerm, lt_irrefl, ite_false, add_zero, one_mul]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_erase.mp hp
        have hpp := (Nat.prime_of_mem_primeFactors hp'.2).two_le
        simp [show 2 < p by omega]
      · rw [Finset.erase_eq_of_notMem h2]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
        have hne : p ≠ 2 := fun he ↦ h2 (he ▸ hp)
        simp [localTerm, show 2 < p by omega]
    _ ≤ ∑ q ∈ T, (4 : ℝ) ^ m * ((squarefreeWeight m) * ζ) q := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦ ?_
      rw [divisor_expansion m q (Finset.mem_Ioc.mp hq).1.ne']
      apply mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ ↦ ?_)
      linarith [(localTerm_bounds m p).1]
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc, mul_comm D (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hmain (by positivity)

-- Counting multiples in the von Mangoldt identity bounds the damping error.
theorem sum_log_prime_div (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hfloor {p : ℕ} (hp : 0 < p) (hpn : p ≤ N) :
      (N : ℝ) / (p : ℝ) ≤ 2 * ((N / p : ℕ) : ℝ) := by
    have hk : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpn)
    have hmul : N < (N / p + 1) * p := by
      rw [add_mul, one_mul, mul_comm (N / p)]
      have hmod := Nat.mod_lt N hp
      have he := Nat.div_add_mod N p
      omega
    have hr : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmul
    have hkr : (1 : ℝ) ≤ (N / p : ℕ) := by exact_mod_cast hk
    apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hkr) (Nat.cast_nonneg (α := ℝ) p)]
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ = ∑ p ∈ S, Real.log (p : ℝ) * ((N : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ p ∈ S, 2 * (Λ p * ((N / p : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := hS p hp
      rw [vonMangoldt_apply_prime h.1, ← mul_assoc, mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfloor h.1.pos h.2) (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le))
    _ ≤ ∑ p ∈ Finset.Ioc 0 N, 2 * (Λ p * ((N / p : ℕ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ Finset.mem_Ioc.mpr ⟨(hS p hp).1.pos, (hS p hp).2⟩)
        fun _ _ _ ↦ mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ = 2 * ∑ p ∈ Finset.Ioc 0 N, Real.log (p : ℝ) := by
      rw [← Finset.mul_sum, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
      rfl
    _ ≤ _ := by
      have hsum : (∑ p ∈ Finset.Ioc 0 N, Real.log (p : ℝ)) ≤ (N : ℝ) * Real.log N := by
        calc
          _ ≤ ∑ _p ∈ Finset.Ioc 0 N, Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ Real.log_le_log ?_ ?_
            · exact_mod_cast (Finset.mem_Ioc.mp hp).1
            · exact_mod_cast (Finset.mem_Ioc.mp hp).2
          _ = _ := by simp
      nlinarith

theorem shifted_product_le_zeta (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {s : ℝ} (hs : 1 < s) :
    (∏ p ∈ S, (1 + (p : ℝ) ^ (-s))) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  classical
  let n := ∏ p ∈ S, p
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero
  have hnS : n.primeFactors = S := Nat.primeFactors_prod hS
  calc
    _ = ∑ d ∈ n.divisors.filter Squarefree, (d : ℝ) ^ (-s) := by
      rw [Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq, Finset.prod_one_add]
      change (∑ T ∈ S.powerset, ∏ p ∈ T, (p : ℝ) ^ (-s)) =
        ∑ T ∈ n.primeFactors.powerset, (T.val.prod : ℝ) ^ (-s)
      rw [hnS]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [T.prod_val, Nat.cast_prod, Real.finsetProd_rpow T (fun p ↦ (p : ℝ))
        (fun p _ ↦ Nat.cast_nonneg p)]
      rfl
    _ ≤ _ := (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).sum_le_tsum _
      (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _)

theorem zeta_real_upper {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + 1 / (s - 1) := by
  have hpow : -s < -1 := by linarith
  have hsum := Real.summable_nat_rpow.mpr hpow
  have ha : AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ici 1) :=
    fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have hi := ha.tsum_comp_add_le_integral 1 (integrableOn_Ioi_rpow_of_lt hpow zero_lt_one)
    (fun t ht ↦ Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  have hsum' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s)) :=
    hsum.comp_injective Nat.succ_injective
  rw [hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Real.zero_rpow (show -s ≠ 0 by linarith),
    Nat.cast_one, Real.one_rpow, zero_add]
  apply add_le_add_right
  refine hi.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt hpow (by norm_num : (0 : ℝ) < (1 : ℕ))]
  rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, Nat.cast_one, Real.one_rpow]

theorem small_prime_product (S : Finset ℕ) (y : ℝ) (hy : Real.exp 1 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) :
    (∏ p ∈ S, (1 + ((p : ℝ)⁻¹))) ≤ (2 * Real.exp 2) * Real.log y := by
  have hlog : 1 ≤ Real.log y := by simpa using Real.log_le_log (Real.exp_pos 1) hy
  let s := 1 + (Real.log y)⁻¹
  have hs : 1 < s := by dsimp [s]; have := inv_pos.mpr (show 0 < Real.log y by linarith); linarith
  have hy₀ := (Real.exp_pos 1).trans_le hy
  have hN : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).mpr
    ((Real.one_le_exp_iff.mpr zero_le_one).trans hy)
  have hsum : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) / Real.log y ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ (by linarith : 0 < Real.log y)]
    refine (sum_log_prime_div S ⌊y⌋₊ hN (fun p hp ↦
      ⟨(hS p hp).1, (Nat.le_floor_iff hy₀.le).mpr (hS p hp).2⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)) (Nat.floor_le hy₀.le)) (by norm_num)
  calc
    _ ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ (-s)) *
        Real.exp (Real.log (p : ℝ) / (p : ℝ) / Real.log y) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
      have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.one_lt.le
      let d := Real.log (p : ℝ) / Real.log y
      have hd : 0 ≤ d := div_nonneg (Real.log_nonneg hp₁) (by linarith)
      have heq : (p : ℝ) ^ (-s) = (p : ℝ)⁻¹ * Real.exp (-d) := by
        rw [show -s = -1 + -(Real.log y)⁻¹ by dsimp [s]; ring, Real.rpow_add hp₀,
          Real.rpow_neg_one, Real.rpow_def_of_pos hp₀]
        congr 2
        simp [d, div_eq_mul_inv]
      have hdiff : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-s) + d / (p : ℝ) := by
        rw [heq, div_eq_mul_inv]
        nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (inv_nonneg.mpr hp₀.le)]
      have harg : 0 ≤ Real.log (p : ℝ) / (p : ℝ) / Real.log y := by
        exact div_nonneg (div_nonneg (Real.log_nonneg hp₁) hp₀.le) (by linarith)
      have he := Real.add_one_le_exp (Real.log (p : ℝ) / (p : ℝ) / Real.log y)
      have hh := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr harg)
        (Real.rpow_nonneg hp₀.le (-s))
      rw [show d / (p : ℝ) = Real.log (p : ℝ) / (p : ℝ) / Real.log y by unfold d; ring] at hdiff
      nlinarith only [hdiff, he, hh]
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      have hz := (shifted_product_le_zeta S (fun p hp ↦ (hS p hp).1) hs).trans (zeta_real_upper hs)
      have hdiv : 1 / (s - 1) = Real.log y := by
        rw [show s - 1 = (Real.log y)⁻¹ by dsimp [s]; ring, one_div, inv_inv]
      rw [hdiv] at hz
      have hp0 : 0 ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ (-s)) := Finset.prod_nonneg fun _ _ ↦ by positivity
      calc
        _ ≤ (2 * Real.log y) * Real.exp 2 :=
          mul_le_mul (hz.trans (by linarith)) (Real.exp_le_exp.mpr hsum) (by positivity) (by positivity)
        _ = _ := by ring

theorem mertens_density :
    ∃ D : ℝ, 0 < D ∧ ∀ (Q : ℝ) (q : ℕ), 10 ≤ Q → 1 ≤ q → (q : ℝ) ≤ Q →
      0 < (SingleModulusHybrid.primSet q).card →
        densityInverse q ≤ D * (Real.log (Real.log (3 * Q))) ^ 2 := by
  classical
  let V : ℝ := ∑' p : ℕ, ((p : ℝ) ^ (2 : ℕ))⁻¹
  have hV : Summable (fun p : ℕ ↦ ((p : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine ⟨4 * (2 * Real.exp 2) ^ 2 * Real.exp (14 * V) * Real.exp 6, by positivity, ?_⟩
  intro Q q hQ hq hqQ hprim
  let y := Real.log (3 * Q)
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hy : Real.exp 1 ≤ y := by
    have h3 : Real.exp 3 ≤ 3 * Q := by
      calc
        Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by simp [← Real.exp_nat_mul]
        _ ≤ (3 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg 1) he3 _
        _ ≤ _ := by norm_num; linarith
    have : (3 : ℝ) ≤ y := by simpa [y] using Real.log_le_log (Real.exp_pos 3) h3
    exact he3.trans this
  have hy₁ : 1 ≤ Real.log y := by simpa using Real.log_le_log (Real.exp_pos 1) hy
  let T := q.primeFactors.erase 2
  let S := T.filter fun p : ℕ ↦ (p : ℝ) ≤ y
  let L := T.filter fun p : ℕ ↦ ¬ (p : ℝ) ≤ y
  have hp (p : ℕ) (hpT : p ∈ T) : p.Prime ∧ (3 : ℝ) ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hpT
    have hp' := Nat.prime_of_mem_primeFactors hmem
    refine ⟨hp', ?_⟩
    exact_mod_cast (show 3 ≤ p from by have := hp'.two_le; omega)
  let a (p : ℕ) : ℝ := 1 + 2 / ((p : ℝ) - 2)
  have ha₀ (p : ℕ) (hpT : p ∈ T) : 0 < a p := by
    have h3 := (hp p hpT).2
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by norm_num) (by linarith))
  have hsmall : ∏ p ∈ S, a p ≤ ((2 * Real.exp 2) * Real.log y) ^ 2 * Real.exp (14 * V) := by
    calc
      _ ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ^ (2 : ℕ) * Real.exp (14 * ((p : ℝ) ^ (2 : ℕ))⁻¹) := by
        refine Finset.prod_le_prod₀ (fun p h ↦ (ha₀ p (Finset.mem_filter.mp h).1).le)
          fun p h ↦ ?_
        have hT := (Finset.mem_filter.mp h).1
        have h3 := (hp p hT).2
        have hp₀ : 0 < (p : ℝ) := by linarith
        have hden : 0 < (p : ℝ) - 2 := by linarith
        have hcorr : 4 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 12 * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hp₀ hden) (by positivity)]
          nlinarith [mul_nonneg hp₀.le (show 0 ≤ (p : ℝ) - 3 by linarith)]
        have heq : 2 / ((p : ℝ) - 2) = 2 * (p : ℝ)⁻¹ + 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
          field_simp [hden.ne', hp₀.ne']
          ring
        let u := (p : ℝ)⁻¹
        have hu : 0 ≤ u := inv_nonneg.mpr hp₀.le
        have hu1 : 0 < 1 + u := by linarith
        have hl : u - u ^ 2 ≤ Real.log (1 + u) := by
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu1)
          rw [Real.log_inv] at hlog
          have hh : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
            rw [show 1 - (1 + u)⁻¹ = u / (1 + u) from by
              field_simp [hu1.ne']
              ring]
            apply (le_div_iff₀ hu1).mpr
            nlinarith [pow_nonneg hu 3]
          linarith
        have hlogA := Real.log_le_sub_one_of_pos (ha₀ p hT)
        change Real.log (a p) ≤ a p - 1 at hlogA
        have hlA : Real.log (a p) ≤
            2 * Real.log (1 + u) + 14 * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
          dsimp only [a] at hlogA
          rw [heq] at hlogA
          rw [← inv_pow]
          change _ ≤ 2 * Real.log (1 + u) + 14 * u ^ 2
          rw [← inv_pow] at hcorr
          change _ ≤ 12 * u ^ 2 at hcorr
          have hhA : Real.log (a p) ≤ 2 * u + 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
            simpa only [a, heq, add_sub_cancel_left] using hlogA
          linarith
        rw [← Real.exp_log (ha₀ p hT), ← Real.exp_log hu1, ← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hlA
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Finset.mul_sum]
        gcongr
        · exact small_prime_product S y hy fun p h ↦
            ⟨(hp p (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩
        · exact hV.sum_le_tsum S (fun _ _ ↦ by positivity)
  have hlarge : ∏ p ∈ L, a p ≤ Real.exp 6 := by
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hprod : (∏ p ∈ L, p) ∣ q :=
      dvd_trans (Finset.prod_dvd_prod_of_subset L q.primeFactors id
        (fun p hpL ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hpL).1).2)) (Nat.prod_primeFactors_dvd q)
    have hslog : ∑ p ∈ L, Real.log (p : ℝ) ≤ Real.log q := by
      have hpos (p : ℕ) (hpL : p ∈ L) : 0 < (p : ℝ) := by
        linarith [(hp p (Finset.mem_filter.mp hpL).1).2]
      rw [← Real.log_prod (fun p hpL ↦ (hpos p hpL).ne'), ← Nat.cast_prod]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hprod (by omega))
        (by exact_mod_cast Nat.le_of_dvd (by omega) hprod)
    have hypos : 0 < y := (Real.exp_pos 1).trans_le hy
    have hsum : ∑ p ∈ L, ((p : ℝ)⁻¹) ≤ 1 := by
      calc
        _ ≤ ∑ p ∈ L, Real.log (p : ℝ) / y := by
          refine Finset.sum_le_sum fun p hpL ↦ ?_
          have hlt : y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hpL).2
          exact (inv_anti₀ hypos hlt.le).trans
            (by simpa [one_div] using
              (div_le_div_of_nonneg_right (hy₁.trans (Real.log_le_log hypos hlt.le)) hypos.le))
        _ ≤ Real.log (3 * Q) / y := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right
            (hslog.trans (Real.log_le_log hqpos (by linarith))) hypos.le
        _ = 1 := div_self hypos.ne'
    calc
      _ ≤ ∏ p ∈ L, Real.exp (6 * (p : ℝ)⁻¹) := by
        refine Finset.prod_le_prod₀ (fun p h ↦ (ha₀ p (Finset.mem_filter.mp h).1).le) fun p h ↦ ?_
        have h3 := (hp p (Finset.mem_filter.mp h).1).2
        have hh : 2 / ((p : ℝ) - 2) ≤ 6 * (p : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        exact (add_le_add_right hh 1).trans (by simpa [add_comm] using Real.add_one_le_exp (6 * (p : ℝ)⁻¹))
      _ ≤ _ := by rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by linarith)
  have hall := SingleModulusHybrid.q_div_primSet_le_odd_prime_product hq hprim
  change densityInverse q ≤ 4 * ∏ p ∈ T, a p at hall
  refine hall.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun p : ℕ ↦ (p : ℝ) ≤ y) a]
  calc
    _ ≤ 4 * ((((2 * Real.exp 2) * Real.log y) ^ 2 * Real.exp (14 * V)) * Real.exp 6) := by
      have hL0 : 0 ≤ ∏ p ∈ L, a p :=
        Finset.prod_nonneg fun p hpL ↦ (ha₀ p (Finset.mem_filter.mp hpL).1).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul hsmall hlarge hL0 (by positivity)) (by norm_num)
    _ = _ := by dsimp [y]; ring

end ExceptionalModuliDensity

namespace Conjectures.NegMoments

/-- Uniform moments for the reciprocal primitive density. -/
theorem ExceptionalModuliDensity (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ,
      (∑ q ∈ Finset.filter (fun q ↦ 0 < (SingleModulusHybrid.primSet q).card) (Finset.Ioc 0 N),
        _root_.ExceptionalModuliDensity.densityInverse q ^ m) ≤ D * (N : ℝ) :=
  _root_.ExceptionalModuliDensity.reciprocal_moment m

end Conjectures.NegMoments
