import Mathlib
import Conjectures.NegMoments.BeurlingSelbergMajorant
import Conjectures.NegMoments.PrimitiveCharGramIdentity
import Conjectures.NegMoments.FejerFourierHybridIdentity
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import Conjectures.NegMoments.ShortWindowStoppingAlgebra

namespace SingleModulusHybrid

open MeasureTheory Set Filter Real Complex Finset
open scoped BigOperators Topology

/-! ### Section 1: Density-free hybrid mean-value theorem and elementary prime bounds -/

noncomputable def primSet (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)

noncomputable def hybridAvg (q : ℕ) (T b : ℝ) (f : DirichletCharacter ℂ q → ℝ → ℝ) : ℝ :=
  (1 / (b * ((primSet q).card : ℝ))) *
    (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), f χ t)

noncomputable def dirWave (n : ℕ) (t : ℝ) : ℂ :=
  (n : ℂ) ^ (-(t : ℂ) * Complex.I)

lemma norm_dirWave {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : ‖dirWave n t‖ = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold dirWave
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  simp

lemma dirWave_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirWave (m * n) t = dirWave m t * dirWave n t := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmnc : ((m * n : ℕ) : ℂ) ≠ 0 := by
    push_cast
    exact mul_ne_zero hmc hnc
  simp only [dirWave, Complex.cpow_def_of_ne_zero hmnc, Complex.cpow_def_of_ne_zero hmc,
    Complex.cpow_def_of_ne_zero hnc, ← Complex.natCast_log]
  rw [← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul hm0.ne' hn0.ne']
  push_cast
  ring

lemma dirWave_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (t : ℝ) :
    dirWave (n ^ k) t = (dirWave n t) ^ k := by
  induction k with
  | zero => simp [dirWave]
  | succ k ih =>
    rw [pow_succ, pow_succ, dirWave_mul (Nat.one_le_pow k n hn) hn, ih]

lemma continuous_dirWave {n : ℕ} (hn : 1 ≤ n) : Continuous (dirWave n) := by
  unfold dirWave
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hnc)

private noncomputable def totientInt : ArithmeticFunction ℤ where
  toFun n := (Nat.totient n : ℤ)
  map_zero' := by simp

private lemma totientInt_isMult : totientInt.IsMultiplicative := by
  refine ⟨by simp [totientInt], fun {m n} hmn => ?_⟩
  simp only [totientInt, ArithmeticFunction.coe_mk]
  exact_mod_cast Nat.totient_mul hmn

private noncomputable def phiStarAF : ArithmeticFunction ℤ :=
  ArithmeticFunction.moebius * totientInt

private lemma phiStarAF_isMult : phiStarAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.mul totientInt_isMult

private lemma phiStarAF_apply (q : ℕ) :
    phiStarAF q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (Nat.totient d : ℤ) := by
  change (ArithmeticFunction.moebius * totientInt) q = _
  rw [ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * (totientInt b : ℤ))]
  rfl

private lemma primSet_card_eq_phiStarAF {q : ℕ} (hq : 1 ≤ q) :
    ((primSet q).card : ℝ) = (phiStarAF q : ℝ) := by
  have h := Conjectures.NegMoments.PrimitiveCharGramIdentity q {1} (fun _ => 1) hq
    (fun n hn => by rw [Finset.mem_singleton.mp hn]; exact Nat.coprime_one_left q)
  dsimp only at h
  simp only [Finset.sum_singleton, one_mul, Nat.cast_one, map_one, norm_one, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.dist_self, dvd_zero, ite_true, star_one,
    Complex.one_re] at h
  have hlhs : ((primSet q).card : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) := by
    simpa [primSet] using h
  rw [hlhs, phiStarAF_apply]
  push_cast
  rfl

private lemma phiStarAF_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    phiStarAF (p ^ k) =
      if k = 1 then (p : ℤ) - 2 else ((p : ℤ) ^ (k - 2)) * ((p : ℤ) - 1) ^ 2 := by
  rw [phiStarAF_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℤ) * (Nat.totient (p ^ j) : ℤ) =
      (ArithmeticFunction.moebius (p ^ (k - j)) : ℤ) * (Nat.totient (p ^ j) : ℤ) := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.pow_div hjk hp.pos]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [ite_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      pow_one, ArithmeticFunction.moebius_apply_prime hp, pow_zero, Nat.totient_one, Nat.cast_one,
      mul_one, Nat.sub_self, ArithmeticFunction.moebius_apply_one, one_mul,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    ring
  · rw [ite_eq_right hk1]
    have hk2 : 2 ≤ k := by omega
    have hsplit : k + 1 = (k - 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range (k - 1),
        (ArithmeticFunction.moebius (p ^ (k - j)) : ℤ) * (Nat.totient (p ^ j) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < k - 1 := Finset.mem_range.mp hj
      have hge2 : 2 ≤ k - j := by omega
      have hnsq : ¬ Squarefree (p ^ (k - j)) := by
        intro hsq
        have hdv : p * p ∣ p ^ (k - j) := by
          rw [← sq]
          exact Nat.pow_dvd_pow p hge2
        exact hp.not_isUnit (hsq p hdv)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
    rw [hzero, zero_add]
    have he1 : k - (k - 1) = 1 := by omega
    have he2 : k - (k - 1 + 1) = 0 := by omega
    have he3 : k - 1 + 1 = k := by omega
    rw [he1, he2, he3, pow_one, pow_zero, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one, one_mul, neg_one_mul,
      Nat.totient_prime_pow hp (show 0 < k - 1 by omega),
      Nat.totient_prime_pow hp (show 0 < k by omega)]
    have hpow1 : (p ^ (k - 1 - 1) : ℕ) = p ^ (k - 2) := by rw [Nat.sub_sub]
    have hpow2 : (p ^ (k - 1) : ℕ) = p ^ (k - 2) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow1, hpow2]
    push_cast
    rw [Nat.cast_sub hp.one_le]
    ring

private lemma mult_prod_coprime {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (S : Finset ℕ) (g : ℕ → ℕ) (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (g a) (g b))) :
    f (∏ x ∈ S, g x) = ∏ x ∈ S, f (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hf.1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ x ∈ s, g x) :=
      Nat.Coprime.prod_right fun x hx => hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hx) (fun he => ha (he ▸ hx))
    rw [hf.2 hcop_a, ih (hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))]

private lemma phiStarAF_eq_prod {q : ℕ} (hq : q ≠ 0) :
    phiStarAF q = ∏ p ∈ q.primeFactors, phiStarAF (p ^ q.factorization p) := by
  have hprod : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq
  conv_lhs => rw [← hprod]
  refine mult_prod_coprime phiStarAF_isMult q.primeFactors (fun p => p ^ q.factorization p) ?_
  intro p hp r hr hne
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpr := Nat.prime_of_mem_primeFactors hr
  exact ((Nat.coprime_primes hpp hpr).mpr hne).pow _ _

private lemma card_sqfree_divisors_le {q : ℕ} (hq : q ≠ 0) :
    ((q.divisors.filter (fun d => ArithmeticFunction.moebius (q / d) ≠ 0)).card : ℝ) ≤
      (2 : ℝ) ^ q.primeFactors.card := by
  let S := q.divisors.filter (fun d => ArithmeticFunction.moebius (q / d) ≠ 0)
  have hinj : Set.InjOn (fun d : ℕ => (q / d).primeFactors) (S : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have hd1' := Finset.mem_filter.mp hd1
    have hd2' := Finset.mem_filter.mp hd2
    have hdv1 : d1 ∣ q := Nat.dvd_of_mem_divisors hd1'.1
    have hdv2 : d2 ∣ q := Nat.dvd_of_mem_divisors hd2'.1
    have hsq1 : Squarefree (q / d1) := by
      by_contra h
      exact hd1'.2 (ArithmeticFunction.moebius_eq_zero_of_not_squarefree h)
    have hsq2 : Squarefree (q / d2) := by
      by_contra h
      exact hd2'.2 (ArithmeticFunction.moebius_eq_zero_of_not_squarefree h)
    have hprod1 : ∏ p ∈ (q / d1).primeFactors, p = q / d1 :=
      Nat.prod_primeFactors_of_squarefree hsq1
    have hprod2 : ∏ p ∈ (q / d2).primeFactors, p = q / d2 :=
      Nat.prod_primeFactors_of_squarefree hsq2
    have hqdiv : q / d1 = q / d2 := by
      have heq' : (q / d1).primeFactors = (q / d2).primeFactors := heq
      rw [← hprod1, heq', hprod2]
    have hpos1 : 0 < q / d1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdv1)
      (Nat.pos_of_dvd_of_pos hdv1 (Nat.pos_of_ne_zero hq))
    have hmul : q / d1 * d1 = q / d2 * d2 := by
      rw [Nat.div_mul_cancel hdv1, Nat.div_mul_cancel hdv2]
    rw [hqdiv] at hmul
    exact Nat.eq_of_mul_eq_mul_left (hqdiv ▸ hpos1) hmul
  have hsub : S.image (fun d => (q / d).primeFactors) ⊆ q.primeFactors.powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_powerset]
    have hdv : q / d ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
    exact Nat.primeFactors_mono hdv hq
  have hcard : S.card ≤ 2 ^ q.primeFactors.card := by
    calc S.card = (S.image (fun d => (q / d).primeFactors)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.primeFactors.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ q.primeFactors.card := Finset.card_powerset _
  exact_mod_cast hcard

private lemma odd_prime_ratio_prod :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
      (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 2))) ≤ 2 * (n : ℝ) + 1 := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_odd : 2 * k + 3 ≤ m := by
      have hinj : Set.InjOn (fun p : ℕ => (p - 3) / 2) (S : Set ℕ) := by
        intro a ha b hb hab
        have hpa := hS a ha
        have hpb := hS b hb
        have hoa : a % 2 = 1 := hpa.1.eq_two_or_odd.resolve_left (by omega)
        have hob : b % 2 = 1 := hpb.1.eq_two_or_odd.resolve_left (by omega)
        dsimp only at hab
        omega
      have hsub : S.image (fun p => (p - 3) / 2) ⊆ Finset.range ((m - 1) / 2) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have hpm : p ≤ m := Finset.le_max' S p hp
        have hp3 := (hS p hp).2
        have hpm_odd : m % 2 = 1 := (hS m hm_mem).1.eq_two_or_odd.resolve_left (by have := (hS m hm_mem).2; omega)
        rw [Finset.mem_range]
        omega
      have hle : k + 1 ≤ (m - 1) / 2 := by
        calc k + 1 = S.card := hcard.symm
          _ = (S.image (fun p => (p - 3) / 2)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range ((m - 1) / 2)).card := Finset.card_le_card hsub
          _ = (m - 1) / 2 := Finset.card_range _
      omega
    have herase_card : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hih := ih (S.erase m) herase_card (fun p hp => hS p (Finset.mem_of_mem_erase hp))
    rw [← Finset.mul_prod_erase S _ hm_mem]
    have hm_real : (2 * (k : ℝ) + 3) ≤ (m : ℝ) := by exact_mod_cast hm_odd
    have hden1 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have hden2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hratio : (m : ℝ) / ((m : ℝ) - 2) ≤ (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    have hprod_nn : 0 ≤ ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_of_mem_erase hp)).2
      exact div_nonneg (by linarith) (by linarith)
    calc ((m : ℝ) / ((m : ℝ) - 2)) * (∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 2)))
        ≤ ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1)) * (2 * (k : ℝ) + 1) :=
          mul_le_mul hratio hih hprod_nn (by positivity)
      _ = 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          field_simp [hden2.ne']
          ring

lemma q_div_primSet_le_odd_prime_product {q : ℕ} (hq : 1 ≤ q)
    (hprim : 0 < (primSet q).card) :
    (q : ℝ) / ((primSet q).card : ℝ) ≤
      4 * ∏ p ∈ q.primeFactors.erase 2, (1 + 2 / ((p : ℝ) - 2)) := by
  have hq0 : q ≠ 0 := by omega
  have hcard_pos : (0 : ℝ) < ((primSet q).card : ℝ) := by exact_mod_cast hprim
  rw [primSet_card_eq_phiStarAF (by omega : 1 ≤ q), phiStarAF_eq_prod hq0] at hcard_pos ⊢
  have hq_prod_nat : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq0
  have hq_prod : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) := by
    exact_mod_cast hq_prod_nat.symm
  have hfac_ne : ∀ p ∈ q.primeFactors, phiStarAF (p ^ q.factorization p) ≠ 0 := by
    intro p hp hzero
    have hprod0 : (∏ r ∈ q.primeFactors, phiStarAF (r ^ q.factorization r)) = 0 :=
      Finset.prod_eq_zero hp hzero
    rw [hprod0] at hcard_pos
    simp at hcard_pos
  have hfac_pos : ∀ p ∈ q.primeFactors, (0 : ℝ) < (phiStarAF (p ^ q.factorization p) : ℝ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [phiStarAF_prime_pow hpp hk]
    by_cases hk1 : q.factorization p = 1
    · rw [ite_eq_left hk1]
      have hne := hfac_ne p hp
      rw [phiStarAF_prime_pow hpp hk, ite_eq_left hk1] at hne
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      push_cast
      linarith
    · rw [ite_eq_right hk1]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      push_cast
      exact mul_pos (pow_pos hp0 _) (sq_pos_of_pos hm1)
  rw [hq_prod, Int.cast_prod, ← Finset.prod_div_distrib]
  have hfactor : ∀ p ∈ q.primeFactors,
      ((p ^ q.factorization p : ℕ) : ℝ) / (phiStarAF (p ^ q.factorization p) : ℝ) ≤
        if p = 2 then 4 else (p : ℝ) / ((p : ℝ) - 2) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hpos := hfac_pos p hp
    rw [phiStarAF_prime_pow hpp hk] at hpos ⊢
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl]
      have hk1 : q.factorization 2 ≠ 1 := by
        intro h1
        have hne := hfac_ne 2 hp
        rw [phiStarAF_prime_pow hpp hk, ite_eq_left h1] at hne
        simp at hne
      rw [ite_eq_right hk1] at hpos ⊢
      have hk2 : 2 ≤ q.factorization 2 := by omega
      have hpow : (2 : ℝ) ^ q.factorization 2 = (2 : ℝ) ^ (q.factorization 2 - 2) * 4 := by
        have : q.factorization 2 = (q.factorization 2 - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      push_cast at hpos ⊢
      rw [hpow]
      have hp0 : (0 : ℝ) < (2 : ℝ) ^ (q.factorization 2 - 2) := by positivity
      rw [mul_one, mul_div_cancel_left₀ _ hp0.ne']
    · rw [ite_eq_right hp2]
      have hp3 : (3 : ℝ) ≤ p := by
        have := hpp.two_le
        have : 3 ≤ p := by omega
        exact_mod_cast this
      by_cases hk1 : q.factorization p = 1
      · rw [ite_eq_left hk1, hk1, pow_one]
        push_cast
        exact le_rfl
      · rw [ite_eq_right hk1] at hpos ⊢
        have hk2 : 2 ≤ q.factorization p := by omega
        have hpow : (p : ℝ) ^ q.factorization p = (p : ℝ) ^ (q.factorization p - 2) * (p : ℝ) ^ 2 := by
          have : q.factorization p = (q.factorization p - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
        push_cast at hpos ⊢
        rw [hpow]
        have hpm : (0 : ℝ) < (p : ℝ) ^ (q.factorization p - 2) := pow_pos (by linarith) _
        have hden1 : (0 : ℝ) < (p : ℝ) ^ (q.factorization p - 2) * ((p : ℝ) - 1) ^ 2 :=
          mul_pos hpm (sq_pos_of_pos (by linarith))
        rw [div_le_div_iff₀ hden1 (by linarith)]
        have hkey : (p : ℝ) ^ 2 * ((p : ℝ) - 2) ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by
          nlinarith [sq_nonneg ((p : ℝ) - 1)]
        nlinarith [mul_le_mul_of_nonneg_left hkey hpm.le]
  calc ∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) / (phiStarAF (p ^ q.factorization p) : ℝ)
      ≤ ∏ p ∈ q.primeFactors, (if p = 2 then (4 : ℝ) else (p : ℝ) / ((p : ℝ) - 2)) :=
        Finset.prod_le_prod₀ (fun p hp => div_nonneg (Nat.cast_nonneg _) (hfac_pos p hp).le) hfactor
    _ ≤ 4 * ∏ p ∈ q.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 2)) := by
        by_cases h2 : 2 ∈ q.primeFactors
        · rw [← Finset.mul_prod_erase _ _ h2, ite_eq_left rfl]
          have heq : ∏ p ∈ q.primeFactors.erase 2,
              (if p = 2 then (4 : ℝ) else (p : ℝ) / ((p : ℝ) - 2)) =
              ∏ p ∈ q.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 2)) :=
            Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_erase.mp hp).1
          rw [heq]
        · rw [Finset.erase_eq_of_notMem h2]
          have heq : ∏ p ∈ q.primeFactors, (if p = 2 then (4 : ℝ) else (p : ℝ) / ((p : ℝ) - 2)) =
              ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            exact ite_eq_right (fun he : p = 2 => h2 (he ▸ hp))
          rw [heq]
          have hnn : 0 ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) := by
            refine Finset.prod_nonneg fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            have : 3 ≤ p := by have := hpp.two_le; have : p ≠ 2 := fun he => h2 (he ▸ hp); omega
            have : (3 : ℝ) ≤ p := by exact_mod_cast this
            exact div_nonneg (by linarith) (by linarith)
          linarith
    _ = 4 * ∏ p ∈ q.primeFactors.erase 2, (1 + 2 / ((p : ℝ) - 2)) := by
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_erase.mp hp
        have hge := (Nat.prime_of_mem_primeFactors hp'.2).two_le
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith] <;> ring

private lemma q_div_primSet_le {q : ℕ} (hq : 3 ≤ q) (hprim : 0 < (primSet q).card) :
    (q : ℝ) / ((primSet q).card : ℝ) ≤ 4 * (2 * (q.primeFactors.card : ℝ) + 1) := by
  calc
    _ ≤ 4 * ∏ p ∈ q.primeFactors.erase 2, (1 + 2 / ((p : ℝ) - 2)) :=
      q_div_primSet_le_odd_prime_product (by omega) hprim
    _ = 4 * ∏ p ∈ q.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 2)) := by
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp' := Finset.mem_erase.mp hp
        have hge := (Nat.prime_of_mem_primeFactors hp'.2).two_le
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith] <;> ring
    _ ≤ 4 * (2 * ((q.primeFactors.erase 2).card : ℝ) + 1) := by
        gcongr
        refine odd_prime_ratio_prod (q.primeFactors.erase 2).card (q.primeFactors.erase 2) rfl fun p hp => ?_
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        have := hpp.two_le
        exact ⟨hpp, by omega⟩
    _ ≤ 4 * (2 * (q.primeFactors.card : ℝ) + 1) := by
        have hce : ((q.primeFactors.erase 2).card : ℝ) ≤ (q.primeFactors.card : ℝ) := by
          exact_mod_cast Finset.card_erase_le
        linarith

private lemma factorial_le_prod_pos :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → (∀ p ∈ S, 1 ≤ p) →
      n.factorial ≤ ∏ p ∈ S, p := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 1 m := fun p hp =>
      Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
    have hle : k + 1 ≤ m := by
      calc k + 1 = S.card := hcard.symm
        _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by simp
    have herase_card : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hih := ih (S.erase m) herase_card (fun p hp => hS p (Finset.mem_of_mem_erase hp))
    rw [Nat.factorial_succ, ← Finset.mul_prod_erase S _ hm_mem]
    exact Nat.mul_le_mul hle hih

private lemma factorial_le_of_primeFactors {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card).factorial ≤ q := by
  have h1 := factorial_le_prod_pos q.primeFactors.card q.primeFactors rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hdvd : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
  exact h1.trans (Nat.le_of_dvd (by omega) hdvd)

private lemma log_factorial_ge (v : ℕ) (hv : 1 ≤ v) :
    (v : ℝ) * (Real.log (v : ℝ) - 1) ≤ Real.log ((v.factorial : ℕ) : ℝ) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hfpos : (0 : ℝ) < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  have hterm : (v : ℝ) ^ v / (v.factorial : ℝ) ≤ Real.exp (v : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hvpos.le (v + 1)
    have hsingle : (v : ℝ) ^ v / (v.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (v + 1), (v : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (v : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self v))
    exact hsingle.trans hsum
  have hfact_ge : (v : ℝ) ^ v * Real.exp (-(v : ℝ)) ≤ (v.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_iff₀ hfpos] at hterm
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hlog := Real.log_le_log (by positivity) hfact_ge
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma schur_density_ratio_le {q : ℕ} {b : ℝ} (hq : 3 ≤ q) (hb : 1 ≤ b)
    (hprim : 0 < (primSet q).card) (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) :
    (q : ℝ) * (2 : ℝ) ^ q.primeFactors.card / ((primSet q).card : ℝ) ≤
      Real.exp ((8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b))) := by
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set S : ℝ := Real.log Db
  set v : ℕ := q.primeFactors.card
  have hDb_pos : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb
  have hS_ge : 100 ≤ S := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log Db := Real.log_le_log (Real.exp_pos 100) hDb
  have hS_pos : 0 < S := by linarith
  have hDb_ge_S2 : (1000 : ℝ) * S ^ 2 ≤ Db := by
    have hs := Real.sum_le_exp_of_nonneg hS_pos.le 6
    have hterm : S ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 6, S ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => S ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 5 < 6))
    have h5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
    rw [h5] at hterm
    have h2 : S ^ 5 / 120 ≤ Db := by
      have := hterm.trans hs
      rwa [Real.exp_log hDb_pos] at this
    have hS3_ge : (120000 : ℝ) ≤ S ^ 3 := by nlinarith [sq_nonneg S]
    have hS5_ge : (120000 : ℝ) * S ^ 2 ≤ S ^ 5 := by
      have := mul_le_mul_of_nonneg_right hS3_ge (sq_nonneg S)
      linarith [show S ^ 3 * S ^ 2 = S ^ 5 by ring]
    linarith
  have hv_le : (v : ℝ) ≤ (11 / 10 : ℝ) * Db / S := by
    by_contra hvgt
    have hvgt' : (11 / 10 : ℝ) * Db / S < (v : ℝ) := lt_of_not_ge hvgt
    have hv1 : 1 ≤ v := by
      have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) * Db / S := by
        rw [le_div_iff₀ hS_pos]
        have hS1 : S ≤ S ^ 2 := by nlinarith
        nlinarith
      have h2 : (1 : ℝ) < (v : ℝ) := lt_of_le_of_lt h1 hvgt'
      exact_mod_cast h2.le
    have hlogv_ge : Real.log ((11 / 10 : ℝ) * Db / S) ≤ Real.log (v : ℝ) :=
      Real.log_le_log (by positivity) hvgt'.le
    rw [Real.log_div (by positivity) hS_pos.ne', Real.log_mul (by norm_num) hDb_pos.ne'] at hlogv_ge
    have hlog11 : (0 : ℝ) ≤ Real.log (11 / 10 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogS_le : Real.log S ≤ S / 20 + 3 := by
      have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < S / 20 by linarith)
      rw [Real.log_div hS_pos.ne' (by norm_num)] at hsub
      have hlog20 : Real.log 20 ≤ 4 := by
        have h20 : (20 : ℝ) ≤ Real.exp 4 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at hs
          linarith
        have hl := Real.log_le_log (by norm_num) h20
        rwa [Real.log_exp] at hl
      linarith
    have hlogv_m1' : (91 / 100 : ℝ) * S ≤ Real.log (v : ℝ) - 1 := by
      change Real.log (11 / 10 : ℝ) + S - Real.log S ≤ Real.log (v : ℝ) at hlogv_ge
      linarith
    have hvf_ge : Db < Real.log ((v.factorial : ℕ) : ℝ) := by
      have hlf := log_factorial_ge v hv1
      have hmul1 : ((11 / 10 : ℝ) * Db / S) * ((91 / 100 : ℝ) * S) < (v : ℝ) * ((91 / 100 : ℝ) * S) :=
        mul_lt_mul_of_pos_right hvgt' (by positivity)
      have hmul2 : (v : ℝ) * ((91 / 100 : ℝ) * S) ≤ (v : ℝ) * (Real.log (v : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlogv_m1' (Nat.cast_nonneg v)
      have hsimp : ((11 / 10 : ℝ) * Db / S) * ((91 / 100 : ℝ) * S) = (1001 / 1000 : ℝ) * Db := by
        field_simp [hS_pos.ne']; ring
      linarith
    have hvf_le : Real.log ((v.factorial : ℕ) : ℝ) ≤ Db := by
      have hf1 : (v.factorial : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast factorial_le_of_primeFactors (by omega : 1 ≤ q)
      have hf2 : (q : ℝ) ≤ (q : ℝ) * b := le_mul_of_one_le_right (by positivity) hb
      exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos v) (hf1.trans hf2)
    linarith
  have hbase := q_div_primSet_le hq hprim
  have h1 : (q : ℝ) * (2 : ℝ) ^ v / ((primSet q).card : ℝ) ≤
      4 * (2 * (v : ℝ) + 1) * (2 : ℝ) ^ v := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  apply h1.trans
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * (2 * (v : ℝ) + 1) * (2 : ℝ) ^ v)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h42v : 4 * (2 * (v : ℝ) + 1) ≤ 10 * Db := by
    have hvs : (v : ℝ) ≤ Db := by
      have : (11 / 10 : ℝ) * Db / S ≤ Db := by
        rw [div_le_iff₀ hS_pos]
        nlinarith
      linarith
    have hDb4 : 4 ≤ Db := by nlinarith
    linarith
  have hlog42v : Real.log (4 * (2 * (v : ℝ) + 1)) ≤ S + 3 := by
    have h10 : Real.log (10 * Db) = Real.log 10 + S := Real.log_mul (by norm_num) hDb_pos.ne'
    have hlog10 : Real.log 10 ≤ 3 := by
      have hle10 : (10 : ℝ) ≤ Real.exp 3 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs
        linarith
      have hl := Real.log_le_log (by norm_num) hle10
      rwa [Real.log_exp] at hl
    have hl := Real.log_le_log (by positivity) h42v
    linarith
  have hS3 : S + 3 ≤ (3 / 100 : ℝ) * Db / S := by
    rw [le_div_iff₀ hS_pos]
    nlinarith
  have hvlog2 : (v : ℝ) * Real.log 2 ≤ (77 / 100 : ℝ) * Db / S := by
    have hmul : (v : ℝ) * Real.log 2 ≤ ((11 / 10 : ℝ) * Db / S) * (7 / 10 : ℝ) :=
      mul_le_mul hv_le hlog2.le (Real.log_nonneg (by norm_num)) (by positivity)
    have hrew : ((11 / 10 : ℝ) * Db / S) * (7 / 10 : ℝ) = (77 / 100 : ℝ) * Db / S := by ring
    linarith
  have hadd : (3 / 100 : ℝ) * Db / S + (77 / 100 : ℝ) * Db / S = (8 / 10 : ℝ) * Db / S := by ring
  linarith

private lemma offdiag_row_count {m d K : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 (m + K)).filter (fun n => n ≠ m ∧ Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card ≤
      2 * (K / d) := by
  let A := (Finset.Icc 1 (m + K)).filter (fun n => n ≠ m ∧ Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)
  let B := Finset.Icc 1 (K / d)
  let f1 (k : ℕ) := m + k * d
  let f2 (k : ℕ) := m - k * d
  have hsub : A ⊆ B.image f1 ∪ B.image f2 := by
    intro n hn
    obtain ⟨_, hne, hle, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      exact hne (Nat.eq_of_dist_eq_zero hk).symm
    have hk_le : k ≤ K / d := by
      rw [Nat.le_div_iff_mul_le hd]
      have : k * d = Nat.dist m n := by rw [mul_comm, ← hk]
      omega
    have hkB : k ∈ B := Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hmn : m ≤ n
    · left
      refine ⟨k, hkB, ?_⟩
      have hdist : Nat.dist m n = n - m := Nat.dist_eq_sub_of_le hmn
      have hkd : k * d = n - m := by rw [mul_comm, ← hk, hdist]
      dsimp [f1]
      omega
    · right
      refine ⟨k, hkB, ?_⟩
      have hnm : n ≤ m := le_of_not_ge hmn
      have hdist : Nat.dist m n = m - n := Nat.dist_eq_sub_of_le_right hnm
      have hkd : k * d = m - n := by rw [mul_comm, ← hk, hdist]
      dsimp [f2]
      omega
  calc A.card ≤ (B.image f1 ∪ B.image f2).card := Finset.card_le_card hsub
    _ ≤ (B.image f1).card + (B.image f2).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (K / d) := by simp [B]; omega

private lemma fejer_support_dist {b N : ℝ} {m n : ℕ} (hb : 1 ≤ b) (hN : 1 ≤ N)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmN : (m : ℝ) ≤ N) (hnN : (n : ℝ) ≤ N)
    (hne : m ≠ n) (hpos : 0 < max 0 (1 - 2 * b * |Real.log ((n : ℝ) / (m : ℝ))|)) :
    Nat.dist m n ≤ ⌊N / (2 * b)⌋₊ := by
  have hb0 : 0 < b := by linarith
  have hlt : 2 * b * |Real.log ((n : ℝ) / (m : ℝ))| < 1 := by
    by_contra hge
    have : max (0 : ℝ) (1 - 2 * b * |Real.log ((n : ℝ) / (m : ℝ))|) = 0 :=
      max_eq_left (by linarith)
    linarith
  rw [Nat.le_floor_iff (by positivity)]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have aux : ∀ a c : ℕ, 1 ≤ a → a < c → (c : ℝ) ≤ N →
      2 * b * Real.log ((c : ℝ) / (a : ℝ)) < 1 → ((c - a : ℕ) : ℝ) ≤ N / (2 * b) := by
    intro a c ha1 hac hcN hlg
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have h1 : 1 - (a : ℝ) / (c : ℝ) ≤ Real.log ((c : ℝ) / (a : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hc0 ha0)
      rwa [inv_div] at h
    have h2 : ((c - a : ℕ) : ℝ) / (c : ℝ) = 1 - (a : ℝ) / (c : ℝ) := by
      rw [Nat.cast_sub hac.le]
      field_simp [hc0.ne']
    rw [← h2] at h1
    have h3 : ((c - a : ℕ) : ℝ) ≤ Real.log ((c : ℝ) / (a : ℝ)) * (c : ℝ) :=
      (div_le_iff₀ hc0).mp h1
    have hlg_nn : 0 ≤ Real.log ((c : ℝ) / (a : ℝ)) :=
      Real.log_nonneg ((one_le_div ha0).mpr (by exact_mod_cast hac.le))
    have h4 : Real.log ((c : ℝ) / (a : ℝ)) * (c : ℝ) ≤ Real.log ((c : ℝ) / (a : ℝ)) * N :=
      mul_le_mul_of_nonneg_left hcN hlg_nn
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * b)]
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · rw [Nat.dist_eq_sub_of_le hlt'.le]
    have hpos_log : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm0).mpr (by exact_mod_cast hlt'.le))
    rw [abs_of_nonneg hpos_log] at hlt
    exact aux m n hm1 hlt' hnN hlt
  · rw [Nat.dist_eq_sub_of_le_right hgt'.le]
    have hneg_log : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hpos_log : 0 ≤ Real.log ((m : ℝ) / (n : ℝ)) :=
      Real.log_nonneg ((one_le_div hn0).mpr (by exact_mod_cast hgt'.le))
    rw [hneg_log, abs_neg, abs_of_nonneg hpos_log] at hlt
    exact aux n m hn1 hgt' hmN hlt

private lemma window_ge_quarter {u : ℝ} (hu : |u| ≤ 1) :
    (1 / 4 : ℝ) ≤ if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2 := by
  by_cases h0 : u = 0
  · rw [ite_eq_left h0]; norm_num
  · rw [ite_eq_right h0]
    have hne : u / 4 ≠ 0 := div_ne_zero h0 (by norm_num)
    rw [← Real.sinc_of_ne_zero hne]
    have hb : |u / 4| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.pi_gt_three]
    have hc := Real.cos_le_sinc hb
    have hh := Real.one_sub_sq_div_two_le_cos (x := u / 4)
    have hsq : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u,
        mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
    nlinarith [sq_nonneg (Real.sinc (u / 4) - 1 / 2)]

theorem hybrid_mean_value_le {q : ℕ} {T b N : ℝ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ N) (a : ℕ → ℂ) :
    hybridAvg q T b (fun χ t => ‖∑ n ∈ S, a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  have hb0 : 0 < b := by linarith
  have hcard0 : (0 : ℝ) < ((primSet q).card : ℝ) := by exact_mod_cast hprim
  let S' := S.filter (fun n => Nat.Coprime n q)
  have hpoly_eq (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ∑ n ∈ S, a n * χ (n : ZMod q) * dirWave n t =
      ∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hnot => ?_
    have hncop : ¬ Nat.Coprime n q := by simpa [S', hn] using hnot
    have hnis : ¬ IsCoprime (n : ℤ) (q : ℤ) := by
      rwa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    have hzero : χ (n : ZMod q) = 0 := by
      have := (χ.apply_eq_zero_iff (n : ℤ)).mpr hnis
      simpa using this
    simp [hzero]
  simp_rw [hpoly_eq]
  have hS'_prop : ∀ n ∈ S', 1 ≤ n ∧ Nat.Coprime n q := fun n hn =>
    ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
  let tc : ℝ := T + b / 2
  have hfejer := Conjectures.NegMoments.FejerFourierHybridIdentity q b tc S' a
    (by omega : 1 ≤ q) hb hS'_prop
  dsimp only at hfejer
  let W (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2
  let G (m n : ℕ) : ℝ := ∑ d ∈ q.divisors,
    if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) else 0
  let M (m n : ℕ) : ℝ := max 0 (1 - 2 * b * |Real.log ((n : ℝ) / (m : ℝ))|)
  let c (n : ℕ) : ℂ := a n * dirWave n tc
  have hfejer_eq : (1 / (4 * Real.pi * b)) *
      (∑ χ ∈ primSet q, ∫ t : ℝ, W ((t - tc) / b) *
        ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) =
      ∑ m ∈ S', ∑ n ∈ S', (G m n * M m n) * (c m * star (c n)).re := by
    have hsum_prim : (∑ χ ∈ primSet q, ∫ t : ℝ, W ((t - tc) / b) *
        ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) =
        letI := Classical.propDecidable
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ∫ t : ℝ, (if (t - tc) / b = 0 then 1 else (Real.sin ((t - tc) / b / 4) / ((t - tc) / b / 4)) ^ 2) *
            ‖∑ n ∈ S', a n * χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
      refine Finset.sum_congr (by ext χ; simp [primSet]) fun χ _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      congr 1
    rw [hsum_prim]
    refine hfejer.trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [G, M, c, dirWave]
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> rfl
  have hW_nn (u : ℝ) : 0 ≤ W u := by
    dsimp [W]; split_ifs <;> positivity
  have hW_int (χ : DirichletCharacter ℂ q) :
      Integrable (fun t : ℝ => W ((t - tc) / b) *
        ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) := by
    have hcont : Continuous (fun t : ℝ => ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) := by
      have hc : Continuous (fun t : ℝ => ∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t) :=
        continuous_finsetSum S' fun n hn => continuous_const.mul (continuous_dirWave (hS'_prop n hn).1)
      exact hc.norm.pow 2
    have hW_eq (t : ℝ) : W ((t - tc) / b) = Real.sinc (((t - tc) / b) / 4) ^ 2 := by
      dsimp [W]
      by_cases h0 : (t - tc) / b = 0
      · simp [h0]
      · rw [ite_eq_right h0, Real.sinc_of_ne_zero (div_ne_zero h0 (by norm_num))]
    simp_rw [hW_eq]
    have hsinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
      apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have h1 : Real.sinc x ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
      have h2 : (Real.sinc x * x) ^ 2 ≤ 1 := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
          nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
      nlinarith
    have hw1 : Integrable (fun t : ℝ => Real.sinc (((t - tc) / b) / 4) ^ 2) := by
      have hscale : Integrable (fun t : ℝ => Real.sinc ((1 / (4 * b)) * t) ^ 2) :=
        hsinc_int.comp_mul_left' (by positivity : (1 / (4 * b) : ℝ) ≠ 0)
      have hshift := hscale.comp_sub_right tc
      refine hshift.congr (Filter.Eventually.of_forall fun t => ?_)
      congr 2; ring
    refine hw1.mul_bdd (c := (∑ n ∈ S', ‖a n‖) ^ 2) hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (norm_sum_le S' _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, norm_dirWave (hS'_prop n hn).1, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hhard : (1 / 4 : ℝ) * (∑ χ ∈ primSet q,
      ∫ t in Icc T (T + b), ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) ≤
      ∑ χ ∈ primSet q, ∫ t : ℝ, W ((t - tc) / b) *
        ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [← integral_const_mul]
    have hcont : Continuous (fun t : ℝ => ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2) := by
      have hc : Continuous (fun t : ℝ => ∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t) :=
        continuous_finsetSum S' fun n hn => continuous_const.mul (continuous_dirWave (hS'_prop n hn).1)
      exact hc.norm.pow 2
    refine le_trans ?_ (setIntegral_le_integral (s := Icc T (T + b)) (hW_int χ)
      (Filter.Eventually.of_forall fun t => mul_nonneg (hW_nn _) (sq_nonneg _)))
    refine setIntegral_mono_on ((continuous_const.mul hcont).integrableOn_Icc)
      (hW_int χ).integrableOn measurableSet_Icc fun t ht => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply window_ge_quarter
    rw [abs_le]
    dsimp [tc]
    constructor
    · rw [le_div_iff₀ hb0]; linarith [ht.1]
    · rw [div_le_iff₀ hb0]; linarith [ht.2]
  have hdiag (m : ℕ) (hm : m ∈ S') :
      (G m m * M m m) * (c m * star (c m)).re = ((primSet q).card : ℝ) * ‖a m‖ ^ 2 := by
    have hGmm : G m m = ((primSet q).card : ℝ) := by
      rw [primSet_card_eq_phiStarAF (by omega : 1 ≤ q), phiStarAF_apply]
      dsimp [G]
      simp only [Nat.dist_self, dvd_zero, ite_true]
      push_cast
      rfl
    have hMmm : M m m = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (hS'_prop m hm).1; omega)
      simp [M, div_self hm0]
    have hcm : (c m * star (c m)).re = ‖a m‖ ^ 2 := by
      change (c m * (starRingEnd ℂ) (c m)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      dsimp [c]
      rw [norm_mul, norm_dirWave (hS'_prop m hm).1, mul_one]
    rw [hGmm, hMmm, mul_one, hcm]
  have hsymm (m n : ℕ) (_hm : m ∈ S') (_hn : n ∈ S') :
      |G m n| * M m n = |G n m| * M n m := by
    have hG : G m n = G n m := by
      dsimp [G]; simp_rw [Nat.dist_comm]
    have hM : M m n = M n m := by
      dsimp [M]
      have hlog : |Real.log ((n : ℝ) / (m : ℝ))| = |Real.log ((m : ℝ) / (n : ℝ))| := by
        rw [show (n : ℝ) / (m : ℝ) = ((m : ℝ) / (n : ℝ))⁻¹ by rw [inv_div], Real.log_inv, abs_neg]
      rw [hlog]
    rw [hG, hM]
  have hoff_row (m : ℕ) (hm : m ∈ S') :
      ∑ n ∈ S'.erase m, |G m n| * M m n ≤
        (N / b) * (2 : ℝ) ^ q.primeFactors.card := by
    let K := ⌊N / (2 * b)⌋₊
    have hterm (n : ℕ) (hn : n ∈ S'.erase m) :
        |G m n| * M m n ≤
          if Nat.dist m n ≤ K then
            ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
              |((ArithmeticFunction.moebius (q / d) : ℝ))| * (Nat.totient d : ℝ) else 0
          else 0 := by
      have hnS' := (Finset.mem_erase.mp hn).2
      have hne : n ≠ m := (Finset.mem_erase.mp hn).1
      have hMle : M m n ≤ 1 := by
        dsimp [M]
        exact max_le zero_le_one (by
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * b)
            (abs_nonneg (Real.log ((n : ℝ) / (m : ℝ))))])
      have hMnn : 0 ≤ M m n := le_max_left _ _
      by_cases hMpos : 0 < M m n
      · have hdist : Nat.dist m n ≤ K :=
          fejer_support_dist hb hN1 (hS'_prop m hm).1 (hS'_prop n hnS').1
            (hS m (Finset.mem_filter.mp hm).1).2 (hS n (Finset.mem_filter.mp hnS').1).2
            hne.symm hMpos
        rw [ite_eq_left hdist]
        refine (mul_le_of_le_one_right (abs_nonneg _) hMle).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient d))]
        · simp
      · have hM0 : M m n = 0 := le_antisymm (le_of_not_gt hMpos) hMnn
        rw [hM0, mul_zero]
        split_ifs
        · exact Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
        · exact le_rfl
    refine (Finset.sum_le_sum hterm).trans ?_
    have hswap : (∑ n ∈ S'.erase m,
        if Nat.dist m n ≤ K then
          ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
            |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0
        else 0) =
      ∑ d ∈ q.divisors,
        |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) *
          ((S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card := by
      have h1 (n : ℕ) : (if Nat.dist m n ≤ K then
          ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then
            |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0
        else 0) =
          ∑ d ∈ q.divisors, if Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n then
            |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) else 0 := by
        split_ifs with h
        · exact Finset.sum_congr rfl fun d _ => by simp [h]
        · simp [h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hq0 : q ≠ 0 := by omega
    calc ∑ d ∈ q.divisors,
            |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) *
              (((S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card : ℝ)
        ≤ ∑ d ∈ q.divisors.filter (fun d => ArithmeticFunction.moebius (q / d) ≠ 0), (N / b) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun d hd => ?_
          by_cases hμ : ArithmeticFunction.moebius (q / d) = 0
          · simp [hμ]
          · rw [ite_eq_left hμ]
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
            have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
            have hsub : (S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n) ⊆
                (Finset.Icc 1 (m + K)).filter (fun n => n ≠ m ∧ Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n) := by
              intro n hn
              obtain ⟨hnE, hle, hdvd⟩ := Finset.mem_filter.mp hn
              obtain ⟨hne, hnS'⟩ := Finset.mem_erase.mp hnE
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS'_prop n hnS').1, ?_⟩, hne, hle, hdvd⟩
              by_cases hmn : m ≤ n
              · have h1 := Nat.dist_eq_sub_of_le hmn; omega
              · omega
            have hcard : (((S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card : ℝ) ≤
                (2 : ℝ) * ((K / d : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (offdiag_row_count hd1)
            have hKd : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd0]
              exact_mod_cast Nat.div_mul_le_self K d
            have hK_le : (K : ℝ) ≤ N / (2 * b) := Nat.floor_le (by positivity)
            have hcard' : (((S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card : ℝ) ≤
                N / (b * (d : ℝ)) := by
              calc _ ≤ 2 * ((K : ℝ) / (d : ℝ)) := by linarith
                _ ≤ 2 * ((N / (2 * b)) / (d : ℝ)) := by gcongr
                _ = N / (b * (d : ℝ)) := by field_simp [hb0.ne', hd0.ne']
            have hμ1 : |(ArithmeticFunction.moebius (q / d) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / d)
            have hφ : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
            calc |(ArithmeticFunction.moebius (q / d) : ℝ)| * (Nat.totient d : ℝ) *
                    (((S'.erase m).filter (fun n => Nat.dist m n ≤ K ∧ d ∣ Nat.dist m n)).card : ℝ)
                ≤ 1 * (d : ℝ) * (N / (b * (d : ℝ))) := by
                  refine mul_le_mul (mul_le_mul hμ1 hφ (Nat.cast_nonneg _) zero_le_one) hcard'
                    (Nat.cast_nonneg _) (by positivity)
              _ = N / b := by field_simp [hd0.ne', hb0.ne']
      _ = ((q.divisors.filter (fun d => ArithmeticFunction.moebius (q / d) ≠ 0)).card : ℝ) * (N / b) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ q.primeFactors.card * (N / b) :=
          mul_le_mul_of_nonneg_right (card_sqfree_divisors_le hq0) (by positivity)
      _ = (N / b) * (2 : ℝ) ^ q.primeFactors.card := mul_comm _ _
  have hratio_le_one : (N / b) * (2 : ℝ) ^ q.primeFactors.card ≤ ((primSet q).card : ℝ) := by
    have hsch := schur_density_ratio_le hq hb hprim hDb
    have hN_exp : N ≤ (q : ℝ) * b *
        Real.exp (-((8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))) := by
      have h1 := Real.exp_le_exp.mpr hNlen
      rw [Real.exp_log (by linarith : 0 < N), Real.exp_sub,
        Real.exp_log (by positivity : (0 : ℝ) < (q : ℝ) * b), div_eq_mul_inv, ← Real.exp_neg] at h1
      exact h1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hprod : (N / b) * ((2 : ℝ) ^ q.primeFactors.card / ((primSet q).card : ℝ)) ≤ 1 := by
      calc (N / b) * ((2 : ℝ) ^ q.primeFactors.card / ((primSet q).card : ℝ))
          = (N / ((q : ℝ) * b)) * ((q : ℝ) * (2 : ℝ) ^ q.primeFactors.card / ((primSet q).card : ℝ)) := by
            field_simp [hb0.ne', hqpos.ne', hcard0.ne']
        _ ≤ Real.exp (-((8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))) *
              Real.exp ((8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b))) := by
            refine mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hN_exp))
              hsch (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_div_assoc, div_le_one hcard0] at hprod
    exact hprod
  have hrhs : ∑ m ∈ S', ∑ n ∈ S', (G m n * M m n) * (c m * star (c n)).re ≤
      2 * ((primSet q).card : ℝ) * ∑ m ∈ S', ‖a m‖ ^ 2 := by
    have hsplit : ∑ m ∈ S', ∑ n ∈ S', (G m n * M m n) * (c m * star (c n)).re =
        (∑ m ∈ S', (G m m * M m m) * (c m * star (c m)).re) +
        (∑ m ∈ S', ∑ n ∈ S'.erase m, (G m n * M m n) * (c m * star (c n)).re) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.add_sum_erase _ _ hm]
    rw [hsplit]
    have h1 : ∑ m ∈ S', (G m m * M m m) * (c m * star (c m)).re =
        ((primSet q).card : ℝ) * ∑ m ∈ S', ‖a m‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hdiag
    have h2 : ∑ m ∈ S', ∑ n ∈ S'.erase m, (G m n * M m n) * (c m * star (c n)).re ≤
        ((primSet q).card : ℝ) * ∑ m ∈ S', ‖a m‖ ^ 2 := by
      have hpair : ∑ m ∈ S', ∑ n ∈ S'.erase m, (G m n * M m n) * (c m * star (c n)).re ≤
          ∑ m ∈ S', ∑ n ∈ S'.erase m, (|G m n| * M m n) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
        have hnS' := (Finset.mem_erase.mp hn).2
        have hMnn : 0 ≤ M m n := le_max_left _ _
        have hre : |(c m * star (c n)).re| ≤ ‖a m‖ * ‖a n‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_star]
          dsimp [c]
          rw [norm_mul, norm_mul, norm_dirWave (hS'_prop m hm).1, norm_dirWave (hS'_prop n hnS').1,
            mul_one, mul_one]
        have ham : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
        calc (G m n * M m n) * (c m * star (c n)).re
            ≤ |(G m n * M m n) * (c m * star (c n)).re| := le_abs_self _
          _ = |G m n| * M m n * |(c m * star (c n)).re| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hMnn]
          _ ≤ (|G m n| * M m n) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left (hre.trans ham) (mul_nonneg (abs_nonneg _) hMnn)
      refine hpair.trans ?_
      have hsplit2 : (∑ m ∈ S', ∑ n ∈ S'.erase m, (|G m n| * M m n) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2)) =
          ∑ m ∈ S', ‖a m‖ ^ 2 * (∑ n ∈ S'.erase m, |G m n| * M m n) := by
        have hrew (m : ℕ) : ∑ n ∈ S'.erase m, (|G m n| * M m n) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) =
            (∑ n ∈ S'.erase m, (|G m n| * M m n) * (‖a m‖ ^ 2 / 2)) +
            (∑ n ∈ S'.erase m, (|G m n| * M m n) * (‖a n‖ ^ 2 / 2)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
        simp_rw [hrew, Finset.sum_add_distrib]
        have hswap2 : (∑ m ∈ S', ∑ n ∈ S'.erase m, (|G m n| * M m n) * (‖a n‖ ^ 2 / 2)) =
            ∑ m ∈ S', ∑ n ∈ S'.erase m, (|G m n| * M m n) * (‖a m‖ ^ 2 / 2) := by
          have hite (f : ℕ → ℕ → ℝ) :
              (∑ m ∈ S', ∑ n ∈ S'.erase m, f m n) = ∑ m ∈ S', ∑ n ∈ S', if n ≠ m then f m n else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_filter, Finset.filter_ne']
          rw [hite, hite, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
          by_cases hne : n = m
          · subst hne; simp
          · rw [ite_eq_left hne, ite_eq_left (Ne.symm hne), hsymm n m hn hm]
        rw [hswap2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit2, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hoff_row m hm).trans hratio_le_one) (sq_nonneg _)
    linarith
  have hS'_sum : ∑ m ∈ S', ‖a m‖ ^ 2 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => sq_nonneg _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfejer' : ∑ χ ∈ primSet q, ∫ t : ℝ, W ((t - tc) / b) *
      ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2 ≤
      4 * Real.pi * b * (2 * ((primSet q).card : ℝ) * ∑ m ∈ S', ‖a m‖ ^ 2) := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at hfejer_eq
    rw [hfejer_eq]
    exact mul_le_mul_of_nonneg_left hrhs (by positivity)
  have hcomb : ∑ χ ∈ primSet q, ∫ t in Icc T (T + b),
      ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2 ≤
      32 * Real.pi * b * ((primSet q).card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    have hstep : ∑ χ ∈ primSet q, ∫ t in Icc T (T + b),
        ‖∑ n ∈ S', a n * χ (n : ZMod q) * dirWave n t‖ ^ 2 ≤
        32 * Real.pi * b * ((primSet q).card : ℝ) * ∑ m ∈ S', ‖a m‖ ^ 2 := by
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hS'_sum (by positivity))
  unfold hybridAvg
  rw [one_div, inv_mul_le_iff₀ (mul_pos hb0 hcard0)]
  linarith

/-! ### Elementary prime sums (Mertens upper bounds) -/

noncomputable def primeBlock (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime

lemma mem_primeBlock {a b : ℝ} {p : ℕ} :
    p ∈ primeBlock a b ↔ p.Prime ∧ a < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b := by
  unfold primeBlock
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (Real.exp_pos _).le,
    Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨hp, (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mpr h1,
      (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h2⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨(Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp h1,
      (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h2⟩, hp⟩

private lemma theta_mul_cont_int {A B : ℝ} {g : ℝ → ℝ} (hA : 0 < A)
    (hg : ContinuousOn g (Icc A B)) :
    IntegrableOn (fun t => g t * Chebyshev.theta t) (Icc A B) := by
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : Chebyshev.theta t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp_rw [he]
  exact integrableOn_mul_sum_Icc c hA.le hg.integrableOn_Icc

theorem sum_log_div_prime_le {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ primeBlock a b, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 4 * (1 + b - a) := by
  let A := Real.exp a
  let B := Real.exp b
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hAB : A ≤ B := Real.exp_le_exp.mpr hab
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  let f := fun t : ℝ => t⁻¹
  have hd (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt f (-(t ^ 2)⁻¹) t := by
    simpa [f] using hasDerivAt_inv (hA.trans_le ht.1).ne'
  have hi : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Icc A B) :=
    ((continuousOn_id.pow 2).inv₀ (fun t (ht : t ∈ Icc A B) => pow_ne_zero 2 (hA.trans_le ht.1).ne')).neg
  have ha := sum_mul_eq_sub_sub_integral_mul c hA.le hAB (f := f)
    (fun t ht => (hd t ht).differentiableAt)
    ((hi.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc)
  simp_rw [he] at ha
  have ee : (∫ t in Ioc A B, deriv f t * Chebyshev.theta t) =
      -(∫ t in Ioc A B, (t ^ 2)⁻¹ * Chebyshev.theta t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [ee, sub_neg_eq_add] at ha
  have hsum : (∑ p ∈ primeBlock a b, Real.log (p : ℝ) / (p : ℝ)) =
      ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k := by
    unfold primeBlock
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases hp : Nat.Prime p <;> simp [hp, c, f, div_eq_mul_inv, mul_comm]
  have hθB : f B * Chebyshev.theta B ≤ Real.log 4 := by
    have hθ := Chebyshev.theta_le_log4_mul_x hB.le
    simpa [f, ← mul_assoc, hB.ne', mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr hB.le)
  have hθA : 0 ≤ f A * Chebyshev.theta A :=
    mul_nonneg (inv_nonneg.mpr hA.le) (Chebyshev.theta_nonneg _)
  have hinv_cont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc A B) :=
    (continuousOn_id.pow 2).inv₀ (fun t (ht : t ∈ Icc A B) => pow_ne_zero 2 (hA.trans_le ht.1).ne')
  have hir : ContinuousOn (fun t : ℝ => Real.log 4 * t⁻¹) (Icc A B) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun t (ht : t ∈ Icc A B) => (hA.trans_le ht.1).ne'))
  have hcomp : (∫ t in Ioc A B, (t ^ 2)⁻¹ * Chebyshev.theta t) ≤
      ∫ t in Ioc A B, Real.log 4 * t⁻¹ := by
    refine setIntegral_mono_on ((theta_mul_cont_int hA hinv_cont).mono_set Ioc_subset_Icc_self)
      (hir.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hp := hA.trans ht.1
    have hm := Chebyshev.theta_le_log4_mul_x hp.le
    field_simp [hp.ne']
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]
  have ei : (∫ t in Ioc A B, Real.log 4 * t⁻¹) = Real.log 4 * (b - a) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_inv (by rw [uIcc_of_le hAB]; exact fun h => (not_le.mpr hA) h.1),
      Real.log_div hB.ne' hA.ne']
    simp [A, B]
  rw [hsum, ha]
  linarith [ei]

theorem sum_inv_prime_block_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ p ∈ primeBlock a b, (p : ℝ)⁻¹ ≤ Real.log 4 * (1 / a + Real.log (b / a)) := by
  let A := Real.exp a
  let B := Real.exp b
  have hA1 : 1 < A := Real.one_lt_exp_iff.mpr ha
  have hA : 0 < A := by linarith
  have hB : 0 < B := Real.exp_pos _
  have hAB : A ≤ B := Real.exp_le_exp.mpr hab
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  let f := fun t : ℝ => (t * Real.log t)⁻¹
  let g := fun t : ℝ => (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hd (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt f (-g t) t := by
    have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < Real.log t := Real.log_pos ht1
    have hprod : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
    have hprod' : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t :=
      hprod.congr_deriv (by rw [one_mul, mul_inv_cancel₀ ht0.ne'])
    have hinv := hprod'.inv (mul_ne_zero ht0.ne' hl0.ne')
    refine hinv.congr_deriv ?_
    dsimp [g]
    field_simp [ht0.ne', hl0.ne']
  have hlog_cont : ContinuousOn Real.log (Icc A B) :=
    Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : 0 < t).ne'
  have hg_cont : ContinuousOn g (Icc A B) := by
    refine ContinuousOn.div (hlog_cont.add continuousOn_const)
      ((continuousOn_id.pow 2).mul (hlog_cont.pow 2)) fun t ht => ?_
    have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1
    exact mul_ne_zero (pow_ne_zero 2 (by linarith : (0 : ℝ) < t).ne')
      (pow_ne_zero 2 (Real.log_pos ht1).ne')
  have ha_eq := sum_mul_eq_sub_sub_integral_mul c hA.le hAB (f := f)
    (fun t ht => (hd t ht).differentiableAt)
    ((hg_cont.neg.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc)
  simp_rw [he] at ha_eq
  have ee : (∫ t in Ioc A B, deriv f t * Chebyshev.theta t) =
      -(∫ t in Ioc A B, g t * Chebyshev.theta t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [ee, sub_neg_eq_add] at ha_eq
  have hsum : (∑ p ∈ primeBlock a b, (p : ℝ)⁻¹) = ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k := by
    unfold primeBlock
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpp : Nat.Prime p
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hl0 : (Real.log (p : ℝ)) ≠ 0 := (Real.log_pos hp1).ne'
      simp only [hpp, ite_true, c, f]
      field_simp [hl0]
    · simp [hpp, c]
  have hθB : f B * Chebyshev.theta B ≤ Real.log 4 / b := by
    have hθ := Chebyshev.theta_le_log4_mul_x hB.le
    have hlogB : Real.log B = b := Real.log_exp b
    dsimp [f]
    rw [hlogB]
    have h1 := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ (B * b)⁻¹)
    calc (B * b)⁻¹ * Chebyshev.theta B ≤ (B * b)⁻¹ * (Real.log 4 * B) := h1
      _ = Real.log 4 / b := by field_simp [hB.ne', hb0.ne']
  have hθA : 0 ≤ f A * Chebyshev.theta A := by
    have hlogA : Real.log A = a := Real.log_exp a
    dsimp [f]
    rw [hlogA]
    exact mul_nonneg (by positivity) (Chebyshev.theta_nonneg _)
  let rhs_int (t : ℝ) := Real.log 4 * ((t * Real.log t)⁻¹ + (t * (Real.log t) ^ 2)⁻¹)
  have hrhs_cont : ContinuousOn rhs_int (Icc A B) := by
    have h1 : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Icc A B) :=
      (continuousOn_id.mul hlog_cont).inv₀ fun t ht =>
        mul_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne' (Real.log_pos (lt_of_lt_of_le hA1 ht.1)).ne'
    have h2 : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Icc A B) :=
      (continuousOn_id.mul (hlog_cont.pow 2)).inv₀ fun t ht =>
        mul_ne_zero (by linarith [ht.1] : (0 : ℝ) < t).ne'
          (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le hA1 ht.1)).ne')
    exact continuousOn_const.mul (h1.add h2)
  have hcomp : (∫ t in Ioc A B, g t * Chebyshev.theta t) ≤ ∫ t in Ioc A B, rhs_int t := by
    refine setIntegral_mono_on ((theta_mul_cont_int hA hg_cont).mono_set Ioc_subset_Icc_self)
      (hrhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1.le
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < Real.log t := Real.log_pos ht1
    have hm := Chebyshev.theta_le_log4_mul_x ht0.le
    have hmul := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
    refine hmul.trans_eq ?_
    change (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) * (Real.log 4 * t) =
      Real.log 4 * ((t * Real.log t)⁻¹ + (t * Real.log t ^ 2)⁻¹)
    field_simp [ht0.ne', hl0.ne']
  let F (t : ℝ) := Real.log 4 * (Real.log (Real.log t) - (Real.log t)⁻¹)
  have hF_deriv (t : ℝ) (ht : t ∈ uIcc A B) : HasDerivAt F (rhs_int t) t := by
    rw [uIcc_of_le hAB] at ht
    have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt (fun x : ℝ => Real.log (Real.log x)) ((Real.log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log hl0.ne').comp t (Real.hasDerivAt_log ht0.ne')
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x)⁻¹) (-(t⁻¹ / (Real.log t) ^ 2)) t := by
      have := (Real.hasDerivAt_log ht0.ne').inv hl0.ne'
      refine this.congr_deriv ?_
      field_simp [ht0.ne', hl0.ne']
    have h3 := (h1.sub h2).const_mul (Real.log 4)
    refine h3.congr_deriv ?_
    dsimp [rhs_int]
    field_simp [ht0.ne', hl0.ne']
    ring
  have hei : (∫ t in Ioc A B, rhs_int t) = Real.log 4 * (Real.log (b / a) + 1 / a - 1 / b) := by
    rw [← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hrhs_cont.intervalIntegrable_of_Icc hAB)]
    dsimp [F]
    rw [Real.log_exp a, Real.log_exp b, Real.log_div hb0.ne' ha.ne']
    ring
  rw [hsum, ha_eq]
  have hrew : Real.log 4 / b + Real.log 4 * (Real.log (b / a) + 1 / a - 1 / b) =
      Real.log 4 * (1 / a + Real.log (b / a)) := by ring
  linarith [hθB, hθA, hcomp, hei, hrew]

theorem sum_prime_tail_damped_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (1 / η : ℝ) < Real.log (p : ℝ)) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ 2 := by
  by_cases hPe : P = ∅
  · simp [hPe]
  have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
  let M := P.max' hne
  have hMmem : M ∈ P := Finset.max'_mem P hne
  have hMp := hP M hMmem
  let A := Real.exp (1 / η)
  let B := (M : ℝ) + 1
  have hA1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
  have hA : 0 < A := by linarith
  have hMA : A < M := (Real.lt_log_iff_exp_lt (by exact_mod_cast hMp.1.pos)).mp hMp.2
  have hAB : A ≤ B := by linarith
  have hB : 0 < B := by linarith
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  let f := fun t : ℝ => (t ^ (1 + 2 * η) * Real.log t)⁻¹
  let g := fun t : ℝ => ((1 + 2 * η) * Real.log t + 1) / (t ^ (2 + 2 * η) * (Real.log t) ^ 2)
  have hd (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt f (-g t) t := by
    have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < Real.log t := Real.log_pos ht1
    have hrp : HasDerivAt (fun x : ℝ => x ^ (1 + 2 * η)) ((1 + 2 * η) * t ^ (2 * η)) t := by
      have := Real.hasDerivAt_rpow_const (p := 1 + 2 * η) (Or.inl ht0.ne')
      simpa [add_sub_cancel_left] using this
    have hprod : HasDerivAt (fun x : ℝ => x ^ (1 + 2 * η) * Real.log x)
        ((1 + 2 * η) * t ^ (2 * η) * Real.log t + t ^ (1 + 2 * η) * t⁻¹) t :=
      hrp.mul (Real.hasDerivAt_log ht0.ne')
    have hinv := hprod.inv (mul_ne_zero (Real.rpow_pos_of_pos ht0 _).ne' hl0.ne')
    refine hinv.congr_deriv ?_
    dsimp [g]
    have hp1 : t ^ (1 + 2 * η) * t⁻¹ = t ^ (2 * η) := by
      rw [Real.rpow_add ht0, Real.rpow_one, mul_comm t, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
    have hp2 : t ^ (2 + 2 * η) = t ^ (1 + 2 * η) * t := by
      rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_two, Real.rpow_one]; ring
    have hp3 : (t ^ (1 + 2 * η)) ^ 2 = t ^ (2 * η) * t ^ (2 + 2 * η) := by
      rw [sq, hp2, Real.rpow_add ht0, Real.rpow_one]; ring
    rw [hp1, mul_pow, hp3]
    have hpow_ne : t ^ (2 * η) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have hpow2_ne : t ^ (2 + 2 * η) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [hpow_ne, hpow2_ne, hl0.ne']
  have hlog_cont : ContinuousOn Real.log (Icc A B) :=
    Real.continuousOn_log.mono fun x hx => (by linarith [hx.1] : 0 < x).ne'
  have hg_cont : ContinuousOn g (Icc A B) := by
    refine ContinuousOn.div ((continuousOn_const.mul hlog_cont).add continuousOn_const)
      ((continuousOn_id.rpow_const (fun x hx => Or.inl (by linarith [hx.1] : 0 < x).ne')).mul
        (hlog_cont.pow 2)) fun x hx => ?_
    have hx1 : 1 < x := lt_of_lt_of_le hA1 hx.1
    exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith) _).ne'
      (pow_ne_zero 2 (Real.log_pos hx1).ne')
  have ha_eq := sum_mul_eq_sub_sub_integral_mul c hA.le hAB (f := f)
    (fun t ht => (hd t ht).differentiableAt)
    ((hg_cont.neg.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc)
  simp_rw [he] at ha_eq
  have ee : (∫ t in Ioc A B, deriv f t * Chebyshev.theta t) =
      -(∫ t in Ioc A B, g t * Chebyshev.theta t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [ee, sub_neg_eq_add] at ha_eq
  have hsub : P ⊆ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ := by
    intro p hp
    have hpp := hP p hp
    rw [Finset.mem_Ioc, Nat.floor_lt hA.le, Nat.le_floor_iff hB.le]
    refine ⟨(Real.lt_log_iff_exp_lt (by exact_mod_cast hpp.1.pos)).mp hpp.2, ?_⟩
    have : p ≤ M := Finset.le_max' P p hp
    have : (p : ℝ) ≤ M := by exact_mod_cast this
    linarith
  have hsum_le : ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k := by
    have hrew : ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) = ∑ p ∈ P, f p * c p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (hP p hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      simp only [hpp, ite_true, c, f, Real.rpow_neg hp0.le]
      field_simp [hl0]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
    have hkA : A < k := (Nat.floor_lt hA.le).mp (Finset.mem_Ioc.mp hk).1
    have hk1 : (1 : ℝ) < k := lt_trans hA1 hkA
    dsimp [f, c]
    have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1.le
    split_ifs <;> positivity
  have hθB : f B * Chebyshev.theta B ≤ Real.log 4 * η * Real.exp (-2) := by
    have hθ := Chebyshev.theta_le_log4_mul_x hB.le
    have hlogB : 1 / η ≤ Real.log B := by
      calc 1 / η = Real.log A := (Real.log_exp _).symm
        _ ≤ Real.log B := Real.log_le_log hA hAB
    have hBpow : Real.exp 2 ≤ B ^ (2 * η) := by
      rw [Real.rpow_def_of_pos hB]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hlogB (by positivity : 0 ≤ 2 * η)
      have heq : 1 / η * (2 * η) = 2 := by field_simp [hη.ne']
      linarith
    have hBsplit : B ^ (1 + 2 * η) = B * B ^ (2 * η) := by
      rw [Real.rpow_add hB, Real.rpow_one]
    have hlogB_pos : 0 < Real.log B := lt_of_lt_of_le (by positivity) hlogB
    have h1 := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ f B)
    refine h1.trans ?_
    dsimp [f]
    rw [hBsplit]
    have hsimp : (B * B ^ (2 * η) * Real.log B)⁻¹ * (Real.log 4 * B) =
        Real.log 4 * (Real.log B)⁻¹ * (B ^ (2 * η))⁻¹ := by
      field_simp [hB.ne', hlogB_pos.ne', (Real.rpow_pos_of_pos hB _).ne']
    rw [hsimp, Real.exp_neg]
    have hinv1 : (Real.log B)⁻¹ ≤ η := by
      rw [inv_le_comm₀ hlogB_pos hη]
      simpa [one_div] using hlogB
    have hinv2 : (B ^ (2 * η))⁻¹ ≤ (Real.exp 2)⁻¹ :=
      inv_anti₀ (Real.exp_pos 2) hBpow
    have hmul := mul_le_mul hinv1 hinv2 (by positivity) hη.le
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  have hθA : 0 ≤ f A * Chebyshev.theta A := by
    dsimp [f]
    rw [Real.log_exp]
    exact mul_nonneg (by positivity) (Chebyshev.theta_nonneg _)
  let rhs_int (t : ℝ) := Real.log 4 * (2 * η * t ^ (-(1 + 2 * η)))
  have hrhs_cont : ContinuousOn rhs_int (Icc A B) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const (fun x (hx : x ∈ Icc A B) => Or.inl (lt_of_lt_of_le hA hx.1).ne')))
  have hcomp : (∫ t in Ioc A B, g t * Chebyshev.theta t) ≤ ∫ t in Ioc A B, rhs_int t := by
    refine setIntegral_mono_on ((theta_mul_cont_int hA hg_cont).mono_set Ioc_subset_Icc_self)
      (hrhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have htA : A ≤ t := ht.1.le
    have ht0 : 0 < t := lt_of_lt_of_le hA htA
    have hlt : 1 / η ≤ Real.log t := by
      calc 1 / η = Real.log A := (Real.log_exp _).symm
        _ ≤ Real.log t := Real.log_le_log hA htA
    have hl0 : 0 < Real.log t := lt_of_lt_of_le (by positivity) hlt
    have hm := Chebyshev.theta_le_log4_mul_x ht0.le
    have h1 := mul_le_mul_of_nonneg_left hm (by dsimp [g]; positivity : 0 ≤ g t)
    refine h1.trans ?_
    dsimp [g, rhs_int]
    have hp1 : t ^ (2 + 2 * η) = t * t ^ (1 + 2 * η) := by
      rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_two, Real.rpow_one]; ring
    rw [hp1, Real.rpow_neg ht0.le]
    have hsimp : ((1 + 2 * η) * Real.log t + 1) / (t * t ^ (1 + 2 * η) * Real.log t ^ 2) * (Real.log 4 * t) =
        Real.log 4 * ((((1 + 2 * η) * Real.log t + 1) / Real.log t ^ 2) * (t ^ (1 + 2 * η))⁻¹) := by
      field_simp [ht0.ne', hl0.ne', (Real.rpow_pos_of_pos ht0 _).ne']
    rw [hsimp]
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (sq_pos_of_pos hl0)]
    have hinv : 1 ≤ η * Real.log t := by
      have := mul_le_mul_of_nonneg_left hlt hη.le
      rwa [mul_one_div_cancel hη.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_right hinv hl0.le]
  let F (t : ℝ) := -(Real.log 4 * t ^ (-(2 * η)))
  have hF_deriv (t : ℝ) (ht : t ∈ uIcc A B) : HasDerivAt F (rhs_int t) t := by
    rw [uIcc_of_le hAB] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hA ht.1
    have hr := Real.hasDerivAt_rpow_const (p := -(2 * η)) (Or.inl ht0.ne')
    have h1 := (hr.const_mul (Real.log 4)).neg
    refine h1.congr_deriv ?_
    dsimp [rhs_int]
    have : -(2 * η) - 1 = -(1 + 2 * η) := by ring
    rw [this]
    ring
  have hei : (∫ t in Ioc A B, rhs_int t) ≤ Real.log 4 * Real.exp (-2) := by
    rw [← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hrhs_cont.intervalIntegrable_of_Icc hAB)]
    dsimp [F]
    have hApow : A ^ (-(2 * η)) = Real.exp (-2) := by
      rw [Real.rpow_def_of_pos hA, Real.log_exp]
      congr 1; field_simp [hη.ne']
    rw [hApow]
    have hBnn : 0 ≤ Real.log 4 * B ^ (-(2 * η)) :=
      mul_nonneg (Real.log_nonneg (by norm_num)) (Real.rpow_nonneg hB.le _)
    linarith
  have hlog4_le : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hl := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at hl
  have hexp_m2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    norm_num
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have h4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcomb1 : f B * Chebyshev.theta B ≤ 1 / 2 := by
    have : Real.log 4 * η * Real.exp (-2) ≤ 2 * (1 / 4) * (1 / 4) := by
      have h1 : Real.log 4 * η ≤ 2 * (1 / 4) := mul_le_mul hlog4_le hη1 hη.le (by norm_num)
      exact mul_le_mul h1 hexp_m2 (Real.exp_pos _).le (by norm_num)
    linarith
  have hcomb2 : ∫ t in Ioc A B, g t * Chebyshev.theta t ≤ 1 / 2 := by
    have : Real.log 4 * Real.exp (-2) ≤ 2 * (1 / 4) :=
      mul_le_mul hlog4_le hexp_m2 (Real.exp_pos _).le (by norm_num)
    linarith
  exact hsum_le.trans (by rw [ha_eq]; linarith [hcomb1, hθA, hcomb2])

/-! ### Numerator bound for F_λ: log ‖L(2 s_η, χ²)‖ -/

private lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  by_cases hN2 : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [this]
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 - 1 / (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]
        push_cast
        ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hcast] at hnm ⊢
          rw [div_sub_div _ _ hnm.ne' hn0.ne', div_le_div_iff₀ (sq_pos_of_pos hn0) (mul_pos hnm hn0)]
          nlinarith
      _ = 1 - 1 / (N : ℝ) := htele
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_nonprime_primePow_le (F : Finset ℕ) :
    ∑ n ∈ F.filter (fun n => 2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n),
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * (n : ℝ)) ≤ 2 := by
  classical
  let A := F.filter (fun n => 2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n)
  by_cases hAe : A = ∅
  · simp [A, hAe]
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
  let N := A.max' hAne
  have hrepr (n : ℕ) (hn : n ∈ A) :
      ∃ z : ℕ × ℕ, z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) ∧
        z.1 ^ (z.2 + 2) = n := by
    obtain ⟨_, hn2, hnP, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hpn, k, hkn, hp, _, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 2 ≤ k := by
      by_contra hh
      have hk1 : k = 1 := by
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hpk; omega
        omega
      subst hk1; simp at hpk; exact hnP (hpk ▸ hp)
    have hnN : n ≤ N := Finset.le_max' A n hn
    refine ⟨(p, k - 2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn.trans hnN⟩, hp⟩,
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) :
      g' n ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) := by
    simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 2) = n := by
    simpa [g', hn] using hg2 n hn
  let G (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ z.2
  have hgeo : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
    have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range (N + 1)) (fun i _ => by positivity)
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at H
  calc ∑ n ∈ A, (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * (n : ℝ))
      ≤ ∑ n ∈ A, G (g' n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hpair := Finset.mem_product.mp (hmem hn)
        have hp := (Finset.mem_filter.mp hpair.1).2
        have hpeq := hid hn
        set p := (g' n).1
        set k := (g' n).2
        change (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * (n : ℝ)) ≤
          (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k
        rw [← hpeq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp0 : (0 : ℝ) < p := by linarith
        have hl0 : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos (by linarith)
        have hpow : ((p : ℝ) ^ (k + 2)) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by rw [pow_add]; ring
        have hsimp : Real.log (p : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) * ((p : ℝ) ^ (k + 2))) =
            1 / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (p : ℝ) ^ k) := by
          rw [hpow]; field_simp [hl0.ne', hp0.ne']
        rw [hsimp]
        have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
        have h2k : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
        have hinv : 1 / ((p : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ k := by
          rw [one_div_pow, one_div, one_div]
          exact inv_anti₀ (by positivity) h2k
        calc 1 / (((k + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (p : ℝ) ^ k)
            ≤ 1 / (1 * (p : ℝ) ^ 2 * (p : ℝ) ^ k) := by
              gcongr
          _ = (1 / ((p : ℝ) ^ 2)) * (1 / ((p : ℝ) ^ k)) := by ring
          _ ≤ (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k := by gcongr
    _ = ∑ z ∈ A.image g', G z :=
        (Finset.sum_image (fun n hn m hm eq => by
          simpa only [hid hn, hid hm] using congrArg (fun z : ℕ × ℕ => z.1 ^ (z.2 + 2)) eq)).symm
    _ ≤ ∑ z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1), G z :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact hmem hn)
          (fun z _ _ => by dsimp [G]; positivity)
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 / ((p : ℝ) ^ 2)) * 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun p _ => ?_
        change ∑ k ∈ Finset.range (N + 1), (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k ≤ _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ ≤ (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)) * 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
          (by norm_num)
    _ ≤ 2 := by linarith [sum_inv_sq_Icc_le N]

theorem log_norm_LFunction_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η t z : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hz : 1 ≤ z)
    (hP_tail : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (z : ℝ) < (p : ℝ)) →
      ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ B) :
    Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))‖ ≤
      (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
        (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re +
      B + 5 := by
  let ψ : DirichletCharacter ℂ q := χ ^ 2
  let line2 (u : ℝ) : ℂ := (u : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
  have hs_eq : 2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I) = line2 (1 + 2 * η) := by
    dsimp [line2]; push_cast; ring
  rw [hs_eq]
  change Real.log ‖DirichletCharacter.LFunction ψ (line2 (1 + 2 * η))‖ ≤ _
  have hu_le : (1 + 2 * η : ℝ) ≤ 2 := by linarith
  have hre (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) : 1 < (line2 u).re := by
    simp [line2]; linarith [hu.1]
  have hne1 (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) : line2 u ≠ 1 := by
    intro he
    have hre1 : (line2 u).re = (1 : ℂ).re := congrArg Complex.re he
    have hgt := hre u hu
    rw [Complex.one_re] at hre1
    linarith
  have hLne (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) : DirichletCharacter.LFunction ψ (line2 u) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := ψ) (Or.inr (hne1 u hu)) (hre u hu).le
  have hderiv (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) :
      HasDerivAt (fun x : ℝ => Real.log ‖DirichletCharacter.LFunction ψ (line2 x)‖)
        (deriv (DirichletCharacter.LFunction ψ) (line2 u) /
          DirichletCharacter.LFunction ψ (line2 u)).re u := by
    let f : ℂ → ℂ := fun w => DirichletCharacter.LFunction ψ (w + ((2 * t : ℝ) : ℂ) * Complex.I)
    have hfe (x : ℝ) : f (x : ℂ) = DirichletCharacter.LFunction ψ (line2 x) := rfl
    have hi : HasDerivAt (fun w : ℂ => w + ((2 * t : ℝ) : ℂ) * Complex.I) 1 (u : ℂ) :=
      (hasDerivAt_id' (u : ℂ)).add_const (((2 * t : ℝ) : ℂ) * Complex.I)
    have hL : HasDerivAt (DirichletCharacter.LFunction ψ)
        (deriv (DirichletCharacter.LFunction ψ) (line2 u)) (line2 u) :=
      (DirichletCharacter.differentiableAt_LFunction ψ (line2 u) (Or.inl (hne1 u hu))).hasDerivAt
    have hd : HasDerivAt f (deriv (DirichletCharacter.LFunction ψ) (line2 u)) (u : ℂ) := by
      simpa [f, line2, Function.comp_def] using hL.comp (u : ℂ) hi
    have hfne : f (u : ℂ) ≠ 0 := hLne u hu
    have H := ((hd.comp_ofReal.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfne))).div_const 2)
    convert H using 1
    · funext x
      rw [Real.log_pow, hfe]; ring
    · rw [Complex.div_re, ← Complex.sq_norm, real_inner_eq_re_inner ℂ, hfe]
      simp [RCLike.inner_apply]
      ring
  have hcoef_eq (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) :
      (deriv (DirichletCharacter.LFunction ψ) (line2 u) /
        DirichletCharacter.LFunction ψ (line2 u)).re =
      -(∑' n : ℕ, (LSeries.term (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u) n).re) := by
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ (hre u hu)
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ (hre u hu),
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ (hre u hu)] at h1
    have hneg : deriv (DirichletCharacter.LFunction ψ) (line2 u) / DirichletCharacter.LFunction ψ (line2 u) =
        -LSeries (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u) := by
      have hdiv : -deriv (DirichletCharacter.LFunction ψ) (line2 u) / DirichletCharacter.LFunction ψ (line2 u) =
          -(deriv (DirichletCharacter.LFunction ψ) (line2 u) / DirichletCharacter.LFunction ψ (line2 u)) := by ring
      rw [hdiv] at h1
      have hL_eq : LSeries ((fun n : ℕ => ψ n) * fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (line2 u) =
          LSeries (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u) := rfl
      rw [hL_eq] at h1
      rw [h1, neg_neg]
    rw [hneg, Complex.neg_re]
    congr 1
    have hsum : Summable (LSeries.term (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u)) := by
      have hs := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (hre u hu)
      refine hs.congr fun k => ?_
      by_cases hk : k = 0
      · simp [hk, LSeries.term_zero]
      · simp [LSeries.term_of_ne_zero hk, Pi.mul_apply]
    exact Complex.re_tsum hsum
  -- Integrate each term and swap ∑' and ∫ on Icc (1 + 2η) 2
  let termR (n : ℕ) (u : ℝ) : ℝ :=
    (LSeries.term (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u) n).re
  let bound (n : ℕ) : ℝ :=
    ‖LSeries.term (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 (1 + 2 * η)) n‖
  have hbound_sum : Summable bound := by
    have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ
      (hre (1 + 2 * η) (left_mem_Icc.mpr hu_le))).norm
    refine hs.congr fun k => ?_
    dsimp [bound]
    by_cases hk : k = 0
    · simp [hk, LSeries.term_zero]
    · simp [LSeries.term_of_ne_zero hk, Pi.mul_apply]
  have hterm_le (n : ℕ) (u : ℝ) (hu : u ∈ Icc (1 + 2 * η) 2) : ‖termR n u‖ ≤ bound n := by
    dsimp [termR, bound]
    refine (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      simp only [line2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hn0 _)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hu.1)
  have hterm_cont (n : ℕ) : Continuous (termR n) := by
    dsimp [termR]
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hline_c : Continuous line2 := by unfold line2; fun_prop
      have hpow_c : Continuous (fun u : ℝ => (n : ℂ) ^ line2 u) :=
        Continuous.const_cpow hline_c (Or.inl hnc)
      exact Complex.continuous_re.comp (continuous_const.div hpow_c (fun u => by
        rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _))
  have hderiv_cont : ContinuousOn (fun u : ℝ =>
      (deriv (DirichletCharacter.LFunction ψ) (line2 u) /
        DirichletCharacter.LFunction ψ (line2 u)).re) (Icc (1 + 2 * η) 2) := by
    intro u hu
    have hline_c : ContinuousAt line2 u := by unfold line2; fun_prop
    have hdiff : ∀ᶠ z in 𝓝 (line2 u), DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) z := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (hre u hu)] with z hz
      exact DirichletCharacter.differentiableAt_LFunction ψ z
        (Or.inl (fun h1 => by rw [h1] at hz; norm_num at hz))
    have hder_c : ContinuousAt (deriv (DirichletCharacter.LFunction ψ)) (line2 u) := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hda : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) (line2 u) :=
        DifferentiableOn.analyticAt (fun z hz => (DirichletCharacter.differentiableAt_LFunction ψ z
          (Or.inl (fun h1 => by rw [h1] at hz; norm_num at hz))).differentiableWithinAt)
          (hopen.mem_nhds (hre u hu))
      exact hda.deriv.continuousAt
    have hL_c : ContinuousAt (DirichletCharacter.LFunction ψ) (line2 u) :=
      (DirichletCharacter.differentiableAt_LFunction ψ (line2 u) (Or.inl (hne1 u hu))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      ((hder_c.comp hline_c).div (hL_c.comp hline_c) (hLne u hu))).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hderiv u (uIcc_of_le hu_le ▸ hu))
    (hderiv_cont.intervalIntegrable_of_Icc hu_le)
  have hswap : (∫ u in (1 + 2 * η : ℝ)..2,
      (deriv (DirichletCharacter.LFunction ψ) (line2 u) /
        DirichletCharacter.LFunction ψ (line2 u)).re) =
      -(∑' n : ℕ, ∫ u in (1 + 2 * η : ℝ)..2, termR n u) := by
    rw [intervalIntegral.integral_of_le hu_le, ← integral_Icc_eq_integral_Ioc]
    have hcongr := setIntegral_congr_fun (μ := volume) measurableSet_Icc (fun u hu => hcoef_eq u hu)
    rw [hcongr, integral_neg]
    congr 1
    have hswap' := integral_tsum (μ := volume.restrict (Icc (1 + 2 * η) 2))
      (f := termR)
      (fun n => (hterm_cont n).aestronglyMeasurable)
      (by
        have hfin : volume (Icc (1 + 2 * η : ℝ) 2) < ⊤ := measure_Icc_lt_top
        have h1 : ∀ n, ∫⁻ u in Icc (1 + 2 * η) 2, ‖termR n u‖ₑ ≤
            ENNReal.ofReal (bound n) * volume (Icc (1 + 2 * η : ℝ) 2) := fun n => by
          calc ∫⁻ u in Icc (1 + 2 * η) 2, ‖termR n u‖ₑ
              ≤ ∫⁻ _ in Icc (1 + 2 * η) 2, ENNReal.ofReal (bound n) := by
                refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hterm_le n u hu)
            _ = ENNReal.ofReal (bound n) * volume (Icc (1 + 2 * η : ℝ) 2) := by
                rw [setLIntegral_const]
        have h2 : ∑' n, ENNReal.ofReal (bound n) * volume (Icc (1 + 2 * η : ℝ) 2) < ⊤ := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hbound_sum]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
        exact (lt_of_le_of_lt (tsum_le_tsum h1) h2).ne)
    change (∫ a in Icc (1 + 2 * η) 2, ∑' n, termR n a) = _
    rw [hswap']
    refine tsum_congr fun n => ?_
    rw [intervalIntegral.integral_of_le hu_le, ← integral_Icc_eq_integral_Ioc]
  have hterm_int (n : ℕ) : ∫ u in (1 + 2 * η : ℝ)..2, termR n u =
      if 2 ≤ n then
        ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
          ((n : ℂ) ^ (-line2 (1 + 2 * η)) - (n : ℂ) ^ (-line2 2))).re
      else 0 := by
    by_cases hn2 : 2 ≤ n
    · rw [ite_eq_left hn2]
      have hn0 : n ≠ 0 := by omega
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hl0 : (Real.log (n : ℝ)) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      have hlc : ((Real.log (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl0
      let G (u : ℝ) : ℂ := -((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
        (n : ℂ) ^ (-line2 u))
      have hG_deriv (u : ℝ) : HasDerivAt G
          (LSeries.term (fun k => (ψ k) * (ArithmeticFunction.vonMangoldt k : ℂ)) (line2 u) n) u := by
        have hpow_eq (x : ℝ) : (n : ℂ) ^ (-line2 x) = Complex.exp (-(line2 x) * (Real.log (n : ℝ) : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.natCast_log]
          ring_nf
        have hline_d : HasDerivAt (fun x : ℝ => -(line2 x) * (Real.log (n : ℝ) : ℂ))
            (-(Real.log (n : ℝ) : ℂ)) u := by
          have h1 : HasDerivAt line2 (1 : ℂ) u := by
            simpa [line2] using ((hasDerivAt_id u).ofReal_comp).add_const (((2 * t : ℝ) : ℂ) * Complex.I)
          simpa using (h1.neg).mul_const (Real.log (n : ℝ) : ℂ)
        have hexp_d : HasDerivAt (fun x : ℝ => (n : ℂ) ^ (-line2 x))
            ((n : ℂ) ^ (-line2 u) * (-(Real.log (n : ℝ) : ℂ))) u := by
          simpa only [← hpow_eq] using hline_d.cexp
        have hG_d := (hexp_d.const_mul (ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ))).neg
        refine hG_d.congr_deriv ?_
        rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg]
        field_simp [hlc]
      have hre_d (u : ℝ) : HasDerivAt (fun x : ℝ => (G x).re) (termR n u) u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hG_deriv u)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hre_d u)
        ((hterm_cont n).intervalIntegrable _ _)]
      rw [← Complex.sub_re]
      congr 1
      dsimp [G]
      ring
    · rw [ite_eq_right hn2]
      have hzero : ∀ u : ℝ, termR n u = 0 := by
        intro u
        have hn1 : n = 0 ∨ n = 1 := by omega
        rcases hn1 with rfl | rfl
        · simp [termR, LSeries.term_zero]
        · simp [termR, ArithmeticFunction.vonMangoldt_apply_one]
      simp [hzero]
  -- Now bound log ‖L(2 + 2it, ψ)‖ ≤ 1 and split the tsum into primes ≤ z, primes > z, non-primes, and n^{-2}
  have hL2 : Real.log ‖DirichletCharacter.LFunction ψ (line2 2)‖ ≤ 1 := by
    have hre2 : 1 < (line2 2).re := hre 2 (right_mem_Icc.mpr hu_le)
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hre2]
    have hs2 := DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hre2
    have hsum_norm : ‖LSeries (fun n => ψ n) (line2 2)‖ ≤ 2 := by
      refine (norm_tsum_le_tsum_norm hs2.norm).trans ?_
      have hle (n : ℕ) : ‖LSeries.term (fun k => ψ k) (line2 2) n‖ ≤
          if n = 0 then 0 else if n = 1 then 1 else 1 / ((n : ℝ) ^ 2) := by
        by_cases hn0 : n = 0
        · simp [hn0, LSeries.term_zero]
        · rw [ite_eq_right hn0, LSeries.term_of_ne_zero hn0, norm_div]
          have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
          have hre_eq : (line2 2).re = 2 := by simp [line2]
          rw [hre_eq, Real.rpow_two]
          by_cases hn1 : n = 1
          · subst hn1; simp
          · rw [ite_eq_right hn1]
            exact div_le_div_of_nonneg_right (ψ.norm_le_one _) (sq_nonneg _)
      have hgs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else if n = 1 then 1 else 1 / ((n : ℝ) ^ 2)) := by
        have hp2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
          have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
          simpa only [Real.rpow_two] using h
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (hp2.add (summable_of_ne_finset_zero (s := {1}) (f := fun n => if n = 1 then (1 : ℝ) else 0)
            (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
        by_cases h0 : n = 0
        · simp [h0]
        · by_cases h1 : n = 1
          · simp [h1]
          · simp [h0, h1]
      refine (Summable.tsum_le_tsum hle hs2.norm hgs).trans ?_
      refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun N => ?_
      by_cases hN2 : N ≤ 2
      · interval_cases N <;> simp [Finset.sum_range_succ]
      · have hsplit : Finset.range N = {0, 1} ∪ Finset.Icc 2 (N - 1) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega)]
        have h01 : ∑ x ∈ ({0, 1} : Finset ℕ),
            (if x = 0 then (0 : ℝ) else if x = 1 then 1 else 1 / ((x : ℝ) ^ 2)) = 1 := by simp
        have h2N : ∑ x ∈ Finset.Icc 2 (N - 1),
            (if x = 0 then (0 : ℝ) else if x = 1 then 1 else 1 / ((x : ℝ) ^ 2)) =
            ∑ x ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((x : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 := (Finset.mem_Icc.mp hx).1
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h01, h2N]
        linarith [sum_inv_sq_Icc_le (N - 1)]
    have hL2pos : 0 < ‖LSeries (fun n => ψ n) (line2 2)‖ := by
      rw [← DirichletCharacter.LFunction_eq_LSeries ψ hre2]
      exact norm_pos_iff.mpr (hLne 2 (right_mem_Icc.mpr hu_le))
    exact (Real.log_le_log hL2pos hsum_norm).trans (by linarith [Real.log_two_lt_d9])
  -- Bound the tsum of integrals
  have htsum_summ : Summable (fun n : ℕ => ∫ u in (1 + 2 * η : ℝ)..2, termR n u) := by
    refine Summable.of_norm_bounded (g := fun n => bound n) hbound_sum fun n => ?_
    calc ‖∫ u in (1 + 2 * η : ℝ)..2, termR n u‖
        ≤ bound n * |2 - (1 + 2 * η)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
            hterm_le n u (uIcc_of_le hu_le ▸ Set.Ioc_subset_Icc_self hu)
      _ ≤ bound n * 1 := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ = bound n := mul_one _
  have htsum_le : (∑' n : ℕ, ∫ u in (1 + 2 * η : ℝ)..2, termR n u) ≤
      (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
        (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re +
      B + 4 := by
    let S_le := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    let g_main (n : ℕ) : ℝ :=
      if n ∈ S_le then
        ((((n : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (n : ZMod q)) ^ 2 * dirWave n (2 * t)).re
      else 0
    have hmain_sum : ∑' n : ℕ, g_main n =
        (∑ p ∈ S_le, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re := by
      rw [tsum_eq_sum (s := S_le) (fun n hn => ite_eq_right hn), Complex.re_sum]
      exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
    have hdiff_summ : Summable (fun n : ℕ => (∫ u in (1 + 2 * η : ℝ)..2, termR n u) - g_main n) :=
      htsum_summ.sub (summable_of_ne_finset_zero (s := S_le) (fun n hn => ite_eq_right hn))
    have hsub_eq : (∑' n : ℕ, ∫ u in (1 + 2 * η : ℝ)..2, termR n u) -
        (∑' n : ℕ, g_main n) =
        ∑' n : ℕ, ((∫ u in (1 + 2 * η : ℝ)..2, termR n u) - g_main n) :=
      (htsum_summ.tsum_sub (summable_of_ne_finset_zero (s := S_le) (fun n hn => ite_eq_right hn))).symm
    suffices hrem : (∑' n : ℕ, ((∫ u in (1 + 2 * η : ℝ)..2, termR n u) - g_main n)) ≤ B + 4 by
      linarith [hmain_sum, hsub_eq]
    have hrem_bound : ∀ F : Finset ℕ,
        ∑ n ∈ F, ((∫ u in (1 + 2 * η : ℝ)..2, termR n u) - g_main n) ≤ B + 4 := by
      intro F
      have hpt (n : ℕ) :
          (∫ u in (1 + 2 * η : ℝ)..2, termR n u) - g_main n ≤
            (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) +
            (if n.Prime ∧ z < (n : ℝ) then (n : ℝ) ^ (-(1 + 2 * η)) else 0) +
            (if 2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n then
              (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * (n : ℝ)) else 0) := by
        rw [hterm_int n]
        by_cases hn2 : 2 ≤ n
        · rw [ite_eq_left hn2, ite_eq_left hn2]
          have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hl0 : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          have hsub_re : ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
              ((n : ℂ) ^ (-line2 (1 + 2 * η)) - (n : ℂ) ^ (-line2 2))).re =
              ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
                (n : ℂ) ^ (-line2 (1 + 2 * η))).re -
              ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
                (n : ℂ) ^ (-line2 2)).re := by
            rw [mul_sub, Complex.sub_re]
          rw [hsub_re]
          have hpart2 : -((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
              (n : ℂ) ^ (-line2 2)).re ≤ 1 / ((n : ℝ) ^ 2) := by
            refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
            rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg hl0.le, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hnp]
            have hre2 : (-line2 2).re = -2 := by simp [line2]
            rw [hre2, Real.rpow_neg hnp.le, Real.rpow_two, ← one_div]
            have hψ1 : ‖ψ n‖ ≤ 1 := ψ.norm_le_one _
            have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
              div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl0.le
            have h1 : ‖ψ n‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) ≤ 1 := by
              have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
                div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl0.le
              nlinarith [norm_nonneg (ψ n)]
            calc ‖ψ n‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / (n : ℝ) ^ 2)
                ≤ 1 * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 1 / (n : ℝ) ^ 2 := one_mul _
          have hpow1_eq : (n : ℂ) ^ (-line2 (1 + 2 * η)) =
              (((n : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * dirWave n (2 * t) := by
            unfold dirWave line2
            rw [Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc,
              ← Complex.natCast_log, Real.rpow_def_of_pos hnp, Complex.ofReal_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
          by_cases hpr : n.Prime
          · have hvm1 : (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) = 1 := by
              rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hl0.ne']
            have hψ_eq : ψ n = (χ (n : ZMod q)) ^ 2 := by
              change (χ ^ 2) (n : ZMod q) = (χ (n : ZMod q)) ^ 2
              rw [sq, sq, MulChar.mul_apply]
            have hterm1 : ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
                (n : ℂ) ^ (-line2 (1 + 2 * η))).re =
                ((((n : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (n : ZMod q)) ^ 2 * dirWave n (2 * t)).re := by
              rw [hpow1_eq, hψ_eq, ← Complex.ofReal_div, hvm1, Complex.ofReal_one, mul_one]
              congr 1; ring
            rw [hterm1]
            have hnot_np : ¬ (2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n) := fun h => h.2.1 hpr
            rw [ite_eq_right hnot_np, add_zero]
            by_cases hnz : (n : ℝ) ≤ z
            · have hmem : n ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2,
                (Nat.le_floor_iff (by linarith)).mpr hnz⟩, hpr⟩
              have hnot_gt : ¬ (n.Prime ∧ z < (n : ℝ)) := fun h => not_lt_of_ge hnz h.2
              simp only [g_main, ite_eq_left hmem, ite_eq_right hnot_gt, add_zero]
              linarith
            · have hgt : z < (n : ℝ) := lt_of_not_ge hnz
              have hnot_mem : n ∉ S_le := fun h =>
                hnz ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2)
              have hgt_pair : n.Prime ∧ z < (n : ℝ) := ⟨hpr, hgt⟩
              simp only [g_main, ite_eq_right hnot_mem, ite_eq_left hgt_pair, sub_zero]
              have hbound1 : ((((n : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (n : ZMod q)) ^ 2 *
                  dirWave n (2 * t)).re ≤ (n : ℝ) ^ (-(1 + 2 * η)) := by
                refine (Complex.re_le_norm _).trans ?_
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _),
                  norm_pow, norm_dirWave (by omega : 1 ≤ n), mul_one]
                have hχ1 : ‖χ (n : ZMod q)‖ ^ 2 ≤ 1 := by
                  have := χ.norm_le_one (n : ZMod q)
                  nlinarith [norm_nonneg (χ (n : ZMod q))]
                exact mul_le_of_le_one_right (Real.rpow_nonneg hnp.le _) hχ1
              linarith
          · have hnot_mem : n ∉ S_le := fun h => hpr (Finset.mem_filter.mp h).2
            have hnot_gt : ¬ (n.Prime ∧ z < (n : ℝ)) := fun h => hpr h.1
            simp only [g_main, ite_eq_right hnot_mem, ite_eq_right hnot_gt, sub_zero, add_zero]
            by_cases hpp : IsPrimePow n
            · rw [ite_eq_left ⟨hn2, hpr, hpp⟩]
              have hpart1 : ((ψ n * ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) : ℂ)) *
                  (n : ℂ) ^ (-line2 (1 + 2 * η))).re ≤
                  ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
                refine (Complex.re_le_norm _).trans ?_
                rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                  Real.norm_of_nonneg hl0.le, ← Complex.ofReal_natCast,
                  Complex.norm_cpow_eq_rpow_re_of_pos hnp]
                have hre1 : (-line2 (1 + 2 * η)).re = -(1 + 2 * η) := by simp [line2]
                rw [hre1]
                have hrp : (n : ℝ) ^ (-(1 + 2 * η)) ≤ (n : ℝ)⁻¹ := by
                  rw [← Real.rpow_neg_one]
                  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
                    (by linarith)
                have h1 := mul_le_mul_of_nonneg_right (ψ.norm_le_one (n : ZMod q))
                  (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) hl0.le)
                rw [one_mul] at h1
                calc ‖ψ n‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 + 2 * η))
                    ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (n : ℝ)⁻¹ :=
                      mul_le_mul h1 hrp (Real.rpow_nonneg hnp.le _)
                        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl0.le)
                  _ = ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
                      rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
              linarith
            · have hvm0 : ArithmeticFunction.vonMangoldt n = 0 :=
                ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
              have hnot_np : ¬ (2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n) := fun h => hpp h.2.2
              rw [ite_eq_right hnot_np, add_zero, hvm0]
              simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, Complex.zero_re, sub_zero]
              positivity
        · have hnot_mem : n ∉ S_le := fun h => hn2 (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
          have hnot_pr : ¬ (n.Prime ∧ z < (n : ℝ)) := fun h => hn2 h.1.two_le
          have hnot_np : ¬ (2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n) := fun h => hn2 h.1
          simp [g_main, ite_eq_right hn2, ite_eq_right hnot_mem, ite_eq_right hnot_pr,
            ite_eq_right hnot_np]
      refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ n ∈ F, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) ^ 2) else 0) ≤ 1 := by
        rw [← Finset.sum_filter]
        by_cases hFe : (F.filter (fun n => 2 ≤ n)) = ∅
        · simp [hFe]
        · let N := (F.filter (fun n => 2 ≤ n)).max' (Finset.nonempty_iff_ne_empty.mpr hFe)
          have hsub : F.filter (fun n => 2 ≤ n) ⊆ Finset.Icc 2 N := fun n hn =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hn).2, Finset.le_max' _ n hn⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_inv_sq_Icc_le N)
      have h2 : ∑ n ∈ F, (if n.Prime ∧ z < (n : ℝ) then (n : ℝ) ^ (-(1 + 2 * η)) else 0) ≤ B := by
        rw [← Finset.sum_filter]
        exact hP_tail _ fun p hp => (Finset.mem_filter.mp hp).2
      have h3 : ∑ n ∈ F, (if 2 ≤ n ∧ ¬ n.Prime ∧ IsPrimePow n then
          (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * (n : ℝ)) else 0) ≤ 2 := by
        rw [← Finset.sum_filter]
        exact sum_nonprime_primePow_le F
      linarith
    exact le_of_tendsto hdiff_summ.hasSum (Filter.Eventually.of_forall hrem_bound)
  linarith [hFTC, hswap, hL2, htsum_le]

/-! ### Section 2: Finite Dirichlet polynomials, torus Parseval, and HalvingTreeTiltedHoeffding bridge -/

noncomputable def torusBox (P : Finset ℕ) : Set (P → ℝ) :=
  Set.univ.pi (fun _ : P => Icc (0 : ℝ) 1)

noncomputable def torusPhase (P : Finset ℕ) (n : ℕ) (θ : P → ℝ) : ℂ :=
  ∏ p : P, Complex.exp (2 * Real.pi * Complex.I * ((n.factorization p.1 : ℝ) : ℂ) * (θ p : ℂ))

lemma torusPhase_one (P : Finset ℕ) (θ : P → ℝ) : torusPhase P 1 θ = 1 := by
  simp [torusPhase]

lemma torusPhase_prime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p : P) (θ : P → ℝ) :
    torusPhase P p.1 θ = Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) := by
  unfold torusPhase
  rw [Finset.prod_eq_single p]
  · have hfp : p.1.factorization p.1 = 1 := Nat.Prime.factorization_self (hP p.1 p.2)
    rw [hfp]; simp
  · intro r _ hr
    have hne : r.1 ≠ p.1 := fun h => hr (Subtype.ext h)
    have hfr : p.1.factorization r.1 = 0 := by
      rw [Nat.Prime.factorization (hP p.1 p.2), Finsupp.single_eq_of_ne hne]
    rw [hfr]; simp
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma torusPhase_mul (P : Finset ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (θ : P → ℝ) :
    torusPhase P (m * n) θ = torusPhase P m θ * torusPhase P n θ := by
  unfold torusPhase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.cast_add,
    Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

lemma torusPhase_pow (P : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (θ : P → ℝ) :
    torusPhase P (n ^ k) θ = (torusPhase P n θ) ^ k := by
  induction k with
  | zero => simp [torusPhase_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, torusPhase_mul P (Nat.one_le_pow k n hn) hn, ih]

lemma continuous_torusPhase (P : Finset ℕ) (n : ℕ) : Continuous (torusPhase P n) := by
  unfold torusPhase
  exact continuous_finsetProd Finset.univ fun p _ =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p)))

private lemma integral_exp_two_pi_int (k : ℤ) :
    (∫ t in Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    let F (t : ℝ) : ℂ := Complex.exp (c * (t : ℂ)) / c
    have hd (t : ℝ) : HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
      have h2 := h1.cexp.div_const c
      refine h2.congr_deriv ?_
      field_simp [hc]
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hd t) (hcont.intervalIntegrable _ _)
    change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
    rw [heq]
    dsimp [F, c]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, mul_zero, Complex.exp_zero, sub_self]

lemma integral_torusPhase_mul_conj {P : Finset ℕ} {m n : ℕ}
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmP : m.primeFactors ⊆ P) (hnP : n.primeFactors ⊆ P) :
    (∫ θ in torusBox P, torusPhase P m θ * star (torusPhase P n θ)) =
      if m = n then 1 else 0 := by
  have hintegrand (θ : P → ℝ) :
      torusPhase P m θ * star (torusPhase P n θ) =
      ∏ p : P, Complex.exp (2 * Real.pi * Complex.I *
        (((m.factorization p.1 : ℤ) - (n.factorization p.1 : ℤ) : ℤ) : ℂ) * (θ p : ℂ)) := by
    unfold torusPhase
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hintegrand]
  have hprod_int : (∫ θ in torusBox P,
      ∏ p : P, Complex.exp (2 * Real.pi * Complex.I *
        (((m.factorization p.1 : ℤ) - (n.factorization p.1 : ℤ) : ℤ) : ℂ) * (θ p : ℂ))) =
      ∏ p : P, ∫ t in Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I *
        (((m.factorization p.1 : ℤ) - (n.factorization p.1 : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    unfold torusBox
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (f := fun (p : P) (t : ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I *
        (((m.factorization p.1 : ℤ) - (n.factorization p.1 : ℤ) : ℤ) : ℂ) * (t : ℂ)))
  rw [hprod_int]
  simp_rw [integral_exp_two_pi_int]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right hmn]
    have hex : ∃ p : P, (m.factorization p.1 : ℤ) - (n.factorization p.1 : ℤ) ≠ 0 := by
      by_contra hall
      have hfac_eq : m.factorization = n.factorization := by
        ext r
        by_cases hr : r ∈ P
        · have h0 : (m.factorization r : ℤ) - (n.factorization r : ℤ) = 0 := by
            by_contra hne
            exact hall ⟨⟨r, hr⟩, hne⟩
          omega
        · have hm0 : m.factorization r = 0 := by
            by_contra hne
            exact hr (hmP (Finsupp.mem_support_iff.mpr hne))
          have hn0 : n.factorization r = 0 := by
            by_contra hne
            exact hr (hnP (Finsupp.mem_support_iff.mpr hne))
          rw [hm0, hn0]
      have hm_eq := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      have hn_eq := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [hfac_eq, hn_eq] at hm_eq
      exact hmn hm_eq.symm
    obtain ⟨p, hp⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

lemma parseval_finite {P : Finset ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n.primeFactors ⊆ P) (c : ℕ → ℂ) :
    (∫ θ in torusBox P, ‖∑ n ∈ S, c n * torusPhase P n θ‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hcpt : IsCompact (torusBox P) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnorm_sq (θ : P → ℝ) :
      ‖∑ n ∈ S, c n * torusPhase P n θ‖ ^ 2 =
      (∑ m ∈ S, ∑ n ∈ S, (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ))).re := by
    have hz : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      change _ = (z * (starRingEnd ℂ) z).re
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hz]
    congr 1
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul']
    ring
  simp_rw [hnorm_sq]
  have hint_pair (m n : ℕ) :
      Integrable (fun θ : P → ℝ => (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ)))
        (volume.restrict (torusBox P)) := by
    have hcont : Continuous (fun θ : P → ℝ =>
        (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ))) :=
      continuous_const.mul ((continuous_torusPhase P m).mul (continuous_star.comp (continuous_torusPhase P n)))
    exact hcont.continuousOn.integrableOn_compact hcpt
  have hint_sum : Integrable (fun θ : P → ℝ =>
      ∑ m ∈ S, ∑ n ∈ S, (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ)))
      (volume.restrict (torusBox P)) :=
    integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hint_pair m n
  have hre_eq : (∫ θ in torusBox P,
      (∑ m ∈ S, ∑ n ∈ S, (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ))).re) =
      (∫ θ in torusBox P,
        ∑ m ∈ S, ∑ n ∈ S, (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ))).re :=
    integral_re (f := fun θ : P → ℝ =>
      ∑ m ∈ S, ∑ n ∈ S, (c m * star (c n)) * (torusPhase P m θ * star (torusPhase P n θ))) hint_sum
  rw [hre_eq, integral_finsetSum S fun m _ =>
    integrable_finsetSum S fun n _ => hint_pair m n]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum S fun n _ => hint_pair m n, Complex.re_sum]
  rw [Finset.sum_eq_single m]
  · rw [integral_const_mul, integral_torusPhase_mul_conj (hS m hm).1 (hS m hm).1 (hS m hm).2 (hS m hm).2,
      ite_eq_left rfl, mul_one]
    change (c m * (starRingEnd ℂ) (c m)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · intro n hn hne
    rw [integral_const_mul, integral_torusPhase_mul_conj (hS m hm).1 (hS n hn).1 (hS m hm).2 (hS n hn).2,
      ite_eq_right hne.symm, mul_zero, Complex.zero_re]
  · intro hnot; exact absurd hm hnot

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → (α →₀ β)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma finsupp_support_finset_sum_subset {α β ι : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → (α →₀ β)) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  classical
  intro a ha
  by_contra hnot
  have hz : (∑ i ∈ s, f i) a = 0 := by
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Finsupp.notMem_support_iff.mp fun hai => hnot (Finset.mem_biUnion.mpr ⟨i, hi, hai⟩)
  exact Finsupp.mem_support_iff.mp ha hz

/-! ### Finite Dirichlet polynomial algebra (`ℕ →₀ ℂ` and `ℕ →₀ ℝ`) -/

noncomputable def dirEval (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (a : ℕ →₀ ℂ) : ℂ :=
  ∑ n ∈ a.support, a n * χ (n : ZMod q) * dirWave n t

noncomputable def torusEval (P : Finset ℕ) (θ : P → ℝ) (a : ℕ →₀ ℂ) : ℂ :=
  ∑ n ∈ a.support, a n * torusPhase P n θ

noncomputable def torusEvalR (P : Finset ℕ) (θ : P → ℝ) (a : ℕ →₀ ℝ) : ℂ :=
  ∑ n ∈ a.support, (a n : ℂ) * torusPhase P n θ

noncomputable def dirMul (a b : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  a.sum (fun m am => b.sum (fun n bn => Finsupp.single (m * n) (am * bn)))

noncomputable def dirMulR (a b : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.sum (fun m am => b.sum (fun n bn => Finsupp.single (m * n) (am * bn)))

noncomputable def dirPow (a : ℕ →₀ ℂ) : ℕ → (ℕ →₀ ℂ)
  | 0 => Finsupp.single 1 1
  | k + 1 => dirMul (dirPow a k) a

noncomputable def dirPowR (a : ℕ →₀ ℝ) : ℕ → (ℕ →₀ ℝ)
  | 0 => Finsupp.single 1 1
  | k + 1 => dirMulR (dirPowR a k) a

noncomputable def dirProdList : List (ℕ →₀ ℂ) → (ℕ →₀ ℂ)
  | [] => Finsupp.single 1 1
  | x :: xs => dirMul x (dirProdList xs)

noncomputable def dirProdListR : List (ℕ →₀ ℝ) → (ℕ →₀ ℝ)
  | [] => Finsupp.single 1 1
  | x :: xs => dirMulR x (dirProdListR xs)

def DirSuppBound (a : ℕ →₀ ℂ) (N : ℝ) : Prop :=
  ∀ n ∈ a.support, 1 ≤ n ∧ (n : ℝ) ≤ N

def DirSmooth (a : ℕ →₀ ℂ) (P : Finset ℕ) : Prop :=
  ∀ n ∈ a.support, 1 ≤ n ∧ n.primeFactors ⊆ P

def DirSmoothR (a : ℕ →₀ ℝ) (P : Finset ℕ) : Prop :=
  ∀ n ∈ a.support, 1 ≤ n ∧ n.primeFactors ⊆ P

def DirDom (a : ℕ →₀ ℂ) (b : ℕ →₀ ℝ) : Prop :=
  ∀ n, ‖a n‖ ≤ b n

lemma dirEval_eq_sum_of_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (a : ℕ →₀ ℂ) {S : Finset ℕ} (hS : a.support ⊆ S) :
    dirEval q χ t a = ∑ n ∈ S, a n * χ (n : ZMod q) * dirWave n t := by
  unfold dirEval
  refine Finset.sum_subset hS fun n _ hnot => ?_
  have h0 : a n = 0 := Finsupp.notMem_support_iff.mp hnot
  simp [h0]

lemma dirEval_single {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) (c : ℂ) :
    dirEval q χ t (Finsupp.single n c) = c * χ (n : ZMod q) * dirWave n t := by
  by_cases hc : c = 0
  · subst hc; simp [dirEval]
  · simp [dirEval, Finsupp.support_single, hc]

lemma dirEval_add {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (a b : ℕ →₀ ℂ) :
    dirEval q χ t (a + b) = dirEval q χ t a + dirEval q χ t b := by
  let S := a.support ∪ b.support
  rw [dirEval_eq_sum_of_subset χ t (a + b) Finsupp.support_add,
    dirEval_eq_sum_of_subset χ t a Finset.subset_union_left,
    dirEval_eq_sum_of_subset χ t b Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.add_apply]
  ring

lemma dirEval_smul {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (c : ℂ) (a : ℕ →₀ ℂ) :
    dirEval q χ t (c • a) = c * dirEval q χ t a := by
  rw [dirEval_eq_sum_of_subset χ t (c • a) Finsupp.support_smul, dirEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

lemma dirEval_finset_sum {ι : Type*} {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (s : Finset ι) (f : ι → (ℕ →₀ ℂ)) :
    dirEval q χ t (∑ i ∈ s, f i) = ∑ i ∈ s, dirEval q χ t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dirEval]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dirEval_add, ih]

lemma dirEval_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {a b : ℕ →₀ ℂ}
    (ha : ∀ n ∈ a.support, 1 ≤ n) (hb : ∀ n ∈ b.support, 1 ≤ n) :
    dirEval q χ t (dirMul a b) = dirEval q χ t a * dirEval q χ t b := by
  unfold dirMul
  rw [Finsupp.sum, dirEval_finset_sum]
  have h1 : ∀ m ∈ a.support, dirEval q χ t (b.sum fun n bn => Finsupp.single (m * n) (a m * bn)) =
      (a m * χ (m : ZMod q) * dirWave m t) * dirEval q χ t b := by
    intro m hm
    rw [Finsupp.sum, dirEval_finset_sum, dirEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [dirEval_single, Nat.cast_mul, map_mul, dirWave_mul (ha m hm) (hb n hn)]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  rfl

lemma dirEval_pow {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {a : ℕ →₀ ℂ}
    (ha : ∀ n ∈ a.support, 1 ≤ n) (k : ℕ) :
    dirEval q χ t (dirPow a k) = (dirEval q χ t a) ^ k := by
  have hpos : ∀ j, ∀ n ∈ (dirPow a j).support, 1 ≤ n := by
    intro j
    induction j with
    | zero =>
      intro n hn
      have : n = 1 := by simpa [dirPow] using hn
      omega
    | succ j ih =>
      intro n hn
      unfold dirPow dirMul at hn
      rw [Finsupp.sum] at hn
      obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
      rw [Finsupp.sum] at hmem
      obtain ⟨r, hr, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
      have hne : n = m * r := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
      rw [hne]
      exact Nat.mul_pos (ih m hm) (ha r hr)
  induction k with
  | zero => simp [dirPow, dirEval_single, dirWave]
  | succ k ih =>
    rw [dirPow, dirEval_mul χ t (hpos k) ha, ih, pow_succ]

lemma torusEvalR_eq_sum_of_subset {P : Finset ℕ} (θ : P → ℝ) (a : ℕ →₀ ℝ)
    {S : Finset ℕ} (hS : a.support ⊆ S) :
    torusEvalR P θ a = ∑ n ∈ S, (a n : ℂ) * torusPhase P n θ := by
  unfold torusEvalR
  refine Finset.sum_subset hS fun n _ hnot => ?_
  have h0 : a n = 0 := Finsupp.notMem_support_iff.mp hnot
  simp [h0]

lemma torusEvalR_single {P : Finset ℕ} (θ : P → ℝ) (n : ℕ) (c : ℝ) :
    torusEvalR P θ (Finsupp.single n c) = (c : ℂ) * torusPhase P n θ := by
  by_cases hc : c = 0
  · subst hc; simp [torusEvalR]
  · simp [torusEvalR, Finsupp.support_single, hc]

lemma torusEvalR_add {P : Finset ℕ} (θ : P → ℝ) (a b : ℕ →₀ ℝ) :
    torusEvalR P θ (a + b) = torusEvalR P θ a + torusEvalR P θ b := by
  rw [torusEvalR_eq_sum_of_subset θ (a + b) Finsupp.support_add,
    torusEvalR_eq_sum_of_subset θ a Finset.subset_union_left,
    torusEvalR_eq_sum_of_subset θ b Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.add_apply, Complex.ofReal_add]
  ring

lemma torusEvalR_smul {P : Finset ℕ} (θ : P → ℝ) (c : ℝ) (a : ℕ →₀ ℝ) :
    torusEvalR P θ (c • a) = (c : ℂ) * torusEvalR P θ a := by
  rw [torusEvalR_eq_sum_of_subset θ (c • a) Finsupp.support_smul, torusEvalR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma torusEvalR_finset_sum {ι : Type*} {P : Finset ℕ} (θ : P → ℝ)
    (s : Finset ι) (f : ι → (ℕ →₀ ℝ)) :
    torusEvalR P θ (∑ i ∈ s, f i) = ∑ i ∈ s, torusEvalR P θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusEvalR]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, torusEvalR_add, ih]

lemma torusEvalR_mul {P : Finset ℕ} (θ : P → ℝ) {a b : ℕ →₀ ℝ}
    (ha : ∀ n ∈ a.support, 1 ≤ n) (hb : ∀ n ∈ b.support, 1 ≤ n) :
    torusEvalR P θ (dirMulR a b) = torusEvalR P θ a * torusEvalR P θ b := by
  unfold dirMulR
  rw [Finsupp.sum, torusEvalR_finset_sum]
  have h1 : ∀ m ∈ a.support,
      torusEvalR P θ (b.sum fun n bn => Finsupp.single (m * n) (a m * bn)) =
      ((a m : ℂ) * torusPhase P m θ) * torusEvalR P θ b := by
    intro m hm
    rw [Finsupp.sum, torusEvalR_finset_sum, torusEvalR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [torusEvalR_single, Complex.ofReal_mul, torusPhase_mul P (ha m hm) (hb n hn)]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  rfl

lemma torusEvalR_pow {P : Finset ℕ} (θ : P → ℝ) {a : ℕ →₀ ℝ}
    (ha : ∀ n ∈ a.support, 1 ≤ n) (k : ℕ) :
    torusEvalR P θ (dirPowR a k) = (torusEvalR P θ a) ^ k := by
  have hpos : ∀ j, ∀ n ∈ (dirPowR a j).support, 1 ≤ n := by
    intro j
    induction j with
    | zero =>
      intro n hn
      have : n = 1 := by simpa [dirPowR] using hn
      omega
    | succ j ih =>
      intro n hn
      unfold dirPowR dirMulR at hn
      rw [Finsupp.sum] at hn
      obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
      rw [Finsupp.sum] at hmem
      obtain ⟨r, hr, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
      have hne : n = m * r := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
      rw [hne]
      exact Nat.mul_pos (ih m hm) (ha r hr)
  induction k with
  | zero => simp [dirPowR, torusEvalR_single, torusPhase_one]
  | succ k ih =>
    rw [dirPowR, torusEvalR_mul θ (hpos k) ha, ih, pow_succ]

lemma dirSuppBound_add {a b : ℕ →₀ ℂ} {N : ℝ}
    (ha : DirSuppBound a N) (hb : DirSuppBound b N) : DirSuppBound (a + b) N := by
  intro n hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
  · exact ha n h
  · exact hb n h

lemma dirSuppBound_smul {a : ℕ →₀ ℂ} {N : ℝ} (c : ℂ) (ha : DirSuppBound a N) :
    DirSuppBound (c • a) N := fun n hn => ha n (Finsupp.support_smul hn)

lemma dirSuppBound_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℂ)) {N : ℝ}
    (hf : ∀ i ∈ s, DirSuppBound (f i) N) : DirSuppBound (∑ i ∈ s, f i) N := by
  intro n hn
  obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
  exact hf i hi n hni

lemma dirSuppBound_mul {a b : ℕ →₀ ℂ} {M N : ℝ}
    (ha : DirSuppBound a M) (hb : DirSuppBound b N) : DirSuppBound (dirMul a b) (M * N) := by
  intro k hk
  unfold dirMul at hk
  rw [Finsupp.sum] at hk
  obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hk)
  rw [Finsupp.sum] at hmem
  obtain ⟨n, hn, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
  have heq : k = m * n := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
  rw [heq]
  have ⟨hm1, hmM⟩ := ha m hm
  have ⟨hn1, hnN⟩ := hb n hn
  refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul hmM hnN (Nat.cast_nonneg n) (le_trans (Nat.cast_nonneg m) hmM)

lemma dirSuppBound_pow {a : ℕ →₀ ℂ} {M : ℝ} (_hM : 1 ≤ M)
    (ha : DirSuppBound a M) (k : ℕ) : DirSuppBound (dirPow a k) (M ^ k) := by
  induction k with
  | zero =>
    intro n hn
    have : n = 1 := by simpa [dirPow] using hn
    subst this; simp
  | succ k ih =>
    rw [dirPow, pow_succ]
    exact dirSuppBound_mul ih ha

lemma dirSmooth_add {a b : ℕ →₀ ℂ} {P : Finset ℕ}
    (ha : DirSmooth a P) (hb : DirSmooth b P) : DirSmooth (a + b) P := by
  intro n hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
  · exact ha n h
  · exact hb n h

lemma dirSmooth_smul {a : ℕ →₀ ℂ} {P : Finset ℕ} (c : ℂ) (ha : DirSmooth a P) :
    DirSmooth (c • a) P := fun n hn => ha n (Finsupp.support_smul hn)

lemma dirSmooth_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℂ)) {P : Finset ℕ}
    (hf : ∀ i ∈ s, DirSmooth (f i) P) : DirSmooth (∑ i ∈ s, f i) P := by
  intro n hn
  obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
  exact hf i hi n hni

lemma dirSmooth_mul {a b : ℕ →₀ ℂ} {P : Finset ℕ}
    (ha : DirSmooth a P) (hb : DirSmooth b P) : DirSmooth (dirMul a b) P := by
  intro k hk
  unfold dirMul at hk
  rw [Finsupp.sum] at hk
  obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hk)
  rw [Finsupp.sum] at hmem
  obtain ⟨n, hn, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
  have heq : k = m * n := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
  rw [heq]
  have ⟨hm1, hmP⟩ := ha m hm
  have ⟨hn1, hnP⟩ := hb n hn
  refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  exact Finset.union_subset hmP hnP

lemma dirSmooth_pow {a : ℕ →₀ ℂ} {P : Finset ℕ} (ha : DirSmooth a P) (k : ℕ) :
    DirSmooth (dirPow a k) P := by
  induction k with
  | zero =>
    intro n hn
    have : n = 1 := by simpa [dirPow] using hn
    subst this; simp
  | succ k ih =>
    exact dirSmooth_mul ih ha

lemma dirSmoothR_add {a b : ℕ →₀ ℝ} {P : Finset ℕ}
    (ha : DirSmoothR a P) (hb : DirSmoothR b P) : DirSmoothR (a + b) P := by
  intro n hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
  · exact ha n h
  · exact hb n h

lemma dirSmoothR_smul {a : ℕ →₀ ℝ} {P : Finset ℕ} (c : ℝ) (ha : DirSmoothR a P) :
    DirSmoothR (c • a) P := fun n hn => ha n (Finsupp.support_smul hn)

lemma dirSmoothR_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℝ)) {P : Finset ℕ}
    (hf : ∀ i ∈ s, DirSmoothR (f i) P) : DirSmoothR (∑ i ∈ s, f i) P := by
  intro n hn
  obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
  exact hf i hi n hni

lemma dirSmoothR_mul {a b : ℕ →₀ ℝ} {P : Finset ℕ}
    (ha : DirSmoothR a P) (hb : DirSmoothR b P) : DirSmoothR (dirMulR a b) P := by
  intro k hk
  unfold dirMulR at hk
  rw [Finsupp.sum] at hk
  obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hk)
  rw [Finsupp.sum] at hmem
  obtain ⟨n, hn, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
  have heq : k = m * n := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
  rw [heq]
  have ⟨hm1, hmP⟩ := ha m hm
  have ⟨hn1, hnP⟩ := hb n hn
  refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  exact Finset.union_subset hmP hnP

lemma dirSmoothR_pow {a : ℕ →₀ ℝ} {P : Finset ℕ} (ha : DirSmoothR a P) (k : ℕ) :
    DirSmoothR (dirPowR a k) P := by
  induction k with
  | zero =>
    intro n hn
    have : n = 1 := by simpa [dirPowR] using hn
    subst this; simp
  | succ k ih =>
    exact dirSmoothR_mul ih ha

lemma dirDom_add {a1 a2 : ℕ →₀ ℂ} {b1 b2 : ℕ →₀ ℝ}
    (h1 : DirDom a1 b1) (h2 : DirDom a2 b2) : DirDom (a1 + a2) (b1 + b2) := fun n => by
  simp only [Finsupp.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h1 n) (h2 n))

lemma dirDom_smul {a : ℕ →₀ ℂ} {b : ℕ →₀ ℝ} {c : ℝ} (hc : 0 ≤ c) (h : DirDom a b) :
    DirDom ((c : ℂ) • a) (c • b) := fun n => by
  simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h n) hc

lemma dirDom_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ ℂ)) (g : ι → (ℕ →₀ ℝ))
    (h : ∀ i ∈ s, DirDom (f i) (g i)) : DirDom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact dirDom_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma dirDom_mul {a1 a2 : ℕ →₀ ℂ} {b1 b2 : ℕ →₀ ℝ}
    (h1 : DirDom a1 b1) (h2 : DirDom a2 b2) : DirDom (dirMul a1 a2) (dirMulR b1 b2) := by
  intro k
  unfold dirMul dirMulR
  rw [Finsupp.sum_apply, Finsupp.sum_apply]
  have h1sub : a1.support ⊆ b1.support := fun m hm =>
    Finsupp.mem_support_iff.mpr (by
      have hpos : 0 < ‖a1 m‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hm)
      linarith [h1 m])
  have h2sub : a2.support ⊆ b2.support := fun n hn =>
    Finsupp.mem_support_iff.mpr (by
      have hpos : 0 < ‖a2 n‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn)
      linarith [h2 n])
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ a1.support, ‖(a2.sum fun n bn => Finsupp.single (m * n) (a1 m * bn)) k‖
      ≤ ∑ m ∈ a1.support, (b2.sum fun n bn => Finsupp.single (m * n) (b1 m * bn)) k := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finsupp.sum_apply, Finsupp.sum_apply]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ a2.support, ‖(Finsupp.single (m * n) (a1 m * a2 n)) k‖
            ≤ ∑ n ∈ a2.support, (Finsupp.single (m * n) (b1 m * b2 n)) k := by
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases heq : m * n = k
              · subst heq
                simp only [Finsupp.single_eq_same, norm_mul]
                exact mul_le_mul (h1 m) (h2 n) (norm_nonneg _) ((norm_nonneg _).trans (h1 m))
              · rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne (Ne.symm heq), norm_zero]
          _ ≤ ∑ n ∈ b2.support, (Finsupp.single (m * n) (b1 m * b2 n)) k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg h2sub fun n _ _ => ?_
              by_cases heq : m * n = k
              · subst heq
                simp only [Finsupp.single_eq_same]
                exact mul_nonneg ((norm_nonneg _).trans (h1 m)) ((norm_nonneg _).trans (h2 n))
              · change 0 ≤ (Finsupp.single (m * n) (b1 m * b2 n)) k
                rw [Finsupp.single_eq_of_ne (Ne.symm heq)]
    _ ≤ ∑ m ∈ b1.support, (b2.sum fun n bn => Finsupp.single (m * n) (b1 m * bn)) k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg h1sub fun m _ _ => ?_
        rw [Finsupp.sum_apply]
        refine Finset.sum_nonneg fun n _ => ?_
        by_cases heq : m * n = k
        · subst heq
          simp only [Finsupp.single_eq_same]
          exact mul_nonneg ((norm_nonneg _).trans (h1 m)) ((norm_nonneg _).trans (h2 n))
        · change 0 ≤ (Finsupp.single (m * n) (b1 m * b2 n)) k
          rw [Finsupp.single_eq_of_ne (Ne.symm heq)]

lemma dirDom_pow {a : ℕ →₀ ℂ} {b : ℕ →₀ ℝ} (h : DirDom a b) (k : ℕ) :
    DirDom (dirPow a k) (dirPowR b k) := by
  induction k with
  | zero =>
    intro n
    by_cases hn : n = 1
    · subst hn; simp [dirPow, dirPowR]
    · simp only [dirPow, dirPowR, Finsupp.single_eq_of_ne hn, norm_zero, le_refl]
  | succ k ih =>
    exact dirDom_mul ih h

lemma dirDom_l2_le {a : ℕ →₀ ℂ} {b : ℕ →₀ ℝ} (h : DirDom a b) :
    ∑ n ∈ a.support, ‖a n‖ ^ 2 ≤ ∑ n ∈ b.support, (b n) ^ 2 := by
  have hsub : a.support ⊆ b.support := fun n hn =>
    Finsupp.mem_support_iff.mpr (by
      have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn)
      linarith [h n])
  refine (Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h n) 2).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

lemma dirMul_l2_disjoint {a b : ℕ →₀ ℂ} {P Q : Finset ℕ}
    (ha : DirSmooth a P) (hb : DirSmooth b Q) (hdisj : Disjoint P Q) :
    ∑ k ∈ (dirMul a b).support, ‖dirMul a b k‖ ^ 2 =
      (∑ m ∈ a.support, ‖a m‖ ^ 2) * (∑ n ∈ b.support, ‖b n‖ ^ 2) := by
  classical
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.support ×ˢ b.support : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨m1, n1⟩ h1 ⟨m2, n2⟩ h2 heq
    obtain ⟨hm1, hn1⟩ := Finset.mem_product.mp h1
    obtain ⟨hm2, hn2⟩ := Finset.mem_product.mp h2
    have h1_pos := (ha m1 hm1).1
    have h2_pos := (ha m2 hm2).1
    have hn1_pos := (hb n1 hn1).1
    have hn2_pos := (hb n2 hn2).1
    have hfac_eq : (m1 * n1).factorization = (m2 * n2).factorization := congrArg Nat.factorization heq
    have hm_fac : m1.factorization = m2.factorization := by
      ext p
      have hp := Finsupp.ext_iff.mp hfac_eq p
      rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul (by omega) (by omega),
        Finsupp.add_apply, Finsupp.add_apply] at hp
      by_cases hpP : p ∈ P
      · have hpQ : p ∉ Q := Finset.disjoint_left.mp hdisj hpP
        have h10 : n1.factorization p = 0 := by
          by_contra hne; exact hpQ ((hb n1 hn1).2 (Finsupp.mem_support_iff.mpr hne))
        have h20 : n2.factorization p = 0 := by
          by_contra hne; exact hpQ ((hb n2 hn2).2 (Finsupp.mem_support_iff.mpr hne))
        omega
      · have h10 : m1.factorization p = 0 := by
          by_contra hne; exact hpP ((ha m1 hm1).2 (Finsupp.mem_support_iff.mpr hne))
        have h20 : m2.factorization p = 0 := by
          by_contra hne; exact hpP ((ha m2 hm2).2 (Finsupp.mem_support_iff.mpr hne))
        rw [h10, h20]
    have hm_eq : m1 = m2 := by
      have e1 := Nat.prod_factorization_pow_eq_self (by omega : m1 ≠ 0)
      have e2 := Nat.prod_factorization_pow_eq_self (by omega : m2 ≠ 0)
      rw [hm_fac, e2] at e1; exact e1.symm
    subst hm_eq
    have hn_eq : n1 = n2 := Nat.eq_of_mul_eq_mul_left h1_pos heq
    exact Prod.ext rfl hn_eq
  have hsub : (dirMul a b).support ⊆ (a.support ×ˢ b.support).image (fun p => p.1 * p.2) := by
    intro k hk
    unfold dirMul at hk
    rw [Finsupp.sum] at hk
    obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hk)
    rw [Finsupp.sum] at hmem
    obtain ⟨n, hn, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
    have heq : k = m * n := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
    exact Finset.mem_image.mpr ⟨(m, n), Finset.mem_product.mpr ⟨hm, hn⟩, heq.symm⟩
  have hval (m n : ℕ) (hm : m ∈ a.support) (hn : n ∈ b.support) :
      dirMul a b (m * n) = a m * b n := by
    unfold dirMul
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single m]
    · rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single n]
      · simp
      · intro n' hn' hne
        have hmul_ne : m * n' ≠ m * n := fun h => hne (Nat.eq_of_mul_eq_mul_left (ha m hm).1 h)
        exact Finsupp.single_eq_of_ne (Ne.symm hmul_ne)
      · intro hnot; exact absurd hn hnot
    · intro m' hm' hne
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun n' hn' => ?_
      have hmul_ne : m' * n' ≠ m * n := fun h => by
        have hp := hinj (x₁ := (m', n')) (Finset.mem_product.mpr ⟨hm', hn'⟩)
          (x₂ := (m, n)) (Finset.mem_product.mpr ⟨hm, hn⟩) h
        exact hne (congrArg Prod.fst hp)
      exact Finsupp.single_eq_of_ne (Ne.symm hmul_ne)
    · intro hnot; exact absurd hm hnot
  calc ∑ k ∈ (dirMul a b).support, ‖dirMul a b k‖ ^ 2
      = ∑ k ∈ (a.support ×ˢ b.support).image (fun p => p.1 * p.2), ‖dirMul a b k‖ ^ 2 := by
        refine Finset.sum_subset hsub fun k _ hnot => ?_
        have h0 : dirMul a b k = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0]
    _ = ∑ p ∈ a.support ×ˢ b.support, ‖dirMul a b (p.1 * p.2)‖ ^ 2 :=
        Finset.sum_image (fun p1 hp1 p2 hp2 heq => hinj hp1 hp2 heq)
    _ = ∑ p ∈ a.support ×ˢ b.support, ‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
        rw [hval p.1 p.2 hm hn, norm_mul, mul_pow]
    _ = (∑ m ∈ a.support, ‖a m‖ ^ 2) * (∑ n ∈ b.support, ‖b n‖ ^ 2) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only
        rw [← Finset.mul_sum]

lemma linear_pow_l2_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) (m : ℕ) :
    let U : ℕ →₀ ℂ := ∑ p ∈ Q, Finsupp.single p (d p)
    ∑ n ∈ (dirPow U m).support, ‖dirPow U m n‖ ^ 2 ≤
      (m.factorial : ℝ) * (∑ p ∈ Q, ‖d p‖ ^ 2) ^ m := by
  classical
  intro U
  let freq (k : ℕ → ℕ) : ℕ := ∏ p ∈ Q, p ^ k p
  let coeff (k : ℕ → ℕ) : ℂ := (Nat.multinomial Q k : ℂ) * ∏ p ∈ Q, (d p) ^ k p
  have hfreq_fac (k : ℕ → ℕ) (p : ℕ) (hp : p ∈ Q) : (freq k).factorization p = k p := by
    unfold freq
    rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hQ r hr).ne_zero)]
    rw [Finset.sum_eq_single p]
    · rw [Nat.Prime.factorization_pow (hQ p hp), Finsupp.single_eq_same]
    · intro r hr hne
      rw [Nat.Prime.factorization_pow (hQ r hr), Finsupp.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd hp hnot
  have hfreq_inj : Set.InjOn freq (Finset.piAntidiag Q m : Set (ℕ → ℕ)) := by
    intro k hk l hl heq
    funext p
    by_cases hp : p ∈ Q
    · rw [← hfreq_fac k p hp, heq, hfreq_fac l p hp]
    · rw [show k p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp hk).2 p) hp,
        show l p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp hl).2 p) hp]
  have hU_smooth : DirSmooth U Q := by
    refine dirSmooth_finset_sum Q _ fun p hp n hn => ?_
    have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    refine ⟨(hQ p hp).one_le, ?_⟩
    rw [(hQ p hp).primeFactors]
    exact Finset.singleton_subset_iff.mpr hp
  have hpow_smooth : DirSmooth (dirPow U m) Q := dirSmooth_pow hU_smooth m
  have heval_eq (θ : Q → ℝ) :
      torusEval Q θ (dirPow U m) = ∑ k ∈ Finset.piAntidiag Q m, coeff k * torusPhase Q (freq k) θ := by
    have h1 : ∀ j : ℕ, torusEval Q θ (dirPow U j) = (torusEval Q θ U) ^ j := by
      have hmul_tor : ∀ a b : ℕ →₀ ℂ, (∀ n ∈ a.support, 1 ≤ n) → (∀ n ∈ b.support, 1 ≤ n) →
          torusEval Q θ (dirMul a b) = torusEval Q θ a * torusEval Q θ b := by
        intro a b ha hb
        unfold dirMul
        have hadd : ∀ a1 a2 : ℕ →₀ ℂ, torusEval Q θ (a1 + a2) = torusEval Q θ a1 + torusEval Q θ a2 := by
          intro a1 a2
          have hsub : ∀ x : ℕ →₀ ℂ, ∀ S : Finset ℕ, x.support ⊆ S →
              torusEval Q θ x = ∑ n ∈ S, x n * torusPhase Q n θ := fun x S hS => by
            unfold torusEval
            refine Finset.sum_subset hS fun n _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot]
          rw [hsub (a1 + a2) (a1.support ∪ a2.support) Finsupp.support_add,
            hsub a1 _ Finset.subset_union_left, hsub a2 _ Finset.subset_union_right,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by simp only [Finsupp.add_apply]; ring
        have hsum : ∀ (s : Finset ℕ) (f : ℕ → (ℕ →₀ ℂ)),
            torusEval Q θ (∑ i ∈ s, f i) = ∑ i ∈ s, torusEval Q θ (f i) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [torusEval]
          | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
        have hsing : ∀ (n : ℕ) (c : ℂ), torusEval Q θ (Finsupp.single n c) = c * torusPhase Q n θ := by
          intro n c
          by_cases hc : c = 0
          · subst hc; simp [torusEval]
          · simp [torusEval, Finsupp.support_single, hc]
        rw [Finsupp.sum, hsum]
        have hinner : ∀ n1 ∈ a.support,
            torusEval Q θ (b.sum fun n2 bn => Finsupp.single (n1 * n2) (a n1 * bn)) =
            (a n1 * torusPhase Q n1 θ) * torusEval Q θ b := by
          intro n1 hn1
          rw [Finsupp.sum, hsum, torusEval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n2 hn2 => ?_
          rw [hsing, torusPhase_mul Q (ha n1 hn1) (hb n2 hn2)]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        rfl
      intro j
      induction j with
      | zero =>
        simp [dirPow, torusEval, torusPhase_one]
      | succ k ih =>
        rw [dirPow, hmul_tor _ _ (fun n hn => (dirSmooth_pow hU_smooth k n hn).1)
          (fun n hn => (hU_smooth n hn).1), ih, pow_succ]
    rw [h1 m]
    have hU_eval : torusEval Q θ U = ∑ p ∈ Q, d p * torusPhase Q p θ := by
      have hadd : ∀ a1 a2 : ℕ →₀ ℂ, torusEval Q θ (a1 + a2) = torusEval Q θ a1 + torusEval Q θ a2 := by
        intro a1 a2
        have hsub : ∀ x : ℕ →₀ ℂ, ∀ S : Finset ℕ, x.support ⊆ S →
            torusEval Q θ x = ∑ n ∈ S, x n * torusPhase Q n θ := fun x S hS => by
          unfold torusEval
          refine Finset.sum_subset hS fun n _ hnot => by simp [Finsupp.notMem_support_iff.mp hnot]
        rw [hsub (a1 + a2) (a1.support ∪ a2.support) Finsupp.support_add,
          hsub a1 _ Finset.subset_union_left, hsub a2 _ Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by simp only [Finsupp.add_apply]; ring
      have hsum : ∀ (s : Finset ℕ) (f : ℕ → (ℕ →₀ ℂ)),
          torusEval Q θ (∑ i ∈ s, f i) = ∑ i ∈ s, torusEval Q θ (f i) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [torusEval]
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
      dsimp [U]
      rw [hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hd : d p = 0
      · simp [hd, torusEval]
      · simp [torusEval, Finsupp.support_single, hd]
    rw [hU_eval, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod_phase : torusPhase Q (freq k) θ = ∏ p ∈ Q, (torusPhase Q p θ) ^ k p := by
      unfold freq
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          torusPhase Q (∏ p ∈ s, p ^ k p) θ = ∏ p ∈ s, (torusPhase Q p θ) ^ k p := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [torusPhase_one]
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have h1 : 1 ≤ p ^ k p := Nat.one_le_pow _ _ (hs p (Finset.mem_insert_self p s)).one_le
          have h2 : 1 ≤ ∏ r ∈ s, r ^ k r :=
            Finset.prod_pos fun r hr => pow_pos (hs r (Finset.mem_insert_of_mem hr)).pos _
          rw [torusPhase_mul Q h1 h2, torusPhase_pow Q (hs p (Finset.mem_insert_self p s)).one_le,
            ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]
      exact haux Q hQ
    rw [hprod_phase]
    dsimp [coeff]
    simp only [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  let S := (Finset.piAntidiag Q m).image freq
  let invF := Function.invFunOn freq (Finset.piAntidiag Q m : Set (ℕ → ℕ))
  let b (n : ℕ) : ℂ := coeff (invF n)
  have hS_smooth : ∀ n ∈ S, 1 ≤ n ∧ n.primeFactors ⊆ Q := by
    intro n hn
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
    refine ⟨Finset.prod_pos fun p hp => pow_pos (hQ p hp).pos _, ?_⟩
    intro r hr
    have hdv := Nat.dvd_of_mem_primeFactors hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hdvd_prod : ∀ s : Finset ℕ, r ∣ ∏ p ∈ s, p ^ k p → ∃ p ∈ s, r ∣ p ^ k p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (Nat.dvd_one.mp h1) hrp.ne_one
      | insert p s hp ih =>
        intro hmul
        rw [Finset.prod_insert hp] at hmul
        rcases hrp.dvd_mul.mp hmul with h1 | h2
        · exact ⟨p, Finset.mem_insert_self p s, h1⟩
        · obtain ⟨q, hqs, hq⟩ := ih h2
          exact ⟨q, Finset.mem_insert_of_mem hqs, hq⟩
    obtain ⟨p, hpQ, hdvp⟩ := hdvd_prod Q hdv
    have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrp (hQ p hpQ)).mp (hrp.dvd_of_dvd_pow hdvp)
    exact hr_eq ▸ hpQ
  have hparseval_l := parseval_finite (P := Q) (dirPow U m).support hpow_smooth (fun n => dirPow U m n)
  have hparseval_r := parseval_finite (P := Q) S hS_smooth b
  have heq_fn (θ : Q → ℝ) :
      (∑ n ∈ (dirPow U m).support, dirPow U m n * torusPhase Q n θ) =
      (∑ n ∈ S, b n * torusPhase Q n θ) := by
    change torusEval Q θ (dirPow U m) = _
    rw [heval_eq θ, Finset.sum_image (fun k hk l hl he => hfreq_inj hk hl he)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [b, invF, hfreq_inj.leftInvOn_invFunOn hk]
  have hl2_eq : ∑ n ∈ (dirPow U m).support, ‖dirPow U m n‖ ^ 2 =
      ∑ k ∈ Finset.piAntidiag Q m, ‖coeff k‖ ^ 2 := by
    rw [← hparseval_l]
    simp_rw [heq_fn]
    rw [hparseval_r, Finset.sum_image (fun k hk l hl he => hfreq_inj hk hl he)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [b, invF, hfreq_inj.leftInvOn_invFunOn hk]
  rw [hl2_eq, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hm : Nat.multinomial Q k ≤ m.factorial := by
    unfold Nat.multinomial
    rw [(Finset.mem_piAntidiag.mp hk).1]
    exact Nat.div_le_self _ _
  have hm' : (Nat.multinomial Q k : ℝ) ≤ m.factorial := by exact_mod_cast hm
  have he : (∏ p ∈ Q, ‖d p‖ ^ k p) ^ 2 = ∏ p ∈ Q, (‖d p‖ ^ 2) ^ k p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [coeff, norm_mul, Complex.norm_natCast, norm_prod, norm_pow, mul_pow, he]
  rw [sq, mul_assoc]
  gcongr

/-! ### Short-prime Taylor polynomials `P_i` and bridge to `HalvingTreeTiltedHoeffding` -/

noncomputable def primeAmp (η : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / 2 : ℝ) - η)

noncomputable def layerBPoly (η ε : ℝ) (Q : Finset ℕ) : ℕ →₀ ℂ :=
  ∑ p ∈ Q, (Finsupp.single p (-(primeAmp η p : ℂ)) +
    Finsupp.single (p ^ 2) (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)))

noncomputable def layerBPolyR (η : ℝ) (Q : Finset ℕ) : ℕ →₀ ℝ :=
  ∑ p ∈ Q, (Finsupp.single p (primeAmp η p) +
    Finsupp.single (p ^ 2) ((primeAmp η p) ^ 2 / 2))

noncomputable def taylorDir (k : ℝ) (n : ℕ) (B : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ∑ m ∈ Finset.range (n + 1), (((k ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • dirPow B m)

noncomputable def taylorDirR (k : ℝ) (n : ℕ) (B : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  ∑ m ∈ Finset.range (n + 1), ((k ^ m / (m.factorial : ℝ) : ℝ) • dirPowR B m)

lemma dirDom_layerBPoly {η ε : ℝ} (hε : |ε| ≤ 1) (Q : Finset ℕ) :
    DirDom (layerBPoly η ε Q) (layerBPolyR η Q) := by
  refine dirDom_finset_sum Q _ _ fun p _ => dirDom_add ?_ ?_
  · intro n
    by_cases h : p = n
    · subst h
      simp only [Finsupp.single_eq_same, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)).le
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), norm_zero]
  · intro n
    by_cases h : p ^ 2 = n
    · subst h
      simp only [Finsupp.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (sq_nonneg (primeAmp η p))]
      have h1 := mul_le_mul_of_nonneg_right hε (sq_nonneg (primeAmp η p))
      linarith
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), norm_zero]

lemma dirDom_taylorDir {k : ℝ} (hk : 0 ≤ k) (n : ℕ) {B : ℕ →₀ ℂ} {BR : ℕ →₀ ℝ}
    (hB : DirDom B BR) : DirDom (taylorDir k n B) (taylorDirR k n BR) := by
  refine dirDom_finset_sum (Finset.range (n + 1)) _ _ fun m _ => ?_
  exact dirDom_smul (by positivity) (dirDom_pow hB m)

lemma dirPowR_nonneg {B : ℕ →₀ ℝ} (hB : ∀ n, 0 ≤ B n) (m : ℕ) (n : ℕ) :
    0 ≤ dirPowR B m n := by
  have hmul_nn : ∀ a b : ℕ →₀ ℝ, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → ∀ x, 0 ≤ dirMulR a b x := by
    intro a b ha hb x
    unfold dirMulR
    rw [Finsupp.sum_apply]
    refine Finset.sum_nonneg fun m _ => ?_
    change 0 ≤ (b.sum fun n bn => Finsupp.single (m * n) (a m * bn)) x
    rw [Finsupp.sum_apply]
    refine Finset.sum_nonneg fun r _ => ?_
    by_cases he : m * r = x
    · subst he; simp only [Finsupp.single_eq_same]; exact mul_nonneg (ha m) (hb r)
    · change 0 ≤ (Finsupp.single (m * r) (a m * b r)) x
      rw [Finsupp.single_eq_of_ne (Ne.symm he)]
  induction m generalizing n with
  | zero =>
    by_cases h : 1 = n
    · subst h; simp [dirPowR]
    · simp only [dirPowR, Finsupp.single_eq_of_ne (Ne.symm h), le_refl]
  | succ m ih =>
    exact hmul_nn _ _ ih hB n

lemma taylorDirR_mono {k : ℝ} (hk : 0 ≤ k) {n M : ℕ} (hnM : n ≤ M)
    {B : ℕ →₀ ℝ} (hB : ∀ u, 0 ≤ B u) (u : ℕ) :
    taylorDirR k n B u ≤ taylorDirR k M B u := by
  unfold taylorDirR
  rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnM)) fun m _ _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (dirPowR_nonneg hB m u)

lemma taylor_exp_lower {w : ℂ} {L : ℝ} {n : ℕ} (hL : 10 ≤ L) (hw : ‖w‖ ≤ L / 2)
    (hn : 10 * L ≤ (n : ℝ)) :
    (1 - Real.exp (-(2 * L))) * Real.exp w.re ≤
      ‖∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ)‖ := by
  have hL0 : 0 < L := by linarith
  have hn1 : 1 ≤ n + 1 := by omega
  have hhas : HasSum (fun m : ℕ => w ^ m / (m.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w).congr_fun fun m => by
      simp [div_eq_inv_mul, mul_comm]
  have htail : HasSum (fun j : ℕ => w ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℂ))
      (Complex.exp w - ∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ)) :=
    (hasSum_nat_add_iff' (n + 1)).mpr hhas
  have hdom_sum : Summable (fun j : ℕ => (‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) * (‖w‖ ^ j / (j.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖w‖).mul_left _
  have hterm_le (j : ℕ) : ‖w ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℂ)‖ ≤
      (‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) * (‖w‖ ^ j / (j.factorial : ℝ)) := by
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
    have hfac_le : (j.factorial : ℝ) * ((n + 1).factorial : ℝ) ≤ ((j + (n + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_factorial_dvd_factorial_add j (n + 1) |>
        Nat.le_of_dvd (Nat.factorial_pos _)
    rw [show (‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) * (‖w‖ ^ j / (j.factorial : ℝ)) =
        (‖w‖ ^ j * ‖w‖ ^ (n + 1)) / ((j.factorial : ℝ) * ((n + 1).factorial : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
  have herr : ‖Complex.exp w - ∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ)‖ ≤
      (‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp ‖w‖ := by
    have h1' := norm_tsum_le_tsum_norm (htail.summable.norm)
    rw [htail.tsum_eq] at h1'
    refine h1'.trans ((Summable.tsum_le_tsum hterm_le htail.summable.norm hdom_sum).trans ?_)
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hfact_lb : ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1) ≤ ((n + 1).factorial : ℝ) := by
    have hlog := log_factorial_ge (n + 1) hn1
    have hlhs : Real.log (((n + 1 : ℝ) / Real.exp 1) ^ (n + 1)) =
        ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - 1) := by
      rw [Real.log_pow, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      push_cast; rfl
    rw [← hlhs] at hlog
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity), Real.exp_log (by exact_mod_cast Nat.factorial_pos (n + 1))] at this
  have hratio : ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ (1 / 6 : ℝ) ^ (n + 1) := by
    have h1 : ‖w‖ / ((n + 1 : ℝ) / Real.exp 1) ≤ 1 / 6 := by
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hmul : ‖w‖ * Real.exp 1 ≤ (L / 2) * 3 :=
        mul_le_mul hw he1.le (Real.exp_pos 1).le (by linarith)
      linarith
    calc ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)
        ≤ ‖w‖ ^ (n + 1) / ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (by positivity) hfact_lb
      _ = (‖w‖ / ((n + 1 : ℝ) / Real.exp 1)) ^ (n + 1) := (div_pow ..).symm
      _ ≤ (1 / 6 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 _
  have h16 : (1 / 6 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hpow_exp : (1 / 6 : ℝ) ^ (n + 1) ≤ Real.exp (-(10 * L)) := by
    calc (1 / 6 : ℝ) ^ (n + 1) ≤ (Real.exp (-1)) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h16 _
      _ = Real.exp (-((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(10 * L)) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hrel : ‖Complex.exp w - ∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ)‖ ≤
      Real.exp (-(2 * L)) * Real.exp w.re := by
    have hre : -w.re ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      linarith [(abs_le.mp this).1]
    calc ‖Complex.exp w - ∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ)‖
        ≤ Real.exp (-(10 * L)) * Real.exp (L / 2) :=
          herr.trans (mul_le_mul (hratio.trans hpow_exp) (Real.exp_le_exp.mpr hw)
            (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (-(2 * L)) * Real.exp (-(15 / 2 : ℝ) * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(2 * L)) * Real.exp w.re := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (by linarith)
  have htri := norm_sub_norm_le (Complex.exp w) (Complex.exp w - ∑ m ∈ Finset.range (n + 1), w ^ m / (m.factorial : ℂ))
  rw [sub_sub_cancel, Complex.norm_exp] at htri
  linarith

/-! ### Bridge from finite Taylor product polynomials to `HalvingTreeTiltedHoeffding` -/

lemma dirProdList_evalDir {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (L : List (ℕ →₀ ℂ)) (hL : ∀ a ∈ L, ∀ n ∈ a.support, 1 ≤ n) :
    dirEval q χ t (dirProdList L) = (L.map (dirEval q χ t)).prod := by
  induction L with
  | nil => simp [dirProdList, dirEval_single, dirWave]
  | cons a xs ih =>
    have hxs_pos : ∀ n ∈ (dirProdList xs).support, 1 ≤ n := by
      have haux : ∀ ys : List (ℕ →₀ ℂ), (∀ b ∈ ys, ∀ n ∈ b.support, 1 ≤ n) →
          ∀ n ∈ (dirProdList ys).support, 1 ≤ n := by
        intro ys hys
        induction ys with
        | nil =>
          intro n hn
          have : n = 1 := by simpa [dirProdList] using hn
          omega
        | cons b zs ihz =>
          intro n hn
          unfold dirProdList dirMul at hn
          rw [Finsupp.sum] at hn
          obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
          rw [Finsupp.sum] at hmem
          obtain ⟨r, hr, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
          have heq : n = m * r := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
          rw [heq]
          exact Nat.mul_pos (hys b (List.mem_cons_self ..) m hm)
            (ihz (fun c hc => hys c (List.mem_cons_of_mem _ hc)) r hr)
      exact haux xs (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    rw [dirProdList, List.map_cons, List.prod_cons,
      dirEval_mul χ t (hL a (List.mem_cons_self ..)) hxs_pos,
      ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]

lemma dirProdListR_torusEval {P : Finset ℕ} (θ : P → ℝ)
    (L : List (ℕ →₀ ℝ)) (hL : ∀ a ∈ L, ∀ n ∈ a.support, 1 ≤ n) :
    torusEvalR P θ (dirProdListR L) = (L.map (torusEvalR P θ)).prod := by
  induction L with
  | nil => simp [dirProdListR, torusEvalR_single, torusPhase_one]
  | cons a xs ih =>
    have hxs_pos : ∀ n ∈ (dirProdListR xs).support, 1 ≤ n := by
      have haux : ∀ ys : List (ℕ →₀ ℝ), (∀ b ∈ ys, ∀ n ∈ b.support, 1 ≤ n) →
          ∀ n ∈ (dirProdListR ys).support, 1 ≤ n := by
        intro ys hys
        induction ys with
        | nil =>
          intro n hn
          have : n = 1 := by simpa [dirProdListR] using hn
          omega
        | cons b zs ihz =>
          intro n hn
          unfold dirProdListR dirMulR at hn
          rw [Finsupp.sum] at hn
          obtain ⟨m, hm, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
          rw [Finsupp.sum] at hmem
          obtain ⟨r, hr, hsing⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
          have heq : n = m * r := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
          rw [heq]
          exact Nat.mul_pos (hys b (List.mem_cons_self ..) m hm)
            (ihz (fun c hc => hys c (List.mem_cons_of_mem _ hc)) r hr)
      exact haux xs (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    rw [dirProdListR, List.map_cons, List.prod_cons,
      torusEvalR_mul θ (hL a (List.mem_cons_self ..)) hxs_pos,
      ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]

lemma dirProdList_smooth {P : Finset ℕ} (L : List (ℕ →₀ ℂ)) (hL : ∀ a ∈ L, DirSmooth a P) :
    DirSmooth (dirProdList L) P := by
  induction L with
  | nil =>
    intro n hn
    have : n = 1 := by simpa [dirProdList] using hn
    subst this; simp
  | cons a xs ih =>
    exact dirSmooth_mul (hL a (List.mem_cons_self ..))
      (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)))

lemma dirProdListR_smooth {P : Finset ℕ} (L : List (ℕ →₀ ℝ)) (hL : ∀ a ∈ L, DirSmoothR a P) :
    DirSmoothR (dirProdListR L) P := by
  induction L with
  | nil =>
    intro n hn
    have : n = 1 := by simpa [dirProdListR] using hn
    subst this; simp
  | cons a xs ih =>
    exact dirSmoothR_mul (hL a (List.mem_cons_self ..))
      (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)))

lemma dirProdList_dom (L : List (ℕ →₀ ℂ)) (LR : List (ℕ →₀ ℝ))
    (h : List.Forall₂ DirDom L LR) : DirDom (dirProdList L) (dirProdListR LR) := by
  induction h with
  | nil =>
    intro n
    by_cases hn : n = 1
    · subst hn; simp [dirProdList, dirProdListR]
    · simp only [dirProdList, dirProdListR, Finsupp.single_eq_of_ne hn, norm_zero, le_refl]
  | cons hhead _ ih =>
    exact dirDom_mul hhead ih

lemma dirProdList_suppBound (L : List (ℕ →₀ ℂ)) (B : List ℝ)
    (h : List.Forall₂ DirSuppBound L B) :
    DirSuppBound (dirProdList L) B.prod := by
  induction h with
  | nil =>
    intro n hn
    have : n = 1 := by simpa [dirProdList] using hn
    subst this; simp
  | cons hhead _ ih =>
    rw [dirProdList, List.prod_cons]
    exact dirSuppBound_mul hhead ih

lemma dirDom_trans {a : ℕ →₀ ℂ} {b1 b2 : ℕ →₀ ℝ} (h1 : DirDom a b1) (h2 : ∀ n, b1 n ≤ b2 n) :
    DirDom a b2 := fun n => (h1 n).trans (h2 n)

lemma layerBPolyR_nonneg (η : ℝ) (Q : Finset ℕ) (n : ℕ) : 0 ≤ layerBPolyR η Q n := by
  unfold layerBPolyR
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [Finsupp.add_apply]
  refine add_nonneg ?_ ?_
  · by_cases h : p = n
    · subst h; simp only [Finsupp.single_eq_same]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
  · by_cases h : p ^ 2 = n
    · subst h; simp only [Finsupp.single_eq_same]; positivity
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]

lemma layerBPoly_smooth {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQP : Q ⊆ P) (η ε : ℝ) :
    DirSmooth (layerBPoly η ε Q) P := by
  refine dirSmooth_finset_sum Q _ fun p hp => dirSmooth_add ?_ ?_
  · intro n hn
    have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    have hpp := hP p (hQP hp)
    refine ⟨hpp.one_le, ?_⟩
    rw [hpp.primeFactors]
    exact Finset.singleton_subset_iff.mpr (hQP hp)
  · intro n hn
    have heq : n = p ^ 2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    have hpp := hP p (hQP hp)
    refine ⟨Nat.one_le_pow 2 p hpp.one_le, ?_⟩
    rw [Nat.primeFactors_pow p (by norm_num), hpp.primeFactors]
    exact Finset.singleton_subset_iff.mpr (hQP hp)

lemma layerBPolyR_smooth {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQP : Q ⊆ P) (η : ℝ) :
    DirSmoothR (layerBPolyR η Q) P := by
  refine dirSmoothR_finset_sum Q _ fun p hp => dirSmoothR_add ?_ ?_
  · intro n hn
    have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    have hpp := hP p (hQP hp)
    refine ⟨hpp.one_le, ?_⟩
    rw [hpp.primeFactors]
    exact Finset.singleton_subset_iff.mpr (hQP hp)
  · intro n hn
    have heq : n = p ^ 2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    have hpp := hP p (hQP hp)
    refine ⟨Nat.one_le_pow 2 p hpp.one_le, ?_⟩
    rw [Nat.primeFactors_pow p (by norm_num), hpp.primeFactors]
    exact Finset.singleton_subset_iff.mpr (hQP hp)

theorem tilted_l2_bridge {k η z : ℝ} (hk : 0 < k) (_hη : 0 < η) (_hη1 : η ≤ 1 / 4) (_hz : 2 ≤ z)
    {ε : ℝ} (hε : |ε| ≤ 1)
    (Qs : List (Finset ℕ)) (ns : List ℕ) (hlen : Qs.length = ns.length)
    (hpart_sub : ∀ Q ∈ Qs, Q ⊆ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime)
    (hpart_disj : Qs.Pairwise Disjoint)
    (hpart_cover : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ∃ Q ∈ Qs, p ∈ Q)
    (d : ℕ → ℂ) (m : ℕ) :
    let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    let E (θ : P → ℝ) : ℂ := ∏ p : P, Complex.exp
      (((k * primeAmp η p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
        ((k * (primeAmp η p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))
    let Ppoly : ℕ →₀ ℂ := dirProdList ((Qs.zip ns).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)))
    let Upoly : ℕ →₀ ℂ := ∑ p ∈ P, Finsupp.single p (d p)
    let Uabs (θ : P → ℝ) : ℂ := ∑ p : P, ((‖d p.1‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ))
    (∑ n ∈ Ppoly.support, ‖Ppoly n‖ ^ 2 ≤ ∫ θ in torusBox P, ‖E θ‖ ^ 2) ∧
    (∑ n ∈ (dirMul Ppoly (dirPow Upoly m)).support, ‖dirMul Ppoly (dirPow Upoly m) n‖ ^ 2 ≤
      ∫ θ in torusBox P, ‖E θ * (Uabs θ) ^ m‖ ^ 2) := by
  classical
  intro P E Ppoly Upoly Uabs
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let M0 : ℕ := ns.foldr max 0
  have hM0_ge : ∀ n ∈ ns, n ≤ M0 := by
    have haux : ∀ (ms : List ℕ) (n : ℕ), n ∈ ms → n ≤ ms.foldr max 0 := by
      intro ms
      induction ms with
      | nil => intro _ h; cases h
      | cons a xs ih =>
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact le_max_left _ _
        · exact (ih n hmem).trans (le_max_right _ _)
    exact haux ns
  let UpolyR : ℕ →₀ ℝ := ∑ p ∈ P, Finsupp.single p ‖d p‖
  have hU_dom : DirDom Upoly UpolyR := by
    refine dirDom_finset_sum P _ _ fun p _ n => ?_
    by_cases h : p = n
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), norm_zero]
  have hU_smoothR : DirSmoothR UpolyR P := by
    refine dirSmoothR_finset_sum P _ fun p hp n hn => ?_
    have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [heq]
    refine ⟨(hP_prime p hp).one_le, ?_⟩
    rw [(hP_prime p hp).primeFactors]
    exact Finset.singleton_subset_iff.mpr hp
  -- For any M ≥ M0, build E_M_poly := dirProdListR (Qs.map (taylorDirR k M (layerBPolyR η ·)))
  let EM (M : ℕ) : ℕ →₀ ℝ := dirProdListR (Qs.map (fun Q => taylorDirR k M (layerBPolyR η Q)))
  have hEM_smooth (M : ℕ) : DirSmoothR (EM M) P := by
    refine dirProdListR_smooth _ fun a ha => ?_
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp ha
    refine dirSmoothR_finset_sum _ _ fun j _ => dirSmoothR_smul _ (dirSmoothR_pow ?_ j)
    exact layerBPolyR_smooth hP_prime (hpart_sub Q hQ) η
  have hP_dom_EM (M : ℕ) (hM : M0 ≤ M) : DirDom Ppoly (EM M) := by
    refine dirProdList_dom _ _ ?_
    have haux : ∀ (qs : List (Finset ℕ)) (ms : List ℕ), qs.length = ms.length →
        (∀ n ∈ ms, n ≤ M) →
        List.Forall₂ DirDom ((qs.zip ms).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)))
          (qs.map (fun Q => taylorDirR k M (layerBPolyR η Q))) := by
      intro qs
      induction qs with
      | nil => intro ms hm _; cases ms with | nil => exact List.Forall₂.nil | cons _ _ => simp at hm
      | cons Q qs ih =>
        intro ms hm hms
        cases ms with
        | nil => simp at hm
        | cons n ms =>
          simp only [List.zip_cons_cons, List.map_cons]
          refine List.Forall₂.cons ?_ (ih ms (by simpa using hm) (fun x hx => hms x (List.mem_cons_of_mem _ hx)))
          exact dirDom_trans (dirDom_taylorDir hk.le n (dirDom_layerBPoly hε Q))
            (taylorDirR_mono hk.le (hms n (List.mem_cons_self ..)) (layerBPolyR_nonneg η Q))
    exact haux Qs ns hlen fun n hn => (hM0_ge n hn).trans hM
  -- Compute torusEvalR P θ (EM M) and its limit as M → ∞
  let W (Q : Finset ℕ) (θ : P → ℝ) : ℂ :=
    ∑ p ∈ Q, (((k * primeAmp η p : ℝ) : ℂ) * torusPhase P p θ +
      ((k * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ) * (torusPhase P p θ) ^ 2)
  have hlayer_eval (Q : Finset ℕ) (hQ : Q ⊆ P) (M : ℕ) (θ : P → ℝ) :
      torusEvalR P θ (taylorDirR k M (layerBPolyR η Q)) =
        ∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ) := by
    unfold taylorDirR
    rw [torusEvalR_finset_sum]
    have hB_pos : ∀ n ∈ (layerBPolyR η Q).support, 1 ≤ n := fun n hn =>
      (layerBPolyR_smooth hP_prime hQ η n hn).1
    have hB_eval : ((k : ℝ) : ℂ) * torusEvalR P θ (layerBPolyR η Q) = W Q θ := by
      unfold layerBPolyR W
      rw [torusEvalR_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [torusEvalR_add, torusEvalR_single, torusEvalR_single,
        torusPhase_pow P (hP_prime p (hQ hp)).one_le 2]
      push_cast; ring
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [torusEvalR_smul, torusEvalR_pow θ hB_pos j, ← hB_eval, mul_pow]
    push_cast
    ring
  have hEM_eval (M : ℕ) (θ : P → ℝ) :
      torusEvalR P θ (EM M) =
        (Qs.map (fun Q => ∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ))).prod := by
    dsimp [EM]
    rw [dirProdListR_torusEval θ]
    · rw [List.map_map]
      congr 1
      refine List.map_congr_left fun Q hQ => ?_
      exact hlayer_eval Q (hpart_sub Q hQ) M θ
    · intro a ha
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp ha
      intro n hn
      exact (dirSmoothR_finset_sum _ _ (fun j _ => dirSmoothR_smul _
        (dirSmoothR_pow (layerBPolyR_smooth hP_prime (hpart_sub Q hQ) η) j)) n hn).1
  have hE_eq_prod (θ : P → ℝ) :
      (Qs.map (fun Q => Complex.exp (W Q θ))).prod = E θ := by
    have hlist_exp : ∀ (qs : List (Finset ℕ)),
        (qs.map (fun Q => Complex.exp (W Q θ))).prod = Complex.exp (qs.map (fun Q => W Q θ)).sum := by
      intro qs
      induction qs with
      | nil => simp
      | cons Q qs ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, ← Complex.exp_add]
    rw [hlist_exp]
    have hsum_part : (Qs.map (fun Q => W Q θ)).sum =
        ∑ p : P, (((k * primeAmp η p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          ((k * (primeAmp η p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ))) := by
      let f (p : ℕ) : ℂ := ((k * primeAmp η p : ℝ) : ℂ) * torusPhase P p θ +
        ((k * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ) * (torusPhase P p θ) ^ 2
      have hbi : (Qs.map (fun Q => ∑ p ∈ Q, f p)).sum = ∑ p ∈ P, f p := by
        have hfold : ∀ (qs : List (Finset ℕ)), qs.Pairwise Disjoint →
            (qs.map (fun Q => ∑ p ∈ Q, f p)).sum = ∑ p ∈ qs.foldr (· ∪ ·) ∅, f p := by
          intro qs hpw
          induction qs with
          | nil => simp
          | cons Q qs ih =>
            obtain ⟨hQdisj, hpw'⟩ := List.pairwise_cons.mp hpw
            rw [List.map_cons, List.sum_cons, List.foldr_cons, ih hpw', ← Finset.sum_union]
            rw [Finset.disjoint_left]
            intro p hpQ hpU
            have hmem_fold : ∀ (ys : List (Finset ℕ)), p ∈ ys.foldr (· ∪ ·) ∅ → ∃ R ∈ ys, p ∈ R := by
              intro ys
              induction ys with
              | nil => simp
              | cons R ys ihy =>
                intro h
                rcases Finset.mem_union.mp h with hR | hy
                · exact ⟨R, List.mem_cons_self .., hR⟩
                · obtain ⟨S, hS, hpS⟩ := ihy hy
                  exact ⟨S, List.mem_cons_of_mem _ hS, hpS⟩
            obtain ⟨R, hR, hpR⟩ := hmem_fold qs hpU
            exact Finset.disjoint_left.mp (hQdisj R hR) hpQ hpR
        rw [hfold Qs hpart_disj]
        congr 1
        ext p
        constructor
        · intro hp
          have hmem_fold : ∀ (ys : List (Finset ℕ)), p ∈ ys.foldr (· ∪ ·) ∅ → ∃ R ∈ ys, p ∈ R := by
            intro ys
            induction ys with
            | nil => simp
            | cons R ys ihy =>
              intro h
              rcases Finset.mem_union.mp h with hR | hy
              · exact ⟨R, List.mem_cons_self .., hR⟩
              · obtain ⟨S, hS, hpS⟩ := ihy hy
                exact ⟨S, List.mem_cons_of_mem _ hS, hpS⟩
          obtain ⟨Q, hQ, hpQ⟩ := hmem_fold Qs hp
          exact hpart_sub Q hQ hpQ
        · intro hp
          obtain ⟨Q, hQ, hpQ⟩ := hpart_cover p hp
          have hmem_of : ∀ (ys : List (Finset ℕ)), Q ∈ ys → p ∈ Q → p ∈ ys.foldr (· ∪ ·) ∅ := by
            intro ys
            induction ys with
            | nil => intro h; cases h
            | cons R ys ihy =>
              intro h hpQ'
              rcases List.mem_cons.mp h with rfl | hmem
              · exact Finset.mem_union_left _ hpQ'
              · exact Finset.mem_union_right _ (ihy hmem hpQ')
          exact hmem_of Qs hQ hpQ
      change (Qs.map (fun Q => ∑ p ∈ Q, f p)).sum = _
      rw [hbi, ← P.sum_coe_sort f]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [f]
      rw [torusPhase_prime hP_prime p θ, ← Complex.exp_nat_mul]
      congr 2; congr 1; push_cast; ring
    rw [hsum_part, Complex.exp_sum]
  have hU_eval (θ : P → ℝ) : torusEvalR P θ UpolyR = Uabs θ := by
    dsimp [UpolyR, Uabs]
    rw [torusEvalR_finset_sum, ← P.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [torusEvalR_single, torusPhase_prime hP_prime p θ]
  -- Dominated convergence as M → ∞ on the compact torusBox P
  have hlim_int : ∀ (G : (P → ℝ) → ℂ) (hG_cont : Continuous G),
      Filter.Tendsto (fun M : ℕ => ∫ θ in torusBox P, ‖torusEvalR P θ (EM M) * G θ‖ ^ 2)
        Filter.atTop (𝓝 (∫ θ in torusBox P, ‖E θ * G θ‖ ^ 2)) := by
    intro G hG_cont
    have hcpt : IsCompact (torusBox P) := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hW_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ Q ∈ Qs, ∀ θ : P → ℝ, ‖W Q θ‖ ≤ B := by
      let B : ℝ := ∑ p ∈ P, (k * primeAmp η p + k * (primeAmp η p) ^ 2 / 2)
      refine ⟨B, Finset.sum_nonneg fun p _ => by
        have : 0 ≤ primeAmp η p := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity, fun Q hQ θ => ?_⟩
      refine (norm_sum_le Q _).trans ?_
      have hterm : ∀ p ∈ Q, ‖(((k * primeAmp η p : ℝ) : ℂ) * torusPhase P p θ +
          ((k * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ) * (torusPhase P p θ) ^ 2)‖ ≤
          k * primeAmp η p + k * (primeAmp η p) ^ 2 / 2 := fun p hp => by
        have hph : ‖torusPhase P p θ‖ = 1 := by
          unfold torusPhase
          rw [norm_prod]
          refine Finset.prod_eq_one fun r _ => ?_
          rw [Complex.norm_exp]
          simp [Complex.mul_re]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hnn : 0 ≤ k * primeAmp η p := mul_nonneg hk.le (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          rw [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        · have hnn : 0 ≤ k * (primeAmp η p) ^ 2 / 2 := by
            have : 0 ≤ primeAmp η p := Real.rpow_nonneg (Nat.cast_nonneg p) _
            positivity
          rw [norm_mul, norm_pow, hph, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (hpart_sub Q hQ) fun p _ _ => by
          have : 0 ≤ primeAmp η p := Real.rpow_nonneg (Nat.cast_nonneg _) _
          positivity)
    obtain ⟨B, hB0, hBW⟩ := hW_bound
    obtain ⟨CG, hCG⟩ := hcpt.exists_bound_of_continuousOn hG_cont.continuousOn
    let boundVal : ℝ := ((Real.exp B) ^ Qs.length * max 0 CG) ^ 2
    have hbox_meas : MeasurableSet (torusBox P) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => boundVal) ?_
      (integrableOn_const hcpt.measure_ne_top) ?_ ?_
    · intro M
      have hcont : Continuous (fun θ : P → ℝ => ‖torusEvalR P θ (EM M) * G θ‖ ^ 2) := by
        have hc1 : Continuous (fun θ : P → ℝ => torusEvalR P θ (EM M)) := by
          unfold torusEvalR
          exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_torusPhase P n)
        exact (hc1.mul hG_cont).norm.pow 2
      exact hcont.aestronglyMeasurable
    · intro M
      filter_upwards [ae_restrict_mem hbox_meas] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul]
      apply pow_le_pow_left₀ (by positivity) _ 2
      have hG_le : ‖G θ‖ ≤ max 0 CG := (hCG θ hθ).trans (le_max_right _ _)
      have hEM_le : ‖torusEvalR P θ (EM M)‖ ≤ (Real.exp B) ^ Qs.length := by
        rw [hEM_eval M θ]
        have hfac : ∀ Q ∈ Qs, ‖∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ)‖ ≤ Real.exp B := by
          intro Q hQ
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j ∈ Finset.range (M + 1), ‖(W Q θ) ^ j / (j.factorial : ℂ)‖
              ≤ ∑ j ∈ Finset.range (M + 1), B ^ j / (j.factorial : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_div, norm_pow, Complex.norm_natCast]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBW Q hQ θ) j) (by positivity)
            _ ≤ Real.exp B := Real.sum_le_exp_of_nonneg hB0 (M + 1)
        have haux : ∀ (ys : List (Finset ℕ)), (∀ Q ∈ ys, ‖∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ)‖ ≤ Real.exp B) →
            ‖(ys.map (fun Q => ∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ))).prod‖ ≤ (Real.exp B) ^ ys.length := by
          intro ys hys
          induction ys with
          | nil => simp
          | cons Q ys ihy =>
            rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
            exact mul_le_mul (hys Q (List.mem_cons_self ..))
              (ihy fun R hR => hys R (List.mem_cons_of_mem _ hR))
              (norm_nonneg _) (Real.exp_pos B).le
        exact haux Qs hfac
      exact mul_le_mul hEM_le hG_le (norm_nonneg _) (by positivity)
    · filter_upwards with θ
      have hprod_lim : Filter.Tendsto (fun M : ℕ => torusEvalR P θ (EM M)) Filter.atTop (𝓝 (E θ)) := by
        rw [← hE_eq_prod θ]
        simp_rw [hEM_eval _ θ]
        have haux : ∀ (ys : List (Finset ℕ)),
            Filter.Tendsto (fun M : ℕ => (ys.map (fun Q => ∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ))).prod)
              Filter.atTop (𝓝 (ys.map (fun Q => Complex.exp (W Q θ))).prod) := by
          intro ys
          induction ys with
          | nil => simp
          | cons Q ys ihy =>
            simp only [List.map_cons, List.prod_cons]
            have h1 : Filter.Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (M + 1), (W Q θ) ^ j / (j.factorial : ℂ))
                Filter.atTop (𝓝 (Complex.exp (W Q θ))) := by
              rw [Complex.exp_eq_exp_ℂ]
              have hhas := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (W Q θ)
              have ht := hhas.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
              refine ht.congr fun M => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [div_eq_inv_mul]
            exact h1.mul ihy
        exact haux Qs
      exact ((hprod_lim.mul tendsto_const_nhds).norm).pow 2
  constructor
  · have hstep (M : ℕ) (hM : M0 ≤ M) :
        ∑ n ∈ Ppoly.support, ‖Ppoly n‖ ^ 2 ≤ ∫ θ in torusBox P, ‖torusEvalR P θ (EM M)‖ ^ 2 := by
      refine (dirDom_l2_le (hP_dom_EM M hM)).trans ?_
      have hp := parseval_finite (P := P) (EM M).support (hEM_smooth M) (fun n => ((EM M n : ℝ) : ℂ))
      have hsum_eq : ∑ n ∈ (EM M).support, ‖((EM M n : ℝ) : ℂ)‖ ^ 2 = ∑ n ∈ (EM M).support, (EM M n) ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => by simp [Complex.norm_real]
      rw [← hsum_eq, ← hp]
      rfl
    have hlim := hlim_int (fun _ => (1 : ℂ)) continuous_const
    simp only [mul_one] at hlim
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨M0, hstep⟩)
  · have hstep (M : ℕ) (hM : M0 ≤ M) :
        ∑ n ∈ (dirMul Ppoly (dirPow Upoly m)).support, ‖dirMul Ppoly (dirPow Upoly m) n‖ ^ 2 ≤
          ∫ θ in torusBox P, ‖torusEvalR P θ (EM M) * (Uabs θ) ^ m‖ ^ 2 := by
      have hdom : DirDom (dirMul Ppoly (dirPow Upoly m)) (dirMulR (EM M) (dirPowR UpolyR m)) :=
        dirDom_mul (hP_dom_EM M hM) (dirDom_pow hU_dom m)
      refine (dirDom_l2_le hdom).trans ?_
      have hsm : DirSmoothR (dirMulR (EM M) (dirPowR UpolyR m)) P :=
        dirSmoothR_mul (hEM_smooth M) (dirSmoothR_pow hU_smoothR m)
      have hp := parseval_finite (P := P) (dirMulR (EM M) (dirPowR UpolyR m)).support hsm
        (fun n => ((dirMulR (EM M) (dirPowR UpolyR m) n : ℝ) : ℂ))
      have hsum_eq : ∑ n ∈ (dirMulR (EM M) (dirPowR UpolyR m)).support,
          ‖((dirMulR (EM M) (dirPowR UpolyR m) n : ℝ) : ℂ)‖ ^ 2 =
          ∑ n ∈ (dirMulR (EM M) (dirPowR UpolyR m)).support, (dirMulR (EM M) (dirPowR UpolyR m) n) ^ 2 :=
        Finset.sum_congr rfl fun n _ => by simp [Complex.norm_real]
      rw [← hsum_eq, ← hp]
      refine le_of_eq (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun θ _ => ?_)
      change ‖torusEvalR P θ (dirMulR (EM M) (dirPowR UpolyR m))‖ ^ 2 = _
      rw [torusEvalR_mul θ (fun n hn => (hEM_smooth M n hn).1)
        (fun n hn => (dirSmoothR_pow hU_smoothR m n hn).1),
        torusEvalR_pow θ (fun n hn => (hU_smoothR n hn).1) m, hU_eval θ]
    have hU_cont : Continuous (fun θ : P → ℝ => (Uabs θ) ^ m) := by
      have hc : Continuous Uabs := by
        unfold Uabs
        exact continuous_finsetSum Finset.univ fun p _ =>
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p))))
      exact hc.pow m
    have hlim := hlim_int (fun θ => (Uabs θ) ^ m) hU_cont
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨M0, hstep⟩)

/-! ### Section 3: Halving-tree layers, pointwise cap, and weighted tail bound -/

noncomputable def lineS (η t : ℝ) : ℂ :=
  ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I

noncomputable def YVal {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q)
    (η t : ℝ) : ℝ :=
  if flag then
    Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) /
      DirichletCharacter.LFunction χ (lineS η t)‖
  else
    Real.log ‖(DirichletCharacter.LFunction χ (lineS η t))⁻¹‖

lemma LFunction_lineS_ne_zero
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (t : ℝ) :
    DirichletCharacter.LFunction χ (lineS η t) ≠ 0 := by
  intro hz
  have hre : (lineS η t).re = 1 / 2 + η := by simp [lineS]
  have h := hGRH q χ (lineS η t) (by linarith) (by linarith) hz
  linarith

lemma LFunction_two_lineS_ne_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) ≠ 0 := by
  have hre : (2 * lineS η t).re = 1 + 2 * η := by
    simp [lineS]; ring
  have hne1 : 2 * lineS η t ≠ 1 := by
    intro h1
    have := congrArg Complex.re h1
    rw [hre, Complex.one_re] at this
    linarith
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ ^ 2) (Or.inr hne1) (by linarith)

lemma continuous_YVal
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    Continuous (fun t : ℝ => YVal flag χ η t) := by
  have hline : Continuous (fun t : ℝ => lineS η t) := by unfold lineS; fun_prop
  have hne1 : ∀ t : ℝ, lineS η t ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp [lineS] at this; linarith
  have hL1 : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ (lineS η t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (DirichletCharacter.differentiableAt_LFunction χ (lineS η t) (Or.inl (hne1 t))).continuousAt.comp
      hline.continuousAt
  have hL1_ne : ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0 :=
    LFunction_lineS_ne_zero hGRH χ hη hη1
  have hne2 : ∀ t : ℝ, 2 * lineS η t ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp [lineS] at this; linarith
  have hL2 : Continuous (fun t : ℝ => DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h2l : Continuous (fun s : ℝ => (2 : ℂ) * lineS η s) := continuous_const.mul hline
    have hdiff : ContinuousAt (DirichletCharacter.LFunction (χ ^ 2)) (2 * lineS η t) :=
      (DirichletCharacter.differentiableAt_LFunction (χ ^ 2) (2 * lineS η t) (Or.inl (hne2 t))).continuousAt
    exact hdiff.comp (f := fun s : ℝ => (2 : ℂ) * lineS η s) h2l.continuousAt
  have hL2_ne : ∀ t : ℝ, DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) ≠ 0 :=
    LFunction_two_lineS_ne_zero χ hη
  cases flag
  · simp only [YVal, Bool.false_eq_true, ite_false]
    exact (hL1.inv₀ hL1_ne).norm.log fun t => norm_ne_zero_iff.mpr (inv_ne_zero (hL1_ne t))
  · simp only [YVal, ite_true]
    have hq : Continuous (fun t : ℝ =>
        DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) / DirichletCharacter.LFunction χ (lineS η t)) :=
      hL2.div hL1 hL1_ne
    have hnorm : Continuous (fun t : ℝ =>
        ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) / DirichletCharacter.LFunction χ (lineS η t)‖) :=
      continuous_norm.comp hq
    exact hnorm.log fun t => norm_ne_zero_iff.mpr (div_ne_zero (hL2_ne t) (hL1_ne t))

lemma YVal_eq_neg_log_add
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) (t : ℝ) :
    YVal flag χ η t =
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ +
        if flag then Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ else 0 := by
  have h1 := norm_ne_zero_iff.mpr (LFunction_lineS_ne_zero hGRH χ hη hη1 t)
  have h2 := norm_ne_zero_iff.mpr (LFunction_two_lineS_ne_zero χ hη t)
  cases flag
  · simp only [YVal, Bool.false_eq_true, ite_false, add_zero, norm_inv, Real.log_inv]
  · simp only [YVal, ite_true, norm_div, Real.log_div h2 h1]
    ring

lemma exp_r_YVal_eq
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q) {r η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) (t : ℝ) :
    Real.exp (r * YVal flag χ η t) =
      if flag then
        ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t) /
          DirichletCharacter.LFunction χ (lineS η t)‖ ^ r
      else
        ‖(DirichletCharacter.LFunction χ (lineS η t))⁻¹‖ ^ r := by
  have h1 := norm_pos_iff.mpr (LFunction_lineS_ne_zero hGRH χ hη hη1 t)
  have h2 := norm_pos_iff.mpr (LFunction_two_lineS_ne_zero χ hη t)
  cases flag
  · simp only [YVal, Bool.false_eq_true, ite_false]
    rw [Real.rpow_def_of_pos (by rw [norm_inv]; exact inv_pos.mpr h1), mul_comm]
  · simp only [YVal, ite_true]
    rw [Real.rpow_def_of_pos (by rw [norm_div]; exact div_pos h2 h1), mul_comm]

/-! ### Layer scales, prime partitions, and short-prime polynomials `P_i` -/

noncomputable def LLayer (D : ℝ) (i : ℕ) : ℝ :=
  2 * D / (2 : ℝ) ^ i

noncomputable def zLayer (D : ℝ) (i : ℕ) : ℝ :=
  Real.exp (D / (LLayer D i) ^ 4)

noncomputable def PLayer (D : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊zLayer D i⌋₊).filter Nat.Prime

noncomputable def QLayer (D : ℝ) (j : ℕ) : Finset ℕ :=
  if j = 0 then PLayer D 0
  else (Finset.Ioc ⌊zLayer D (j - 1)⌋₊ ⌊zLayer D j⌋₊).filter Nat.Prime

noncomputable def degLayer (D : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (10 * LLayer D j)

noncomputable def BPoly (D η ε : ℝ) (j : ℕ) : ℕ →₀ ℂ :=
  layerBPoly η ε (QLayer D j)

noncomputable def BPolyLin (D η : ℝ) (j : ℕ) : ℕ →₀ ℂ :=
  ∑ p ∈ QLayer D j, Finsupp.single p (-(primeAmp η p : ℂ))

noncomputable def PPoly (D η ε k : ℝ) (i : ℕ) : ℕ →₀ ℂ :=
  dirProdList ((List.range (i + 1)).map (fun j => taylorDir k (degLayer D j) (BPoly D η ε j)))

noncomputable def SVal {q : ℕ} (D η ε : ℝ) (i : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (i + 1), dirEval q χ t (BPoly D η ε j)

noncomputable def RVal {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  YVal flag χ η t - (SVal D η (if flag then 1 else -1) i χ t).re

lemma LLayer_le_two_D {D : ℝ} (hD : 0 ≤ D) (i : ℕ) : LLayer D i ≤ 2 * D := by
  unfold LLayer
  exact div_le_self (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

lemma LLayer_pos {D : ℝ} (hD : 0 < D) (i : ℕ) : 0 < LLayer D i := by
  unfold LLayer; positivity

lemma LLayer_succ (D : ℝ) (i : ℕ) : LLayer D (i + 1) = LLayer D i / 2 := by
  unfold LLayer
  rw [pow_succ]
  ring

lemma LLayer_antitone {D : ℝ} (hD : 0 < D) {j i : ℕ} (hji : j ≤ i) :
    LLayer D i ≤ LLayer D j := by
  unfold LLayer
  exact div_le_div_of_nonneg_left (by linarith) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hji)

lemma LLayer_ratio {D : ℝ} (hD : 0 < D) {j i : ℕ} (hji : j ≤ i) :
    LLayer D j = (2 : ℝ) ^ (i - j) * LLayer D i := by
  unfold LLayer
  have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - j) * (2 : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hji]
  rw [hpow]
  have h1 : (2 : ℝ) ^ (i - j) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h1, h2]

lemma zLayer_ge_one {D : ℝ} (hD : 0 < D) (i : ℕ) : 1 ≤ zLayer D i :=
  Real.one_le_exp (div_nonneg hD.le (pow_nonneg (LLayer_pos hD i).le 4))

lemma zLayer_mono {D : ℝ} (hD : 0 < D) {j i : ℕ} (hji : j ≤ i) :
    zLayer D j ≤ zLayer D i := by
  unfold zLayer
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left hD.le (pow_pos (LLayer_pos hD i) 4)
    (pow_le_pow_left₀ (LLayer_pos hD i).le (LLayer_antitone hD hji) 4)

lemma zLayer_zero_lt_two {D : ℝ} (hD : 10 ≤ D) : zLayer D 0 < 2 := by
  unfold zLayer LLayer
  simp only [pow_zero, div_one]
  have hsmall : D / (2 * D) ^ 4 < Real.log 2 := by
    have hD0 : 0 < D := by linarith
    have h1 : D / (2 * D) ^ 4 ≤ 1 / 16000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hD3 : (1000 : ℝ) ≤ D ^ 3 := by nlinarith [sq_nonneg D]
      nlinarith [show (2 * D) ^ 4 = 16 * D * D ^ 3 by ring]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  calc Real.exp (D / (2 * D) ^ 4) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hsmall
    _ = 2 := Real.exp_log (by norm_num)

lemma QLayer_zero_empty {D : ℝ} (hD : 10 ≤ D) : QLayer D 0 = ∅ := by
  unfold QLayer PLayer
  simp only [ite_true]
  have hfl : ⌊zLayer D 0⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos _).le).mpr (zLayer_zero_lt_two hD)
  have hempty : Finset.Icc 2 ⌊zLayer D 0⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hempty]

lemma QLayer_subset_PLayer {D : ℝ} (hD : 10 ≤ D) {j i : ℕ} (hji : j ≤ i) :
    QLayer D j ⊆ PLayer D i := by
  intro p hp
  unfold QLayer at hp
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl] at hp
    have h0 := QLayer_zero_empty hD
    unfold QLayer at h0
    simp only [ite_true] at h0
    rw [h0] at hp
    exact absurd hp (Finset.notMem_empty p)
  · rw [ite_eq_right hj0] at hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hle : ⌊zLayer D j⌋₊ ≤ ⌊zLayer D i⌋₊ := Nat.floor_mono (zLayer_mono (by linarith) hji)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2.trans hle⟩, hpr⟩

lemma QLayer_pairwise_disjoint {D : ℝ} (hD : 10 ≤ D) (i : ℕ) :
    ((List.range (i + 1)).map (QLayer D)).Pairwise Disjoint := by
  have haux : ∀ n : ℕ, ((List.range n).map (QLayer D)).Pairwise Disjoint := by
    intro n
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} _ _ hab => ?_
    rw [Finset.disjoint_left]
    intro p ha hb
    by_cases ha0 : a = 0
    · subst ha0; rw [QLayer_zero_empty hD] at ha; exact Finset.notMem_empty p ha
    · have hb0 : b ≠ 0 := by omega
      unfold QLayer at ha hb
      rw [ite_eq_right ha0] at ha
      rw [ite_eq_right hb0] at hb
      have hpa : p ≤ ⌊zLayer D a⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2
      have hpb : ⌊zLayer D (b - 1)⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
      have hmono : ⌊zLayer D a⌋₊ ≤ ⌊zLayer D (b - 1)⌋₊ :=
        Nat.floor_mono (zLayer_mono (by linarith) (by omega))
      omega
  exact haux (i + 1)

lemma QLayer_cover_PLayer {D : ℝ} (hD : 10 ≤ D) (i : ℕ) :
    ∀ p ∈ PLayer D i, ∃ Q ∈ (List.range (i + 1)).map (QLayer D), p ∈ Q := by
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_le : p ≤ ⌊zLayer D i⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hex : ∃ j, p ≤ ⌊zLayer D j⌋₊ := ⟨i, hp_le⟩
  classical
  let j0 := Nat.find hex
  have hj0_le : j0 ≤ i := Nat.find_min' hex hp_le
  have hj0_spec : p ≤ ⌊zLayer D j0⌋₊ := Nat.find_spec hex
  have hj0_ne : j0 ≠ 0 := by
    intro h0
    rw [h0] at hj0_spec
    have hfl : ⌊zLayer D 0⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos _).le).mpr (zLayer_zero_lt_two hD)
    have := hpr.two_le
    omega
  have hj0_prev : ⌊zLayer D (j0 - 1)⌋₊ < p := by
    have hnot := Nat.find_min hex (show j0 - 1 < j0 by omega)
    omega
  refine ⟨QLayer D j0, List.mem_map.mpr ⟨j0, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  unfold QLayer
  rw [ite_eq_right hj0_ne]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj0_prev, hj0_spec⟩, hpr⟩

lemma QLayer_biUnion_eq_PLayer {D : ℝ} (hD : 10 ≤ D) (i : ℕ) :
    (Finset.range (i + 1)).biUnion (QLayer D) = PLayer D i := by
  ext p
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp
  · intro hp
    obtain ⟨Q, hQ, hpQ⟩ := QLayer_cover_PLayer hD i p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ
    exact ⟨j, Finset.mem_range.mpr (List.mem_range.mp hj), hpQ⟩

lemma PPoly_smooth {D η ε k : ℝ} (hD : 10 ≤ D) (i : ℕ) :
    DirSmooth (PPoly D η ε k i) (PLayer D i) := by
  have hP_prime : ∀ p ∈ PLayer D i, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  refine dirProdList_smooth _ fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  refine dirSmooth_finset_sum _ _ fun m _ => dirSmooth_smul _ (dirSmooth_pow ?_ m)
  exact layerBPoly_smooth hP_prime (QLayer_subset_PLayer hD hji) η ε

lemma PPoly_suppBound {D η ε k : ℝ} (hD : 10 ≤ D) {i : ℕ} (hLi : 10 ≤ LLayer D i) :
    DirSuppBound (PPoly D η ε k i) (Real.exp (26 * D / (LLayer D i) ^ 3)) := by
  have hD0 : 0 < D := by linarith
  have hfac : ∀ j ∈ List.range (i + 1),
      DirSuppBound (taylorDir k (degLayer D j) (BPoly D η ε j))
        (Real.exp (22 * D / (LLayer D j) ^ 3)) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have hLj : 10 ≤ LLayer D j := hLi.trans (LLayer_antitone hD0 hji)
    have hLj0 : 0 < LLayer D j := by linarith
    have hB_bound : DirSuppBound (BPoly D η ε j) ((zLayer D j) ^ 2) := by
      refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp => dirSuppBound_add ?_ ?_
      · intro n hn
        have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
        rw [heq]
        have hp_mem := QLayer_subset_PLayer hD le_rfl hp
        have hpp := (Finset.mem_filter.mp hp_mem).2
        have hpz : (p : ℝ) ≤ zLayer D j :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        have hz1 : 1 ≤ zLayer D j := zLayer_ge_one hD0 j
        refine ⟨hpp.one_le, hpz.trans (by nlinarith)⟩
      · intro n hn
        have heq : n = p ^ 2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
        rw [heq]
        have hp_mem := QLayer_subset_PLayer hD le_rfl hp
        have hpp := (Finset.mem_filter.mp hp_mem).2
        have hpz : (p : ℝ) ≤ zLayer D j :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        refine ⟨Nat.one_le_pow 2 p hpp.one_le, ?_⟩
        push_cast
        exact pow_le_pow_left₀ (Nat.cast_nonneg p) hpz 2
    have hz1 : 1 ≤ (zLayer D j) ^ 2 := one_le_pow₀ (zLayer_ge_one hD0 j)
    refine dirSuppBound_finset_sum (Finset.range (degLayer D j + 1)) _ fun m hm => ?_
    refine dirSuppBound_smul _ fun n hn => ?_
    have ⟨hn1, hnM⟩ := dirSuppBound_pow hz1 hB_bound m n hn
    refine ⟨hn1, hnM.trans ?_⟩
    have hm_le : m ≤ degLayer D j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hdeg_le : (degLayer D j : ℝ) ≤ 11 * LLayer D j := by
      have hceil : (degLayer D j : ℝ) < 10 * LLayer D j + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow_le : ((zLayer D j) ^ 2) ^ m ≤ ((zLayer D j) ^ 2) ^ (degLayer D j) :=
      pow_le_pow_right₀ hz1 hm_le
    refine hpow_le.trans ?_
    unfold zLayer
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : ((degLayer D j : ℕ) : ℝ) * (2 * (D / (LLayer D j) ^ 4)) ≤
        (11 * LLayer D j) * (2 * (D / (LLayer D j) ^ 4)) :=
      mul_le_mul_of_nonneg_right hdeg_le (by positivity)
    refine h1.trans_eq ?_
    field_simp [hLj0.ne']
    ring
  have hprod_bound := dirProdList_suppBound
    ((List.range (i + 1)).map (fun j => taylorDir k (degLayer D j) (BPoly D η ε j)))
    ((List.range (i + 1)).map (fun j => Real.exp (22 * D / (LLayer D j) ^ 3)))
    (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact hfac)
  intro n hn
  have ⟨hn1, hnM⟩ := hprod_bound n hn
  refine ⟨hn1, hnM.trans ?_⟩
  have hlist_exp : ((List.range (i + 1)).map (fun j => Real.exp (22 * D / (LLayer D j) ^ 3))).prod =
      Real.exp (∑ j ∈ Finset.range (i + 1), (22 * D / (LLayer D j) ^ 3)) := by
    have haux : ∀ m : ℕ, ((List.range m).map (fun j => Real.exp (22 * D / (LLayer D j) ^ 3))).prod =
        Real.exp (∑ j ∈ Finset.range m, (22 * D / (LLayer D j) ^ 3)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, Finset.sum_range_succ, Real.exp_add]
    exact haux (i + 1)
  rw [hlist_exp]
  apply Real.exp_le_exp.mpr
  have hsum_eq : ∑ j ∈ Finset.range (i + 1), (22 * D / (LLayer D j) ^ 3) =
      (22 * D / (LLayer D i) ^ 3) * ∑ j ∈ Finset.range (i + 1), ((1 / 8 : ℝ) ^ (i - j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [LLayer_ratio hD0 hji, mul_pow]
    have h23 : ((2 : ℝ) ^ (i - j)) ^ 3 = (8 : ℝ) ^ (i - j) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h23, one_div_pow]
    ring
  rw [hsum_eq]
  have hgeo : ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) ≤ 8 / 7 := by
    have hrev : ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) =
        ∑ m ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ m := by
      simpa using Finset.sum_range_reflect (fun m => (1 / 8 : ℝ) ^ m) (i + 1)
    rw [hrev]
    have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).sum_le_tsum (Finset.range (i + 1)) (fun _ _ => by positivity)
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), show (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 by norm_num] at H
  have h1 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 22 * D / (LLayer D i) ^ 3)
  have h2 : 22 * D / (LLayer D i) ^ 3 * (8 / 7) ≤ 26 * D / (LLayer D i) ^ 3 := by
    have hnn : 0 ≤ D / (LLayer D i) ^ 3 := by positivity
    have hl : 22 * D / (LLayer D i) ^ 3 * (8 / 7) = (176 / 7 : ℝ) * (D / (LLayer D i) ^ 3) := by ring
    have hr : 26 * D / (LLayer D i) ^ 3 = (26 : ℝ) * (D / (LLayer D i) ^ 3) := by ring
    rw [hl, hr]
    nlinarith
  exact h1.trans h2

lemma PPoly_l2_le {D η ε k C1H C2H : ℝ} (hD : 10 ≤ D) (hk : 0 < k) (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (hε : |ε| ≤ 1) (hC1H : 0 < C1H) (hC2H : 0 < C2H) (i : ℕ)
    (hHTH : ∀ z : ℝ, 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θ : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        (((k * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          ((k * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))
      let Mz : ℝ := ∫ θ in torusBox P, ‖E θ‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ (k ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θ : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ))
        (∫ θ in torusBox P, ‖E θ * (U θ) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    let Mbound : ℝ := max 1 C1H * η ^ (-(k ^ 2))
    (∑ n ∈ (PPoly D η ε k i).support, ‖PPoly D η ε k i n‖ ^ 2 ≤ Mbound) ∧
    (∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
      let Upoly : ℕ →₀ ℂ := ∑ p ∈ PLayer D i, Finsupp.single p (d p)
      ∑ n ∈ (dirMul (PPoly D η ε k i) (dirPow Upoly m)).support,
        ‖dirMul (PPoly D η ε k i) (dirPow Upoly m) n‖ ^ 2 ≤
        Mbound * (C2H * ((m : ℝ) * (∑ p ∈ PLayer D i, ‖d p‖ ^ 2) +
          (∑ p ∈ PLayer D i, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) := by
  intro Mbound
  have hη_ge1 : (1 : ℝ) ≤ η ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hη.le, one_le_inv₀ (Real.rpow_pos_of_pos hη _)]
    exact Real.rpow_le_one hη.le (by linarith) (sq_nonneg k)
  by_cases hz2 : 2 ≤ zLayer D i
  · obtain ⟨hMz_le, hU_le⟩ := hHTH (zLayer D i) hz2
    have hmin_pos : 0 ≤ min η⁻¹ (1 + Real.log (zLayer D i)) :=
      le_min (inv_nonneg.mpr hη.le) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ zLayer D i)])
    have hmin_le : (min η⁻¹ (1 + Real.log (zLayer D i))) ^ (k ^ 2) ≤ η ^ (-(k ^ 2)) := by
      calc (min η⁻¹ (1 + Real.log (zLayer D i))) ^ (k ^ 2)
          ≤ (η⁻¹) ^ (k ^ 2) := Real.rpow_le_rpow hmin_pos (min_le_left ..) (sq_nonneg k)
        _ = η ^ (-(k ^ 2)) := by rw [Real.rpow_neg hη.le, Real.inv_rpow hη.le]
    have hMz_bound : (∫ θ in torusBox (PLayer D i), ‖∏ p : PLayer D i, Complex.exp
        (((k * primeAmp η p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          ((k * (primeAmp η p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))‖ ^ 2) ≤
        Mbound := by
      refine hMz_le.trans ?_
      dsimp [Mbound]
      exact mul_le_mul (le_max_right 1 C1H) hmin_le (Real.rpow_nonneg hmin_pos _) (by positivity)
    let Qs := (List.range (i + 1)).map (QLayer D)
    let ns := (List.range (i + 1)).map (degLayer D)
    have hzip_eq : (Qs.zip ns).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)) =
        (List.range (i + 1)).map (fun j => taylorDir k (degLayer D j) (BPoly D η ε j)) := by
      dsimp [Qs, ns, BPoly]
      have haux : ∀ l : List ℕ,
          ((l.map (QLayer D)).zip (l.map (degLayer D))).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)) =
          l.map (fun j => taylorDir k (degLayer D j) (layerBPoly η ε (QLayer D j))) := by
        intro l
        induction l with
        | nil => simp
        | cons j l ih => simp [ih]
      exact haux (List.range (i + 1))
    constructor
    · have hbr := (tilted_l2_bridge hk hη hη1 hz2 hε Qs ns (by simp [Qs, ns])
        (fun Q hQ => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ; exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp (List.mem_range.mp hj)))
        (QLayer_pairwise_disjoint hD i) (QLayer_cover_PLayer hD i) (fun _ => 0) 1).1
      dsimp only at hbr
      rw [hzip_eq] at hbr
      exact hbr.trans hMz_bound
    · intro d m hm Upoly
      have hbr := (tilted_l2_bridge hk hη hη1 hz2 hε Qs ns (by simp [Qs, ns])
        (fun Q hQ => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ; exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp (List.mem_range.mp hj)))
        (QLayer_pairwise_disjoint hD i) (QLayer_cover_PLayer hD i) d m).2
      dsimp only at hbr
      rw [hzip_eq] at hbr
      have hU := hU_le (fun p => ((‖d p‖ : ℝ) : ℂ)) m hm
      dsimp only at hU
      have hnorm_d : ∀ p : ℕ, ‖((‖d p‖ : ℝ) : ℂ)‖ = ‖d p‖ := fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      simp_rw [hnorm_d] at hU
      refine (hbr.trans hU).trans ?_
      exact mul_le_mul_of_nonneg_right hMz_bound (pow_nonneg (by
        have h1 : 0 ≤ (m : ℝ) * ∑ p ∈ PLayer D i, ‖d p‖ ^ 2 :=
          mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h2 : 0 ≤ (∑ p ∈ PLayer D i, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2 := sq_nonneg _
        exact mul_nonneg hC2H.le (add_nonneg h1 h2)) m)
  · -- zLayer D i < 2: PLayer D i = ∅, so PPoly = single 1 1 and Upoly = 0!
    have hfl : ⌊zLayer D i⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos _).le).mpr (lt_of_not_ge hz2)
    have hP_empty : PLayer D i = ∅ := by
      unfold PLayer
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    have hQ_empty : ∀ j ≤ i, QLayer D j = ∅ := fun j hji =>
      Finset.subset_empty.mp (hP_empty ▸ QLayer_subset_PLayer hD hji)
    have hPPoly_one : PPoly D η ε k i = Finsupp.single 1 1 := by
      unfold PPoly
      have haux : ∀ l : List ℕ, (∀ j ∈ l, QLayer D j = ∅) →
          dirProdList (l.map (fun j => taylorDir k (degLayer D j) (BPoly D η ε j))) = Finsupp.single 1 1 := by
        intro l hl
        induction l with
        | nil => simp [dirProdList]
        | cons j l ih =>
          rw [List.map_cons, dirProdList, ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
          have hB0 : BPoly D η ε j = 0 := by simp [BPoly, layerBPoly, hl j (List.mem_cons_self ..)]
          have ht1 : taylorDir k (degLayer D j) 0 = Finsupp.single 1 1 := by
            unfold taylorDir
            rw [Finset.sum_eq_single 0]
            · simp [dirPow]
            · intro m _ hm0
              cases m with
              | zero => exact absurd rfl hm0
              | succ m =>
                simp [dirPow, dirMul]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
          rw [hB0, ht1]
          change dirMul (Finsupp.single 1 1) (Finsupp.single 1 1) = Finsupp.single 1 1
          ext n
          unfold dirMul
          simp only [Finsupp.sum_single_index, zero_mul, Finsupp.single_zero, one_mul]
      exact haux (List.range (i + 1)) fun j hj => hQ_empty j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
    constructor
    · rw [hPPoly_one]
      have h1 : (1 : ℝ) ≤ Mbound := by
        dsimp [Mbound]
        exact one_le_mul_of_one_le_of_one_le (le_max_left 1 C1H) hη_ge1
      simpa using h1
    · intro d m hm Upoly
      have hU0 : Upoly = 0 := by simp [Upoly, hP_empty]
      have hpow0 : dirPow Upoly m = 0 := by
        cases m with
        | zero => omega
        | succ m => simp [dirPow, hU0, dirMul]
      have hmul0 : dirMul (PPoly D η ε k i) (dirPow Upoly m) = 0 := by
        simp [hpow0, dirMul]
      rw [hmul0]
      simp [hP_empty, zero_pow (by omega : m ≠ 0)]

lemma PPoly_lower {q : ℕ} {D η ε k : ℝ} (hD : 10 ≤ D) (hk0 : 0 < k) (hk1 : k ≤ 1 / 2)
    {i : ℕ} (hLi : 10 ≤ LLayer D i) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hgood : ∀ j ≤ i, ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j) :
    Real.exp ((2 * k) * (SVal D η ε i χ t).re) ≤
      Real.exp 1 * ‖dirEval q χ t (PPoly D η ε k i)‖ ^ 2 := by
  have hD0 : 0 < D := by linarith
  have hP_eval : dirEval q χ t (PPoly D η ε k i) =
      ∏ j ∈ Finset.range (i + 1), dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j)) := by
    unfold PPoly
    rw [dirProdList_evalDir]
    · rw [List.map_map]
      have haux : ∀ m : ℕ, ((List.range m).map (fun j => dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j)))).prod =
          ∏ j ∈ Finset.range m, dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, ih, Finset.prod_range_succ]
      exact haux (i + 1)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      have hsm : DirSmooth (taylorDir k (degLayer D j) (BPoly D η ε j)) (PLayer D i) :=
        dirSmooth_finset_sum _ _ fun m _ => dirSmooth_smul _ (dirSmooth_pow
          (layerBPoly_smooth (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD hji) η ε) m)
      exact fun n hn => (hsm n hn).1
  have hfac_lb : ∀ j ∈ Finset.range (i + 1),
      Real.exp (-(2 * Real.exp (-(2 * LLayer D j)))) *
        Real.exp (k * (dirEval q χ t (BPoly D η ε j)).re) ≤
      ‖dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j))‖ := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hLj : 10 ≤ LLayer D j := hLi.trans (LLayer_antitone hD0 hji)
    have hB_pos : ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := fun n hn =>
      (layerBPoly_smooth (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD hji) η ε n hn).1
    have ht_eval : dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j)) =
        ∑ m ∈ Finset.range (degLayer D j + 1),
          (((k : ℝ) : ℂ) * dirEval q χ t (BPoly D η ε j)) ^ m / (m.factorial : ℂ) := by
      unfold taylorDir
      rw [dirEval_finset_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [dirEval_smul, dirEval_pow χ t hB_pos m, mul_pow]
      push_cast; ring
    rw [ht_eval]
    have hw_le : ‖((k : ℝ) : ℂ) * dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      have h1 := mul_le_mul hk1 (hgood j hji) (norm_nonneg _) (by norm_num)
      linarith
    have htl := taylor_exp_lower hLj hw_le (Nat.le_ceil (10 * LLayer D j))
    have hre_eq : (((k : ℝ) : ℂ) * dirEval q χ t (BPoly D η ε j)).re =
        k * (dirEval q χ t (BPoly D η ε j)).re := by simp
    rw [hre_eq] at htl
    refine le_trans ?_ htl
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    -- For 0 ≤ x ≤ 1/2, exp(-2x) ≤ 1 - x (from 1 - x ≤ ... wait: exp(2x) ≥ 1 + 2x ≥ 1/(1-x)!)
    set x := Real.exp (-(2 * LLayer D j))
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_half : x ≤ 1 / 2 := by
      dsimp [x]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      linarith [Real.add_one_le_exp (2 * LLayer D j)]
    have h1mx : 0 < 1 - x := by linarith
    have hexp2x : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
      rw [inv_le_iff_one_le_mul₀ h1mx]
      have h := Real.add_one_le_exp (2 * x)
      nlinarith [mul_nonneg hx_pos.le (show 0 ≤ 1 - 2 * x by linarith)]
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ h1mx hexp2x
  have hprod_lb : Real.exp (-(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
      Real.exp (k * (SVal D η ε i χ t).re) ≤ ‖dirEval q χ t (PPoly D η ε k i)‖ := by
    rw [hP_eval, norm_prod]
    calc Real.exp (-(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
          Real.exp (k * (SVal D η ε i χ t).re)
        = ∏ j ∈ Finset.range (i + 1),
            (Real.exp (-(2 * Real.exp (-(2 * LLayer D j)))) *
              Real.exp (k * (dirEval q χ t (BPoly D η ε j)).re)) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
          congr 1
          · congr 1; rw [Finset.mul_sum, Finset.sum_neg_distrib]
          · congr 1; unfold SVal; rw [Complex.re_sum, Finset.mul_sum]
      _ ≤ ∏ j ∈ Finset.range (i + 1), ‖dirEval q χ t (taylorDir k (degLayer D j) (BPoly D η ε j))‖ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac_lb
  have hsum_err : ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)) ≤ 1 / 4 := by
    calc ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j))
        ≤ ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h2pow : ((i - j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i - j) := by
            have : i - j + 1 ≤ 2 ^ (i - j) := by
              clear hji hj
              induction (i - j) with
              | zero => norm_num
              | succ m ih =>
                have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                omega
            exact_mod_cast this
          have hLge : 10 * ((i - j + 1 : ℕ) : ℝ) ≤ LLayer D j := by
            rw [LLayer_ratio hD0 hji]
            nlinarith
          have h18 : Real.exp (-20) ≤ (1 / 8 : ℝ) := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 20) (by norm_num)]
            norm_num
            linarith [Real.add_one_le_exp (20 : ℝ)]
          calc Real.exp (-(2 * LLayer D j))
              ≤ Real.exp (-(20 * ((i - j + 1 : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (-20)) ^ (i - j + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 8 : ℝ) ^ (i - j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h18 _
      _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      _ ≤ (1 / 8 : ℝ) * (8 / 7) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hrev : ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) =
              ∑ m ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ m := by
            simpa using Finset.sum_range_reflect (fun m => (1 / 8 : ℝ) ^ m) (i + 1)
          rw [hrev]
          have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
            (by norm_num : (1 / 8 : ℝ) < 1)).sum_le_tsum (Finset.range (i + 1)) (fun _ _ => by positivity)
          rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), show (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 by norm_num] at H
      _ ≤ 1 / 4 := by norm_num
  have h1 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (k * (SVal D η ε i χ t).re) ≤
      ‖dirEval q χ t (PPoly D η ε k i)‖ := by
    refine le_trans ?_ hprod_lb
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 1).le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : (1 : ℝ) + (2 : ℕ) * -(1 / 2 : ℝ) = 0 := by norm_num
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  have hexp_eq : ((2 : ℕ) : ℝ) * (k * (SVal D η ε i χ t).re) = 2 * k * (SVal D η ε i χ t).re := by
    push_cast; ring
  rwa [hexp_eq] at hmul

lemma QLayer_inv_sum_le {D : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    ∑ p ∈ QLayer D j, (p : ℝ)⁻¹ ≤ 10 := by
  have hD0 : 0 < D := by linarith
  by_cases hj0 : j = 0
  · subst hj0; rw [QLayer_zero_empty hD]; simp
  · by_cases hzj : zLayer D j < 2
    · have hfl : ⌊zLayer D j⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos _).le).mpr hzj
      have hQ0 : QLayer D j = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        have hmem := QLayer_subset_PLayer hD le_rfl hp
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
        omega
      rw [hQ0]; simp
    · have hzj2 : 2 ≤ zLayer D j := le_of_not_gt hzj
      have hlog_ratio : D / (LLayer D j) ^ 4 = 16 * (D / (LLayer D (j - 1)) ^ 4) := by
        have hLj : LLayer D j = LLayer D (j - 1) / 2 := by
          have hj1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj1, LLayer_succ]
        rw [hLj]
        have hpos : LLayer D (j - 1) ≠ 0 := (LLayer_pos hD0 _).ne'
        field_simp [hpos]; ring
      let a : ℝ := max (Real.log (3 / 2 : ℝ)) (D / (LLayer D (j - 1)) ^ 4)
      let b : ℝ := D / (LLayer D j) ^ 4
      have ha_pos : 0 < a := lt_of_lt_of_le (Real.log_pos (by norm_num)) (le_max_left _ _)
      have hb_ge_log2 : Real.log 2 ≤ b := by
        have := Real.log_le_log (by norm_num) hzj2
        rwa [zLayer, Real.log_exp] at this
      have hab : a ≤ b := by
        refine max_le ?_ ?_
        · exact (Real.log_le_log (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans hb_ge_log2
        · have hnn : 0 ≤ D / (LLayer D (j - 1)) ^ 4 := by positivity
          linarith
      have hsub : QLayer D j ⊆ primeBlock a b := by
        intro p hp
        unfold QLayer at hp
        rw [ite_eq_right hj0] at hp
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        rw [mem_primeBlock]
        refine ⟨hpr, ?_, ?_⟩
        · apply max_lt
          · exact Real.log_lt_log (by norm_num) (by have h2p : (2 : ℝ) ≤ p := (by exact_mod_cast hpr.two_le); linarith)
          · have hgt : zLayer D (j - 1) < (p : ℝ) :=
              (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
            rw [zLayer] at hgt
            have hlg := Real.log_lt_log (Real.exp_pos _) hgt
            rwa [Real.log_exp] at hlg
        · have hle : (p : ℝ) ≤ zLayer D j :=
            (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
          rw [zLayer] at hle
          have hlg := Real.log_le_log (by exact_mod_cast hpr.pos) hle
          rwa [Real.log_exp] at hlg
      have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_prime_block_le ha_pos hab)
      have ha_ge : (1 / 3 : ℝ) ≤ a := by
        refine le_trans ?_ (le_max_left _ _)
        have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        norm_num at h2
        linarith
      have hinv_le : 1 / a ≤ 3 := by
        rw [div_le_iff₀ ha_pos]; linarith
      have hba_le : b / a ≤ 16 := by
        rw [div_le_iff₀ ha_pos]
        have h1 : D / (LLayer D (j - 1)) ^ 4 ≤ a := le_max_right _ _
        dsimp [b]
        linarith
      have hlog_ba : Real.log (b / a) ≤ 3 := by
        have h1 : Real.log (b / a) ≤ Real.log 16 :=
          Real.log_le_log (div_pos (lt_of_lt_of_le ha_pos hab) ha_pos) hba_le
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hlog4_le : Real.log 4 ≤ 3 / 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      have hsum_inner : 1 / a + Real.log (b / a) ≤ 6 := by linarith
      have h4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hmul : Real.log 4 * (1 / a + Real.log (b / a)) ≤ (3 / 2) * 6 := by
        have hnn : 0 ≤ 1 / a + Real.log (b / a) :=
          (add_nonneg (by positivity) (Real.log_nonneg ((one_le_div ha_pos).mpr hab)))
        exact mul_le_mul hlog4_le hsum_inner hnn (by norm_num)
      linarith

lemma BPoly_quad_bound {q : ℕ} {D η ε : ℝ} (hD : 10 ≤ D) (hη : 0 < η) (hε : |ε| ≤ 1)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖dirEval q χ t (BPoly D η ε j) - dirEval q χ t (BPolyLin D η j)‖ ≤ 5 ∧
    ∑ p ∈ QLayer D j, ‖-(primeAmp η p : ℂ)‖ ^ 2 ≤ 10 := by
  have hdiff : BPoly D η ε j - BPolyLin D η j =
      ∑ p ∈ QLayer D j, Finsupp.single (p ^ 2) (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) := by
    unfold BPoly layerBPoly BPolyLin
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
  constructor
  · have heval_sub : dirEval q χ t (BPoly D η ε j) - dirEval q χ t (BPolyLin D η j) =
        dirEval q χ t (BPoly D η ε j - BPolyLin D η j) := by
      have h1 := dirEval_add χ t (BPoly D η ε j - BPolyLin D η j) (BPolyLin D η j)
      rw [sub_add_cancel] at h1
      linear_combination h1
    rw [heval_sub, hdiff, dirEval_finset_sum]
    refine (norm_sum_le (QLayer D j) _).trans ?_
    calc ∑ p ∈ QLayer D j, ‖dirEval q χ t (Finsupp.single (p ^ 2) (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)))‖
        ≤ ∑ p ∈ QLayer D j, (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp (QLayer_subset_PLayer hD le_rfl hp)).2
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
          have hp0 : (0 : ℝ) < p := by linarith
          rw [dirEval_single, norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
          have hχ : ‖χ ((p ^ 2 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          refine (mul_le_of_le_one_right (norm_nonneg _) hχ).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_mul, abs_of_nonneg (sq_nonneg (primeAmp η p))]
          have hamp2 : (primeAmp η p) ^ 2 ≤ (p : ℝ)⁻¹ := by
            unfold primeAmp
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
          have h1 := mul_le_mul hε hamp2 (sq_nonneg _) zero_le_one
          linarith
      _ = (1 / 2 : ℝ) * ∑ p ∈ QLayer D j, (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ (1 / 2 : ℝ) * 10 := mul_le_mul_of_nonneg_left (QLayer_inv_sum_le hD j) (by norm_num)
      _ = 5 := by norm_num
  · calc ∑ p ∈ QLayer D j, ‖-(primeAmp η p : ℂ)‖ ^ 2
        ≤ ∑ p ∈ QLayer D j, (p : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp (QLayer_subset_PLayer hD le_rfl hp)).2
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
          have hp0 : (0 : ℝ) < p := by linarith
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          unfold primeAmp
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
      _ ≤ 10 := QLayer_inv_sum_le hD j

/-! ### Guinand-Weil weight helper, `leastJ`, and pointwise cap `YVal ≤ 2 * D` -/

noncomputable def HLoss (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))

noncomputable def gwWeight (η h y : ℝ) : ℝ :=
  if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0

lemma HLoss_pos {x : ℝ} (hx : 0 < x) : 0 < HLoss x := by
  unfold HLoss
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith [Real.exp_pos (-x)]))

lemma HLoss_le_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    HLoss x ≤ Real.log (1 + x⁻¹) := by
  unfold HLoss
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.mpr h1
  rw [← Real.log_inv]
  apply Real.log_le_log (inv_pos.mpr hpos)
  rw [inv_le_iff_one_le_mul₀ hpos]
  have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hinv : Real.exp (-x) ≤ (x + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp
  have hkey : 1 = (1 + x⁻¹) * (1 - (x + 1)⁻¹) := by
    field_simp [hx.ne', (show x + 1 ≠ 0 by linarith)]
    ring
  calc (1 : ℝ) = (1 + x⁻¹) * (1 - (x + 1)⁻¹) := hkey
    _ ≤ (1 + x⁻¹) * (1 - Real.exp (-x)) := by gcongr

lemma HLoss_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : HLoss y ≤ HLoss x := by
  unfold HLoss
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hpx : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hl := Real.log_le_log hpx (by linarith : 1 - Real.exp (-x) ≤ 1 - Real.exp (-y))
  linarith

private lemma norm_LFunction_two_lineS_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ 1 + 1 / (2 * η) := by
  have hre : 1 < (2 * lineS η t).re := by simp [lineS]; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries (χ ^ 2) hre]
  have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re (χ ^ 2) hre
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + 2 * η))) := by
    have h1 := Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * η) < -1)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h1
    by_cases hn : n = 0
    · simp [hn]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [ite_eq_right hn]
  have hle (n : ℕ) : ‖LSeries.term (fun k => (χ ^ 2) k) (2 * lineS η t) n‖ ≤
      if n = 0 then 0 else (n : ℝ) ^ (-(1 + 2 * η)) := by
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]
    · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, norm_div]
      have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      have hre_eq : (2 * lineS η t).re = 1 + 2 * η := by simp [lineS]; ring
      rw [hre_eq, Real.rpow_neg hnp.le, ← one_div]
      exact div_le_div_of_nonneg_right ((χ ^ 2).norm_le_one _) (Real.rpow_nonneg hnp.le _)
  refine (Summable.tsum_le_tsum hle hs.norm hdom).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun N => ?_
  by_cases hN2 : N ≤ 2
  · interval_cases N <;> simp [Finset.sum_range_succ]
    · positivity
    · positivity
    · linarith
  · have hsplit : Finset.range N = {0, 1} ∪ Finset.Icc 2 (N - 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega)]
    have h01 : ∑ x ∈ ({0, 1} : Finset ℕ), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η))) = 1 := by simp
    rw [h01]
    have htail : ∑ x ∈ Finset.Icc 2 (N - 1), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η))) ≤
        1 / (2 * η) := by
      have hint_term (n : ℕ) (hn : 2 ≤ n) :
          (n : ℝ) ^ (-(1 + 2 * η)) ≤
            (((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η) := by
        have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hle_ab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hcast]; linarith
        let F (x : ℝ) := -(x ^ (-(2 * η))) / (2 * η)
        have hFd (x : ℝ) (hx : x ∈ uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :
            HasDerivAt F (x ^ (-(1 + 2 * η))) x := by
          rw [uIcc_of_le hle_ab] at hx
          have hx0 : 0 < x := lt_of_lt_of_le hnm hx.1
          have hr := Real.hasDerivAt_rpow_const (p := -(2 * η)) (Or.inl hx0.ne')
          have h1 := (hr.neg).div_const (2 * η)
          refine h1.congr_deriv ?_
          have hex : -(2 * η) - 1 = -(1 + 2 * η) := by ring
          rw [hex]
          field_simp [hη.ne']
        have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + 2 * η))) (Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
          continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hnm hx.1).ne'
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable_of_Icc hle_ab)
        have hmono : (n : ℝ) ^ (-(1 + 2 * η)) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-(1 + 2 * η)) := by
          have hconst : (n : ℝ) ^ (-(1 + 2 * η)) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-(1 + 2 * η)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hcast]; ring
          rw [hconst]
          refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
            (hcont.intervalIntegrable_of_Icc hle_ab) fun x hx => ?_
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hnm hx.1) hx.2 (by linarith)
        rw [hftc] at hmono
        refine hmono.trans_eq ?_
        dsimp [F]
        ring
      have htele : ∀ M : ℕ, 2 ≤ M →
          ∑ n ∈ Finset.Icc 2 M, ((((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η)) =
          (1 - (M : ℝ) ^ (-(2 * η))) / (2 * η) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), ihm]
          have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
          rw [hcast]
          ring
      calc ∑ x ∈ Finset.Icc 2 (N - 1), (if x = 0 then (0 : ℝ) else (x : ℝ) ^ (-(1 + 2 * η)))
          ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
              ((((n - 1 : ℕ) : ℝ) ^ (-(2 * η)) - (n : ℝ) ^ (-(2 * η))) / (2 * η)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 := (Finset.mem_Icc.mp hn).1
            rw [ite_eq_right (by omega)]
            exact hint_term n hn2
        _ = (1 - ((N - 1 : ℕ) : ℝ) ^ (-(2 * η))) / (2 * η) := htele (N - 1) (by omega)
        _ ≤ 1 / (2 * η) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg (N - 1)) (-(2 * η))]
    linarith

private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  by_cases hN2 : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) =
        2 * Real.sqrt (N : ℝ) - 2 := by
      induction N, hN2' using Nat.le_induction with
      | base => simp; ring
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          rw [div_le_iff₀ hsn]
          have hsq1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have hsq2 : (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hnm0]
          have hprod : 2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) - 1 := by
            have hnn : 0 ≤ 2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) := by positivity
            have hrhs : 0 ≤ 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              linarith
            nlinarith [sq_nonneg (2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) - (2 * (n : ℝ) - 1)),
              hsq2, hcast]
          nlinarith [hsq1, hprod]
      _ = 2 * Real.sqrt (N : ℝ) - 2 := htele
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith

private lemma pointwise_Y_cap_threshold {c C2BS CGW : ℝ} :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ D : ℝ, Dcap ≤ D →
        let K : ℝ := Real.log (1 + 1 / c)
        Real.exp 100 ≤ D ∧
        (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
        2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
        (K + Real.log D) / D < 1 / 10 := by
  let K : ℝ := Real.log (1 + 1 / c)
  have hsqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    have h1 := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq (le_max_left 0 b)] at h1
    exact (le_max_right 0 b).trans h1
  have hlog2_atTop : Filter.Tendsto (fun D : ℝ => (Real.log D) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Real.exp (max 1 b), fun x hx => ?_⟩
    have hl : max 1 b ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have h1 : (1 : ℝ) ≤ Real.log x := (le_max_left 1 b).trans hl
    have hb : b ≤ Real.log x := (le_max_right 1 b).trans hl
    nlinarith
  have ht1 : Filter.Tendsto (fun D : ℝ => (D + 2) * (K + Real.log D) / (Real.log D * D)) Filter.atTop (𝓝 1) := by
    have ha : Filter.Tendsto (fun D : ℝ => 1 + 2 / D) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hb : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hmul := ha.mul hb
    simp only [add_zero, zero_add, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : D ≠ 0 := by linarith
    have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
    field_simp [hD0, hl0]
  have ht2 : Filter.Tendsto (fun D : ℝ => 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D) Filter.atTop (𝓝 0) := by
    have hsqrt_div : Filter.Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) Filter.atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      have h2 := h1.comp hsqrt_atTop
      have h3 : Filter.Tendsto (fun D : ℝ => 2 * ((Real.log (Real.sqrt D)) ^ 1 / (1 * Real.sqrt D + 0)))
          Filter.atTop (𝓝 (2 * 0)) := h2.const_mul 2
      simp only [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
      have hD0 : 0 < D := by linarith
      rw [pow_one, one_mul, add_zero, Real.sqrt_eq_rpow, Real.log_rpow hD0, ← Real.sqrt_eq_rpow]
      ring
    have hinv_sqrt : Filter.Tendsto (fun D : ℝ => (1 + K) / Real.sqrt D) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsum : Filter.Tendsto (fun D : ℝ => 2 * C2BS * ((1 + K) / Real.sqrt D + Real.log D / Real.sqrt D))
        Filter.atTop (𝓝 (2 * C2BS * (0 + 0))) := (hinv_sqrt.add hsqrt_div).const_mul (2 * C2BS)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    have hs0 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
    field_simp [hs0, hD0.ne']
    rw [Real.sq_sqrt hD0.le]
    ring
  have ht3 : Filter.Tendsto (fun D : ℝ => CGW * (1 + (K + Real.log D) / Real.log D +
      (1 + K + Real.log D) / (Real.log D) ^ 2) / D) Filter.atTop (𝓝 0) := by
    have htop : Filter.Tendsto (fun D : ℝ => 1 + (K + Real.log D) / Real.log D +
        (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 (1 + 1 + 0)) := by
      have ha : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
      have ha' : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / Real.log D) Filter.atTop (𝓝 1) := by
        simpa only [zero_add] using ha.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
          have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
          field_simp [hl0])
      have hb : Filter.Tendsto (fun D : ℝ => (1 + K) / (Real.log D) ^ 2 + 1 / Real.log D) Filter.atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop hlog2_atTop).add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      have hb' : Filter.Tendsto (fun D : ℝ => (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 0) := by
        simpa only [add_zero] using hb.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
          have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
          field_simp [hl0])
      exact (tendsto_const_nhds.add ha').add hb'
    simpa using (htop.const_mul CGW).div_atTop Filter.tendsto_id
  have ht4 : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / D) Filter.atTop (𝓝 0) := by
    have hlogD : Filter.Tendsto (fun D : ℝ => Real.log D / D) Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have hsum : Filter.Tendsto (fun D : ℝ => K / D + Real.log D / D) Filter.atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).add hlogD
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    ring
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
      2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
      CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
      (K + Real.log D) / D < 1 / 10 := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 100),
      ht1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with D h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Dcap, hDcap⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max (Real.exp 100) Dcap, le_max_left _ _, fun D hD => hDcap D ((le_max_right _ _).trans hD)⟩

lemma pointwise_Y_cap
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T →
        Dcap ≤ Real.log ((q : ℝ) * T) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * T) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨Dcap, hDcap_e100, hDcap_ev⟩ := pointwise_Y_cap_threshold (c := c) (C2BS := C2BS) (CGW := CGW)
  let K : ℝ := Real.log (1 + 1 / c)
  have hK_nn : 0 ≤ K := Real.log_nonneg (by have h1c : (0 : ℝ) < 1 / c := (by positivity); linarith)
  refine ⟨Dcap, hDcap_e100, ?_⟩
  intro q _ T b η hq hT hb hbT hD hη_lo hη_hi flag χ hprim t ht
  set D : ℝ := Real.log ((q : ℝ) * T)
  obtain ⟨hD_e100, hb1, hb2, hb3, hb4⟩ := hDcap_ev D hD
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hD1 : 1 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hlogD_ge : 100 ≤ Real.log D := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_e100
  have hlogD_pos : 0 < Real.log D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  have hGW_inst := hGW q χ η (Real.log D) t hq hprim hη_pos (by linarith) hlogD_pos
  dsimp only at hGW_inst
  set H1 : ℝ := HLoss (η * Real.log D)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη_pos hlogD_pos)
  have hH1_le : H1 ≤ K + Real.log D := by
    refine (HLoss_le_log_one_add_inv (mul_pos hη_pos hlogD_pos)).trans ?_
    have hinv : (η * Real.log D)⁻¹ ≤ D / c := by
      have h1 : c / D ≤ η * Real.log D := by
        have h1' : 1 ≤ Real.log D := by linarith
        nlinarith [hη_lo, hη_pos]
      calc (η * Real.log D)⁻¹ ≤ (c / D)⁻¹ := inv_anti₀ (div_pos hc hD_pos) h1
        _ = D / c := inv_div c D
    have h2 : 1 + (η * Real.log D)⁻¹ ≤ (1 + 1 / c) * D := by
      have : D / c = (1 / c) * D := by ring
      nlinarith [hinv, hD1, show (0 : ℝ) < 1 / c by positivity]
    calc Real.log (1 + (η * Real.log D)⁻¹)
        ≤ Real.log ((1 + 1 / c) * D) := Real.log_le_log (by positivity) h2
      _ = K + Real.log D := Real.log_mul (by positivity) hD_pos.ne'
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + 2 := by
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_nonneg ht_nn]; linarith [ht.2]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * T)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * T) := by
          rw [show (q : ℝ) * (3 * T) = 3 * ((q : ℝ) * T) by ring, Real.log_mul (by norm_num) (by positivity)]
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (3 / 2 : ℝ) * D := by
    have hDt_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |t|)) := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      exact Real.log_nonneg (by nlinarith [abs_nonneg t])
    have h1 : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (D + 2) * (K + Real.log D) / Real.log D := by
      apply div_le_div_of_nonneg_right _ hlogD_pos.le
      exact mul_le_mul hDt_le hH1_le hH1_pos.le (by linarith)
    have h2 : (D + 2) * (K + Real.log D) / Real.log D ≤ (3 / 2 : ℝ) * D := by
      rw [div_lt_iff₀ (mul_pos hlogD_pos hD_pos)] at hb1
      rw [div_le_iff₀ hlogD_pos]
      linarith
    exact h1.trans h2
  have hBS_inst := (hBS η (Real.log D) hη_pos (by linarith) hlogD_pos).2.2.2.2
  dsimp only at hBS_inst
  have hprime_term : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
      ((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ (1 / 10 : ℝ) * D := by
    rw [Real.exp_log hD_pos]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ n ∈ Finset.Icc 2 ⌊D⌋₊,
        ‖((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤
          C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnD : (n : ℝ) ≤ D := (Nat.le_floor_iff hD_pos.le).mp (Finset.mem_Icc.mp hn).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hl_le : Real.log (n : ℝ) ≤ Real.log D := Real.log_le_log hnp hnD
      have hgw := hBS_inst (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_eq : gwWeight η (Real.log D) (Real.log (n : ℝ)) =
          Real.log (n : ℝ) * (if |Real.log (n : ℝ)| ≤ Real.log D then
            2 * Real.pi * ∫ u in Icc η 2, Real.sinh ((Real.log D - |Real.log (n : ℝ)|) * u) /
              (Real.cosh (Real.log D * u) - 1) else 0) / (2 * Real.pi) := by
        unfold gwWeight
        rw [abs_of_pos hl_pos, ite_eq_left hl_le, ite_eq_left hl_le]
        field_simp [Real.pi_ne_zero]
      have hgw_nn : 0 ≤ gwWeight η (Real.log D) (Real.log (n : ℝ)) := hgw_eq ▸ hgw.1
      have hgw_ub : gwWeight η (Real.log D) (Real.log (n : ℝ)) ≤ C2BS * (1 + H1) := by
        refine (hgw_eq ▸ hgw.2.1).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hfrac_nn : 0 ≤ Real.log (n : ℝ) / Real.log D := div_nonneg hl_pos.le hlogD_pos.le
        have hfrac_le : Real.log (n : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD_pos).mpr hl_le
        have hprod_le : (Real.log (n : ℝ) / Real.log D) * (1 - Real.log (n : ℝ) / Real.log D) ≤ 1 := by
          nlinarith only [hfrac_nn, hfrac_le]
        have hH1_eq : -Real.log (1 - Real.exp (-(η * Real.log D))) = H1 := rfl
        rw [hH1_eq]
        nlinarith only [hH1_pos, hprod_le]
      have hwave : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
        have h1 := norm_dirWave (t := t) (show 1 ≤ n by omega)
        unfold dirWave at h1
        exact h1
      rw [norm_mul, norm_mul, hwave, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hgw_nn ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl_pos.le (Real.sqrt_nonneg _)))]
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl_pos.le
      have hsplit : gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) =
          gwWeight η (Real.log D) (Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (1 / Real.sqrt (n : ℝ)) := by ring
      rw [hsplit]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right hgw_nn hvm).trans hgw_ub
    calc ∑ n ∈ Finset.Icc 2 ⌊D⌋₊,
          ‖((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = C2BS * (1 + H1) * ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, (1 / Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ C2BS * (1 + H1) * (2 * Real.sqrt (⌊D⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le ⌊D⌋₊) (by positivity)
      _ ≤ C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) := by
          have hfl : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD_pos.le
          have h1 : C2BS * (1 + H1) ≤ C2BS * (1 + K + Real.log D) :=
            mul_le_mul_of_nonneg_left (by linarith only [hH1_le]) hC2BS.le
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl) (by norm_num))
            (by positivity) (by positivity)
      _ = 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D := by ring
      _ ≤ (1 / 10 : ℝ) * D := by
          rw [div_lt_iff₀ hD_pos] at hb2
          linarith
  have herr_term : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D := by
    have h1 : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hCGW.le
      have ha : H1 / Real.log D ≤ (K + Real.log D) / Real.log D :=
        div_le_div_of_nonneg_right hH1_le hlogD_pos.le
      have hb' : (1 + H1) / (Real.log D) ^ 2 ≤ (1 + K + Real.log D) / (Real.log D) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hH1_le]) (sq_nonneg _)
      linarith only [ha, hb']
    rw [div_lt_iff₀ hD_pos] at hb3
    linarith only [h1, hb3]
  have hneg_log : -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ (17 / 10 : ℝ) * D := by
    change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D -
        (∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
          ((gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) at hGW_inst
    linarith only [hGW_inst, hDt_term, hprime_term, herr_term]
  rw [YVal_eq_neg_log_add hGRH flag χ hη_pos hη_hi t]
  cases flag
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    linarith
  · simp only [ite_true]
    have hL2_pos : 0 < ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ :=
      norm_pos_iff.mpr (LFunction_two_lineS_ne_zero χ hη_pos t)
    have hnum_le : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ (1 / 10 : ℝ) * D := by
      have h1 : 1 + 1 / (2 * η) ≤ (1 + 1 / c) * D := by
        have hinv : 1 / (2 * η) ≤ D / (2 * c) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hη_lo (show (0 : ℝ) ≤ 2 * D by positivity)
          have hl : 2 * D * (c / D) = 2 * c := by field_simp [hD_pos.ne']
          linarith
        have hhalf : D / (2 * c) ≤ (1 / c) * D := by
          have : (0 : ℝ) < D / c := div_pos hD_pos hc
          linarith [show D / (2 * c) = (1 / 2) * (D / c) by ring, show (1 / c) * D = D / c by ring]
        nlinarith [hD1, hinv, hhalf]
      have h2 := (Real.log_le_log hL2_pos (norm_LFunction_two_lineS_le χ hη_pos t)).trans
        (Real.log_le_log (by positivity) h1)
      rw [Real.log_mul (by positivity) hD_pos.ne'] at h2
      rw [div_lt_iff₀ hD_pos] at hb4
      linarith
    linarith

/-! ### Prime sum helpers & `leastJ` -/

lemma sum_log_div_prime_le_z {z : ℝ} (hz : 1 ≤ z) :
    ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * Real.log z := by
  by_cases hz2 : z < 2
  · have hfl : ⌊z⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr hz2
    rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hz)
  · have hz2' : 2 ≤ z := le_of_not_gt hz2
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this; linarith
    have hlogz : (1 / 2 : ℝ) ≤ Real.log z := hlog2_ge.trans (Real.log_le_log (by norm_num) hz2')
    have hsub : (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime ⊆ primeBlock 0 (Real.log z) := by
      intro p hp
      obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
      rw [mem_primeBlock]
      refine ⟨hpr, Real.log_pos (by exact_mod_cast hpr.one_lt), ?_⟩
      have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hIcc).2
      exact Real.log_le_log (by exact_mod_cast hpr.pos) hpz
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
      have hpr := (mem_primeBlock.mp hp).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _)).trans
        (sum_log_div_prime_le (Real.log_nonneg hz))
    have hlog4_le : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    have h4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith

lemma sum_inv_prime_gt_le {z B : ℝ} (hz : 1 < z) (hB : Real.log z ≤ B)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ Real.log (p : ℝ) ≤ B) :
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 6 + 2 * Real.log (B / Real.log z) := by
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hB_pos : 0 < B := lt_of_lt_of_le hlogz_pos hB
  by_cases hPe : P = ∅
  · rw [hPe, Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log (B / Real.log z) := Real.log_nonneg ((one_le_div hlogz_pos).mpr hB)
    linarith
  · have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
    obtain ⟨p0, hp0⟩ := hne
    have hlog2_B : Real.log 2 ≤ B :=
      (Real.log_le_log (by norm_num) (by exact_mod_cast (hP p0 hp0).1.two_le)).trans (hP p0 hp0).2.2
    let a : ℝ := max (Real.log (3 / 2 : ℝ)) (Real.log z)
    have ha_pos : 0 < a := lt_of_lt_of_le (Real.log_pos (by norm_num)) (le_max_left _ _)
    have ha_le_B : a ≤ B :=
      max_le ((Real.log_le_log (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans hlog2_B) hB
    have hsub : P ⊆ primeBlock a B := by
      intro p hp
      obtain ⟨hpr, hzp, hpB⟩ := hP p hp
      rw [mem_primeBlock]
      refine ⟨hpr, max_lt ?_ (Real.log_lt_log (by linarith) hzp), hpB⟩
      exact Real.log_lt_log (by norm_num) (by have h2p : (2 : ℝ) ≤ p := (by exact_mod_cast hpr.two_le); linarith)
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_prime_block_le ha_pos ha_le_B)
    have ha_ge : (1 / 3 : ℝ) ≤ a := by
      refine le_trans ?_ (le_max_left _ _)
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      norm_num at h2; linarith
    have hinv_le : 1 / a ≤ 3 := by rw [div_le_iff₀ ha_pos]; linarith
    have hBa : B / a ≤ B / Real.log z := div_le_div_of_nonneg_left hB_pos.le hlogz_pos (le_max_right _ _)
    have hlog_le : Real.log (B / a) ≤ Real.log (B / Real.log z) :=
      Real.log_le_log (div_pos hB_pos ha_pos) hBa
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    have h4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsum_nn : 0 ≤ 1 / a + Real.log (B / a) :=
      (add_nonneg (by positivity) (Real.log_nonneg ((one_le_div ha_pos).mpr ha_le_B)))
    nlinarith

private lemma sum_inv_n_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
        2 - 2 / Real.sqrt (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base =>
        simp
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      | succ m hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          have hsnm : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm0
          have hsn_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by rw [hcast]; linarith)
          have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
            have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
            have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Real.mul_self_sqrt hnm0.le, hcast]
            nlinarith
          have hpos_sum : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
          have hsub_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
              1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
            field_simp [hsn.ne', hsnm.ne', hpos_sum.ne']
            linarith [hdiff]
          rw [hsub_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
              2 * (n : ℝ) := by nlinarith [hsn_le, hsq]
          nlinarith [mul_le_mul_of_nonneg_left h1 hsn.le]
      _ = 2 - 2 / Real.sqrt (N : ℝ) := htele
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]

private lemma sum_higher_primePow_le (F : Finset ℕ) :
    ∑ n ∈ F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ 8 := by
  classical
  let A := F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
  by_cases hAe : A = ∅
  · simp [A, hAe]
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
  let N := A.max' hAne
  have hrepr (n : ℕ) (hn : n ∈ A) :
      ∃ z : ℕ × ℕ, z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) ∧
        z.1 ^ (z.2 + 3) = n := by
    obtain ⟨_, hn2, hpp, hnP, hnSq⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hpn, k, hkn, hp, _, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 3 ≤ k := by
      by_contra hh
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hpk; omega
      have hk1 : k ≠ 1 := by intro h1; subst h1; simp at hpk; exact hnP (hpk ▸ hp)
      have hk2 : k ≠ 2 := by intro h2; subst h2; exact hnSq p hpn hp hpk.symm
      omega
    have hnN : n ≤ N := Finset.le_max' A n hn
    refine ⟨(p, k - 3), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn.trans hnN⟩, hp⟩,
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) :
      g' n ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) := by
    simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 3) = n := by
    simpa [g', hn] using hg2 n hn
  let G (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) * Real.sqrt (z.1 : ℝ))) * (3 / 4 : ℝ) ^ z.2
  have hterm (n : ℕ) (hn : n ∈ A) :
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ G (g' n) := by
    have hpr : (g' n).1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (hmem hn)).1).2
    have hp0 : (0 : ℝ) < (g' n).1 := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (g' n).1 := by exact_mod_cast hpr.two_le
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.1
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl0.le
    have hsqrt_ge : ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (4 / 3 : ℝ) ^ (g' n).2 ≤ Real.sqrt (n : ℝ) := by
      have hnc : (n : ℝ) = ((g' n).1 : ℝ) ^ ((g' n).2 + 3) := by exact_mod_cast (hid hn).symm
      have hrhs : Real.sqrt (n : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
        rw [hnc, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        have hexp : (((g' n).2 + 3 : ℕ) : ℝ) * (1 / 2) = (3 / 2 : ℝ) + ((g' n).2 : ℝ) * (1 / 2) := by
          push_cast; ring
        rw [hexp, Real.rpow_add hp0]
        have h32 : ((g' n).1 : ℝ) ^ (3 / 2 : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, Real.sqrt_eq_rpow]
        have hk2 : ((g' n).1 : ℝ) ^ (((g' n).2 : ℝ) * (1 / 2)) = (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
          rw [mul_comm, Real.rpow_mul hp0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        rw [h32, hk2]
      rw [hrhs]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by norm_num)
      have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [Real.sqrt_nonneg 2]
      exact h43.trans (Real.sqrt_le_sqrt hp2)
    have hdiv_le : 1 / Real.sqrt (n : ℝ) ≤ G (g' n) := by
      dsimp [G]
      have h34 : (3 / 4 : ℝ) ^ (g' n).2 = 1 / (4 / 3 : ℝ) ^ (g' n).2 := by
        rw [one_div, ← inv_pow]; norm_num
      rw [h34, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt_ge
    calc (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
        = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by ring
      _ ≤ 1 * (1 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right hvm (by positivity)
      _ = 1 / Real.sqrt (n : ℝ) := one_mul _
      _ ≤ G (g' n) := hdiv_le
  have hinj : Set.InjOn g' (A : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := hid hx
    have hy' := hid hy
    rw [hxy] at hx'
    exact hx'.symm.trans hy'
  calc ∑ n ∈ A, (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
      ≤ ∑ n ∈ A, G (g' n) := Finset.sum_le_sum hterm
    _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1), G z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [G]; positivity)
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        exact hmem hn
    _ = (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) *
          (∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [G]
        rw [← Finset.mul_sum]
    _ ≤ 2 * 4 := by
        have h1 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
            (sum_inv_n_sqrt_Icc_le N)
        have h2 : ∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k ≤ 4 := by
          have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
            (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
          rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num] at H
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 8 := by norm_num

def critJ (A V : ℝ) (J : ℕ) : Prop :=
  4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - HLoss (A * (J : ℝ) / V)

lemma leastJ_exists {A V : ℝ} (hA : 0 < A) (hV : 0 < V) : ∃ J : ℕ, critJ A V J := by
  let J : ℕ := max 4 (⌈V / A⌉₊ + 1)
  refine ⟨J, le_max_left _ _, ?_⟩
  have hJ4 : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_max_left 4 (⌈V / A⌉₊ + 1)
  have hJ_ge : V / A ≤ (J : ℝ) := by
    have h1 : V / A ≤ (⌈V / A⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈V / A⌉₊ : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 (⌈V / A⌉₊ + 1))
    linarith
  have hx1 : 1 ≤ A * (J : ℝ) / V := by
    rw [one_le_div hV]
    have := mul_le_mul_of_nonneg_left hJ_ge hA.le
    rwa [mul_div_cancel₀ _ hA.ne'] at this
  have hH_le : HLoss (A * (J : ℝ) / V) ≤ Real.log 2 := by
    refine (HLoss_anti (by norm_num : (0 : ℝ) < 1) hx1).trans ?_
    refine (HLoss_le_log_one_add_inv (by norm_num : (0 : ℝ) < 1)).trans ?_
    norm_num
  linarith [Real.log_two_lt_d9]

noncomputable def leastJ_of {A V : ℝ} (hA : 0 < A) (hV : 0 < V) : ℕ :=
  by classical exact Nat.find (leastJ_exists hA hV)

lemma leastJ_spec {A V : ℝ} (hA : 0 < A) (hV : 0 < V) :
    critJ A V (leastJ_of hA hV) := by
  classical exact Nat.find_spec (leastJ_exists hA hV)

lemma leastJ_min {A V : ℝ} (hA : 0 < A) (hV : 0 < V) :
    ∀ k : ℕ, k < leastJ_of hA hV → ¬ critJ A V k := by
  classical exact fun k hk => Nat.find_min (leastJ_exists hA hV) hk

lemma leastJ_H_le {A V : ℝ} (hA : 0 < A) (hV : 0 < V) :
    HLoss (A * (leastJ_of hA hV : ℝ) / V) ≤ (leastJ_of hA hV : ℝ) - 2 := by
  linarith [(leastJ_spec hA hV).2]

lemma leastJ_ge_four {A V : ℝ} (hA : 0 < A) (hV : 0 < V) :
    4 ≤ leastJ_of hA hV := (leastJ_spec hA hV).1

/-! ### Residual prime polynomials, deterministic cover, and L² bounds -/

noncomputable def dOv (η h : ℝ) (p : ℕ) : ℂ :=
  (((Real.exp (-(η * Real.log (p : ℝ))) - Real.exp (-(2 * Real.log (p : ℝ))) -
      gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ)

noncomputable def UOv (D η h : ℝ) (i : ℕ) : ℕ →₀ ℂ :=
  ∑ p ∈ PLayer D i, Finsupp.single p (dOv η h p)

noncomputable def PLong0 (D w : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp w⌋₊).filter Nat.Prime

noncomputable def PLongJ (w : ℝ) (j : ℕ) : Finset ℕ :=
  primeBlock ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)

noncomputable def dLong (η h : ℝ) (p : ℕ) : ℂ :=
  ((-(gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) : ℝ) : ℂ)

noncomputable def ULong0 (D η w h : ℝ) (i : ℕ) : ℕ →₀ ℂ :=
  ∑ p ∈ PLong0 D w i, Finsupp.single p (dLong η h p)

noncomputable def ULongJ (η w h : ℝ) (j : ℕ) : ℕ →₀ ℂ :=
  ∑ p ∈ PLongJ w j, Finsupp.single p (dLong η h p)

noncomputable def gwTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (η h t : ℝ) (n : ℕ) : ℂ :=
  ((gwWeight η h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
    (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod q) * dirWave n t

private lemma gwWeight_eq_bs (η h y : ℝ) (hy : 0 < y) (hyh : y ≤ h) :
    gwWeight η h y = y * (if |y| ≤ h then 2 * Real.pi *
      ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0) / (2 * Real.pi) := by
  unfold gwWeight
  rw [abs_of_pos hy, ite_eq_left hyh, ite_eq_left hyh]
  field_simp [Real.pi_ne_zero]

private lemma primeAmp_eq_exp_div_sqrt {η : ℝ} {p : ℕ} (hp : 0 < p) :
    primeAmp η p = Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_sub]
  congr 1; ring

private lemma primeAmp_sq_eq_exp_div {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [primeAmp_eq_exp_div_sqrt hp, div_pow, ← Real.exp_nat_mul, Real.sq_sqrt hp0.le]
  congr 2; push_cast; ring

private lemma primeAmp_sq_eq_rpow {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = (p : ℝ) ^ (-(1 + 2 * η)) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1; push_cast; ring

private lemma PLong0_disjoint_PLayer (D w : ℝ) (i : ℕ) :
    Disjoint (PLayer D i) (PLong0 D w i) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

private lemma PLongJ_disjoint_PLayer {D w : ℝ} {i j : ℕ}
    (hz_w : D / (LLayer D i) ^ 4 < w) (hj : 1 ≤ j) :
    Disjoint (PLayer D i) (PLongJ w j) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨hpr, hgt, _⟩ := mem_primeBlock.mp hp2
  have hp_le : (p : ℝ) ≤ zLayer D i :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have hlp : Real.log (p : ℝ) ≤ D / (LLayer D i) ^ 4 := by
    rw [zLayer] at hp_le
    have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
    rwa [Real.log_exp] at this
  have hw0 : 0 < w := lt_of_le_of_lt (by have := hlp; linarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)]) hz_w
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

private lemma PLongJ_pairwise_disjoint {w : ℝ} (hw : 0 < w) (J : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ) (PLongJ w) := by
  intro j1 _ j2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨_, h1l, h1r⟩ := mem_primeBlock.mp hp1
  obtain ⟨_, h2l, h2r⟩ := mem_primeBlock.mp hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (((j1 + 1 : ℕ) : ℝ)) ≤ (j2 : ℝ) := by exact_mod_cast hlt
    have : (((j1 + 1 : ℕ) : ℝ) * w) ≤ (j2 : ℝ) * w := mul_le_mul_of_nonneg_right hle hw.le
    linarith
  · have hle : (((j2 + 1 : ℕ) : ℝ)) ≤ (j1 : ℝ) := by exact_mod_cast hgt
    have : (((j2 + 1 : ℕ) : ℝ) * w) ≤ (j1 : ℝ) * w := mul_le_mul_of_nonneg_right hle hw.le
    linarith

private lemma gw_sum_split {q : ℕ} (χ : DirichletCharacter ℂ q) {D η w : ℝ}
    {i J : ℕ} (hD : 10 ≤ D) (hw : 0 < w) (hz_w : D / (LLayer D i) ^ 4 < w) (hJ : 4 ≤ J) (t : ℝ) :
    let h : ℝ := (J : ℝ) * w
    let S_sq_long : Finset ℕ := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    let S_hi : Finset ℕ := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) +
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
  intro h S_sq_long S_hi
  have hD0 : 0 < D := by linarith
  have hz_lt_ew : zLayer D i < Real.exp w := Real.exp_lt_exp.mpr hz_w
  have hew_le_eh2 : Real.exp w ≤ Real.exp (h / 2) := by
    apply Real.exp_le_exp.mpr
    dsimp [h]
    have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have heh2_le_eh : Real.exp (h / 2) ≤ Real.exp h := by
    apply Real.exp_le_exp.mpr
    dsimp [h]
    have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hfl_z_w : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp w⌋₊ := Nat.floor_mono hz_lt_ew.le
  have hfl_z_h2 : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp (h / 2)⌋₊ := Nat.floor_mono (hz_lt_ew.le.trans hew_le_eh2)
  have hfl_w_h : ⌊Real.exp w⌋₊ ≤ ⌊Real.exp h⌋₊ := Nat.floor_mono (hew_le_eh2.trans heh2_le_eh)
  have hfl_z_h : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp h⌋₊ := hfl_z_w.trans hfl_w_h
  set S_h := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hdrop : ∑ n ∈ S_h, gwTerm χ η h t n = ∑ n ∈ S_h.filter IsPrimePow, gwTerm χ η h t n := by
    rw [← Finset.sum_filter_add_sum_filter_not S_h IsPrimePow]
    have h0 : ∑ n ∈ S_h.filter (fun n => ¬ IsPrimePow n), gwTerm χ η h t n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnp : ¬ IsPrimePow n := (Finset.mem_filter.mp hn).2
      have hvm : ArithmeticFunction.vonMangoldt n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
      simp [gwTerm, hvm]
    rw [h0, add_zero]
  rw [hdrop, ← Finset.sum_filter_add_sum_filter_not (S_h.filter IsPrimePow) Nat.Prime]
  have hpr_eq : (S_h.filter IsPrimePow).filter Nat.Prime = S_h.filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.isPrimePow⟩, h3⟩⟩
  rw [hpr_eq]
  have hnp_split : ∑ n ∈ (S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime), gwTerm χ η h t n =
      (∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2),
        gwTerm χ η h t n) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime))
      (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, S_hi, S_h, Finset.mem_Icc]
    constructor
    · intro ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, hnsq⟩
      refine ⟨⟨h2, hle⟩, h2, hpp, hnp, fun p hpn hp hsq => hnsq ⟨p, hpn, hp, hsq⟩⟩
    · intro ⟨⟨h2, hle⟩, _, hpp, hnp, hnsq⟩
      refine ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, fun ⟨p, hpn, hp, hsq⟩ => hnsq p hpn hp hsq⟩
  rw [hnp_split]
  have hpr_part : ∑ p ∈ S_h.filter Nat.Prime, gwTerm χ η h t p =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_h.filter Nat.Prime) (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : (S_h.filter Nat.Prime).filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_h, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h⟩, hp⟩, hle⟩⟩
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊))
      (fun p => p ≤ ⌊Real.exp w⌋₊)]
    have h2 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => p ≤ ⌊Real.exp w⌋₊) =
        PLong0 D w i := by
      ext p; simp only [Finset.mem_filter, S_h, PLong0, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨⟨⟨_, _⟩, hpr⟩, hgt⟩, hle⟩; exact ⟨⟨by omega, hle⟩, hpr⟩
      · intro ⟨⟨hgt, hle⟩, hpr⟩; exact ⟨⟨⟨⟨hpr.two_le, hle.trans hfl_w_h⟩, hpr⟩, by omega⟩, hle⟩
    have h3 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => ¬ p ≤ ⌊Real.exp w⌋₊) =
        (Finset.Ico 1 J).biUnion (PLongJ w) := by
      ext p
      simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico,
        PLongJ, mem_primeBlock]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, hpr⟩, _⟩, hgt⟩
        have hew_lt : Real.exp w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (by omega)
        have hw_lt : w < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hew_lt; rwa [Real.log_exp] at this
        have hp_le_eh : (p : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hlp_le : Real.log (p : ℝ) ≤ h := by
          have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le_eh; rwa [Real.log_exp] at this
        have h1_lt : (1 : ℝ) < Real.log (p : ℝ) / w := (one_lt_div hw).mpr hw_lt
        have hle_J : Real.log (p : ℝ) / w ≤ (J : ℝ) := (div_le_iff₀ hw).mpr hlp_le
        let k := ⌈Real.log (p : ℝ) / w⌉₊
        have hk2 : 2 ≤ k := by
          have : 1 < k := Nat.lt_ceil.mpr (by exact_mod_cast h1_lt)
          omega
        have hkJ : k ≤ J := Nat.ceil_le.mpr hle_J
        refine ⟨k - 1, ⟨by omega, by omega⟩, hpr, ?_, ?_⟩
        · have hlt : k - 1 < k := by omega
          have := Nat.lt_ceil.mp hlt
          exact (lt_div_iff₀ hw).mp this
        · have hadd : k - 1 + 1 = k := by omega
          rw [hadd]
          exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
      · intro ⟨j, ⟨hj1, hjJ⟩, hpr, hgt, hle⟩
        have hlp_le_h : Real.log (p : ℝ) ≤ h := by
          have hleJ : (((j + 1 : ℕ) : ℝ)) ≤ (J : ℝ) := by exact_mod_cast hjJ
          exact hle.trans (mul_le_mul_of_nonneg_right hleJ hw.le)
        have hp_le_eh : (p : ℝ) ≤ Real.exp h := by
          have := Real.exp_le_exp.mpr hlp_le_h
          rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hw_lt : w < Real.log (p : ℝ) := by
          have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          nlinarith
        have hew_lt : Real.exp w < (p : ℝ) := by
          have := Real.exp_lt_exp.mpr hw_lt
          rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hgt_w : ⌊Real.exp w⌋₊ < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hew_lt
        have hgt_z : ⌊zLayer D i⌋₊ < p := lt_of_le_of_lt hfl_z_w hgt_w
        refine ⟨⟨⟨⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_le_eh⟩, hpr⟩, by omega⟩, by omega⟩
    rw [h2, h3, Finset.sum_biUnion (PLongJ_pairwise_disjoint hw J), add_assoc]
  have hsq_part : ∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2), gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) := by
    let S_sq_pr := (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    have hbij : ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2) = S_sq_pr.image (fun p => p ^ 2) := by
      ext n
      simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_image, S_sq_pr]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, _⟩, _⟩, ⟨p, _, hp, hsq⟩⟩
        subst hsq
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hp2_le : (p : ℝ) ^ 2 ≤ (Real.exp (h / 2)) ^ 2 := by
            simpa [hsq_eq] using hp2_eh
          nlinarith [Real.exp_pos (h / 2), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        exact ⟨p, ⟨⟨hp.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_eh2⟩, hp⟩, rfl⟩
      · intro ⟨p, ⟨⟨_, hle⟩, hp⟩, hsq⟩
        subst hsq
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          push_cast
          rw [← hsq_eq]
          exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_eh2 2
        have hp2_ge : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        have hnp : ¬ (p ^ 2).Prime := Nat.Prime.not_prime_pow (by norm_num)
        refine ⟨⟨⟨⟨hp2_ge, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp2_eh⟩, hp.isPrimePow.pow (by norm_num)⟩, hnp⟩,
          ⟨p, by have := hp.two_le; nlinarith, hp, rfl⟩⟩
    rw [hbij, Finset.sum_image (fun x _ y _ hxy => by
      have : x * x = y * y := by simpa [sq] using hxy
      nlinarith)]
    rw [← Finset.sum_filter_add_sum_filter_not S_sq_pr (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : S_sq_pr.filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h2⟩, hp⟩, hle⟩⟩
    have h2 : S_sq_pr.filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊) = S_sq_long := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, S_sq_long, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨⟨_, hle⟩, hp⟩, hgt⟩; exact ⟨⟨by omega, hle⟩, hp⟩
      · intro ⟨⟨hgt, hle⟩, hp⟩; exact ⟨⟨⟨hp.two_le, hle⟩, hp⟩, by omega⟩
    rw [h1, h2]
  rw [hpr_part, hsq_part]
  ring

private lemma gwTerm_prime {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t p = ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  congr 2
  exact_mod_cast (show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) = gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by
    field_simp [hl0])

private lemma gwTerm_prime_sq {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t (p ^ 2) = ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
      χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
    push_cast; exact Real.sqrt_sq hp0.le
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, hlog2, hsq]
  congr 2
  exact_mod_cast (show gwWeight η h (2 * Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (2 * Real.log (p : ℝ) * (p : ℝ)) = gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) by
    field_simp [hl0, hp0.ne'])

private lemma flag_true_num_tail {D η c : ℝ} (hD : 10 ≤ D) (hc : 0 < c)
    (hη_lo : c / D ≤ η) (hη_hi : η ≤ 1 / 4) {i : ℕ} (hLi : 10 ≤ LLayer D i)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ zLayer D i < (p : ℝ)) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ 8 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
  have hD0 : 0 < D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_pos : 0 < LLayer D i := by linarith
  have hL1 : 1 ≤ LLayer D i := by linarith
  have hlogz_pos : 0 < D / (LLayer D i) ^ 4 := by positivity
  have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr hlogz_pos
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)]
  have hpart2 : ∑ p ∈ P.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤ 2 :=
    sum_prime_tail_damped_le hη_pos hη_hi _ fun p hp => by
      obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
      exact ⟨(hP p hpP).1, lt_of_not_ge hgt⟩
  have hpart1 : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
      6 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
    by_cases hcmp : D / (LLayer D i) ^ 4 ≤ 1 / η
    · have hle_inv : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
          ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := (hP p (Finset.mem_filter.mp hp).1).1
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hlogz_eq : Real.log (zLayer D i) = D / (LLayer D i) ^ 4 := Real.log_exp _
      have h2 := sum_inv_prime_gt_le (B := 1 / η) hz1 (by rwa [hlogz_eq])
        (P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)) fun p hp => by
          obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
          exact ⟨(hP p hpP).1, (hP p hpP).2, hle⟩
      rw [hlogz_eq] at h2
      have hratio : (1 / η) / (D / (LLayer D i) ^ 4) ≤ (LLayer D i) ^ 4 / c := by
        have h1 : 1 / η ≤ D / c := by
          rw [div_le_div_iff₀ hη_pos hc]
          have hmul := mul_le_mul_of_nonneg_left hη_lo hD0.le
          rw [mul_div_cancel₀ _ hD0.ne'] at hmul
          linarith
        have h2' := div_le_div_of_nonneg_right h1 hlogz_pos.le
        refine h2'.trans_eq ?_
        field_simp [hc.ne', hD0.ne', hL_pos.ne']
      have hlog_ratio : Real.log ((1 / η) / (D / (LLayer D i) ^ 4)) ≤ 4 * Real.log (LLayer D i) + |Real.log c| := by
        have hpos_l : 0 < (1 / η) / (D / (LLayer D i) ^ 4) := div_pos (by positivity) hlogz_pos
        have hl1 := Real.log_le_log hpos_l hratio
        rw [Real.log_div (by positivity) hc.ne', Real.log_pow] at hl1
        have : -Real.log c ≤ |Real.log c| := neg_le_abs _
        push_cast at hl1
        linarith
      linarith [hle_inv.trans h2]
    · have hemp : P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
        have hgt := (hP p hpP).2
        rw [zLayer] at hgt
        have hl := Real.log_lt_log (Real.exp_pos _) hgt
        rw [Real.log_exp] at hl
        linarith
      rw [hemp, Finset.sum_empty]
      have hlogL_nn : 0 ≤ Real.log (LLayer D i) := Real.log_nonneg hL1
      linarith [abs_nonneg (Real.log c)]
  linarith

private lemma SVal_eq_sum_PLayer {q : ℕ} {D η ε : ℝ} (hD : 10 ≤ D) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
  have hB (j : ℕ) : dirEval q χ t (BPoly D η ε j) =
      ∑ p ∈ QLayer D j,
        (((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t +
          (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
    unfold BPoly layerBPoly
    rw [dirEval_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dirEval_add, dirEval_single, dirEval_single]
  have hdisj : Set.PairwiseDisjoint (Finset.range (i + 1) : Set ℕ) (QLayer D) := by
    intro j1 hj1 j2 hj2 hne
    have hpw := QLayer_pairwise_disjoint hD i
    rw [List.pairwise_map] at hpw
    have h1 := Finset.mem_range.mp hj1
    have h2 := Finset.mem_range.mp hj2
    have hlist : ∀ a b : ℕ, a < b → b < i + 1 → Disjoint (QLayer D a) (QLayer D b) := by
      intro a b hab hb
      have hm1 : a ∈ List.range (i + 1) := List.mem_range.mpr (lt_trans hab hb)
      have hm2 : b ∈ List.range (i + 1) := List.mem_range.mpr hb
      have hidx : List.Pairwise (fun x y => x < y) (List.range (i + 1)) := List.pairwise_lt_range
      -- Actually direct proof from QLayer definition is 5 lines!
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have ha0 : a ≠ 0 := fun h0 => by subst h0; rw [QLayer_zero_empty hD] at hpa; exact Finset.notMem_empty _ hpa
      have hb0 : b ≠ 0 := by omega
      unfold QLayer at hpa hpb
      rw [ite_eq_right ha0] at hpa
      rw [ite_eq_right hb0] at hpb
      have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
      have hmono : ⌊zLayer D a⌋₊ ≤ ⌊zLayer D (b - 1)⌋₊ :=
        Nat.floor_mono (zLayer_mono (by linarith) (by omega))
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlist j1 j2 hlt h2
    · exact (hlist j2 j1 hgt h1).symm
  unfold SVal
  simp_rw [hB]
  rw [← Finset.sum_biUnion hdisj, QLayer_biUnion_eq_PLayer hD i, Finset.sum_add_distrib]

private lemma residual_short_sq_le {q : ℕ} {C3BS D η V : ℝ} {i J : ℕ}
    (hC3BS : 0 < C3BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_hi : V ≤ 2 * LLayer D i) (hJ4 : 4 ≤ J) (hη0 : 0 < η)
    (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2) (hV0 : 0 < V)
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      |gwWeight η ((J : ℝ) * (D / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (D / V))) * (1 + HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let h : ℝ := (J : ℝ) * (D / V)
    (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS := by
  intro h
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  have h1pH1_h : (1 + HLoss (η * h)) / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rw [heq]; dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [hJH, div_pos hD0 hV0]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ p ∈ PLayer D i,
      ‖(((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t‖ ≤
        (1 : ℝ) / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpz : (p : ℝ) ≤ zLayer D i :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
      rw [zLayer] at hpz; have := Real.log_le_log hp0 hpz; rwa [Real.log_exp] at this
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith [hz_w, hJ4r]
    have hbs := hBS3 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    rw [norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
    set a1 := Real.exp (-(2 * η * Real.log (p : ℝ)))
    set a2 := Real.exp (-(4 * Real.log (p : ℝ)))
    set bw := gwWeight η h (2 * Real.log (p : ℝ))
    have habs_bs : |bw - (a1 - a2)| ≤ C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have e1 : -(η * (2 * Real.log (p : ℝ))) = -(2 * η * Real.log (p : ℝ)) := by ring
      have e2 : -(2 * (2 * Real.log (p : ℝ))) = -(4 * Real.log (p : ℝ)) := by ring
      simpa only [a1, a2, bw, e1, e2] using hbs
    have habs_diff : |a1 - bw| ≤ a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have htri : |a1 - bw| ≤ |bw - (a1 - a2)| + |a2| := by
        rw [show a1 - bw = -(bw - (a1 - a2)) + a2 by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [abs_of_pos (Real.exp_pos _)] at htri
      linarith
    have hexp4 : a2 / (2 * (p : ℝ)) ≤ 1 / ((p : ℝ) ^ 2) := by
      have h1 : a2 ≤ 1 / (p : ℝ) := by
        dsimp [a2]; rw [Real.exp_neg, one_div]
        apply inv_anti₀ hp0
        simpa [Real.exp_log hp0] using Real.exp_le_exp.mpr (show Real.log (p : ℝ) ≤ 4 * Real.log (p : ℝ) by linarith)
      calc a2 / (2 * (p : ℝ)) ≤ (1 / (p : ℝ)) / (2 * (p : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (1 / ((p : ℝ) ^ 2)) := by field_simp [hp0.ne']
        _ ≤ 1 / ((p : ℝ) ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
    have hsec : C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) ≤
        (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
      have hrew : C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) =
          C3BS * ((1 + HLoss (η * h)) / h) * (Real.log (p : ℝ) / (p : ℝ)) := by field_simp [hh0.ne', hp0.ne']
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left h1pH1_h hC3BS.le
      rw [mul_one_div] at h1
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg hl0.le hp0.le)
    calc |a1 - bw| / (2 * (p : ℝ))
        ≤ (a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h))) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right habs_diff (by positivity)
      _ = a2 / (2 * (p : ℝ)) + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) := add_div _ _ _
      _ ≤ 1 / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le ⌊zLayer D i⌋₊)
  have h2 : (C3BS / w) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 10 * C3BS := by
    have hsum := sum_log_div_prime_le_z (z := zLayer D i) (Real.one_le_exp (by positivity))
    rw [zLayer, Real.log_exp] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hC3BS.le hw0.le)
    refine hm.trans ?_
    have hrew : C3BS / w * (5 * (D / L ^ 4)) = 5 * C3BS * (V / L ^ 4) := by
      dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
    rw [hrew]
    have hVL4 : V / L ^ 4 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hV_hi, hLi, hL2, hL4eq]
    nlinarith
  linarith

private lemma residual_long_sq_le {q : ℕ} {C2BS D η V : ℝ} {i J : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hη0 : 0 < η) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (((J : ℝ) * (D / V)) / 2)⌋₊).filter Nat.Prime,
      gwTerm χ η ((J : ℝ) * (D / V)) t (p ^ 2)).re ≤
      C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log (LLayer D i)) := by
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  set S_sq_long := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_w : H1 / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, heq] using hJH
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [div_pos hD0 hV0]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hterm : ∀ p ∈ S_sq_long,
      ‖gwTerm χ η h t (p ^ 2)‖ ≤
        (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by
      have := Real.log_le_log hp0 hp_eh2; rw [Real.log_exp] at this; linarith
    have hbs := hBS2 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    have hgw_ub : gwWeight η h (2 * Real.log (p : ℝ)) ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) := by
      refine hbs.2.trans ?_
      apply mul_le_mul_of_nonneg_left _ hC2BS.le
      have h1m : 1 - 2 * Real.log (p : ℝ) / h ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ 2 * Real.log (p : ℝ) by linarith) hh0.le]
      have h1 : 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤
          2 * Real.log (p : ℝ) / h * H1 := by
        have hnn : 0 ≤ 2 * Real.log (p : ℝ) / h := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn h1m) hH1_pos.le
      have h2 : 2 * Real.log (p : ℝ) / h * H1 ≤ 2 * Real.log (p : ℝ) / w := by
        rw [show 2 * Real.log (p : ℝ) / h * H1 = 2 * Real.log (p : ℝ) * (H1 / h) by ring,
          div_eq_mul_inv (2 * Real.log (p : ℝ)) w]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hH1_w) (by linarith)
      change 1 + 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤ 1 + 2 * Real.log (p : ℝ) / w
      linarith
    rw [gwTerm_prime_sq χ hpr, norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hbs.1 (by positivity))]
    calc gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ))
        ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right hgw_ub (by positivity)
      _ = (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
          field_simp [hp0.ne', hw0.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv_sum : ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ 6 + 2 * (J : ℝ) + 6 * Real.log L := by
    have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogz_le : Real.log (zLayer D i) ≤ h / 2 := by
      rw [zLayer, Real.log_exp]; dsimp [h]; nlinarith [hz_w, hJ4r]
    have h1 := sum_inv_prime_gt_le hz1 hlogz_le S_sq_long fun p hp => by
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      refine ⟨hpr, (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1, ?_⟩
      have hle := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
      have := Real.log_le_log (by exact_mod_cast hpr.pos) hle; rwa [Real.log_exp] at this
    rw [zLayer, Real.log_exp] at h1
    have hratio : (h / 2) / (D / L ^ 4) ≤ (J : ℝ) * L ^ 3 := by
      have heq : (h / 2) / (D / L ^ 4) = ((J : ℝ) * L ^ 4) / (2 * V) := by
        dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      have : (J : ℝ) * L ^ 4 = (J : ℝ) * L ^ 3 * L := by ring
      nlinarith [hV_lo, show (0 : ℝ) < (J : ℝ) * L ^ 3 by positivity]
    have hlog_r : Real.log ((h / 2) / (D / L ^ 4)) ≤ (J : ℝ) + 3 * Real.log L := by
      have h1' := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul hJ0.ne' (by positivity), Real.log_pow] at h1'
      have hlogJ : Real.log (J : ℝ) ≤ (J : ℝ) := by linarith [Real.log_le_sub_one_of_pos hJ0]
      push_cast at h1'; linarith
    linarith
  have hlog_sum : ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (h / 2) := by
    have hsub : S_sq_long ⊆ (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
      have hpr := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _)).trans
      (sum_log_div_prime_le_z (Real.one_le_exp (by linarith)))
    rwa [Real.log_exp] at h1
  have hpart1 : (C2BS / 2) * ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ C2BS * (3 + (J : ℝ) + 3 * Real.log L) := by
    have := mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ C2BS / 2); linarith
  have hpart2 : (C2BS / w) * ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ C2BS * (3 * (J : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_sum (div_nonneg hC2BS.le hw0.le)
    have heq : (C2BS / w) * (5 * (h / 2)) = C2BS * ((5 / 2 : ℝ) * (J : ℝ)) := by
      dsimp [h]; field_simp [hw0.ne']
    rw [heq] at hm; nlinarith [hC2BS, hJ0]
  linarith

lemma residual_deterministic_le
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V : ℝ} {i J : ℕ}
    (hq : 3 ≤ q) (hT : 10 ≤ T) (hbT : b ≤ T) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * T))
    (hη_lo : c / Real.log ((q : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b)) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let L : ℝ := LLayer D i
    let ε : ℝ := if flag then (1 : ℝ) else -1
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    RVal flag D η i χ t ≤
      V - 2 * V / (J : ℝ) + C_det * (1 + (J : ℝ) + Real.log L) +
      (dirEval q χ t (UOv D η h i)).re +
      (dirEval q χ t (ULong0 D η w h i)).re +
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
  intro D L ε w h C_det
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_le_2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
  have hV_le_4D : V ≤ 4 * D := by linarith
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hV0]; linarith
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hh_ge1 : 1 ≤ h := by dsimp [h]; nlinarith
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]
    rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hL4 : V < L ^ 4 := by nlinarith [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left hL4 hD0
  have hH1_eq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, hH1_eq] using hJH
  have h1pH1_h : (1 + H1) / h ≤ 1 / w := by
    dsimp [h]
    rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hw0]
    nlinarith
  have hH1_h_le_VD : H1 / h ≤ V / D := by
    dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) hD0]
    have h1 : V * ((J : ℝ) * (D / V)) = (J : ℝ) * D := by field_simp [hV0.ne']
    rw [h1]
    nlinarith [hD0, hH1_le]
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + 2 := by
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_nonneg ht_nn]; linarith [ht.2]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * T)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * T) := by
          rw [show (q : ℝ) * (3 * T) = 3 * ((q : ℝ) * T) by ring, Real.log_mul (by norm_num) (by positivity)]
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ V - 2 * V / (J : ℝ) + 8 := by
    have hD_H1 : D * H1 / h ≤ V - 2 * V / (J : ℝ) := by
      have hl : D * H1 / h = H1 * (V / (J : ℝ)) := by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hJ0.ne']
      rw [hl]
      have h1 := mul_le_mul_of_nonneg_right hH1_le (div_nonneg hV0.le hJ0.le)
      refine h1.trans_eq ?_
      field_simp [hJ0.ne']
    have h2_H1 : 2 * H1 / h ≤ 8 := by
      have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
      linarith [show 2 * H1 / h = 2 * (H1 / h) by ring]
    have hDt_split : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ D * H1 / h + 2 * H1 / h := by
      have h1 := mul_le_mul_of_nonneg_right hDt_le (div_nonneg hH1_pos.le hh0.le)
      linarith [show Real.log ((q : ℝ) * (2 + |t|)) * H1 / h = Real.log ((q : ℝ) * (2 + |t|)) * (H1 / h) by ring,
        show (D + 2) * (H1 / h) = D * H1 / h + 2 * H1 / h by ring]
    linarith
  have hCGW_term : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 9 * CGW := by
    rw [mul_comm 9 CGW]
    apply mul_le_mul_of_nonneg_left _ hCGW.le
    have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
    have h2 : (1 + H1) / h ^ 2 ≤ 4 := by
      calc (1 + H1) / h ^ 2 = ((1 + H1) / h) / h := by ring
        _ ≤ (1 / w) / 1 := div_le_div₀ (by positivity) h1pH1_h zero_lt_one hh_ge1
        _ = 1 / w := div_one _
        _ ≤ 4 := by rw [div_le_iff₀ hw0]; linarith
    linarith
  have hGW_inst := hGW q χ η h t hq hprim hη0 (by linarith) hh0
  dsimp only at hGW_inst
  change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
    Real.log ((q : ℝ) * (2 + |t|)) * H1 / h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
      CGW * (1 + H1 / h + (1 + H1) / h ^ 2) at hGW_inst
  have hsplit := gw_sum_split χ (η := η) hD hw0 hz_w hJ4 t
  dsimp only at hsplit
  have hBS_h := hBS η h hη0 (by linarith) hh0
  dsimp only at hBS_h
  have hS_decomp : SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) :=
    SVal_eq_sum_PLayer hD i χ t
  have hlong0_eq : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p) = dirEval q χ t (ULong0 D η w h i) := by
    unfold ULong0
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, gwTerm_prime χ hpr]
    unfold dLong; push_cast; ring
  have hlongJ_eq : ∀ j ∈ Finset.Ico 1 J,
      -(∑ p ∈ PLongJ w j, gwTerm χ η h t p) = dirEval q χ t (ULongJ η w h j) := by
    intro j _
    unfold ULongJ
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_primeBlock.mp hp).1
    rw [dirEval_single, gwTerm_prime χ hpr]
    unfold dLong; push_cast; ring
  have hlin_short_eq : -(∑ p ∈ PLayer D i, gwTerm χ η h t p) -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) =
      dirEval q χ t (UOv D η h i) +
      ∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t := by
    unfold UOv
    rw [dirEval_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, gwTerm_prime χ hpr, primeAmp_eq_exp_div_sqrt hpr.pos]
    unfold dOv; push_cast; ring
  have hlin_err_le : (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ p ∈ PLayer D i, ‖((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t‖ ≤ ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      rw [norm_mul, norm_mul, norm_dirWave hpr.one_le, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-(2 * Real.log (p : ℝ))) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]
      rw [hexp]
      have hs1 : 1 ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt hp1
      exact div_le_self (by positivity) hs1
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le ⌊zLayer D i⌋₊))
  have hshort_sq_le : (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS :=
    residual_short_sq_le hC3BS hD hLi hV_hi hJ4 hη0 hJH hV0
      (fun y hy hyh => (hBS_h y hy hyh).2.2) χ t
  have hlong_sq_le : -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime,
      gwTerm χ η h t (p ^ 2)).re ≤ C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) :=
    residual_long_sq_le hC2BS hD hLi hV_lo hV_hi hJ4 hη0 hJH
      (fun y hy hyh => let h' := hBS_h y hy hyh; ⟨h'.1, h'.2.1⟩) χ t
  have hhi_le : -(∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      gwTerm χ η h t n).re ≤ 8 * C2BS * (J : ℝ) := by
    set S_hi := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm : ∀ n ∈ S_hi,
        ‖gwTerm χ η h t n‖ ≤ (C2BS * (J : ℝ)) *
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) := by
      intro n hn
      have hIcc := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_eh : (n : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln_h : Real.log (n : ℝ) ≤ h := by
        have := Real.log_le_log hnp hn_eh; rwa [Real.log_exp] at this
      have hbs := hBS_h (Real.log (n : ℝ)) hl0 hln_h
      have hgw_ub : gwWeight η h (Real.log (n : ℝ)) ≤ C2BS * (J : ℝ) := by
        refine hbs.2.1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hH1_rfl : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
        rw [hH1_rfl]
        have hf0 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hl0.le hh0.le
        have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_h
        have hpr_le : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith only [hf0, hf1]
        nlinarith only [hH1_pos, hH1_le, hpr_le]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega : 1 ≤ n), mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hbs.1 ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl0.le (Real.sqrt_nonneg _)))]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hgw_ub (by positivity)
    calc ∑ n ∈ S_hi, ‖gwTerm χ η h t n‖
        ≤ ∑ n ∈ S_hi, (C2BS * (J : ℝ)) *
            (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (C2BS * (J : ℝ)) * ∑ n ∈ S_hi,
            ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ (C2BS * (J : ℝ)) * 8 := mul_le_mul_of_nonneg_left (sum_higher_primePow_le _) (by positivity)
      _ = 8 * C2BS * (J : ℝ) := by ring
  unfold RVal
  rw [YVal_eq_neg_log_add hGRH flag χ hη0 hη_hi t]
  have hre_split : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re =
      -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re -
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime, gwTerm χ η h t (p ^ 2)).re -
      (∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
        (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2), gwTerm χ η h t n).re := by
    rw [hsplit]
    simp only [Complex.add_re]; ring
  have hre_long0 : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re = (dirEval q χ t (ULong0 D η w h i)).re := by
    rw [← Complex.neg_re, hlong0_eq]
  have hre_longJ : -(∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re =
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Complex.neg_re, hlongJ_eq j hj]
  have hre_lin : -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re =
      (dirEval q χ t (UOv D η h i)).re +
      (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t).re := by
    have := congrArg Complex.re hlin_short_eq
    simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using this
  have hS_re : (SVal D η ε i χ t).re =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
    rw [hS_decomp, Complex.add_re]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  cases flag
  · dsimp only [ε] at hS_re
    simp only [Bool.false_eq_true, ite_false, add_zero] at hS_re ⊢
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [gwTerm_prime_sq χ hpr, primeAmp_sq_eq_exp_div hpr.pos]
        push_cast; ring
      simpa only [Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    dsimp only [C_det]
    have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]
  · dsimp only [ε] at hS_re
    simp only [ite_true] at hS_re ⊢
    have hnum := log_norm_LFunction_sq_le (t := t) χ hη0 hη_hi (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D / L ^ 4))
      (flag_true_num_tail hD hc hη_lo hη_hi hLi)
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re +
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) +
          (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hχ2 : (χ (p : ZMod q)) ^ 2 = χ ((p ^ 2 : ℕ) : ZMod q) := by
          push_cast; rw [map_pow]
        have hdw2 : dirWave p (2 * t) = dirWave (p ^ 2) t := by
          unfold dirWave
          have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
          have hp0r : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hp2_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hpr.ne_zero
          rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp2_ne]
          have hlog : Complex.log ((p ^ 2 : ℕ) : ℂ) = 2 * Complex.log (p : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0r.le]
            push_cast; rw [Real.log_pow]; push_cast; ring
          rw [hlog]; congr 1; push_cast; ring
        rw [gwTerm_prime_sq χ hpr, ← primeAmp_sq_eq_rpow hpr.pos, primeAmp_sq_eq_exp_div hpr.pos, hχ2, hdw2]
        push_cast; ring
      simpa only [Complex.add_re, Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    have hnum' : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re +
        (8 + 8 * Real.log L + 2 * |Real.log c|) + 5 := by
      simpa only [lineS, PLayer, zLayer] using hnum
    dsimp only [C_det]
    have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) +
        (8 + 8 * Real.log L + 2 * |Real.log c|) + 5 ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hnum', hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]

lemma residual_cover
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V : ℝ} {i J : ℕ}
    (hq : 3 ≤ q) (hT : 10 ≤ T) (hbT : b ≤ T) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * T))
    (hη_lo : c / Real.log ((q : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ))
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b))
    (hR : V < RVal flag (Real.log ((q : ℝ) * T)) η i χ t) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ := by
  intro D w h
  have hdet := residual_deterministic_le hCGW hC2BS hC3BS hGW hBS hGRH hq hT hbT hc hD hη_lo hη_hi
    hLi hV_lo hV_hi hJ4 hJH flag χ hprim ht
  dsimp only at hdet
  have hsum_gt : V / (J : ℝ) <
      ‖dirEval q χ t (UOv D η h i)‖ + ‖dirEval q χ t (ULong0 D η w h i)‖ +
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ := by
    have h1 : (dirEval q χ t (UOv D η h i)).re ≤ ‖dirEval q χ t (UOv D η h i)‖ := Complex.re_le_norm _
    have h2 : (dirEval q χ t (ULong0 D η w h i)).re ≤ ‖dirEval q χ t (ULong0 D η w h i)‖ := Complex.re_le_norm _
    have h3 : ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re ≤
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ :=
      Finset.sum_le_sum fun j _ => Complex.re_le_norm _
    have h2V : 2 * V / (J : ℝ) = 2 * (V / (J : ℝ)) := by ring
    linarith only [hR, hdet, hdet_small, h1, h2, h3, h2V]
  by_contra hnone
  have h1 : ‖dirEval q χ t (UOv D η h i)‖ ≤ V / (16 * (J : ℝ)) :=
    le_of_not_gt fun hc1 => hnone (Or.inl hc1)
  have h2 : ‖dirEval q χ t (ULong0 D η w h i)‖ ≤ V / (16 * (J : ℝ)) :=
    le_of_not_gt fun hc2 => hnone (Or.inr (Or.inl hc2))
  have h3 : ∀ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤
      V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := fun j hj =>
    le_of_not_gt fun hc3 => hnone (Or.inr (Or.inr ⟨j, hj, hc3⟩))
  have hinv_d : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((d : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun j => J - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
        dsimp only at heq
        omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        refine ⟨J - d, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · dsimp only; omega
    rw [hbij]
    have hsplit_1 : Finset.Icc 1 (J - 1) = insert 1 (Finset.Icc 2 (J - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_1, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one]
    linarith [sum_inv_sq_Icc_le (J - 1)]
  have h3sum : ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤ 2 * (V / (16 * (J : ℝ))) := by
    calc ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖
        ≤ ∑ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum h3
      _ = (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (V / (16 * (J : ℝ))) * 2 := mul_le_mul_of_nonneg_left hinv_d (by
          have hV0 : 0 < V := by linarith
          have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
          positivity)
      _ = 2 * (V / (16 * (J : ℝ))) := by ring
  have hVJ_pos : 0 < V / (J : ℝ) := div_pos (by linarith) (by exact_mod_cast (show 0 < J by omega))
  have h16 : V / (16 * (J : ℝ)) = (1 / 16 : ℝ) * (V / (J : ℝ)) := by ring
  linarith

lemma UOv_l2_bounds {C3BS D η V : ℝ} {i J : ℕ}
    (hC3BS : 0 < C3BS) (hD : 10 ≤ D) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer D i) (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      |gwWeight η ((J : ℝ) * (D / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (D / V))) * (1 + HLoss (η * ((J : ℝ) * (D / V))))) :
    let L := LLayer D i
    let h := (J : ℝ) * (D / V)
    (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ) ≤ 10 * C3BS / L ^ 3) ∧
    (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 20 * C3BS ^ 2 / L ^ 6) := by
  intro L h
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  set w : ℝ := D / V
  have hw0 : 0 < w := div_pos hD0 hV0
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have : V < L ^ 4 := by nlinarith [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left this hD0
  have h1pH1_h : (1 + HLoss (η * h)) / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rw [heq]
    dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [hJH, div_pos hD0 hV0]
  have hd_le : ∀ p ∈ PLayer D i, ‖dOv η h p‖ ≤ (C3BS / w) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpz : (p : ℝ) ≤ zLayer D i :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
      rw [zLayer] at hpz
      have := Real.log_le_log hp0 hpz; rwa [Real.log_exp] at this
    have hlp_h : Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith [hz_w, hJ4r]
    have hbs := hBS3 (Real.log (p : ℝ)) hl0 hlp_h
    unfold dOv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hp0), abs_sub_comm]
    calc |gwWeight η h (Real.log (p : ℝ)) - (Real.exp (-(η * Real.log (p : ℝ))) - Real.exp (-(2 * Real.log (p : ℝ))))| /
          Real.sqrt (p : ℝ)
        ≤ C3BS * (Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / Real.sqrt (p : ℝ) :=
          div_le_div_of_nonneg_right hbs (Real.sqrt_nonneg _)
      _ = C3BS * ((1 + HLoss (η * h)) / h) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by ring
      _ ≤ (C3BS / w) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left h1pH1_h hC3BS.le
          rw [mul_one_div] at h1
          exact mul_le_mul_of_nonneg_right h1 (div_nonneg hl0.le (Real.sqrt_nonneg _))
  have hsum_log : ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (D / L ^ 4) := by
    have h1 := sum_log_div_prime_le_z (z := zLayer D i) (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D / L ^ 4))
    rwa [zLayer, Real.log_exp] at h1
  constructor
  · calc ∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ PLayer D i, (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have h1 := div_le_div_of_nonneg_right (hd_le p hp) (Real.sqrt_nonneg (p : ℝ))
          refine h1.trans_eq ?_
          rw [mul_div_assoc, div_div, Real.mul_self_sqrt hp0.le]
      _ = (C3BS / w) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (C3BS / w) * (5 * (D / L ^ 4)) := mul_le_mul_of_nonneg_left hsum_log (by positivity)
      _ = 5 * C3BS * (V / L ^ 4) := by dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
      _ ≤ 10 * C3BS / L ^ 3 := by
          have h1 : V / L ^ 4 ≤ 2 / L ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 2 * L ^ 4 = 2 * L * L ^ 3 := by ring
            nlinarith [hV_hi, show (0 : ℝ) < L ^ 3 by positivity]
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5 * C3BS)
          linarith [show 5 * C3BS * (2 / L ^ 3) = 10 * C3BS / L ^ 3 by ring]
  · calc ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2
        ≤ ∑ p ∈ PLayer D i, (C3BS / w) ^ 2 * (D / L ^ 4) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
          have hpz : (p : ℝ) ≤ zLayer D i :=
            (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
            rw [zLayer] at hpz
            have := Real.log_le_log hp0 hpz; rwa [Real.log_exp] at this
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hd_le p hp) 2
          rw [mul_pow, div_pow (Real.log (p : ℝ)), Real.sq_sqrt hp0.le] at hsq
          refine hsq.trans ?_
          have hrew : (C3BS / w) ^ 2 * (Real.log (p : ℝ) ^ 2 / (p : ℝ)) =
              (C3BS / w) ^ 2 * Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlp_z (sq_nonneg _))
            (div_nonneg hl0.le hp0.le)
      _ = (C3BS / w) ^ 2 * (D / L ^ 4) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (C3BS / w) ^ 2 * (D / L ^ 4) * (5 * (D / L ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum_log (by positivity)
      _ = 5 * C3BS ^ 2 * (V / L ^ 4) ^ 2 := by dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
      _ ≤ 20 * C3BS ^ 2 / L ^ 6 := by
          have h1 : V / L ^ 4 ≤ 2 / L ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 2 * L ^ 4 = 2 * L * L ^ 3 := by ring
            nlinarith [hV_hi, show (0 : ℝ) < L ^ 3 by positivity]
          have h2 : (V / L ^ 4) ^ 2 ≤ (2 / L ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * C3BS ^ 2)
          refine this.trans_eq ?_; ring

lemma ULong0_l2_bound {C2BS D η V : ℝ} {i J : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V))))) :
    let L := LLayer D i
    let w := D / V
    let h := (J : ℝ) * w
    ∑ p ∈ PLong0 D w i, ‖dLong η h p‖ ^ 2 ≤ 4 * C2BS ^ 2 * (8 + 6 * Real.log L) := by
  intro L w h
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hw0 : 0 < w := div_pos hD0 hV0
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hH_le : HLoss (η * h) ≤ (J : ℝ) - 2 := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rwa [heq]
  have hd_le : ∀ p ∈ PLong0 D w i, ‖dLong η h p‖ ^ 2 ≤ (4 * C2BS ^ 2) * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpw : (p : ℝ) ≤ Real.exp w := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have hlp_w : Real.log (p : ℝ) ≤ w := by
      have := Real.log_le_log hp0 hpw; rwa [Real.log_exp] at this
    have hlp_h : Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith
    have hbs := hBS2 (Real.log (p : ℝ)) hl0 hlp_h
    have hgw_le : gwWeight η h (Real.log (p : ℝ)) ≤ 2 * C2BS := by
      refine hbs.2.trans ?_
      have hfrac : Real.log (p : ℝ) / h ≤ 1 / (J : ℝ) := by
        dsimp [h]; rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hJ0]; nlinarith
      have h1m : 1 - Real.log (p : ℝ) / h ≤ 1 := by
        linarith [div_nonneg hl0.le hh0.le]
      have hprod : Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) ≤ 1 / (J : ℝ) :=
        (mul_le_of_le_one_right (div_nonneg hl0.le hh0.le) h1m).trans hfrac
      have hprod_nn : 0 ≤ Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) :=
        mul_nonneg (div_nonneg hl0.le hh0.le) (sub_nonneg.mpr ((div_le_one hh0).mpr hlp_h))
      have hH_prod : Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) * HLoss (η * h) ≤ 1 := by
        calc Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) * HLoss (η * h)
            ≤ (1 / (J : ℝ)) * (J : ℝ) := by
              have hHpos : 0 ≤ Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) := hprod_nn
              have h1 := mul_le_mul_of_nonneg_left (show HLoss (η * h) ≤ (J : ℝ) by linarith) hHpos
              have h2 := mul_le_mul_of_nonneg_right hprod hJ0.le
              linarith
          _ = 1 := one_div_mul_cancel hJ0.ne'
      nlinarith
    unfold dLong
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hbs.1 (Real.sqrt_nonneg _)),
      div_pow, Real.sq_sqrt hp0.le, div_eq_mul_inv]
    have hsq : gwWeight η h (Real.log (p : ℝ)) ^ 2 ≤ (2 * C2BS) ^ 2 :=
      pow_le_pow_left₀ hbs.1 hgw_le 2
    have := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hp0.le)
    linarith [show (2 * C2BS) ^ 2 = 4 * C2BS ^ 2 by ring]
  refine (Finset.sum_le_sum hd_le).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr (by positivity)
  have hz_w : Real.log (zLayer D i) ≤ w := by
    rw [zLayer, Real.log_exp]; dsimp [w]
    rw [div_le_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have : V ≤ L ^ 4 := by nlinarith [hLi, hV_hi, hL2, hL4eq]
    exact mul_le_mul_of_nonneg_left this hD0.le
  have hinv := sum_inv_prime_gt_le hz1 hz_w (PLong0 D w i) fun p hp => by
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    refine ⟨hpr, (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1, ?_⟩
    have hle := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have := Real.log_le_log (by exact_mod_cast hpr.pos) hle
    rwa [Real.log_exp] at this
  rw [zLayer, Real.log_exp] at hinv
  have hratio : w / (D / L ^ 4) ≤ 2 * L ^ 3 := by
    have heq : w / (D / L ^ 4) = L ^ 4 / V := by dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
    rw [heq, div_le_iff₀ hV0]
    have : 2 * L ^ 3 * V = L ^ 3 * (2 * V) := by ring
    nlinarith [hV_lo, show (0 : ℝ) < L ^ 3 by positivity]
  have hlog_r : Real.log (w / (D / L ^ 4)) ≤ 1 + 3 * Real.log L := by
    have h1 := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  linarith

lemma ULongJ_l2_bound {C2BS D η V : ℝ} {J j : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hη0 : 0 < η) (hV0 : 0 < V) (hV_4D : V ≤ 4 * D)
    (hJ4 : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V))))) :
    let w := D / V
    let h := (J : ℝ) * w
    let d : ℝ := ((J - j : ℕ) : ℝ)
    ∑ p ∈ PLongJ w j, ‖dLong η h p‖ ^ 2 ≤
      60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2 := by
  intro w h d
  have hD0 : 0 < D := by linarith
  have hw_ge : (1 / 4 : ℝ) ≤ w := by dsimp [w]; rw [le_div_iff₀ hV0]; linarith
  have hw0 : 0 < w := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hd_ge1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
  have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
  have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hH_le : HLoss (η * h) ≤ (J : ℝ) := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rw [heq]; linarith
  have hjd_ge_J : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * d := by
    have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [this, hd_eq]
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) * ((J : ℝ) - (j : ℝ) - 1) from
      mul_nonneg (by linarith) (by linarith [hd_ge1, hd_eq])]
  have hd_le : ∀ p ∈ PLongJ w j,
      ‖dLong η h p‖ ^ 2 ≤ (4 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * d ^ 2 / (J : ℝ) ^ 2) * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hpr, hgt, hle⟩ := mem_primeBlock.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hlp_h : Real.log (p : ℝ) ≤ h := by
      have hleJ : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
      exact hle.trans (mul_le_mul_of_nonneg_right hleJ hw0.le)
    have hbs := hBS2 (Real.log (p : ℝ)) hl0 hlp_h
    have hgw_le : gwWeight η h (Real.log (p : ℝ)) ≤ 2 * C2BS * (((j + 1 : ℕ) : ℝ) * d / (J : ℝ)) := by
      refine hbs.2.trans ?_
      have h1 : Real.log (p : ℝ) / h ≤ ((j + 1 : ℕ) : ℝ) / (J : ℝ) := by
        dsimp [h]; rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hJ0]; nlinarith
      have h2 : 1 - Real.log (p : ℝ) / h ≤ d / (J : ℝ) := by
        have hgt' : (j : ℝ) / (J : ℝ) ≤ Real.log (p : ℝ) / h := by
          dsimp [h]; rw [div_le_div_iff₀ hJ0 (mul_pos hJ0 hw0)]; nlinarith
        rw [hd_eq, sub_div, div_self hJ0.ne']
        linarith
      have hprod : Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) ≤
          ((j + 1 : ℕ) : ℝ) * d / (J : ℝ) ^ 2 := by
        have hm := mul_le_mul h1 h2 (sub_nonneg.mpr ((div_le_one hh0).mpr hlp_h)) (by positivity)
        refine hm.trans_eq ?_; ring
      have hprod_nn : 0 ≤ Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) :=
        mul_nonneg (div_nonneg hl0.le hh0.le) (sub_nonneg.mpr ((div_le_one hh0).mpr hlp_h))
      have hH_prod : Real.log (p : ℝ) / h * (1 - Real.log (p : ℝ) / h) * HLoss (η * h) ≤
          ((j + 1 : ℕ) : ℝ) * d / (J : ℝ) := by
        have hH_nn : 0 ≤ HLoss (η * h) := (HLoss_pos (mul_pos hη0 hh0)).le
        have hm := mul_le_mul hprod hH_le hH_nn (by positivity)
        refine hm.trans_eq ?_; field_simp [hJ0.ne']
      have h1_le : 1 ≤ ((j + 1 : ℕ) : ℝ) * d / (J : ℝ) := (one_le_div hJ0).mpr hjd_ge_J
      nlinarith
    unfold dLong
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hbs.1 (Real.sqrt_nonneg _)),
      div_pow, Real.sq_sqrt hp0.le, div_eq_mul_inv]
    have hsq := pow_le_pow_left₀ hbs.1 hgw_le 2
    have hm := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hp0.le)
    refine hm.trans_eq ?_; ring
  refine (Finset.sum_le_sum hd_le).trans ?_
  rw [← Finset.mul_sum]
  have hinv_le : ∑ p ∈ PLongJ w j, (p : ℝ)⁻¹ ≤ 15 / ((j + 1 : ℕ) : ℝ) := by
    have ha0 : 0 < (j : ℝ) * w := mul_pos (by linarith) hw0
    have hab : (j : ℝ) * w ≤ ((j + 1 : ℕ) : ℝ) * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hw0.le
    have h1 := sum_inv_prime_block_le ha0 hab
    have hratio : (((j + 1 : ℕ) : ℝ) * w) / ((j : ℝ) * w) = 1 + 1 / (j : ℝ) := by
      push_cast; field_simp [hw0.ne', (show (j : ℝ) ≠ 0 by linarith)]
    rw [hratio] at h1
    have hlog_le : Real.log (1 + 1 / (j : ℝ)) ≤ 1 / (j : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))
      linarith
    have hinv_jw : 1 / ((j : ℝ) * w) ≤ 4 / (j : ℝ) := by
      rw [div_le_div_iff₀ ha0 (by linarith)]
      nlinarith
    have hlog4_le : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have h4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsum_le : Real.log 4 * (1 / ((j : ℝ) * w) + Real.log (1 + 1 / (j : ℝ))) ≤ (15 / 2 : ℝ) / (j : ℝ) := by
      have hinner : 1 / ((j : ℝ) * w) + Real.log (1 + 1 / (j : ℝ)) ≤ 5 / (j : ℝ) := by
        linarith [show 4 / (j : ℝ) + 1 / (j : ℝ) = 5 / (j : ℝ) by ring]
      have hinner_nn : 0 ≤ 1 / ((j : ℝ) * w) + Real.log (1 + 1 / (j : ℝ)) :=
        (add_nonneg (by positivity) (Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / (j : ℝ) by positivity])))
      have hm := mul_le_mul hlog4_le hinner hinner_nn (by norm_num)
      refine hm.trans_eq ?_; ring
    have hj_j1 : (15 / 2 : ℝ) / (j : ℝ) ≤ 15 / ((j + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [this]; nlinarith
    exact h1.trans (hsum_le.trans hj_j1)
  have hm := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 4 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 * d ^ 2 / (J : ℝ) ^ 2)
  refine hm.trans_eq ?_
  have hj1_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hj1_ne, hJ0.ne']; ring

/-! ### `hybridAvg` monotonicity, Markov, and `weighted_tail_bound` -/

lemma continuous_dirEval {q : ℕ} (χ : DirichletCharacter ℂ q) {F : ℕ →₀ ℂ}
    (hF : ∀ n ∈ F.support, 1 ≤ n) : Continuous (fun t : ℝ => dirEval q χ t F) := by
  unfold dirEval
  exact continuous_finsetSum (f := fun (n : ℕ) (t : ℝ) => F n * χ (n : ZMod q) * dirWave n t)
    F.support fun n hn => continuous_const.mul (continuous_dirWave (hF n hn))

lemma continuous_SVal {q : ℕ} {D : ℝ} (hD : 10 ≤ D) (η ε : ℝ) (i : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => SVal D η ε i χ t) := by
  have heq : (fun t : ℝ => SVal D η ε i χ t) =
      fun t : ℝ =>
        (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
        (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
    ext t; exact SVal_eq_sum_PLayer hD i χ t
  rw [heq]
  exact (continuous_finsetSum (PLayer D i) fun p hp =>
      continuous_const.mul (continuous_dirWave (Finset.mem_filter.mp hp).2.one_le)).add
    (continuous_finsetSum (PLayer D i) fun p hp =>
      continuous_const.mul (continuous_dirWave (Nat.one_le_pow 2 p (Finset.mem_filter.mp hp).2.one_le)))

lemma continuous_RVal
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (flag : Bool) {D : ℝ} (hD : 10 ≤ D) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (i : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => RVal flag D η i χ t) := by
  unfold RVal
  exact (continuous_YVal hGRH flag χ hη hη1).sub
    (Complex.continuous_re.comp (continuous_SVal hD η (if flag then 1 else -1) i χ))

private lemma integrableOn_ite_continuous {T b : ℝ} {P : ℝ → Prop} [DecidablePred P]
    {f : ℝ → ℝ} (hf : Continuous f) (hP : MeasurableSet {t : ℝ | P t}) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc T (T + b)) := by
  have heq : (fun t => if P t then f t else 0) = Set.indicator {t | P t} f := by
    ext t; simp [Set.indicator]
  rw [heq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hP

lemma hybridAvg_mono {q : ℕ} {T b : ℝ} (hb : 0 < b)
    {f g : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, IntegrableOn (f χ) (Icc T (T + b)))
    (hg : ∀ χ ∈ primSet q, IntegrableOn (g χ) (Icc T (T + b)))
    (hle : ∀ χ ∈ primSet q, ∀ t ∈ Icc T (T + b), f χ t ≤ g χ t) :
    hybridAvg q T b f ≤ hybridAvg q T b g := by
  unfold hybridAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun χ hχ => ?_
  exact setIntegral_mono_on (hf χ hχ) (hg χ hχ) measurableSet_Icc (hle χ hχ)

lemma hybridAvg_add {q : ℕ} {T b : ℝ}
    {f g : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, IntegrableOn (f χ) (Icc T (T + b)))
    (hg : ∀ χ ∈ primSet q, IntegrableOn (g χ) (Icc T (T + b))) :
    hybridAvg q T b (fun χ t => f χ t + g χ t) = hybridAvg q T b f + hybridAvg q T b g := by
  unfold hybridAvg
  have h1 : ∑ χ ∈ primSet q, ∫ t in Icc T (T + b), (f χ t + g χ t) =
      (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), f χ t) +
      (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), g χ t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ hχ => integral_add (hf χ hχ) (hg χ hχ)
  rw [h1, mul_add]

lemma hybridAvg_finset_sum {ι : Type*} {q : ℕ} {T b : ℝ} (s : Finset ι)
    (f : ι → DirichletCharacter ℂ q → ℝ → ℝ)
    (hf : ∀ j ∈ s, ∀ χ ∈ primSet q, IntegrableOn (f j χ) (Icc T (T + b))) :
    hybridAvg q T b (fun χ t => ∑ j ∈ s, f j χ t) = ∑ j ∈ s, hybridAvg q T b (f j) := by
  unfold hybridAvg
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ χ ∈ primSet q, ∫ t in Icc T (T + b), ∑ j ∈ s, f j χ t
      = ∑ χ ∈ primSet q, ∑ j ∈ s, ∫ t in Icc T (T + b), f j χ t :=
        Finset.sum_congr rfl fun χ hχ => integral_finsetSum s (fun j hj => hf j hj χ hχ)
    _ = ∑ j ∈ s, ∑ χ ∈ primSet q, ∫ t in Icc T (T + b), f j χ t := Finset.sum_comm

lemma hybridAvg_const_mul {q : ℕ} {T b : ℝ} (c : ℝ) (f : DirichletCharacter ℂ q → ℝ → ℝ) :
    hybridAvg q T b (fun χ t => c * f χ t) = c * hybridAvg q T b f := by
  unfold hybridAvg
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  ring

lemma hybridAvg_dirEval_le {q : ℕ} {T b N : ℝ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (F : ℕ →₀ ℂ) (hF : DirSuppBound F N) :
    hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
  exact hybrid_mean_value_le hq hb hprim hDb hN1 hNlen F.support hF F

lemma hybridAvg_markov {q : ℕ} {T b N τ : ℝ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hτ : 0 < τ) (P X : ℕ →₀ ℂ) (m : ℕ)
    (hP1 : ∀ n ∈ P.support, 1 ≤ n) (hX1 : ∀ n ∈ X.support, 1 ≤ n)
    (hF : DirSuppBound (dirMul P (dirPow X m)) N) :
    hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * (32 * Real.pi * ∑ n ∈ (dirMul P (dirPow X m)).support,
        ‖dirMul P (dirPow X m) n‖ ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hXm1_all : ∀ k, ∀ n ∈ (dirPow X k).support, 1 ≤ n := by
    intro k
    induction k with
    | zero =>
      intro n hn; have h1 : n = 1 := (by simpa [dirPow] using hn); omega
    | succ k ih =>
      intro n hn
      unfold dirPow dirMul at hn
      rw [Finsupp.sum] at hn
      obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hn)
      rw [Finsupp.sum] at hmem
      obtain ⟨c, hc, hmem2⟩ := Finset.mem_biUnion.mp (finsupp_support_finset_sum_subset _ _ hmem)
      have heq : n = a * c := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hmem2) (Finsupp.single_eq_of_ne hne)
      have ha1 := ih a ha
      have hc1 := hX1 c hc
      rw [heq]; exact Nat.mul_pos ha1 hc1
  have hXm1 : ∀ n ∈ (dirPow X m).support, 1 ≤ n := hXm1_all m
  have hF1 : ∀ n ∈ (dirMul P (dirPow X m)).support, 1 ≤ n := fun n hn => (hF n hn).1
  have hmono : hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => (1 / τ ^ 2) ^ m * ‖dirEval q χ t (dirMul P (dirPow X m))‖ ^ 2) := by
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      refine integrableOn_ite_continuous ((continuous_dirEval χ hP1).norm.pow 2) ?_
      exact (isOpen_lt continuous_const (continuous_dirEval χ hX1).norm).measurableSet
    · intro χ _
      exact ((continuous_const.mul ((continuous_dirEval χ hF1).norm.pow 2)).continuousOn).integrableOn_compact isCompact_Icc
    · intro χ _ t _
      by_cases hgt : τ < ‖dirEval q χ t X‖
      · rw [ite_eq_left hgt, dirEval_mul χ t hP1 hXm1, dirEval_pow χ t hX1 m, norm_mul, norm_pow, mul_pow]
        have h1 : (1 : ℝ) ≤ (1 / τ ^ 2) ^ m * (‖dirEval q χ t X‖ ^ m) ^ 2 := by
          have hge1 : 1 ≤ ‖dirEval q χ t X‖ / τ := (one_le_div hτ).mpr hgt.le
          have hsq1 : 1 ≤ (‖dirEval q χ t X‖ / τ) ^ 2 := one_le_pow₀ hge1
          have hm1 : 1 ≤ ((‖dirEval q χ t X‖ / τ) ^ 2) ^ m := one_le_pow₀ hsq1
          refine hm1.trans_eq ?_
          rw [div_pow, div_eq_mul_inv, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m, pow_mul,
            mul_comm, one_div]
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖dirEval q χ t P‖)
        linarith
      · rw [ite_eq_right hgt]; positivity
  refine hmono.trans ?_
  rw [hybridAvg_const_mul]
  exact mul_le_mul_of_nonneg_left (hybridAvg_dirEval_le hq hb hprim hDb hN1 hNlen _ hF) (by positivity)

private lemma dirSuppBound_UOv (D η h : ℝ) (i : ℕ) :
    DirSuppBound (UOv D η h i) (zLayer D i) := by
  refine dirSuppBound_finset_sum (PLayer D i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma dirSuppBound_ULong0 (D η w h : ℝ) (i : ℕ) :
    DirSuppBound (ULong0 D η w h i) (Real.exp w) := by
  refine dirSuppBound_finset_sum (PLong0 D w i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2⟩

private lemma dirSuppBound_ULongJ (η w h : ℝ) (j : ℕ) :
    DirSuppBound (ULongJ η w h j) (Real.exp (((j + 1 : ℕ) : ℝ) * w)) := by
  refine dirSuppBound_finset_sum (PLongJ w j) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hpr, _, hle⟩ := mem_primeBlock.mp hp
  refine ⟨hpr.one_le, ?_⟩
  have := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this

private lemma dirSmooth_linear_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) :
    DirSmooth (∑ p ∈ Q, Finsupp.single p (d p)) Q := by
  refine dirSmooth_finset_sum Q _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  refine ⟨(hQ p hp).one_le, fun q hq => ?_⟩
  have hqp : q = p := by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.prime_dvd_prime_iff_eq hq_pr (hQ p hp)).mp hq_dvd
  rwa [hqp]

private lemma weighted_tail_thresholds {r θ c CGW C2BS C3BS C2H V0 : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H) :
    let ρ : ℝ := r / θ
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    let Jmax (L : ℝ) : ℝ := (1 / ρ) * Real.log (2 * L)
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ L : ℝ, Ltail ≤ L →
        V0 ≤ L / 2 ∧
        C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
        26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
        28 / L ^ 3 ≤ θ / 2 ∧
        1 / Real.log (L / 2) ≤ θ / 4 ∧
        1 ≤ (θ / 4) * (L / 2) ∧
        2 ≤ (θ / 2) * (L / 2) / Jmax L ∧
        Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
        Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
        1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
        (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
  intro ρ C_det Jmax
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hlog2L_atTop : Filter.Tendsto (fun L : ℝ => Real.log (2 * L)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
  have hlogL2_atTop : Filter.Tendsto (fun L : ℝ => Real.log (L / 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id)
  have hpow_log : ∀ k : ℕ, Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ k / L) Filter.atTop (𝓝 0) := by
    intro k
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 k one_ne_zero).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun L : ℝ => 2 * ((Real.log (2 * L)) ^ k / (1 * (2 * L) + 0)))
        Filter.atTop (𝓝 (2 * 0)) := h1.const_mul 2
    simp only [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
    have hL0 : L ≠ 0 := by linarith
    rw [one_mul, add_zero]
    field_simp [hL0]
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, V0 ≤ L / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * V0)] with L hL; linarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L := by
    have ht : Filter.Tendsto (fun L : ℝ => 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) *
        ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1))
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    rw [le_div_iff₀ hJpos]
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have hinner : 1 + Jmax L + Real.log L ≤ (1 + 1 / ρ + 1) * Real.log (2 * L) := by
      dsimp [Jmax]; nlinarith [hlog2L_ge, hlogL_le]
    have hprod : C_det * (1 + Jmax L + Real.log L) * Jmax L ≤
        (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 := by
      have hC : C_det ≤ |C_det| + 1 := by linarith [le_abs_self C_det]
      have h1' : C_det * (1 + Jmax L + Real.log L) ≤ (|C_det| + 1) * ((1 + 1 / ρ + 1) * Real.log (2 * L)) := by
        have hnn : 0 ≤ 1 + Jmax L + Real.log L := by
          have : 0 ≤ Real.log L := Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hL)
          linarith
        have ha := mul_le_mul_of_nonneg_right hC hnn
        have hb := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ |C_det| + 1)
        exact ha.trans hb
      have hm := mul_le_mul_of_nonneg_right h1' hJpos.le
      refine hm.trans_eq ?_; dsimp [Jmax]; ring
    have hlt' : 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 < L := by
      have hrew : 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * ((Real.log (2 * L)) ^ 2 / L) =
          (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2) / L := by ring
      rw [hrew, div_lt_iff₀ hL0] at hlt; linarith
    linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) := by
    have ht : Filter.Tendsto (fun L : ℝ => 260 * ((Real.log (2 * L)) ^ 1 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 1).const_mul 260
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ (by positivity) hlog2L_pos]
    have hlt' : 260 * Real.log (2 * L) < L := by
      rw [pow_one, mul_div_assoc', div_lt_iff₀ hL0] at hlt; linarith
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 28 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (56 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLθ : 56 / θ ≤ L := (le_max_right ..).trans hL
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h56 : 56 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left hLθ hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, 1 / Real.log (L / 2) ≤ θ / 4 := by
    filter_upwards [(tendsto_const_nhds.div_atTop hlogL2_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < θ / 4))]
      with L hL; exact hL.le
  have h6 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ (θ / 4) * (L / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (8 / θ)] with L hL
    have := mul_le_mul_of_nonneg_left hL hθ0.le
    rw [mul_div_cancel₀ _ hθ0.ne'] at this; linarith
  have h7 : ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ (θ / 2) * (L / 2) / Jmax L := by
    have ht : Filter.Tendsto (fun L : ℝ => (8 / (θ * ρ)) * ((Real.log (2 * L)) ^ 1 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 1).const_mul (8 / (θ * ρ))
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    rw [le_div_iff₀ hJpos]
    rw [pow_one, mul_div_assoc', div_lt_iff₀ hL0] at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ θ / 4)
    have hl : (θ / 4) * (8 / (θ * ρ) * Real.log (2 * L)) = 2 * Jmax L := by
      dsimp [Jmax]; field_simp [hθ0.ne', hρ0.ne']; ring
    linarith
  have h8 : ∀ᶠ L : ℝ in Filter.atTop, Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have heq : Real.log (2 * L) * Jmax L / (L / 2) = (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L) := by
      dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne']
    linarith
  have h9 : ∀ᶠ L : ℝ in Filter.atTop, Jmax L ≤ Real.exp ((L / 2) / Jmax L) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    have hle1 : Jmax L ≤ (L / 2) / Jmax L := by
      rw [le_div_iff₀ hJpos]
      have hrew : (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L) = (Jmax L * Jmax L) / (L / 2) := by
        dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne']
      rw [hrew, div_lt_iff₀ (by positivity)] at hlt
      linarith
    exact hle1.trans (by linarith [Real.add_one_le_exp ((L / 2) / Jmax L)])
  have h10 : ∀ᶠ L : ℝ in Filter.atTop,
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 3).const_mul (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * (r + 3))))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have h86 : 8 + 6 * Real.log L ≤ 14 * Real.log (2 * L) := by linarith
    have hstep : 1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤
        (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L) := by
      have hm := mul_le_mul_of_nonneg_left h86 (by positivity : 0 ≤ 1024 * C2BS ^ 2 * (Jmax L) ^ 2)
      have hd := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ L / 2)
      refine hd.trans_eq ?_; dsimp [Jmax]; field_simp [hL0.ne']; ring
    exact hstep.trans hlt.le
  have h11 : ∀ᶠ L : ℝ in Filter.atTop,
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    have ht : Filter.Tendsto (fun L : ℝ => (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 2).const_mul (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * (r + 3))))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hL7 : L ≤ L ^ 7 := by
      have h1' : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
      have : L ^ 7 = L * L ^ 6 := by ring
      nlinarith
    have hstep : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤
        (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L) := by
      have hrew : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) =
          (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L ^ 7) := by
        dsimp [Jmax]; field_simp [hL0.ne']
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hL0 hL7
    exact hstep.trans hlt.le
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      V0 ≤ L / 2 ∧
      C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
      26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
      28 / L ^ 3 ≤ θ / 2 ∧
      1 / Real.log (L / 2) ≤ θ / 4 ∧
      1 ≤ (θ / 4) * (L / 2) ∧
      2 ≤ (θ / 2) * (L / 2) / Jmax L ∧
      Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
      Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with L p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max 100 L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩

private lemma weighted_tail_UOv {q : ℕ} {T b η V r θ C3BS C2H Mbound ε : ℝ} {i J m0 : ℕ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hθ0 : 0 < θ) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H)
    (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hm0_pos : 1 ≤ m0) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_ov : 28 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hUov_base : (1024 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 /
      (LLayer (Real.log ((q : ℝ) * T)) i) ^ 2) * (C2H * (140 * C3BS ^ 2 / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 5)) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      |gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 + HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hl2_ov : ∑ n ∈ (dirMul (PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0)).support,
      ‖dirMul (PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0) n‖ ^ 2 ≤
      Mbound * (C2H * ((m0 : ℝ) * (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
        ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ ^ 2) +
        (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
          ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let h : ℝ := (J : ℝ) * (D / V)
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv D η h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0))
      (Real.exp (28 * D / L ^ 3)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_UOv D η h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm2L : (m0 : ℝ) ≤ 2 * L := hm0_le_V.trans hV_hi
    have hterm : (m0 : ℝ) * (D / L ^ 4) ≤ 2 * D / L ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hm2L (by positivity : 0 ≤ D / L ^ 4)
      refine hm.trans_eq ?_; field_simp [hL0.ne']
    change 26 * D / L ^ 3 + (m0 : ℝ) * (D / L ^ 4) ≤ 28 * D / L ^ 3
    linarith [show 26 * D / L ^ 3 + 2 * D / L ^ 3 = 28 * D / L ^ 3 by ring]
  have hmk := hybridAvg_markov (T := T) hq hb hprim hDb_e100 (Real.one_le_exp (by positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hUOv_1 hsupp
  refine hmk.trans ?_
  have hov_b := UOv_l2_bounds hC3BS hD_ge10 hη0 hη_hi hLi hV_lo hV_hi hJ4 hJH hBS3
  change (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ≤ 10 * C3BS / L ^ 3 ∧
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2) ≤ 20 * C3BS ^ 2 / L ^ 6 at hov_b
  have hinner : C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) ≤ C2H * (140 * C3BS ^ 2 / L ^ 5) := by
    apply mul_le_mul_of_nonneg_left _ hC2H.le
    have ha : (m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 40 * C3BS ^ 2 / L ^ 5 := by
      have hm := mul_le_mul (hm0_le_V.trans hV_hi) hov_b.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine hm.trans_eq ?_; field_simp [hL0.ne']; ring
    have hb' : (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 100 * C3BS ^ 2 / L ^ 5 := by
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hov_b.1 2
      refine hsq.trans ?_
      have hrew : (10 * C3BS / L ^ 3) ^ 2 = 100 * C3BS ^ 2 / L ^ 6 := by ring
      rw [hrew]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : L ^ 6 = L ^ 5 * L := by ring
      nlinarith [show (0 : ℝ) < L ^ 5 by positivity]
    linarith [show 40 * C3BS ^ 2 / L ^ 5 + 100 * C3BS ^ 2 / L ^ 5 = 140 * C3BS ^ 2 / L ^ 5 by ring]
  have htau : 1 / (V / (16 * (J : ℝ))) ^ 2 ≤ 1024 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 / L ^ 2 := by
    have hrew : 1 / (V / (16 * (J : ℝ))) ^ 2 = 256 * (J : ℝ) ^ 2 / V ^ 2 := by
      field_simp [hV0.ne', hJ0.ne']; ring
    rw [hrew]
    have hnum : (J : ℝ) ^ 2 ≤ ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 := pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2
    have hden : (L / 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV_lo 2
    have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 256))
      (by positivity) hden
    refine h1.trans_eq ?_; ring
  have hinner_nn : 0 ≤ C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) :=
    mul_nonneg hC2H.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ≤ Real.exp (-(2 / θ) * (r + 3)) :=
    (mul_le_mul htau hinner hinner_nn (by positivity)).trans hUov_base
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hinner_nn) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (UOv D η h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2_ov (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULong0 {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J m0 : ℕ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hθ0 : 0 < θ) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hm0_le : (m0 : ℝ) ≤ (θ - 1 / Real.log V) * V) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_main : 26 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hU0_base : 1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 *
      (8 + 6 * Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) / (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 i
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0 D η w h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0))
      (Real.exp (26 * D / L ^ 3 + (θ - 1 / Real.log V) * D)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp hw0.le) (dirSuppBound_ULong0 D η w h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hm0_le hw0.le
    have heq : (θ - 1 / Real.log V) * V * w = (θ - 1 / Real.log V) * D := by dsimp [w]; field_simp [hV0.ne']
    linarith
  have hmk := hybridAvg_markov (T := T) hq hb hprim hDb_e100
    (Real.one_le_exp (by have : 0 ≤ (θ - 1 / Real.log V) * D := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hULong0_1 hsupp
  refine hmk.trans ?_
  have hdisj := dirMul_l2_disjoint hP_smooth
    (dirSmooth_pow (dirSmooth_linear_sum (Q := PLong0 D w i)
      (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h)) m0)
    (PLong0_disjoint_PLayer D w i)
  have hlin := linear_pow_l2_le (Q := PLong0 D w i)
    (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h) m0
  have hl2_0 := ULong0_l2_bound hC2BS hD_ge10 hLi hV_lo hV_hi hJ4 hJH hBS2
  dsimp only at hl2_0
  have hfac_le : (m0.factorial : ℝ) ≤ V ^ m0 := by
    have h1 : (m0.factorial : ℝ) ≤ (m0 : ℝ) ^ m0 := by exact_mod_cast Nat.factorial_le_pow m0
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_V m0)
  have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
      ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2 ≤
      Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0 := by
    unfold ULong0
    rw [hdisj, mul_pow]
    have ha : ∑ n ∈ (dirPow (∑ p ∈ PLong0 D w i, Finsupp.single p (dLong η h p)) m0).support,
        ‖dirPow (∑ p ∈ PLong0 D w i, Finsupp.single p (dLong η h p)) m0 n‖ ^ 2 ≤
        V ^ m0 * (4 * C2BS ^ 2 * (8 + 6 * Real.log L)) ^ m0 :=
      hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_0 m0)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m0) (pow_nonneg hV0.le m0))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have h86_nn : 0 ≤ 8 + 6 * Real.log L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)]
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ≤
      Real.exp (-(2 / θ) * (r + 3)) := by
    have hrew : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) =
        1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) / V := by
      field_simp [hV0.ne', hJ0.ne']; ring
    rw [hrew]
    have hnum : 1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) ≤
        1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 * (8 + 6 * Real.log L) := by
      have hsq := pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) h86_nn
    exact (div_le_div₀ (by positivity) hnum (by positivity) hV_lo).trans hU0_base
  have hpow := pow_le_pow_left₀ (by positivity) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULongJ_single {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J j : ℕ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) /
        (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤ 1)
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  set s : ℝ := Real.log V
  let ρ : ℝ := r / θ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
  have hCblock_pos : 0 < C_block := lt_of_lt_of_le (Real.exp_pos 1) hCblock_ge
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
  have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
  have hκ_leρ : κ ≤ ρ / 2 := min_le_right _ _
  have hC'_pos : 0 < C' := by
    have h1 : 1 ≤ Real.log C_block := by
      have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C']; linarith only [h1, h2]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 i
  have hθms_le1 : θ - 1 / s ≤ 1 := by linarith only [hθ1, div_nonneg zero_le_one hs_pos.le]
  set d : ℝ := ((J - j : ℕ) : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
  have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  let mj : ℕ := ⌊(θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)⌋₊
  have hmj_le : (mj : ℝ) ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hmj_le_Vj : (mj : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) :=
    hmj_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hθms_le1, hV0]) hj1_pos.le)
  have hULongJ_1 : ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun n hn => (dirSuppBound_ULongJ η w h j n hn).1
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj))
      (Real.exp (26 * D / L ^ 3 + (θ - 1 / s) * D)) := by
    have h1 := dirSuppBound_mul hP_supp
      (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_ULongJ η w h j) mj)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hmj_le (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * w)
    have heq : (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = (θ - 1 / s) * D := by
      dsimp [w]; field_simp [hj1_pos.ne', hV0.ne']
    change 26 * D / L ^ 3 + (mj : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 26 * D / L ^ 3 + (θ - 1 / s) * D
    linarith only [hm, heq]
  have hmk := hybridAvg_markov (T := T) hq hb hprim hDb_e100
    (Real.one_le_exp (by have : 0 ≤ (θ - 1 / s) * D := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ) * d ^ 2)) _ _ mj hP_1 hULongJ_1 hsupp
  refine hmk.trans ?_
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hLi]
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hL4 : V < L ^ 4 := by nlinarith only [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left hL4 hD0
  have hdisj := dirMul_l2_disjoint hP_smooth
    (dirSmooth_pow (dirSmooth_linear_sum (Q := PLongJ w j)
      (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h)) mj)
    (PLongJ_disjoint_PLayer hz_w hj1)
  have hlin := linear_pow_l2_le (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h) mj
  have hl2_j := ULongJ_l2_bound hC2BS hD_ge10 hη0 hV0 hV_le_4D hJ4 hj1 hjJ hJH hBS2
  dsimp only at hl2_j
  have hfac_le : (mj.factorial : ℝ) ≤ (V / ((j + 1 : ℕ) : ℝ)) ^ mj := by
    have h1 : (mj.factorial : ℝ) ≤ (mj : ℝ) ^ mj := by exact_mod_cast Nat.factorial_le_pow mj
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmj_le_Vj mj)
  have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj)).support,
      ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2 ≤
      Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj := by
    unfold ULongJ
    rw [hdisj, mul_pow]
    have ha : ∑ n ∈ (dirPow (∑ p ∈ PLongJ w j, Finsupp.single p (dLong η h p)) mj).support,
        ‖dirPow (∑ p ∈ PLongJ w j, Finsupp.single p (dLong η h p)) mj n‖ ^ 2 ≤
        (V / ((j + 1 : ℕ) : ℝ)) ^ mj * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2) ^ mj :=
      hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_j mj)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) mj) (by positivity))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have hbase_le : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
      ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ≤
      C_block * d ^ 6 / V := by
    have hd_ne : d ≠ 0 := by linarith only [hd1]
    have hrew : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
        ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) =
        (256 * 60 * C2BS ^ 2) * d ^ 6 / V := by
      field_simp [hV0.ne', hJ0.ne', hd_ne, hj1_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV0.le
  have h6logd : 6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) := by
    have h1 : Real.log d = Real.log ((κ / 6) * d) + Real.log (6 / κ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hκ0.ne']
    have h2 : Real.log ((κ / 6) * d) ≤ (κ / 6) * d - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith only [h1, h2, hκ_le1]
  have hslope : κ ≤ (s - C') / (J : ℝ) := by
    rw [le_div_iff₀ hJ0]
    have h12 : 0 < 12 / θ := div_pos (by norm_num) hθ0
    have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
    nlinarith only [hgap', hκ_leρ, hJ0, h12, hρ0]
  have hgap_j : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) ≤ s - 6 * Real.log d - Real.log C_block := by
    have hrel : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - (d - 1) := by rw [hd_eq]; push_cast; ring
    have hrew : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) = (s - C') - (d - 1) * ((s - C') / (J : ℝ)) := by
      rw [hrel]; field_simp [hJ0.ne']
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_left hslope (show 0 ≤ d - 1 by linarith only [hd1])
    dsimp [C'] at h6logd ⊢
    linarith only [hm, h6logd]
  have hgap_pos : 0 < s - 6 * Real.log d - Real.log C_block := by
    have hsc' : 0 < s - C' := by
      have : 0 < (J : ℝ) * κ := mul_pos hJ0 hκ0
      rw [le_div_iff₀ hJ0] at hslope; linarith only [this, hslope]
    exact lt_of_lt_of_le (div_pos (mul_pos hj1_pos hsc') hJ0) hgap_j
  have hgap_le_s : s - 6 * Real.log d - Real.log C_block ≤ s := by
    have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have h2 : 0 ≤ Real.log C_block := Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hCblock_ge)
    linarith only [h1, h2]
  have hexp_base : (C_block * d ^ 6 / V) ^ mj ≤ Real.exp (-r * V - 10 * V / (J : ℝ)) := by
    have heq_base : C_block * d ^ 6 / V = Real.exp (-(s - 6 * Real.log d - Real.log C_block)) := by
      have h1 : Real.exp (-(s - 6 * Real.log d - Real.log C_block)) =
          Real.exp (Real.log C_block) * Real.exp (6 * Real.log d) / Real.exp s := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rw [h1, Real.exp_log hCblock_pos, Real.exp_log hV0,
        show (6 : ℝ) * Real.log d = ((6 : ℕ) : ℝ) * Real.log d by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity : 0 < d ^ 6)]
    rw [heq_base, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmj_sub : (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) - 1 < (mj : ℝ) := Nat.sub_one_lt_floor _
    have hprod_lb : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') - s ≤
        (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) := by
      have h1 : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) - 1) * (s - 6 * Real.log d - Real.log C_block) ≤
          (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) :=
        mul_le_mul_of_nonneg_right hmj_sub.le hgap_pos.le
      have h2 : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) ≤
          ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (s - 6 * Real.log d - Real.log C_block) :=
        mul_le_mul_of_nonneg_left hgap_j (by positivity)
      have hrew : ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) =
          ((θ - 1 / s) * V / (J : ℝ)) * (s - C') := by field_simp [hj1_pos.ne', hJ0.ne']
      rw [hrew] at h2
      linarith only [h1, h2, hgap_le_s]
    have hθ_part : r * V + 12 * V / (J : ℝ) ≤ (θ * V / (J : ℝ)) * (s - C') := by
      have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
      have h1 : ρ * (J : ℝ) + 12 / θ ≤ s - C' := by linarith only [hgap']
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ * V / (J : ℝ))
      have heq : θ * V / (J : ℝ) * (ρ * (J : ℝ) + 12 / θ) = r * V + 12 * V / (J : ℝ) := by
        dsimp [ρ]; field_simp [hθ0.ne', hJ0.ne']
      linarith only [hm, heq]
    have h1s_part : (1 / s * V / (J : ℝ)) * (s - C') ≤ V / (J : ℝ) := by
      have h1 : (s - C') / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith only [hC'_pos])
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ V / (J : ℝ))
      have heq : 1 / s * V / (J : ℝ) * (s - C') = V / (J : ℝ) * ((s - C') / s) := by ring
      linarith only [hm, heq]
    have hs_part : s ≤ V / (J : ℝ) := by
      have h1 : s * (J : ℝ) / V ≤ 1 := by
        have hlog2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hLi])
        have ha : s * (J : ℝ) ≤ Real.log (2 * L) * ((1 / ρ) * Real.log (2 * L)) :=
          mul_le_mul hs_le_log2L hJ_le_Jmax hJ0.le hlog2L_nn
        have hrhs_nn : 0 ≤ Real.log (2 * L) * ((1 / ρ) * Real.log (2 * L)) :=
          mul_nonneg hlog2L_nn (mul_nonneg (div_nonneg zero_le_one hρ0.le) hlog2L_nn)
        exact (div_le_div₀ hrhs_nn ha (by linarith only [hLi]) hV_lo).trans hsJ_le1
      rw [div_le_iff₀ hV0] at h1
      rw [le_div_iff₀ hJ0]
      linarith only [h1]
    have hsplit : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') =
        (θ * V / (J : ℝ)) * (s - C') - (1 / s * V / (J : ℝ)) * (s - C') := by ring
    have hneg_mj : (mj : ℝ) * -(s - 6 * Real.log d - Real.log C_block) =
        -((mj : ℝ) * (s - 6 * Real.log d - Real.log C_block)) := by ring
    have h10 : 12 * V / (J : ℝ) - V / (J : ℝ) - V / (J : ℝ) = 10 * V / (J : ℝ) := by ring
    linarith only [hprod_lb, hθ_part, h1s_part, hs_part, hsplit, hneg_mj, h10]
  have hpow := (pow_le_pow_left₀ (by positivity) hbase_le mj).trans hexp_base
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj)).support,
          ‖dirMul (PPoly D η ε (r / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          (32 * Real.pi * (Mbound * ((V / ((j + 1 : ℕ) : ℝ)) *
            (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj) := by ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma weighted_tail_ULongJ {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J : ℕ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) /
        (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤ 1)
    (hJ_exp : (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) ≤
      Real.exp ((LLayer (Real.log ((q : ℝ) * T)) i / 2) /
        ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))))
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  let ρ : ℝ := r / θ
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hterm_J : ∀ j ∈ Finset.Ico 1 J,
      hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := fun j hj => by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
    exact weighted_tail_ULongJ_single (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
      hq hb hprim hDb_e100 hD_ge10 hη0 hθ0 hθ1 hr0 hC2BS hM_nn hLi hV_lo hV_hi hJ4 hj1 hjJ hJH
      hs_pos hθms_nn hlen_main hJ_le_Jmax hsJ_le1 hSWA_gap hBS2 hP_l2
  refine (Finset.sum_le_sum hterm_J).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
  have hJ_le_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) := by
    have h1 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ (by positivity) hV_lo hJ0 hJ_le_Jmax
    exact (hJ_le_Jmax.trans hJ_exp).trans (Real.exp_le_exp.mpr h1)
  calc ((J - 1 : ℕ) : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)))
      ≤ (J : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) :=
        mul_le_mul_of_nonneg_right hJ_le_exp (by positivity)
    _ = 32 * Real.pi * Mbound * Real.exp (-r * V - 9 * V / (J : ℝ)) := by
        have hex : Real.exp (V / (J : ℝ)) * Real.exp (-r * V - 10 * V / (J : ℝ)) =
            Real.exp (-r * V - 9 * V / (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hex]; ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ V / (J : ℝ) := by positivity
        have h9 : 9 * V / (J : ℝ) = 9 * (V / (J : ℝ)) := by ring
        have h3 : 3 * V / (J : ℝ) = 3 * (V / (J : ℝ)) := by ring
        linarith only [hnn, h9, h3]

private lemma weighted_tail_union
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * (-Real.log (1 - Real.exp (-(η * h))))) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h) * (1 + (-Real.log (1 - Real.exp (-(η * h))))))
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η c V r : ℝ} {i J : ℕ}
    (hq : 3 ≤ q) (hT : 10 ≤ T) (hb0 : 0 < b) (hbT : b ≤ T) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * T))
    (hη_lo : c / Real.log ((q : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ))
    (flag : Bool) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let ε : ℝ := if flag then (1 : ℝ) else -1
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) := by
  intro D ε w h
  have hD0 : 0 < D := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n :=
    fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD hLi n hn).1
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv D η h i n hn).1
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0 D η w h i n hn).1
  have hULongJ_1 : ∀ j : ℕ, ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun j n hn => (dirSuppBound_ULongJ η w h j n hn).1
  have hcontP : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2) :=
    fun χ => (continuous_dirEval χ hP_1).norm.pow 2
  let fOv (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  let f0 (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  let fJ (j : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0
  have hint_L : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V < RVal flag D η i χ t then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_RVal hGRH flag hD hη0 hη_hi i χ)).measurableSet
  have hint_ov : ∀ χ ∈ primSet q, IntegrableOn (fOv χ) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ hUOv_1).norm).measurableSet
  have hint_0 : ∀ χ ∈ primSet q, IntegrableOn (f0 χ) (Icc T (T + b)) := fun χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ hULong0_1).norm).measurableSet
  have hint_j : ∀ j ∈ Finset.Ico 1 J, ∀ χ ∈ primSet q, IntegrableOn (fJ j χ) (Icc T (T + b)) := fun j _ χ _ =>
    integrableOn_ite_continuous (hcontP χ) (isOpen_lt continuous_const (continuous_dirEval χ (hULongJ_1 j)).norm).measurableSet
  have hint_sumJ : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ j ∈ Finset.Ico 1 J, fJ j χ t) (Icc T (T + b)) :=
    fun χ hχ => integrable_finsetSum (Finset.Ico 1 J) fun j hj => hint_j j hj χ hχ
  have hint_ov0 : ∀ χ ∈ primSet q, IntegrableOn (fun t => fOv χ t + f0 χ t) (Icc T (T + b)) :=
    fun χ hχ => (hint_ov χ hχ).add (hint_0 χ hχ)
  change _ ≤ hybridAvg q T b fOv + hybridAvg q T b f0 + ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fJ j)
  rw [← hybridAvg_finset_sum (Finset.Ico 1 J) fJ hint_j,
    ← hybridAvg_add hint_ov hint_0,
    ← hybridAvg_add hint_ov0 hint_sumJ]
  refine hybridAvg_mono hb0 hint_L (fun χ hχ => (hint_ov0 χ hχ).add (hint_sumJ χ hχ)) ?_
  intro χ hχ t ht
  have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
  have hnn_ov : 0 ≤ fOv χ t := by dsimp [fOv]; split_ifs <;> positivity
  have hnn_0 : 0 ≤ f0 χ t := by dsimp [f0]; split_ifs <;> positivity
  have hnn_j : ∀ j ∈ Finset.Ico 1 J, 0 ≤ fJ j χ t := fun j _ => by dsimp [fJ]; split_ifs <;> positivity
  have hnn_sumJ : 0 ≤ ∑ j ∈ Finset.Ico 1 J, fJ j χ t := Finset.sum_nonneg hnn_j
  by_cases hR : V < RVal flag D η i χ t
  · rw [ite_eq_left hR]
    have hcov := residual_cover hCGW hC2BS hC3BS hGW hBS hGRH hq hT hbT hc hD hη_lo hη_hi
      hLi hV_lo hV_hi hJ4 hJH hdet_small flag χ hprim_χ ht hR
    dsimp only at hcov
    rcases hcov with h1 | h2 | ⟨j, hj, h3⟩
    · have : fOv χ t = ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by dsimp [fOv]; rw [ite_eq_left h1]
      linarith
    · have : f0 χ t = ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by dsimp [f0]; rw [ite_eq_left h2]
      linarith
    · have hle_sum : ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 ≤ ∑ k ∈ Finset.Ico 1 J, fJ k χ t := by
        have h1 := Finset.single_le_sum hnn_j hj
        dsimp [fJ] at h1; rwa [ite_eq_left h3] at h1
      linarith
  · rw [ite_eq_right hR]; linarith

private lemma weighted_tail_m0_prep {D Db L V r θ : ℝ} {J : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hDb_e100 : Real.exp 100 ≤ Db) (hDb_le_D : Db ≤ D) (hθD_Db : θ * D ≤ Db)
    (hL100 : 100 ≤ L) (hV_lo : L / 2 ≤ V) (hV_hi : V ≤ 2 * L) (hV_le_4D : V ≤ 4 * D)
    (hJ4 : 4 ≤ J)
    (hSWA1 : (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D))
    (hlen_26 : 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L))
    (hlen_28 : 28 / L ^ 3 ≤ θ / 2)
    (h1s_le : 1 / Real.log (L / 2) ≤ θ / 4)
    (hθ4V : 1 ≤ (θ / 4) * (L / 2)) :
    let s : ℝ := Real.log V
    let m0 : ℕ := ⌊(θ - 1 / s) * V⌋₊
    0 < s ∧
    0 ≤ θ - 1 / s ∧
    26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    1 ≤ m0 ∧
    (m0 : ℝ) ≤ (θ - 1 / s) * V ∧
    (m0 : ℝ) ≤ V ∧
    (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro s m0
  have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
  have hD0 : 0 < D := lt_of_lt_of_le hDb0 hDb_le_D
  have hV0 : 0 < V := by linarith only [hL100, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hlogL2_le_s : Real.log (L / 2) ≤ s := Real.log_le_log (by linarith only [hL100]) hV_lo
  have hlogL2_pos : 0 < Real.log (L / 2) := Real.log_pos (by linarith only [hL100])
  have hs_pos : 0 < s := lt_of_lt_of_le hlogL2_pos hlogL2_le_s
  have hs_le_log4D : s ≤ Real.log (4 * D) := Real.log_le_log hV0 hV_le_4D
  have h1s_le_θ4 : 1 / s ≤ θ / 4 := (div_le_div_of_nonneg_left zero_le_one hlogL2_pos hlogL2_le_s).trans h1s_le
  have hθms_ge : θ / 2 ≤ θ - 1 / s := by linarith only [h1s_le_θ4, hθ0]
  have hθms_nn : 0 ≤ θ - 1 / s := by linarith only [hθms_ge, hθ0]
  have hlen_main : 26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have h2 : (9 / 10 : ℝ) * D / Real.log (4 * D) ≤ (9 / 10 : ℝ) * D / s :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_log4D
    have h3 : 26 * D / L ^ 3 ≤ (1 / 10 : ℝ) * D / s := by
      have ha : (1 / 10 : ℝ) / Real.log (2 * L) ≤ (1 / 10 : ℝ) / s :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le_log2L
      have hm := mul_le_mul_of_nonneg_right (hlen_26.trans ha) hD0.le
      have e1 : 26 / L ^ 3 * D = 26 * D / L ^ 3 := by ring
      have e2 : (1 / 10 : ℝ) / s * D = (1 / 10 : ℝ) * D / s := by ring
      linarith only [hm, e1, e2]
    have h4 : (θ - 1 / s) * D = θ * D - D / s := by ring
    have h5 : (9 / 10 : ℝ) * D / s + (1 / 10 : ℝ) * D / s = D / s := by ring
    linarith only [hθD_Db, hSWA1, h2, h3, h4, h5]
  have hlen_ov : 28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have hlogDb : 100 ≤ Real.log Db := by
      have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
    have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
      rw [div_le_iff₀ (by linarith only [hlogDb])]
      nlinarith only [hlogDb, hDb0]
    have h28 : 28 * D / L ^ 3 ≤ (θ / 2) * D := by
      have hm := mul_le_mul_of_nonneg_right hlen_28 hD0.le
      have e1 : 28 / L ^ 3 * D = 28 * D / L ^ 3 := by ring
      linarith only [hm, e1]
    linarith only [hθD_Db, hsmall, h28]
  have hm0_le : (m0 : ℝ) ≤ (θ - 1 / s) * V := Nat.floor_le (mul_nonneg hθms_nn hV0.le)
  have hm0_le_V : (m0 : ℝ) ≤ V := hm0_le.trans (by nlinarith only [hθ1, hV0, div_nonneg zero_le_one hs_pos.le])
  have h1_le_θ4V : 1 ≤ (θ / 4) * V := hθ4V.trans (mul_le_mul_of_nonneg_left hV_lo (by positivity))
  have hm0_ge : (θ / 2) * V ≤ (m0 : ℝ) := by
    have hsub := Nat.sub_one_lt_floor ((θ - 1 / s) * V)
    nlinarith only [hsub, h1s_le_θ4, hV0, h1_le_θ4V]
  have hm0_pos : 1 ≤ m0 := by
    have : (1 : ℝ) ≤ (m0 : ℝ) := by linarith only [hm0_ge, h1_le_θ4V, hθ0, hV0]
    exact_mod_cast this
  have hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (m0 : ℝ) * (-(2 / θ) * (r + 3)) ≤ -(r + 3) * V := by
      have hpos : 0 < (2 / θ) * (r + 3) := by positivity
      have hm := mul_le_mul_of_nonneg_right hm0_ge hpos.le
      have heq : θ / 2 * V * (2 / θ * (r + 3)) = (r + 3) * V := by field_simp [hθ0.ne']
      linarith only [hm, heq]
    have h2 : 3 * V / (J : ℝ) ≤ 3 * V := by
      rw [div_le_iff₀ hJ0]
      have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
      nlinarith only [hJ4r, hV0]
    linarith only [h1, h2]
  exact ⟨hs_pos, hθms_nn, hlen_main, hlen_ov, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩

lemma weighted_tail_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    {C1H C2H : ℝ} (hC1H : 0 < C1H) (hC2H : 0 < C2H)
    (hHTH : ∀ (η z : ℝ), 0 < η → η ≤ 1 / 4 → 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θp : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        ((((r / 2) * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ)) +
          (((r / 2) * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θp p : ℂ)))
      let Mz : ℝ := ∫ θp in torusBox P, ‖E θp‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ ((r / 2) ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θp : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ))
        (∫ θp in torusBox P, ‖E θp * (U θp) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ (q : ℕ) [NeZero q] (T b η V : ℝ) (i : ℕ) (flag : Bool),
        3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
        Real.exp 100 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        Ltail ≤ LLayer (Real.log ((q : ℝ) * T)) i →
        LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V →
        V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
        let D : ℝ := Real.log ((q : ℝ) * T)
        let L : ℝ := LLayer D i
        let ε : ℝ := if flag then (1 : ℝ) else -1
        let Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
        hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
          ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
          96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) := by
  obtain ⟨CGW, hCGW, hGW_raw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let ρ : ℝ := r / θ
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hρ1 : ρ ≤ 1 := (div_le_one hθ0).mpr hrθ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  let C1 : ℝ := C' + 12 / θ
  obtain ⟨hSWA1, hSWA2⟩ := Conjectures.NegMoments.ShortWindowStoppingAlgebra
  obtain ⟨V0, hV0_ge1, hSWA_V0⟩ := (hSWA2 r θ c C1 hr0 hθ0 hθ1 hc).1 hρ1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ :=
    weighted_tail_thresholds (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0)
      hθ0 hθ1 hr0 hrθ hc hC2BS hC3BS hC2H
  refine ⟨Ltail, hLtail_ge, ?_⟩
  intro q _ T b η V i flag hq hT hb hbT hprim hDb_e100 hθD_Db hη_lo hη_hi hL_ge hV_lo hV_hi
  dsimp only
  set D : ℝ := Real.log ((q : ℝ) * T)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith only [hb]
  have hDb_le_D : Db ≤ D := Real.log_le_log (mul_pos hq0 hb0) (mul_le_mul_of_nonneg_left hbT hq0.le)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_ge100 : 100 ≤ L := hLtail_ge.trans hL_ge
  have hL_ge10 : 10 ≤ L := by linarith only [hL_ge100]
  have hL0 : 0 < L := by linarith only [hL_ge100]
  have hV0 : 0 < V := by linarith only [hL_ge100, hV_lo]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hA : 0 < η * D := mul_pos hη0 hD0
  set J : ℕ := leastJ_of hA hV0
  have hJ4 : 4 ≤ J := leastJ_ge_four hA hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2 := leastJ_H_le hA hV0
  obtain ⟨hV0_le, hdet_max, hlen_26, hlen_28, h1s_le, hθ4V, _, hsJ_le1, hJ_exp, hU0_base, hUov_base⟩ :=
    hLtail_spec L hL_ge
  have hSWA_gap : C1 ≤ Real.log V - ρ * (J : ℝ) :=
    hSWA_V0 D η V J hD_ge10 hη_lo hη_hi (hV0_le.trans hV_lo) hV_le_4D
      (leastJ_spec hA hV0) (leastJ_min hA hV0)
  have hC1_pos : 0 < C1 := by
    have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
    have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
    have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
    have h1 : 1 ≤ Real.log C_block := by
      have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    have h3 : 0 < 12 / θ := div_pos (by norm_num) hθ0
    dsimp [C1, C']; linarith only [h1, h2, h3]
  have hs_le_log2L : Real.log V ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hJ_le_Jmax : (J : ℝ) ≤ (1 / ρ) * Real.log (2 * L) := by
    have h1 : ρ * (J : ℝ) ≤ Real.log V := by linarith only [hSWA_gap, hC1_pos]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hs_le_log2L) (inv_nonneg.mpr hρ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul] at h2
    simpa [one_div] using h2
  have hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log L) ≤ V / (J : ℝ) := by
    have hCdet_nn : 0 ≤ 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c| := by
      have := abs_nonneg (Real.log c); linarith only [hCGW, hC3BS, hC2BS, this]
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 + (J : ℝ) + Real.log L ≤ 1 + (1 / ρ) * Real.log (2 * L) + Real.log L by linarith only [hJ_le_Jmax]) hCdet_nn
    have h2 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    exact (h1.trans hdet_max).trans h2
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  have hh0 : 0 < h := mul_pos hJ0 (div_pos hD0 hV0)
  have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' →
      ∀ y : ℝ, 0 < y → y ≤ h' →
        0 ≤ gwWeight η' h' y ∧
        gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * (-Real.log (1 - Real.exp (-(η' * h'))))) ∧
        |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h') * (1 + (-Real.log (1 - Real.exp (-(η' * h'))))) := by
    intro η' h' hη'0 hη'1 hh'0 y hy hyh
    have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
    rw [gwWeight_eq_bs η' h' y hy hyh]
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 := PPoly_l2_le hD_ge10 (by linarith only [hr0] : 0 < r / 2) hη0 hη_hi hε_le1 hC1H hC2H i (hHTH η · hη0 hη_hi)
  dsimp only at hP_l2
  have hM_nn : 0 ≤ Mbound := mul_nonneg (le_trans zero_le_one (le_max_left 1 C1H)) (Real.rpow_nonneg hη0.le _)
  have hunion := weighted_tail_union (r := r) hCGW hC2BS hC3BS hGW_raw hBS_conv hGRH hq hT hb0 hbT hc
    hD_ge10 hη_lo hη_hi hL_ge10 hV_lo hV_hi hJ4 hJH hdet_small flag
  dsimp only at hunion
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov_bound, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    weighted_tail_m0_prep hθ0 hθ1 hr0 hDb_e100 hDb_le_D hθD_Db hL_ge100 hV_lo hV_hi hV_le_4D hJ4
      (hSWA1 D Db hDb_e100 hDb_le_D) hlen_26 hlen_28 h1s_le hθ4V
  have hη_le1 : η ≤ 1 := by linarith only [hη_hi]
  have hB_ov := weighted_tail_UOv (r := r) (θ := θ) (C3BS := C3BS) (C2H := C2H) (Mbound := Mbound) (ε := ε)
    hq hb hprim hDb_e100 hD_ge10 hη0 hη_hi hθ0 hC3BS hC2H hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hm0_pos hm0_le_V hlen_ov_bound hJ_le_Jmax hUov_base hexp_m0
    (fun y hy hyh => (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.2)
    (hP_l2.2 (dOv η h) _ hm0_pos)
  dsimp only at hB_ov
  have hB_0 := weighted_tail_ULong0 (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hq hb hprim hDb_e100 hD_ge10 hθ0 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH hθms_nn hm0_le hm0_le_V
    hlen_main hJ_le_Jmax hU0_base hexp_m0
    (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    hP_l2.1
  dsimp only at hB_0
  have hB_J := weighted_tail_ULongJ (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hq hb hprim hDb_e100 hD_ge10 hη0 hθ0 hθ1 hr0 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hs_pos hθms_nn hlen_main hJ_le_Jmax hsJ_le1 hJ_exp hSWA_gap
    (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    hP_l2.1
  dsimp only at hB_J
  have htot : hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
      ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    linarith only [hunion, hB_ov, hB_0, hB_J]
  refine htot.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hM_nn)
  apply Real.exp_le_exp.mpr
  have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith only [hL_ge100])
  have hstep : (3 * ρ / 2) * L / Real.log (2 * L) ≤ 3 * V / (J : ℝ) := by
    have h1 : (L / 2) / ((1 / ρ) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    have e1 : 3 * ((L / 2) / ((1 / ρ) * Real.log (2 * L))) = (3 * ρ / 2) * L / Real.log (2 * L) := by
      field_simp [hρ0.ne', hlog2L_pos.ne']
    have e2 : 3 * (V / (J : ℝ)) = 3 * V / (J : ℝ) := by ring
    linarith only [h2, e1, e2]
  dsimp [ρ] at hstep
  linarith only [hstep]

/-! ### Section 4: Compact layer-cake, block & residual exits, halving tree, and final theorem -/

private lemma compact_layer_cake_single {T b a b' r : ℝ} (hr : 0 < r) (hab : a ≤ b')
    {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    IntegrableOn (fun V => Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0) (Icc a b') ∧
    (∫ t in Icc T (T + b), if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) ≤
      Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f t then w t else 0) +
      r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f t then w t else 0) := by
  let g (p : ℝ × ℝ) : ℝ := if p.2 < f p.1 then Real.exp (r * p.2) * w p.1 else 0
  let μ1 : Measure ℝ := volume.restrict (Icc T (T + b))
  let μ2 : Measure ℝ := volume.restrict (Icc a b')
  have hA : MeasurableSet {p : ℝ × ℝ | p.2 < f p.1} :=
    (isOpen_lt continuous_snd (hf.comp continuous_fst)).measurableSet
  have hcont_g : Continuous (fun p : ℝ × ℝ => Real.exp (r * p.2) * w p.1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hw.comp continuous_fst)
  have hg_int : Integrable g (μ1.prod μ2) := by
    have hprod_eq : μ1.prod μ2 = (volume : Measure (ℝ × ℝ)).restrict (Icc T (T + b) ×ˢ Icc a b') := by
      dsimp [μ1, μ2]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hprod_eq]
    change IntegrableOn g (Icc T (T + b) ×ˢ Icc a b') volume
    have heq : g = Set.indicator {p : ℝ × ℝ | p.2 < f p.1} (fun p => Real.exp (r * p.2) * w p.1) := by
      ext p; simp [g, Set.indicator]
    rw [heq]
    exact (hcont_g.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hA
  have hpull (V : ℝ) : (∫ t in Icc T (T + b), g (t, V)) =
      Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [g]
    by_cases h : V < f t
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hint_V : IntegrableOn (fun V => Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f t then w t else 0) (Icc a b') := by
    have h1 := hg_int.integral_prod_right
    change IntegrableOn (fun V => ∫ t in Icc T (T + b), g (t, V)) (Icc a b') volume at h1
    simpa only [hpull] using h1
  refine ⟨hint_V, ?_⟩
  have hpt : ∀ t ∈ Icc T (T + b),
      (if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) ≤
        Real.exp (r * a) * (if a < f t then w t else 0) + r * ∫ V in Icc a b', g (t, V) := by
    intro t _
    by_cases hft : a < f t ∧ f t ≤ b'
    · rw [ite_eq_left hft, ite_eq_left hft.1]
      have hderiv : ∀ V ∈ uIcc a (f t), HasDerivAt (fun x => Real.exp (r * x)) (r * Real.exp (r * V)) V := by
        intro V _
        have h1 := ((hasDerivAt_id V).const_mul r).exp
        refine h1.congr_deriv ?_; dsimp only [id]; ring
      have hcont_d : Continuous (fun V : ℝ => r * Real.exp (r * V)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_d.intervalIntegrable a (f t))
      rw [intervalIntegral.integral_of_le hft.1.le, integral_const_mul, integral_Ioc_eq_integral_Ioo] at hftc
      have hmono_V : (∫ V in Ioo a (f t), Real.exp (r * V)) ≤
          ∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0 := by
        have hcongr : (∫ V in Ioo a (f t), Real.exp (r * V)) =
            ∫ V in Ioo a (f t), if V < f t then Real.exp (r * V) else 0 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
          rw [ite_eq_left hV.2]
        rw [hcongr]
        have hint_ite : IntegrableOn (fun V : ℝ => if V < f t then Real.exp (r * V) else 0) (Icc a b') := by
          have heq_i : (fun V : ℝ => if V < f t then Real.exp (r * V) else 0) =
              Set.indicator {V : ℝ | V < f t} (fun V => Real.exp (r * V)) := by ext V; simp [Set.indicator]
          rw [heq_i]
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
            isCompact_Icc).indicator (isOpen_lt continuous_id continuous_const).measurableSet
        exact setIntegral_mono_set hint_ite
          (Filter.Eventually.of_forall fun V => by simp only [Pi.zero_apply]; split_ifs <;> positivity)
          (Filter.Eventually.of_forall fun V hV => ⟨hV.1.le, hV.2.le.trans hft.2⟩)
      have hexp_le : Real.exp (r * f t) ≤ Real.exp (r * a) +
          r * ∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0 := by
        have h1 := mul_le_mul_of_nonneg_left hmono_V hr.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right hexp_le (hw_nn t)
      refine hmul.trans_eq ?_
      have hpull_w : (∫ V in Icc a b', if V < f t then Real.exp (r * V) else 0) * w t =
          ∫ V in Icc a b', g (t, V) := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        dsimp [g]
        by_cases hV : V < f t
        · rw [ite_eq_left hV, ite_eq_left hV]
        · rw [ite_eq_right hV, ite_eq_right hV, zero_mul]
      rw [add_mul, mul_assoc, hpull_w]
    · rw [ite_eq_right hft]
      have h1 : 0 ≤ Real.exp (r * a) * (if a < f t then w t else 0) := by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (hw_nn t)
        · simp
      have h2 : 0 ≤ r * ∫ V in Icc a b', g (t, V) :=
        mul_nonneg hr.le (integral_nonneg fun V => by dsimp [g]; split_ifs; exact mul_nonneg (Real.exp_pos _).le (hw_nn t); exact le_rfl)
      linarith
  have hint_lhs : IntegrableOn (fun t => if a < f t ∧ f t ≤ b' then Real.exp (r * f t) * w t else 0) (Icc T (T + b)) :=
    integrableOn_ite_continuous ((Real.continuous_exp.comp (continuous_const.mul hf)).mul hw)
      ((isOpen_lt continuous_const hf).measurableSet.inter (isClosed_le hf continuous_const).measurableSet)
  have hint_r1 : IntegrableOn (fun t => Real.exp (r * a) * (if a < f t then w t else 0)) (Icc T (T + b)) :=
    (integrableOn_ite_continuous hw (isOpen_lt continuous_const hf).measurableSet).const_mul _
  have hint_r2 : IntegrableOn (fun t => r * ∫ V in Icc a b', g (t, V)) (Icc T (T + b)) := by
    have h1 := hg_int.integral_prod_left
    exact h1.const_mul r
  have hint_mono := setIntegral_mono_on hint_lhs (hint_r1.add hint_r2) measurableSet_Icc hpt
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hint_mono
  have hswap := MeasureTheory.integral_integral_swap (f := fun t V => g (t, V)) hg_int
  change (∫ t in Icc T (T + b), ∫ V in Icc a b', g (t, V)) =
    ∫ V in Icc a b', ∫ t in Icc T (T + b), g (t, V) at hswap
  rw [hswap] at hint_mono
  simpa only [hpull] using hint_mono

private lemma compact_layer_cake {q : ℕ} {T b a b' r : ℝ} (hr : 0 < r) (hb0 : 0 < b) (hab : a ≤ b')
    {f w : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, Continuous (f χ))
    (hw : ∀ χ ∈ primSet q, Continuous (w χ))
    (hw_nn : ∀ χ ∈ primSet q, ∀ t, 0 ≤ w χ t) :
    IntegrableOn (fun V => Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') ∧
    hybridAvg q T b (fun χ t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * hybridAvg q T b (fun χ t => if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) := by
  have hsing := fun χ (hχ : χ ∈ primSet q) =>
    compact_layer_cake_single (T := T) (b := b) hr hab (hf χ hχ) (hw χ hχ) (hw_nn χ hχ)
  have hpull_avg (V : ℝ) : Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) =
      (1 / (b * ((primSet q).card : ℝ))) * ∑ χ ∈ primSet q,
        (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    unfold hybridAvg
    rw [Finset.mul_sum]; ring_nf
    simp_rw [← Finset.mul_sum]; ring
  have hint_sum : IntegrableOn (fun V => ∑ χ ∈ primSet q,
      (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0)) (Icc a b') :=
    integrable_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1
  have hint_avg : IntegrableOn (fun V => Real.exp (r * V) *
      hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') := by
    change Integrable (fun V => Real.exp (r * V) *
      hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (volume.restrict (Icc a b'))
    simpa only [hpull_avg] using hint_sum.const_mul (1 / (b * ((primSet q).card : ℝ)))
  refine ⟨hint_avg, ?_⟩
  have hsum_le : ∑ χ ∈ primSet q, (∫ t in Icc T (T + b),
        if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', ∑ χ ∈ primSet q,
        (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    calc ∑ χ ∈ primSet q, (∫ t in Icc T (T + b),
            if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0)
        ≤ ∑ χ ∈ primSet q, (Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
            r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0)) :=
          Finset.sum_le_sum fun χ hχ => (hsing χ hχ).2
      _ = Real.exp (r * a) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
          r * ∑ χ ∈ primSet q, ∫ V in Icc a b', Real.exp (r * V) *
            (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by
          rw [integral_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (b * ((primSet q).card : ℝ)))
  refine hmul.trans_eq ?_
  simp_rw [hpull_avg, integral_const_mul]
  rw [Finset.mul_sum]
  ring

private lemma section4_thresholds {r θ Ltail : ℝ} (hθ0 : 0 < θ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hLt : 100 ≤ Ltail) :
    ∃ L_star : ℝ, max 1000 Ltail ≤ L_star ∧
      ∀ L : ℝ, L_star ≤ L →
        26 / L ^ 3 ≤ θ / 2 ∧
        40 / L ≤ Real.exp (-3) ∧
        32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
        Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
          Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L)) ≤ 1 / L := by
  let α : ℝ := 3 * (r / θ) / 2
  have hα0 : 0 < α := by dsimp [α]; positivity
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (52 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLθ : 52 / θ ≤ L := (le_max_right ..).trans hL
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h52 : 52 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left hLθ hθ0.le; rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    have hL3 : L ≤ L ^ 3 := by
      have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 40 / L ≤ Real.exp (-3) := by
    filter_upwards [Filter.eventually_ge_atTop (40 * Real.exp 3)] with L hL
    have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
    rw [div_le_iff₀ hL0, Real.exp_neg]
    have hm := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr (Real.exp_pos 3).le)
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 3).ne', mul_one] at hm
    linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (32 * Real.pi * Real.exp 4))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLc : 32 * Real.pi * Real.exp 4 ≤ L := (le_max_right ..).trans hL
    have hexp : L ^ 2 ≤ Real.exp (2 * L) := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * L by linarith) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      nlinarith
    have hinv : Real.exp (-2 * L) ≤ 1 / L ^ 2 := by
      rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp
    have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 32 * Real.pi * Real.exp 4)
    refine hm.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
        Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    have hlog2 : Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 2 / L) Filter.atTop (𝓝 0) := by
      have ha := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
      have hb : Filter.Tendsto (fun L : ℝ => 2 * ((Real.log (2 * L)) ^ 2 / (1 * (2 * L) + 0)))
          Filter.atTop (𝓝 (2 * 0)) := ha.const_mul 2
      simp only [mul_zero] at hb
      refine hb.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
      have hL0 : L ≠ 0 := by linarith
      rw [one_mul, add_zero]; field_simp [hL0]
    let K : ℝ := Real.exp 1 * 96 * Real.pi * 3
    filter_upwards [Filter.eventually_ge_atTop (max 10 K),
      hlog2.eventually (gt_mem_nhds (show (0 : ℝ) < α / 4 by positivity))] with L hL hlt
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hLK : K ≤ L := (le_max_right ..).trans hL
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hexp_cmp : 4 * Real.log (2 * L) ≤ α * L / Real.log (2 * L) := by
      rw [le_div_iff₀ hlog2L_pos]
      rw [div_lt_iff₀ hL0] at hlt
      have : 4 * Real.log (2 * L) * Real.log (2 * L) = 4 * (Real.log (2 * L)) ^ 2 := by ring
      linarith
    have hexp_le : Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / (16 * L ^ 4) := by
      have hneg : -α * L / Real.log (2 * L) ≤ -(4 * Real.log (2 * L)) := by
        have : -α * L / Real.log (2 * L) = -(α * L / Real.log (2 * L)) := by ring
        linarith
      refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
      rw [Real.exp_neg, show (4 : ℝ) * Real.log (2 * L) = ((4 : ℕ) : ℝ) * Real.log (2 * L) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), one_div]
      ring
    have hlin : 1 + (3 / 2) * r * L ≤ 3 * L := by nlinarith
    have hprod : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * Real.exp (-α * L / Real.log (2 * L)) ≤
        K * L * (1 / (16 * L ^ 4)) := by
      have ha : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) ≤ K * L := by
        have hm := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ Real.exp 1 * 96 * Real.pi)
        refine hm.trans_eq ?_; dsimp [K]; ring
      exact mul_le_mul ha hexp_le (Real.exp_pos _).le (by positivity)
    refine hprod.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have hL4 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 4 = L ^ 3 * L := by ring
      nlinarith [show (0 : ℝ) < L ^ 3 by positivity]
    have hKL2 : K * L ^ 2 ≤ L ^ 3 := by
      have : L ^ 3 = L * L ^ 2 := by ring
      nlinarith [show (0 : ℝ) < L ^ 2 by positivity]
    have : K * L * L = K * L ^ 2 := by ring
    nlinarith
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      26 / L ^ 3 ≤ θ / 2 ∧
      40 / L ≤ Real.exp (-3) ∧
      32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
        Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    filter_upwards [h1, h2, h3, h4] with L p1 p2 p3 p4
    exact ⟨p1, p2, p3, p4⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max (max 1000 Ltail) L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩

def GoodBlocks {q : ℕ} (D η ε : ℝ) (i : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : Prop :=
  ∀ j < i, ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j

def BlockExit {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : Prop :=
  let ε : ℝ := if flag then 1 else -1
  GoodBlocks D η ε i χ t ∧
    (i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i) ∧
    LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖

def ResidExit {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : Prop :=
  let ε : ℝ := if flag then 1 else -1
  GoodBlocks D η ε (i + 1) χ t ∧
    LLayer D i / 2 < RVal flag D η i χ t ∧
    RVal flag D η i χ t ≤ 2 * LLayer D i

private lemma BPoly_support_ge_one {D η ε : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := by
  intro n hn
  have hsm := layerBPoly_smooth (P := PLayer D j) (Q := QLayer D j)
    (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD le_rfl) η ε
  exact (hsm n hn).1

private lemma BPolyLin_suppBound {D η : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    DirSuppBound (BPolyLin D η j) (zLayer D j) := by
  refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  have hmem := QLayer_subset_PLayer hD le_rfl hp
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hmem
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma PLayer_pred_disjoint_QLayer {D : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    Disjoint (PLayer D (i - 1)) (QLayer D i) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  unfold QLayer at hp2
  rw [ite_eq_right (by omega : i ≠ 0)] at hp2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

private lemma measurableSet_GoodBlocks {q : ℕ} {D : ℝ} (hD : 10 ≤ D) (η ε : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) :
    MeasurableSet {t : ℝ | GoodBlocks D η ε i χ t} := by
  have heq : {t : ℝ | GoodBlocks D η ε i χ t} =
      ⋂ j ∈ Finset.range i, {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} := by
    ext t; simp [GoodBlocks]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ =>
    (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one hD j)).norm continuous_const).measurableSet

private lemma block_exit_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hbT : b ≤ T) (hprim : 0 < (primSet q).card)
    (hθ0 : 0 < θ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hθD_Db : θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 100 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hlen : 26 / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤ θ / 2)
    (h40 : 40 / LLayer (Real.log ((q : ℝ) * T)) i ≤ Real.exp (-3))
    (hexp : 32 * Real.pi * Real.exp 4 * Real.exp (-2 * LLayer (Real.log ((q : ℝ) * T)) i) ≤
      1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) (r / 2) j).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) (r / 2) j n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D
  classical
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := Real.log_le_log (by positivity) (by nlinarith)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hL10 : 10 ≤ L := by linarith
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        (if BlockExit flag D η 0 χ t then Real.exp (r * YVal flag χ η t) else 0) = 0 := by
      intro χ t
      have hfalse : ¬ BlockExit flag D η 0 χ t := by
        intro hbe
        have hB0 : BPoly D η ε 0 = 0 := by simp [BPoly, layerBPoly, QLayer_zero_empty hD_ge10]
        have hlt := hbe.2.2
        change L < ‖dirEval q χ t (BPoly D η ε 0)‖ at hlt
        rw [hB0, show dirEval q χ t 0 = 0 by simp [dirEval], norm_zero] at hlt
        linarith
      rw [ite_eq_right hfalse]
    simp_rw [hzero]
    unfold hybridAvg
    simp only [integral_zero, Finset.sum_const_zero, mul_zero]
    exact div_nonneg hM_nn hL0.le
  · have hi1 : 1 ≤ i := by omega
    have hLprev : LLayer D (i - 1) = 2 * L := by
      have heq : i = (i - 1) + 1 := by omega
      have h1 : LLayer D ((i - 1) + 1) = LLayer D (i - 1) / 2 := LLayer_succ D (i - 1)
      rw [← heq] at h1
      linarith
    have hLprev10 : 10 ≤ LLayer D (i - 1) := by linarith
    let m : ℕ := ⌊L⌋₊
    have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL0.le
    have hm_gt : L - 1 < (m : ℝ) := Nat.sub_one_lt_floor L
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) (i - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hBL_supp := BPolyLin_suppBound (η := η) hD_ge10 i
    have hBL_1 : ∀ n ∈ (BPolyLin D η i).support, 1 ≤ n := fun n hn => (hBL_supp n hn).1
    have hpt_le : hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L + 1) * hybridAvg q T b (fun χ t =>
          if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
            ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 else 0) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ _
        refine integrableOn_ite_continuous (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))) ?_
        have h1 := measurableSet_GoodBlocks hD_ge10 η ε i χ
        have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} := by
          have : {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ L} := by
            ext t; simp [hi0]
          rw [this]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
        have h3 : MeasurableSet {t : ℝ | L < ‖dirEval q χ t (BPoly D η ε i)‖} :=
          (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one hD_ge10 i)).norm).measurableSet
        unfold BlockExit; dsimp only
        exact h1.inter (h2.inter h3)
      · intro χ _
        refine (integrableOn_ite_continuous ((continuous_dirEval χ hP_1).norm.pow 2)
          (isOpen_lt continuous_const (continuous_dirEval χ hBL_1).norm).measurableSet).const_mul _
      · intro χ _ t _
        by_cases hbe : BlockExit flag D η i χ t
        · rw [ite_eq_left hbe]
          obtain ⟨hgood, hRor, hBgt⟩ := hbe
          have hR_le : RVal flag D η (i - 1) χ t ≤ L := hRor.resolve_left hi0
          have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
          have hquad := (BPoly_quad_bound hD_ge10 hη0 hε_le1 i χ t).1
          have hBL_gt : L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ := by
            have htri := norm_sub_norm_le (dirEval q χ t (BPoly D η ε i)) (dirEval q χ t (BPolyLin D η i))
            linarith
          rw [ite_eq_left hBL_gt]
          have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
            hLprev10 χ t (fun j hj => hgood j (by omega))
          have hY_eq : YVal flag χ η t = RVal flag D η (i - 1) χ t + (SVal D η ε (i - 1) χ t).re := by
            unfold RVal; ring
          rw [hY_eq, mul_add, Real.exp_add]
          have h1 : Real.exp (r * RVal flag D η (i - 1) χ t) ≤ Real.exp (r * L) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)
          have h2 : Real.exp (r * (SVal D η ε (i - 1) χ t).re) ≤
              Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 := by
            simpa only [show 2 * (r / 2) = r by ring] using hPlb
          have hm := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
          refine hm.trans_eq ?_
          rw [← mul_assoc, ← Real.exp_add]
        · rw [ite_eq_right hbe]
          split_ifs <;> positivity
    refine hpt_le.trans ?_
    have hsupp : DirSuppBound (dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m))
        (Real.exp (5 * D / L ^ 3)) := by
      have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) hBL_supp m)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      have hLL : LLayer D i = L := rfl
      rw [hLprev, ← Real.exp_nat_mul, ← Real.exp_add]
      simp only [hLL]
      apply Real.exp_le_exp.mpr
      have hm1 : (m : ℝ) * (D / L ^ 4) ≤ D / L ^ 3 := by
        have hm' := mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ D / L ^ 4)
        refine hm'.trans_eq ?_; field_simp [hL0.ne']
      have h26 : 26 * D / (2 * L) ^ 3 = (26 / 8 : ℝ) * (D / L ^ 3) := by ring
      have h5 : 5 * D / L ^ 3 = 5 * (D / L ^ 3) := by ring
      have hnn : 0 ≤ D / L ^ 3 := by positivity
      linarith
    have hlen_5 : 5 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by
        have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
        rw [div_le_iff₀ (by linarith only [hlogDb])]; nlinarith only [hlogDb, hDb0]
      have h5_26 : 5 * D / L ^ 3 ≤ (θ / 2) * D := by
        have h1 : 5 / L ^ 3 ≤ θ / 2 := le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hlen
        have hm := mul_le_mul_of_nonneg_right h1 hD0.le
        linarith [show 5 / L ^ 3 * D = 5 * D / L ^ 3 by ring]
      have hθD_Db' : θ * D ≤ Db := hθD_Db
      linarith only [hθD_Db', hsmall, h5_26]
    have hmk := hybridAvg_markov (T := T) hq hb hprim hDb_e100 (Real.one_le_exp (by positivity))
      (by rwa [Real.log_exp]) (by positivity : 0 < L / 2) _ _ m hP_1 hBL_1 hsupp
    have hdisj := dirMul_l2_disjoint (PPoly_smooth (η := η) (ε := ε) (k := r / 2) hD_ge10 (i - 1))
      (dirSmooth_pow (dirSmooth_linear_sum (Q := QLayer D i)
        (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
        (fun p => (-(primeAmp η p : ℝ) : ℂ))) m)
      (PLayer_pred_disjoint_QLayer hi1)
    have hlin := linear_pow_l2_le (Q := QLayer D i)
      (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
      (fun p => (-(primeAmp η p : ℝ) : ℂ)) m
    have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
    have hquad2 : ∑ p ∈ QLayer D i, ‖(-(primeAmp η p : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
      have hq2 := (BPoly_quad_bound hD_ge10 hη0 hε_le1 i (1 : DirichletCharacter ℂ q) 0).2
      simpa only [Complex.ofReal_neg] using hq2
    have hfac_le : (m.factorial : ℝ) ≤ L ^ m :=
      (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial : ℝ) ≤ (m : ℝ) ^ m).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le m)
    have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m)).support,
        ‖dirMul (PPoly D η ε (r / 2) (i - 1)) (dirPow (BPolyLin D η i) m) n‖ ^ 2 ≤
        Mbound * (10 * L) ^ m := by
      unfold BPolyLin
      rw [hdisj, mul_pow]
      have ha : ∑ n ∈ (dirPow (∑ p ∈ QLayer D i, Finsupp.single p ((-(primeAmp η p : ℝ) : ℂ))) m).support,
          ‖dirPow (∑ p ∈ QLayer D i, Finsupp.single p ((-(primeAmp η p : ℝ) : ℂ))) m n‖ ^ 2 ≤
          10 ^ m * L ^ m := by
        refine hlin.trans ?_
        rw [mul_comm (10 ^ m)]
        exact mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hquad2 m)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m) (pow_nonneg hL0.le m)
      exact mul_le_mul (hP_l2 (i - 1)) ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have hbase : (1 / (L / 2) ^ 2) * (10 * L) ≤ Real.exp (-3) := by
      have hrew : (1 / (L / 2) ^ 2) * (10 * L) = 40 / L := by field_simp [hL0.ne']; ring
      rw [hrew]; exact h40
    have hpow : (1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m ≤ Real.exp (3 - 3 * L) := by
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) hbase m).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      linarith
    have hfinal : Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤ Mbound / L := by
      have h1 : Real.exp (r * L + 1) * Real.exp (3 - 3 * L) ≤ Real.exp 4 * Real.exp (-2 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; nlinarith
      have h2 : Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤
          Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * Real.pi * Mbound)
        linarith
      refine h2.trans ?_
      have hm := mul_le_mul_of_nonneg_left hexp hM_nn
      refine hm.trans_eq ?_; ring
    calc Real.exp (r * L + 1) * hybridAvg q T b (fun χ t =>
            if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
              ‖dirEval q χ t (PPoly D η ε (r / 2) (i - 1))‖ ^ 2 else 0)
        ≤ Real.exp (r * L + 1) * ((1 / (L / 2) ^ 2) ^ m * (32 * Real.pi * (Mbound * (10 * L) ^ m))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact hmk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity))
      _ = Real.exp (r * L + 1) * (32 * Real.pi * Mbound * ((1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m)) := by ring
      _ ≤ Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ Mbound / L := hfinal

private lemma residual_exit_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hdecay : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * LLayer (Real.log ((q : ℝ) * T)) i) *
      Real.exp (-(3 * (r / θ) / 2) * LLayer (Real.log ((q : ℝ) * T)) i /
        Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ≤
      1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (htail : ∀ V : ℝ, LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
      let D := Real.log ((q : ℝ) * T)
      let L := LLayer D i
      let ε := if flag then (1 : ℝ) else -1
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L))) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D
  classical
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hL0 : 0 < L := by linarith
  have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) i).support, 1 ≤ n :=
    fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLi n hn).1
  have hpt : hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Real.exp 1 * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t ∧ RVal flag D η i χ t ≤ 2 * L then
          Real.exp (r * RVal flag D η i χ t) * ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      refine integrableOn_ite_continuous (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε (i + 1) χ
      have h2 : MeasurableSet {t : ℝ | L / 2 < RVal flag D η i χ t} :=
        (isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet
      have h3 : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ 2 * L} :=
        (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet
      unfold ResidExit; dsimp only
      exact h1.inter (h2.inter h3)
    · intro χ _
      have hR := continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ
      have hP := (continuous_dirEval χ hP_1).norm.pow 2
      refine (integrableOn_ite_continuous ((Real.continuous_exp.comp (continuous_const.mul hR)).mul hP)
        ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)).const_mul _
    · intro χ _ t _
      by_cases hre : ResidExit flag D η i χ t
      · rw [ite_eq_left hre]
        obtain ⟨hgood, hRlo, hRhi⟩ := hre
        rw [ite_eq_left ⟨hRlo, hRhi⟩]
        have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
          hLi χ t (fun j hj => hgood j (Nat.lt_succ_of_le hj))
        have hY_eq : YVal flag χ η t = RVal flag D η i χ t + (SVal D η ε i χ t).re := by
          unfold RVal; ring
        rw [hY_eq, mul_add, Real.exp_add]
        have h2 : Real.exp (r * (SVal D η ε i χ t).re) ≤
            Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 := by
          simpa only [show 2 * (r / 2) = r by ring] using hPlb
        have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (r * RVal flag D η i χ t)).le
        linarith
      · rw [ite_eq_right hre]
        split_ifs <;> positivity
  refine hpt.trans ?_
  have hlc := compact_layer_cake (q := q) (T := T) (b := b) (a := L / 2) (b' := 2 * L) hr0 hb0 (by linarith)
    (f := fun χ t => RVal flag D η i χ t)
    (w := fun χ t => ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2)
    (fun χ _ => continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)
    (fun χ _ => (continuous_dirEval χ hP_1).norm.pow 2)
    (fun _ _ _ => sq_nonneg _)
  set E_decay : ℝ := Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L))
  have hbdry : Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
      if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * E_decay := by
    have ht0 := htail (L / 2) le_rfl (by linarith)
    dsimp only at ht0
    have hm := mul_le_mul_of_nonneg_left ht0 (Real.exp_pos (r * (L / 2))).le
    refine hm.trans_eq ?_
    have hex : Real.exp (r * (L / 2)) * Real.exp (-r * (L / 2) - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
      rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
    have hLL : LLayer (Real.log ((q : ℝ) * T)) i = L := rfl
    rw [hLL, ← hex]; ring
  have hint_le : ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
      if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
      (3 / 2 : ℝ) * L * (96 * Real.pi * Mbound * E_decay) := by
    have hconst_int : IntegrableOn (fun _ : ℝ => 96 * Real.pi * Mbound * E_decay) (Icc (L / 2) (2 * L)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hptV : ∀ V ∈ Icc (L / 2) (2 * L),
        Real.exp (r * V) * hybridAvg q T b (fun χ t =>
          if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * E_decay := by
      intro V hV
      have htV := htail V hV.1 hV.2
      dsimp only at htV
      have hm := mul_le_mul_of_nonneg_left htV (Real.exp_pos (r * V)).le
      refine hm.trans_eq ?_
      have hex : Real.exp (r * V) * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
        rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
      have hLL : LLayer (Real.log ((q : ℝ) * T)) i = L := rfl
      rw [hLL, ← hex]; ring
    have hmono := setIntegral_mono_on hlc.1 hconst_int measurableSet_Icc hptV
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L - L / 2)]
    ring
  have hcomb : Real.exp 1 * (Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
      r * ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
        if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0)) ≤
      Mbound / L := by
    have h1 : Real.exp 1 * (Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
          if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) +
        r * ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
          if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0)) ≤
        Mbound * (Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * E_decay) := by
      have ha := add_le_add hbdry (mul_le_mul_of_nonneg_left hint_le hr0.le)
      have hb' := mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le
      refine hb'.trans_eq ?_; ring
    refine h1.trans ?_
    have hm := mul_le_mul_of_nonneg_left hdecay hM_nn
    refine hm.trans_eq ?_; ring
  exact (mul_le_mul_of_nonneg_left hlc.2 (Real.exp_pos 1).le).trans hcomb

def Surv {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) : ℕ → DirichletCharacter ℂ q → ℝ → Prop
  | 0, _, _ => True
  | i + 1, χ, t =>
      Surv flag D η i χ t ∧
      ‖dirEval q χ t (BPoly D η (if flag then 1 else -1) i)‖ ≤ LLayer D i ∧
      RVal flag D η i χ t ≤ LLayer D i / 2

private lemma surv_goodBlocks {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) :
    ∀ (i : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      Surv flag D η i χ t → GoodBlocks D η (if flag then 1 else -1) i χ t := by
  intro i
  induction i with
  | zero => intro _ _ _ j hj; omega
  | succ i ih =>
    intro χ t hs j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih χ t hs.1 j hlt
    · exact hs.2.1

private lemma surv_prev_R {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) {i : ℕ} (hi : 1 ≤ i)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : Surv flag D η i χ t) :
    RVal flag D η (i - 1) χ t ≤ LLayer D i := by
  have heq : i = (i - 1) + 1 := by omega
  have hs' : Surv flag D η ((i - 1) + 1) χ t := heq ▸ hs
  have h1 : RVal flag D η (i - 1) χ t ≤ LLayer D (i - 1) / 2 := hs'.2.2
  rw [← LLayer_succ D (i - 1), ← heq] at h1
  exact h1

private lemma measurableSet_Surv {q : ℕ} [NeZero q]
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {D η : ℝ} (hD : 10 ≤ D) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (i : ℕ) (χ : DirichletCharacter ℂ q) :
    MeasurableSet {t : ℝ | Surv flag D η i χ t} := by
  induction i with
  | zero => simp [Surv]
  | succ i ih =>
    have hB : MeasurableSet {t : ℝ | ‖dirEval q χ t (BPoly D η (if flag then 1 else -1) i)‖ ≤ LLayer D i} :=
      (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one hD i)).norm continuous_const).measurableSet
    have hR : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ LLayer D i / 2} :=
      (isClosed_le (continuous_RVal hGRH flag hD hη0 hη_hi i χ) continuous_const).measurableSet
    unfold Surv
    exact ih.inter (hB.inter hR)

private lemma halving_tree_partition {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ}
    (hD : 10 ≤ D) (χ : DirichletCharacter ℂ q) (t : ℝ) (hY_cap : YVal flag χ η t ≤ 2 * D)
    (I : ℕ) (f : ℝ) (hf_nn : 0 ≤ f) :
    letI := Classical.propDecidable
    f ≤ (if Surv flag D η I χ t then f else 0) +
      ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
  classical
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hstep : ∀ i : ℕ,
      (if Surv flag D η i χ t then f else 0) ≤
        (if Surv flag D η (i + 1) χ t then f else 0) +
        ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
    intro i
    by_cases hs : Surv flag D η i χ t
    · rw [ite_eq_left hs]
      by_cases hs1 : Surv flag D η (i + 1) χ t
      · rw [ite_eq_left hs1]
        have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_right hs1, zero_add]
        have hgood := surv_goodBlocks flag D η i χ t hs
        by_cases hB : LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖
        · have hbe : BlockExit flag D η i χ t := by
            refine ⟨hgood, ?_, hB⟩
            by_cases hi0 : i = 0
            · exact Or.inl hi0
            · exact Or.inr (surv_prev_R flag D η (by omega) χ t hs)
          rw [ite_eq_left hbe]
          have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
        · have hBle : ‖dirEval q χ t (BPoly D η ε i)‖ ≤ LLayer D i := le_of_not_gt hB
          have hRgt : LLayer D i / 2 < RVal flag D η i χ t := by
            by_contra hRle
            exact hs1 ⟨hs, hBle, le_of_not_gt hRle⟩
          have hgood1 : GoodBlocks D η ε (i + 1) χ t := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hgood j hlt
            · exact hBle
          have hRhi : RVal flag D η i χ t ≤ 2 * LLayer D i := by
            by_cases hi0 : i = 0
            · subst hi0
              have hS0 : SVal D η ε 0 χ t = 0 := by
                unfold SVal
                simp [BPoly, layerBPoly, QLayer_zero_empty hD, dirEval]
              have hL0 : LLayer D 0 = 2 * D := by simp [LLayer]
              unfold RVal; rw [hS0, Complex.zero_re, sub_zero, hL0]; linarith
            · have hprev := surv_prev_R flag D η (by omega : 1 ≤ i) χ t hs
              have hSstep : SVal D η ε i χ t = SVal D η ε (i - 1) χ t + dirEval q χ t (BPoly D η ε i) := by
                unfold SVal
                have heq : i + 1 = (i - 1 + 1) + 1 := by omega
                rw [heq, Finset.sum_range_succ, show i - 1 + 1 = i by omega]
              have hRstep : RVal flag D η i χ t =
                  RVal flag D η (i - 1) χ t - (dirEval q χ t (BPoly D η ε i)).re := by
                unfold RVal; rw [hSstep, Complex.add_re]; ring
              have hneg_re : -(dirEval q χ t (BPoly D η ε i)).re ≤ ‖dirEval q χ t (BPoly D η ε i)‖ :=
                (neg_le_abs _).trans (Complex.abs_re_le_norm _)
              linarith
          have hre : ResidExit flag D η i χ t := ⟨hgood1, hRgt, hRhi⟩
          rw [ite_eq_left hre]
          have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
    · rw [ite_eq_right hs]
      have h0 : 0 ≤ (if Surv flag D η (i + 1) χ t then f else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      linarith
  induction I with
  | zero => simp [Surv]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep k]

lemma halving_tree_moment
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T →
        0 < (primSet q).card → D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤ C * η ^ (-(r ^ 2 / 4)) := by
  have hr1 : r ≤ 1 := hrθ.trans hθ1
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap⟩ := pointwise_Y_cap hGRH hc
  obtain ⟨Ltail, hLtail_ge, htail_bound⟩ :=
    weighted_tail_bound hGRH hθ0 hθ1 hr0 hrθ hc hC1H hC2H hHTH_raw
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds hθ0 hr0 hr1 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max Dcap (max (Real.exp 100) L_star)
  refine ⟨C, D0, by positivity, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro q _ T b η hq hT hb hbT hprim hDb_D0 hθD_Db hη_lo hη_hi
  classical
  set D : ℝ := Real.log ((q : ℝ) * T)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := Real.log_le_log (by positivity) (by nlinarith)
  have hDb_e100 : Real.exp 100 ≤ Db := ((le_max_left _ _).trans (le_max_right _ _)).trans hDb_D0
  have hD_Dcap : Dcap ≤ D := ((le_max_left _ _).trans hDb_D0).trans hDb_le_D
  have hD_Lstar : L_star ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans (hDb_D0.trans hDb_le_D)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0_pos) hη_lo
  have hLstar_1000 : 1000 ≤ L_star := (le_max_left _ _).trans hLstar_ge
  have hLstar_tail : Ltail ≤ L_star := (le_max_right _ _).trans hLstar_ge
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly D η ε (r / 2) j).support, ‖PPoly D η ε (r / 2) j n‖ ^ 2 ≤ Mbound := fun j =>
    (PPoly_l2_le hD_ge10 (by linarith : 0 < r / 2) hη0 hη_hi hε_le1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1
  -- Stopping depth I: least i with LLayer D i < L_star
  have hex_I : ∃ i : ℕ, LLayer D i < L_star := by
    let k : ℕ := ⌈2 * D / L_star⌉₊ + 1
    refine ⟨k, ?_⟩
    unfold LLayer
    rw [div_lt_iff₀ (by positivity)]
    have hk_gt : 2 * D / L_star < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [k]; push_cast; linarith)
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hmul := mul_lt_mul_of_pos_left (hk_gt.trans h2k) (show 0 < L_star by linarith)
    rwa [mul_div_cancel₀ _ (show L_star ≠ 0 by linarith)] at hmul
  let I : ℕ := Nat.find hex_I
  have hI_lt : LLayer D I < L_star := Nat.find_spec hex_I
  have hI_min : ∀ i < I, L_star ≤ LLayer D i := fun i hi => le_of_not_gt (Nat.find_min hex_I hi)
  have hI_pos : 1 ≤ I := by
    by_contra h0
    have hI0 : I = 0 := by omega
    rw [hI0, LLayer, pow_zero, div_one] at hI_lt
    linarith
  have hL_Iprev : L_star ≤ LLayer D (I - 1) := hI_min (I - 1) (by omega)
  -- Partition of unity integrated over hybridAvg
  have hpart : hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤
      hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) +
      ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) := by
    have hcontY : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => Real.exp (r * YVal flag χ η t)) :=
      fun χ => Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi))
    have hint_Y : ∀ χ ∈ primSet q, IntegrableOn (fun t => Real.exp (r * YVal flag χ η t)) (Icc T (T + b)) :=
      fun χ _ => (hcontY χ).continuousOn.integrableOn_compact isCompact_Icc
    have hint_S : ∀ χ ∈ primSet q, IntegrableOn (fun t => if Surv flag D η I χ t then
        Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun χ _ => integrableOn_ite_continuous (hcontY χ) (measurableSet_Surv hGRH flag hD_ge10 hη0 hη_hi I χ)
    have hint_B : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous (hcontY χ) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε i χ
      have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} := by
        by_cases hi0 : i = 0
        · simp [hi0]
        · have : {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} =
              {t : ℝ | RVal flag D η (i - 1) χ t ≤ LLayer D i} := by ext t; simp [hi0]
          rw [this]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
      have h3 : MeasurableSet {t : ℝ | LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖} :=
        (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one hD_ge10 i)).norm).measurableSet
      unfold BlockExit; dsimp only
      exact h1.inter (h2.inter h3)
    have hint_R : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous (hcontY χ) ?_
      have h1 := measurableSet_GoodBlocks hD_ge10 η ε (i + 1) χ
      have h2 : MeasurableSet {t : ℝ | LLayer D i / 2 < RVal flag D η i χ t} :=
        (isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet
      have h3 : MeasurableSet {t : ℝ | RVal flag D η i χ t ≤ 2 * LLayer D i} :=
        (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet
      unfold ResidExit; dsimp only
      exact h1.inter (h2.inter h3)
    have hint_BR : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        (if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) (Icc T (T + b)) :=
      fun i hi χ hχ => (hint_B i hi χ hχ).add (hint_R i hi χ hχ)
    have hint_sum : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) (Icc T (T + b)) :=
      fun χ hχ => integrable_finsetSum (Finset.range I) fun i hi => hint_BR i hi χ hχ
    have hrew_sum : ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) =
        hybridAvg q T b (fun χ t => ∑ i ∈ Finset.range I,
          ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
           (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) := by
      rw [hybridAvg_finset_sum (Finset.range I) _ hint_BR]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact (hybridAvg_add (hint_B i hi) (hint_R i hi)).symm
    rw [hrew_sum, ← hybridAvg_add hint_S hint_sum]
    refine hybridAvg_mono hb0 hint_Y (fun χ hχ => (hint_S χ hχ).add (hint_sum χ hχ)) ?_
    intro χ hχ t ht
    have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
    exact halving_tree_partition flag hD_ge10 χ t
      (hYcap q T b η hq hT hb hbT hD_Dcap hη_lo hη_hi flag χ hprim_χ t ht) I _ (Real.exp_pos _).le
  -- Term 1: Terminal survivors Surv I
  have hsurv_le : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      32 * Real.pi * Real.exp (r * L_star + 1) * Mbound := by
    have hLprev10 : 10 ≤ LLayer D (I - 1) := by linarith
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := r / 2) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPoly D η ε (r / 2) (I - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hpt : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L_star + 1) * hybridAvg q T b (fun χ t => ‖dirEval q χ t (PPoly D η ε (r / 2) (I - 1))‖ ^ 2) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ _
        exact integrableOn_ite_continuous
          (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal hGRH flag χ hη0 hη_hi)))
          (measurableSet_Surv hGRH flag hD_ge10 hη0 hη_hi I χ)
      · intro χ _
        exact (continuous_const.mul ((continuous_dirEval χ hP_1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
      · intro χ _ t _
        by_cases hs : Surv flag D η I χ t
        · rw [ite_eq_left hs]
          have hR_le : RVal flag D η (I - 1) χ t ≤ L_star := (surv_prev_R flag D η hI_pos χ t hs).trans hI_lt.le
          have hgood := surv_goodBlocks flag D η I χ t hs
          have hPlb := PPoly_lower hD_ge10 (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ 1 / 2)
            hLprev10 χ t (fun j hj => hgood j (by omega))
          have hY_eq : YVal flag χ η t = RVal flag D η (I - 1) χ t + (SVal D η ε (I - 1) χ t).re := by
            unfold RVal; ring
          rw [hY_eq, mul_add, Real.exp_add]
          have h1 : Real.exp (r * RVal flag D η (I - 1) χ t) ≤ Real.exp (r * L_star) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)
          have h2 : Real.exp (r * (SVal D η ε (I - 1) χ t).re) ≤
              Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (r / 2) (I - 1))‖ ^ 2 := by
            simpa only [show 2 * (r / 2) = r by ring] using hPlb
          have hm := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
          refine hm.trans_eq ?_; rw [← mul_assoc, ← Real.exp_add]
        · rw [ite_eq_right hs]; positivity
    have hlen_term : 26 * D / (LLayer D (I - 1)) ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by
        have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
        rw [div_le_iff₀ (by linarith only [hlogDb])]; nlinarith only [hlogDb, hDb0]
      have h26 := (hLstar_spec (LLayer D (I - 1)) hL_Iprev).1
      have hm := mul_le_mul_of_nonneg_right h26 hD0_pos.le
      have hθD_Db' : θ * D ≤ Db := hθD_Db
      linarith [show 26 / LLayer D (I - 1) ^ 3 * D = 26 * D / LLayer D (I - 1) ^ 3 by ring]
    have hmv := hybridAvg_dirEval_le (T := T) hq hb hprim hDb_e100 (Real.one_le_exp (by positivity))
      (by rwa [Real.log_exp]) (PPoly D η ε (r / 2) (I - 1)) hP_supp
    calc hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0)
        ≤ Real.exp (r * L_star + 1) * (32 * Real.pi * Mbound) :=
          hpt.trans (mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left (hP_l2 (I - 1)) (by positivity)))
            (Real.exp_pos _).le)
      _ = 32 * Real.pi * Real.exp (r * L_star + 1) * Mbound := by ring
  -- Term 2: Sum of block and residual exits over i < I
  have hexits_le : ∑ i ∈ Finset.range I,
      (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
       hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) ≤
      Mbound := by
    have hlayer : ∀ i ∈ Finset.range I,
        hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        2 * Mbound / LLayer D i := by
      intro i hi
      have hLi_star : L_star ≤ LLayer D i := hI_min i (Finset.mem_range.mp hi)
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hLstar_spec (LLayer D i) hLi_star
      have hB := block_exit_bound hGRH flag hq hb hbT hprim hθ0 hr0 hr1 hDb_e100 hθD_Db hη0 hη_hi hM_nn
        (by linarith) hs1 hs2 hs3 hP_l2
      have hR := residual_exit_bound hGRH flag hb0 hr0 hr1 hD_ge10 hη0 hη_hi hM_nn (by linarith) hs4
        (fun V hVlo hVhi => htail_bound q T b η V i flag hq hT hb hbT hprim hDb_e100 hθD_Db hη_lo hη_hi
          (hLstar_tail.trans hLi_star) hVlo hVhi)
      dsimp only at hB hR
      linarith [show Mbound / LLayer D i + Mbound / LLayer D i = 2 * Mbound / LLayer D i by ring]
    have hgeo : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i ≤ 2 / L_star := by
      have hsum_pow : ∑ i ∈ Finset.range I, (2 : ℝ) ^ i = (2 : ℝ) ^ I - 1 := by
        have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) I
        linarith
      have hrew : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i = ((2 : ℝ) ^ I - 1) / (2 * D) := by
        have h1 : ∀ i : ℕ, (1 : ℝ) / LLayer D i = (2 : ℝ) ^ i / (2 * D) := fun i => by
          unfold LLayer; field_simp [hD0_pos.ne']
        simp_rw [h1, ← Finset.sum_div, hsum_pow]
      rw [hrew]
      have hLI_ge : L_star / 2 ≤ LLayer D I := by
        have heq : I = (I - 1) + 1 := by omega
        rw [heq, LLayer_succ]
        linarith
      have hLI_pos : 0 < LLayer D I := LLayer_pos hD0_pos I
      calc ((2 : ℝ) ^ I - 1) / (2 * D)
          ≤ (2 : ℝ) ^ I / (2 * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / LLayer D I := by unfold LLayer; field_simp [hD0_pos.ne']
        _ ≤ 1 / (L_star / 2) := one_div_le_one_div_of_le (by linarith) hLI_ge
        _ = 2 / L_star := by ring
    calc ∑ i ∈ Finset.range I,
          (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
           hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))
        ≤ ∑ i ∈ Finset.range I, 2 * Mbound / LLayer D i := Finset.sum_le_sum hlayer
      _ = (2 * Mbound) * ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (2 * Mbound) * (2 / L_star) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ Mbound := by
          have h4 : 4 / L_star ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hm := mul_le_mul_of_nonneg_left h4 hM_nn
          linarith [show 2 * Mbound * (2 / L_star) = Mbound * (4 / L_star) by ring]
  have hcomb := hpart.trans (add_le_add hsurv_le hexits_le)
  refine hcomb.trans_eq ?_
  dsimp [C, Mbound]
  have hexp_eq : -((r / 2) ^ 2) = -(r ^ 2 / 4) := by ring
  rw [hexp_eq]; ring

end SingleModulusHybrid

theorem Conjectures.NegMoments.SingleModulusHybridMoment : (open MeasureTheory in letI := Classical.propDecidable; (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ r θ c : ℝ, 0 < θ → θ ≤ 1 → 0 < r → r ≤ θ → 0 < c → ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧ ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → let prims := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive); 0 < prims.card → D0 ≤ Real.log ((q : ℝ) * b) → θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) → c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 → (1 / (b * (prims.card : ℝ))) * (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b), ‖(DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))⁻¹‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)) ∧ (1 / (b * (prims.card : ℝ))) * (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b), ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)) / DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4))) := by
  intro hGRH r θ c hθ0 hθ1 hr0 hrθ hc
  obtain ⟨C1, D01, hC1, hD01, h1⟩ := SingleModulusHybrid.halving_tree_moment hGRH hθ0 hθ1 hr0 hrθ hc false
  obtain ⟨C2, D02, hC2, hD02, h2⟩ := SingleModulusHybrid.halving_tree_moment hGRH hθ0 hθ1 hr0 hrθ hc true
  refine ⟨max C1 C2, max D01 D02, lt_of_lt_of_le hC1 (le_max_left _ _), hD01.trans (le_max_left _ _), ?_⟩
  intro q _ T b η hq hT hb hbT prims hprims hDb hθDb hη_lo hη_hi
  have hprims_eq : prims = SingleModulusHybrid.primSet q := by
    ext χ; simp only [prims, SingleModulusHybrid.primSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hprim_pos : 0 < (SingleModulusHybrid.primSet q).card := hprims_eq ▸ hprims
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b) :=
    (hD01.trans (le_max_left _ _)).trans hDb
  have hD_pos : 0 < Real.log ((q : ℝ) * T) :=
    lt_of_lt_of_le (Real.exp_pos 100) (hDb_e100.trans (Real.log_le_log (by positivity) (by nlinarith)))
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  have hη_nn : 0 ≤ η ^ (-(r ^ 2 / 4)) := Real.rpow_nonneg hη0.le _
  have hF1 := h1 q T b η hq hT hb hbT hprim_pos ((le_max_left _ _).trans hDb) hθDb hη_lo hη_hi
  have hF2 := h2 q T b η hq hT hb hbT hprim_pos ((le_max_right _ _).trans hDb) hθDb hη_lo hη_hi
  constructor
  · have heq : (1 / (b * (prims.card : ℝ))) * (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b),
        ‖(DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))⁻¹‖ ^ r) =
        SingleModulusHybrid.hybridAvg q T b (fun χ t => Real.exp (r * SingleModulusHybrid.YVal false χ η t)) := by
      rw [hprims_eq]; unfold SingleModulusHybrid.hybridAvg
      congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have h := SingleModulusHybrid.exp_r_YVal_eq (r := r) hGRH false χ hη0 hη_hi t
      simpa only [SingleModulusHybrid.lineS, Bool.false_eq_true, ite_false] using h.symm
    rw [heq]
    exact hF1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hη_nn)
  · have heq : (1 / (b * (prims.card : ℝ))) * (∑ χ ∈ prims, ∫ t in Set.Icc T (T + b),
        ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)) /
          DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ r) =
        SingleModulusHybrid.hybridAvg q T b (fun χ t => Real.exp (r * SingleModulusHybrid.YVal true χ η t)) := by
      rw [hprims_eq]; unfold SingleModulusHybrid.hybridAvg
      congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have h := SingleModulusHybrid.exp_r_YVal_eq (r := r) hGRH true χ hη0 hη_hi t
      simpa only [SingleModulusHybrid.lineS, ite_true] using h.symm
    rw [heq]
    exact hF2.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hη_nn)
