import Mathlib
import Conjectures.NegMoments.EulerDivisorWeightSqAndR
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.SingleModulusHybridMoment
import Conjectures.NegMoments.ZetaSingleLineMoment

namespace ApAllModuli

open MeasureTheory Complex Real Set Filter Finset
open scoped Topology ArithmeticFunction.Moebius FourierTransform

/-! ### Section 1: Character Orthogonality, Conductor Partition, Counting Bound, and Euler Weights -/

noncomputable abbrev primSet (l : ℕ) : Finset (DirichletCharacter ℂ l) :=
  SingleModulusHybrid.primSet l

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

noncomputable def primCount (l : ℕ) : ℝ :=
  ∑ d ∈ l.divisors, (ArithmeticFunction.moebius (l / d) : ℝ) * (Nat.totient d : ℝ)

noncomputable def Aql (q l : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹

lemma Aql_pos (q l : ℕ) : 0 < Aql q l := by
  unfold Aql
  refine Finset.prod_pos fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hsq : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hinv : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  exact inv_pos.mpr (by linarith)

lemma ap_counting_bound {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    {q a : ℕ} (hq : 1 ≤ q) :
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), g n| ≤ 1 + x / (q : ℝ) := by
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)
  have h1 : |∑ n ∈ S, g n| ≤ (S.card : ℝ) := by
    calc |∑ n ∈ S, g n|
        ≤ ∑ n ∈ S, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg n
      _ = (S.card : ℝ) := by simp
  have hcard : S.card ≤ ⌊x⌋₊ / q + 1 := by
    have hinj : Set.InjOn (fun n => n / q) (S : Set ℕ) := by
      intro m hm n hn hdiv
      have hm' := (Finset.mem_filter.mp hm).2
      have hn' := (Finset.mem_filter.mp hn).2
      have h1m := Nat.div_add_mod m q
      have h1n := Nat.div_add_mod n q
      have hq_eq : q * (m / q) = q * (n / q) := congrArg (q * ·) hdiv
      omega
    have hmaps : Set.MapsTo (fun n => n / q) (S : Set ℕ) ((Finset.range (⌊x⌋₊ / q + 1) : Finset ℕ) : Set ℕ) := by
      intro n hn
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
    have hle := Finset.card_le_card_of_injOn (fun n => n / q) hmaps hinj
    simpa [Finset.card_range] using hle
  have hcard_r : (S.card : ℝ) ≤ 1 + x / (q : ℝ) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hfl : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
      rw [le_div_iff₀ hq0]
      have hmul : (⌊x⌋₊ / q) * q ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ q
      have hmul_r : ((⌊x⌋₊ / q : ℕ) : ℝ) * (q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hmul
      exact hmul_r.trans (Nat.floor_le hx)
    have hcr : (S.card : ℝ) ≤ ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  exact h1.trans hcard_r

private lemma star_dirichlet_apply {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {u : ZMod d} (hu : IsUnit u) : star (χ u) = χ u⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  have hpow : (χ (v : ZMod d)) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (v : ZMod d)‖ ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
  have hnorm : ‖χ (v : ZMod d)‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖χ (v : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ < 1 ^ Fintype.card (ZMod d)ˣ :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
      rw [one_pow] at this; linarith
    · have : (1 : ℝ) ^ Fintype.card (ZMod d)ˣ < ‖χ (v : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ :=
        pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      rw [one_pow] at this; linarith
  have hstar_mul : star (χ (v : ZMod d)) * χ (v : ZMod d) = 1 := by
    have hmul : χ (v : ZMod d) * star (χ (v : ZMod d)) = ((‖χ (v : ZMod d)‖ : ℂ) ^ 2) := by
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (χ (v : ZMod d))
    rw [mul_comm, hmul, hnorm]; norm_num
  have hinv_one : (v : ZMod d)⁻¹ * (v : ZMod d) = 1 :=
    (ZMod.inv_mul_eq_one_of_isUnit v.isUnit (v : ZMod d)).mpr rfl
  have hinv_mul : χ ((v : ZMod d)⁻¹) * χ (v : ZMod d) = 1 := by
    rw [← map_mul, hinv_one, map_one]
  have hne0 : χ (v : ZMod d) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hinv_mul; exact zero_ne_one hinv_mul
  exact mul_right_cancel₀ hne0 (hstar_mul.trans hinv_mul.symm)

lemma char_orthogonality_ap {q a : ℕ} [NeZero q] (hcop : Nat.Coprime a q)
    (g : ℕ → ℝ) (N : ℕ) :
    ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), g n : ℝ) : ℂ) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ q,
          star (ψ (a : ZMod q)) * ∑ n ∈ Finset.Icc 1 N, ((g n : ℝ) : ℂ) * ψ (n : ZMod q) := by
  have hun : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have htot_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hswap : ∑ ψ : DirichletCharacter ℂ q,
        star (ψ (a : ZMod q)) * ∑ n ∈ Finset.Icc 1 N, ((g n : ℝ) : ℂ) * ψ (n : ZMod q) =
      ∑ n ∈ Finset.Icc 1 N, ((g n : ℝ) : ℂ) *
        ∑ ψ : DirichletCharacter ℂ q, ψ (a : ZMod q)⁻¹ * ψ (n : ZMod q) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [star_dirichlet_apply ψ hun]; ring
  rw [hswap]
  have heval : ∀ n ∈ Finset.Icc 1 N,
      (∑ ψ : DirichletCharacter ℂ q, ψ (a : ZMod q)⁻¹ * ψ (n : ZMod q)) =
        if n % q = a % q then (Nat.totient q : ℂ) else 0 := by
    intro n _
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hun (n : ZMod q)]
    have hiff : (a : ZMod q) = (n : ZMod q) ↔ n % q = a % q := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
      rfl
    by_cases h : n % q = a % q
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  have hsum : ∑ n ∈ Finset.Icc 1 N, ((g n : ℝ) : ℂ) *
        ∑ ψ : DirichletCharacter ℂ q, ψ (a : ZMod q)⁻¹ * ψ (n : ZMod q) =
      (Nat.totient q : ℂ) *
        ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), g n : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [heval n hn]
    split_ifs <;> ring
  rw [hsum, one_div, inv_mul_cancel_left₀ htot_ne]

lemma sum_all_eq_sum_divisors_prim {q : ℕ} [NeZero q] {α : Type*} [AddCommMonoid α]
    (F : DirichletCharacter ℂ q → α) :
    (∑ ψ : DirichletCharacter ℂ q, F ψ) =
      ∑ l ∈ q.divisors,
        if h : l ∣ q then ∑ χ ∈ primSet l, F (DirichletCharacter.changeLevel h χ) else 0 := by
  classical
  have hmaps : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ψ.conductor ∈ q.divisors := by
    intro ψ _
    exact Nat.mem_divisors.mpr ⟨ψ.conductor_dvd_level, NeZero.ne q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlq : l ∣ q := Nat.dvd_of_mem_divisors hl
  have : NeZero l := ⟨(Nat.pos_of_mem_divisors hl).ne'⟩
  rw [dite_eq_left hlq]
  symm
  refine Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel hlq χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    simp only [primSet, SingleModulusHybrid.primSet, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    rw [DirichletCharacter.conductor_changeLevel χ hlq]
    exact hχ
  · intro χ₁ _ χ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hlq heq
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    refine ⟨DirichletCharacter.changeLevel (dvd_of_eq hψ) ψ.primitiveCharacter, ?_, ?_⟩
    · simp only [primSet, SingleModulusHybrid.primSet, Finset.mem_filter, Finset.mem_univ, true_and,
        DirichletCharacter.isPrimitive_def]
      rw [DirichletCharacter.conductor_changeLevel ψ.primitiveCharacter (dvd_of_eq hψ),
        ψ.primitiveCharacter_isPrimitive, hψ]
    · rw [← DirichletCharacter.changeLevel_trans]
      exact ψ.changeLevel_primitiveCharacter
  · intro χ _; rfl

lemma primSet_card_eq_primCount {l : ℕ} (hl : 1 ≤ l) :
    ((primSet l).card : ℝ) = primCount l := by
  have h := Conjectures.NegMoments.PrimitiveCharGramIdentity l ({1} : Finset ℕ) (fun _ => (1 : ℂ)) hl
    (by intro n hn; rw [Finset.mem_singleton.mp hn]; exact Nat.coprime_one_left l)
  dsimp only at h
  simp only [Finset.sum_singleton, one_mul, Nat.cast_one, map_one, norm_one, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.dist_self, dvd_zero, ite_true,
    star_one, Complex.one_re] at h
  exact h

lemma primCount_nonneg {l : ℕ} (hl : 1 ≤ l) : 0 ≤ primCount l := by
  rw [← primSet_card_eq_primCount hl]; exact Nat.cast_nonneg _

private lemma card_dirichletCharacter (l : ℕ) [NeZero l] :
    Fintype.card (DirichletCharacter ℂ l) = Nat.totient l := by
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod l)) 1
  simp only [ZMod.inv_one, map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ite_true] at h1
  exact_mod_cast h1

lemma primCount_le_totient {l : ℕ} (hl : 1 ≤ l) : primCount l ≤ (Nat.totient l : ℝ) := by
  have : NeZero l := ⟨by omega⟩
  rw [← primSet_card_eq_primCount hl]
  have hle : (primSet l).card ≤ Fintype.card (DirichletCharacter ℂ l) := Finset.card_le_univ _
  have hcard : Fintype.card (DirichletCharacter ℂ l) = Nat.totient l := card_dirichletCharacter l
  exact_mod_cast hcard ▸ hle

lemma sum_primCount_div_totient {q : ℕ} (hq : 1 ≤ q) :
    ∑ l ∈ q.divisors, primCount l / (Nat.totient q : ℝ) = 1 := by
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [← Finset.sum_div, div_eq_one_iff_eq htot_pos.ne']
  have h1 := sum_all_eq_sum_divisors_prim (q := q) (fun _ => (1 : ℝ))
  have hcard : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := card_dirichletCharacter q
  have hlhs : (∑ _ψ : DirichletCharacter ℂ q, (1 : ℝ)) = (Nat.totient q : ℝ) := by
    simp [hcard]
  rw [hlhs] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlq : l ∣ q := Nat.dvd_of_mem_divisors hl
  have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
  rw [dite_eq_left hlq]
  simp [primSet_card_eq_primCount hl1]

lemma euler_weight_sq_lt {q : ℕ} (hq : 1 ≤ q) :
    ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (Aql q l) ^ 2 < 149 :=
  Conjectures.NegMoments.EulerDivisorWeightSqAndR.1 q hq

lemma euler_weight_l1_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * Aql q l ≤ 13 := by
  have htot_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq q.divisors
    (fun l => Real.sqrt (primCount l / (Nat.totient q : ℝ)))
    (fun l => Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l)
  have hrew_l : ∑ l ∈ q.divisors,
      Real.sqrt (primCount l / (Nat.totient q : ℝ)) *
        (Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l) =
      ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * Aql q l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hnn : 0 ≤ primCount l / (Nat.totient q : ℝ) :=
      div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors hl)) htot_pos.le
    rw [← mul_assoc, Real.mul_self_sqrt hnn]
  have hrew_r1 : ∑ l ∈ q.divisors, (Real.sqrt (primCount l / (Nat.totient q : ℝ))) ^ 2 = 1 := by
    rw [← sum_primCount_div_totient hq]
    refine Finset.sum_congr rfl fun l hl => Real.sq_sqrt
      (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors hl)) htot_pos.le)
  have hrew_r2 : ∑ l ∈ q.divisors, (Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l) ^ 2 =
      ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (Aql q l) ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors hl)) htot_pos.le)]
  rw [hrew_l, hrew_r1, hrew_r2, one_mul] at hcs
  have hsq : (∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * Aql q l) ^ 2 ≤ 13 ^ 2 := by
    have h149 := euler_weight_sq_lt hq; linarith
  have hsum_nn : 0 ≤ ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * Aql q l :=
    Finset.sum_nonneg fun l hl => mul_nonneg
      (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors hl)) htot_pos.le) (Aql_pos q l).le
  nlinarith only [hsq, hsum_nn]

private lemma divisor_card_rpow_le :
    ∃ C_tau : ℝ, 0 < C_tau ∧ ∀ q : ℕ, 1 ≤ q → (q.divisors.card : ℝ) ≤ C_tau * (q : ℝ) ^ (1 / 8 : ℝ) := by
  let C_tau : ℝ := (64 : ℝ) ^ 256
  refine ⟨C_tau, by positivity, fun q hq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hcard_prod : (q.divisors.card : ℝ) = ∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hq0
  have hq_prod : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (q.factorization p)) := by
    have hfp := Nat.prod_factorization_pow_eq_self hq0
    conv_lhs => rw [← hfp]
    rw [Finsupp.prod]; push_cast; rfl
  have hrpow_prod : (q : ℝ) ^ (1 / 8 : ℝ) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (q.factorization p) := by
    rw [hq_prod, finset_prod_rpow _ _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [hcard_prod, hrpow_prod]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 256)
    (fun p => ((q.factorization p + 1 : ℕ) : ℝ))).symm
  rw [hsplit]
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 256)
    (fun p => ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (q.factorization p))).symm
  rw [hsplit2, ← mul_assoc]
  have hhi : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 256), ((q.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 256), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (q.factorization p) := by
    refine prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
    have hp256 : 256 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) := by norm_num; exact_mod_cast hp256
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have hk : ((q.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q.factorization p) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := q.factorization p))
    exact hk.trans (pow_le_pow_left₀ (by norm_num) h2le _)
  have hlo : ∏ p ∈ q.primeFactors.filter (fun p => p < 256), ((q.factorization p + 1 : ℕ) : ℝ) ≤
      C_tau * ∏ p ∈ q.primeFactors.filter (fun p => p < 256), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (q.factorization p) := by
    have hfactor : ∀ p ∈ q.primeFactors.filter (fun p => p < 256),
        ((q.factorization p + 1 : ℕ) : ℝ) ≤ 64 * ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (q.factorization p) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      set e := q.factorization p
      have hpow8 : (2 : ℝ) ^ (e / 8) ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ e := by
        have h1 : (2 : ℝ) ^ (e / 8) ≤ (2 : ℝ) ^ ((e : ℝ) / 8) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self e 8
        have h2 : (2 : ℝ) ^ ((e : ℝ) / 8) ≤ (p : ℝ) ^ ((e : ℝ) / 8) :=
          Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
        have h3 : (p : ℝ) ^ ((e : ℝ) / 8) = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ e := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
        exact (h1.trans h2).trans_eq h3
      have hlin : ((e + 1 : ℕ) : ℝ) ≤ 64 * (2 : ℝ) ^ (e / 8) := by
        have hm : e / 8 + 1 ≤ 2 ^ (e / 8) := Nat.lt_two_pow_self (n := e / 8)
        have he : e + 1 ≤ 8 * (e / 8 + 1) := by omega
        have h1 : ((e + 1 : ℕ) : ℝ) ≤ 8 * ((2 ^ (e / 8) : ℕ) : ℝ) := by
          exact_mod_cast he.trans (Nat.mul_le_mul_left 8 hm)
        push_cast at h1 ⊢; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (e / 8) by positivity]
      exact hlin.trans (mul_le_mul_of_nonneg_left hpow8 (by norm_num))
    have hprod := prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) hfactor
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod
    refine hprod.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
    have hsub : q.primeFactors.filter (fun p => p < 256) ⊆ Finset.range 256 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard : (q.primeFactors.filter (fun p => p < 256)).card ≤ 256 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact pow_le_pow_right₀ (by norm_num) hcard
  exact mul_le_mul hlo hhi (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))

private lemma div_totient_rpow_le :
    ∃ C_phi : ℝ, 0 < C_phi ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) / (Nat.totient q : ℝ) ≤ C_phi * (q : ℝ) ^ (1 / 8 : ℝ) := by
  let C_phi : ℝ := (2 : ℝ) ^ 256
  refine ⟨C_phi, by positivity, fun q hq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have htot_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_eq : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using h
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hratio : (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [htot_eq, div_mul_eq_div_div, div_self hq_pos.ne', one_div, Finset.prod_inv_distrib]
  have hrpow : ∏ p ∈ q.primeFactors, (p : ℝ) ^ (1 / 8 : ℝ) ≤ (q : ℝ) ^ (1 / 8 : ℝ) := by
    have hprod_le : ∏ p ∈ q.primeFactors, p ≤ q := by
      have hdvd := Nat.prod_primeFactors_dvd q
      exact Nat.le_of_dvd (by omega) hdvd
    have hr : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hprod_le
    rw [← finset_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hr (by norm_num)
  rw [hratio]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hsplit := (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 256)
    (fun p => (1 - (p : ℝ)⁻¹)⁻¹)).symm
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 256)
    (fun p => (p : ℝ) ^ (1 / 8 : ℝ))).symm
  rw [hsplit, hsplit2, ← mul_assoc]
  have hhi : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 256), (1 - (p : ℝ)⁻¹)⁻¹ ≤
      ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < 256), (p : ℝ) ^ (1 / 8 : ℝ) := by
    refine prod_le_prod_real (fun p hp => ?_) fun p hp => ?_
    · have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      exact inv_nonneg.mpr (by linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ p by linarith)])
    · have hp256 : 256 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) := by norm_num; exact_mod_cast hp256
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2; exact h2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
      have hinv2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
        have hpi : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        linarith
      exact hinv2.trans h2le
  have hlo : ∏ p ∈ q.primeFactors.filter (fun p => p < 256), (1 - (p : ℝ)⁻¹)⁻¹ ≤
      C_phi * ∏ p ∈ q.primeFactors.filter (fun p => p < 256), (p : ℝ) ^ (1 / 8 : ℝ) := by
    have hfactor : ∀ p ∈ q.primeFactors.filter (fun p => p < 256),
        (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 * (p : ℝ) ^ (1 / 8 : ℝ) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hpi : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hinv2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]; linarith
      have h1le : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hprod := prod_le_prod_real (fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      exact inv_nonneg.mpr (by linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ p by linarith)])) hfactor
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod
    refine hprod.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
    have hsub : q.primeFactors.filter (fun p => p < 256) ⊆ Finset.range 256 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard : (q.primeFactors.filter (fun p => p < 256)).card ≤ 256 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact pow_le_pow_right₀ (by norm_num) hcard
  exact mul_le_mul hlo hhi
    (Finset.prod_nonneg fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      exact inv_nonneg.mpr (by linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ p by linarith)]))
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))

lemma euler_weight_small_l_le :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ q : ℕ, 1 ≤ q →
      ∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
        (primCount l / (Nat.totient q : ℝ)) * Aql q l ≤ C_sm * (q : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C_tau, hCt, htau⟩ := divisor_card_rpow_le
  obtain ⟨C_phi, hCp, hphi⟩ := div_totient_rpow_le
  refine ⟨13 * Real.sqrt (C_tau * C_phi), by positivity, fun q hq => ?_⟩
  set S := q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htot_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun l => Real.sqrt (primCount l / (Nat.totient q : ℝ)))
    (fun l => Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l)
  have hrew_l : ∑ l ∈ S, Real.sqrt (primCount l / (Nat.totient q : ℝ)) *
      (Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l) =
      ∑ l ∈ S, (primCount l / (Nat.totient q : ℝ)) * Aql q l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hnn : 0 ≤ primCount l / (Nat.totient q : ℝ) :=
      div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1)) htot_pos.le
    rw [← mul_assoc, Real.mul_self_sqrt hnn]
  have hrew_r1 : ∑ l ∈ S, (Real.sqrt (primCount l / (Nat.totient q : ℝ))) ^ 2 =
      ∑ l ∈ S, primCount l / (Nat.totient q : ℝ) :=
    Finset.sum_congr rfl fun l hl => Real.sq_sqrt
      (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1)) htot_pos.le)
  have hrew_r2 : ∑ l ∈ S, (Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l) ^ 2 ≤ 149 := by
    have heq : ∑ l ∈ S, (Real.sqrt (primCount l / (Nat.totient q : ℝ)) * Aql q l) ^ 2 =
        ∑ l ∈ S, (primCount l / (Nat.totient q : ℝ)) * (Aql q l) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1)) htot_pos.le)]
    rw [heq]
    have hsub : ∑ l ∈ S, (primCount l / (Nat.totient q : ℝ)) * (Aql q l) ^ 2 ≤
        ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (Aql q l) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)) q.divisors)
        (fun l hl _ => mul_nonneg (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors hl)) htot_pos.le) (sq_nonneg _))
    exact hsub.trans (euler_weight_sq_lt hq).le
  have hmass : ∑ l ∈ S, primCount l / (Nat.totient q : ℝ) ≤
      (C_tau * C_phi) * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hterm : ∀ l ∈ S, primCount l / (Nat.totient q : ℝ) ≤ Real.sqrt (q : ℝ) / (Nat.totient q : ℝ) := by
      intro l hl
      have hl_mem := Finset.mem_filter.mp hl
      have hl1 := Nat.pos_of_mem_divisors hl_mem.1
      have h1 : primCount l ≤ (l : ℝ) :=
        (primCount_le_totient hl1).trans (by exact_mod_cast Nat.totient_le l)
      exact div_le_div_of_nonneg_right (h1.trans hl_mem.2.le) htot_pos.le
    have h1 : ∑ l ∈ S, primCount l / (Nat.totient q : ℝ) ≤
        (q.divisors.card : ℝ) * (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ)) := by
      calc ∑ l ∈ S, primCount l / (Nat.totient q : ℝ)
          ≤ ∑ _l ∈ S, Real.sqrt (q : ℝ) / (Nat.totient q : ℝ) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ)) := by simp
        _ ≤ (q.divisors.card : ℝ) * (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    refine h1.trans ?_
    have hrew : (q.divisors.card : ℝ) * (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ)) =
        (q.divisors.card : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsq : Real.sqrt (q : ℝ) = (q : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
      rw [hsq]; ring
    rw [hrew]
    have hprod := mul_le_mul (htau q hq) (hphi q hq) (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hq0.le (-(1 / 2 : ℝ)))
    refine hmul.trans_eq ?_
    have hexp : (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) =
        (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; norm_num
    rw [← hexp]; ring
  rw [hrew_l, hrew_r1] at hcs
  have hsq_le : (∑ l ∈ S, (primCount l / (Nat.totient q : ℝ)) * Aql q l) ^ 2 ≤
      (13 * Real.sqrt (C_tau * C_phi) * (q : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul hmass hrew_r2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have h2 : (C_tau * C_phi) * (q : ℝ) ^ (-(1 / 4 : ℝ)) * 149 ≤
        (13 * Real.sqrt (C_tau * C_phi) * (q : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 := by
      have hq_sq : ((q : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 = (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hq_sq]
      have hnn : 0 ≤ C_tau * C_phi * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      linarith
    exact h1.trans h2
  have hsum_nn : 0 ≤ ∑ l ∈ S, (primCount l / (Nat.totient q : ℝ)) * Aql q l :=
    Finset.sum_nonneg fun l hl => mul_nonneg
      (div_nonneg (primCount_nonneg (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1)) htot_pos.le)
      (Aql_pos q l).le
  have hrhs_nn : 0 ≤ 13 * Real.sqrt (C_tau * C_phi) * (q : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  nlinarith only [hsq_le, hsum_nn, hrhs_nn]

/-! ### Section 2: Exact Sharp-Endpoint Mellin Kernel `W2` and Zero-Error Contour Shift -/

private lemma integral_Ioi_sq_exp_neg (c : ℂ) (hc_re : c.re = 2) :
    ∫ u in Ioi (0 : ℝ), (((u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (-(c * (u : ℂ))) = 1 / c ^ 3 := by
  have hc_ne : c ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hc_re] at this
  let G : ℝ → ℂ := fun u =>
    -((1 / 2 : ℂ) * ((u : ℂ) ^ 2 / c + 2 * (u : ℂ) / c ^ 2 + 2 / c ^ 3)) * Complex.exp (-(c * (u : ℂ)))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G (((u ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(c * (u : ℂ)))) u := by
    intro u _
    have hu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hpoly : HasDerivAt (fun x : ℝ => -((1 / 2 : ℂ) * ((x : ℂ) ^ 2 / c + 2 * (x : ℂ) / c ^ 2 + 2 / c ^ 3)))
        (-((1 / 2 : ℂ) * ((2 * (u : ℂ) ^ (2 - 1) * 1) / c + (2 * 1) / c ^ 2 + 0))) u :=
      (((((hu.pow 2).div_const c).add ((hu.const_mul 2).div_const (c ^ 2))).add
        (hasDerivAt_const u (2 / c ^ 3))).const_mul (1 / 2 : ℂ)).neg
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(c * (x : ℂ))))
        (Complex.exp (-(c * (u : ℂ))) * (-(c * 1))) u :=
      ((hu.const_mul c).neg).cexp
    refine (hpoly.mul hexp).congr_deriv ?_
    have hu2 : (((u ^ 2 / 2 : ℝ) : ℂ)) = (u : ℂ) ^ 2 / 2 := by push_cast; rfl
    rw [hu2]; norm_num; field_simp [hc_ne]; ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hnorm_G : ∀ u : ℝ, 0 ≤ u → ‖G u‖ ≤ (1 + u ^ 2) * Real.exp (-2 * u) := by
      intro u hu
      have hcn : (2 : ℝ) ≤ ‖c‖ := by
        have := Complex.abs_re_le_norm c; rw [hc_re] at this; norm_num at this; exact this
      have hexp_n : ‖Complex.exp (-(c * (u : ℂ)))‖ = Real.exp (-2 * u) := by
        rw [Complex.norm_exp]; congr 1
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, hc_re]
        ring
      rw [show G u = -((1 / 2 : ℂ) * ((u : ℂ) ^ 2 / c + 2 * (u : ℂ) / c ^ 2 + 2 / c ^ 3)) *
        Complex.exp (-(c * (u : ℂ))) from rfl, norm_mul, hexp_n, norm_neg, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12]
      have htri : ‖(u : ℂ) ^ 2 / c + 2 * (u : ℂ) / c ^ 2 + 2 / c ^ 3‖ ≤
          u ^ 2 / 2 + u / 2 + 1 / 4 := by
        have ha : ‖(u : ℂ) ^ 2 / c‖ ≤ u ^ 2 / 2 := by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hcn
        have hb : ‖2 * (u : ℂ) / c ^ 2‖ ≤ u / 2 := by
          rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu,
            show ‖(2 : ℂ)‖ = 2 by norm_num]
          have h4 : (4 : ℝ) ≤ ‖c‖ ^ 2 := by nlinarith
          calc 2 * u / ‖c‖ ^ 2 ≤ 2 * u / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
            _ = u / 2 := by ring
        have hc3 : ‖(2 : ℂ) / c ^ 3‖ ≤ 1 / 4 := by
          rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have h8 : (8 : ℝ) ≤ ‖c‖ ^ 3 := by
            have : (2 : ℝ) ^ 3 ≤ ‖c‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hcn 3
            norm_num at this; exact this
          calc 2 / ‖c‖ ^ 3 ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8
            _ = 1 / 4 := by ring
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc3))
      nlinarith [sq_nonneg (u - 1)]
    have htend_rhs : Tendsto (fun u : ℝ => (1 + u ^ 2) * Real.exp (-2 * u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
      have h2 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-2 * u)) atTop (𝓝 0) := by
        have ha := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
        have hb := ha.const_mul (1 / 4 : ℝ)
        simp only [mul_zero] at hb
        exact hb.congr fun u => by simp [Function.comp]; ring
      have h3 := h1.add h2
      simp only [add_zero] at h3
      exact h3.congr fun u => by ring
    exact squeeze_zero_norm' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hnorm_G) htend_rhs
  have hint_g : IntegrableOn (fun u : ℝ => (((u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (-(c * (u : ℂ)))) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ 2 / 2 * Real.exp (-2 * u)) (Ioi 0) volume := by
      have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 2) (by norm_num) (by norm_num)
      have hcont_r : Continuous (fun u : ℝ => u ^ 2 / 2 * Real.exp (-2 * u)) :=
        ((continuous_id.pow 2).div_const 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine h.mono' hcont_r.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, Real.rpow_one]
      have hexp : Real.exp (-2 * u) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      have hhalf : u ^ 2 / 2 ≤ u ^ 2 := by nlinarith
      exact mul_le_mul hhalf hexp (Real.exp_pos _).le (sq_nonneg u)
    have hcont_g : Continuous (fun u : ℝ => (((u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (-(c * (u : ℂ)))) :=
      (Complex.continuous_ofReal.comp ((continuous_id.pow 2).div_const 2)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
    refine h1.mono' hcont_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hre : (-(c * (u : ℂ))).re = -2 * u := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hc_re]
      ring
    rw [hre]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g htend
  rw [hftc]
  simp only [G, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
    zero_add, neg_zero, Complex.exp_zero, mul_one, zero_sub, neg_neg]
  ring

private lemma mellin_inv_cube_aux (v : ℝ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
      if 0 ≤ v then (((v ^ 2 / 2 * Real.exp (-2 * v) : ℝ) : ℂ)) else 0 := by
  let f : ℝ → ℂ := fun u => if 0 ≤ u then (((u ^ 2 / 2 * Real.exp (-2 * u) : ℝ) : ℂ)) else 0
  have hf_cont : Continuous f := by
    refine continuous_if_le continuous_const continuous_id
      (Complex.continuous_ofReal.comp (((continuous_id.pow 2).div_const 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
      continuous_const.continuousOn ?_
    intro u hu; subst hu; simp
  have hf_int : Integrable f := by
    have hpos : IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-2 * u)) (Ioi 0) volume := by
      have h1 := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 2) (by norm_num) (by norm_num)
      have hcont_r : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-2 * u)) :=
        (continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine h1.mono' hcont_r.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg u)
    have heq : f = (Ici (0 : ℝ)).indicator (fun u => (((u ^ 2 / 2 * Real.exp (-2 * u) : ℝ) : ℂ))) := by
      ext u; simp [f, Set.indicator]
    rw [heq, integrable_indicator_iff measurableSet_Ici]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hreal : IntegrableOn (fun u : ℝ => u ^ 2 / 2 * Real.exp (-2 * u)) (Ioi 0) volume :=
      IntegrableOn.congr_fun (hpos.const_mul (1 / 2 : ℝ)) (fun u _ => by ring) measurableSet_Ioi
    exact hreal.ofReal
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ = 1 / ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 3 := by
    intro ξ
    rw [Real.fourier_eq']
    have heq1 : (∫ u : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) • f u) =
        ∫ u in Ioi (0 : ℝ), (((u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (-(((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ))) := by
      have hind : (fun u : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) • f u) =
          (Ici (0 : ℝ)).indicator (fun u => (((u ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (-(((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)))) := by
        ext u
        by_cases hu : 0 ≤ u
        · simp only [f, ite_eq_left hu, Set.indicator_of_mem (Set.mem_Ici.mpr hu), smul_eq_mul]
          have hinn : inner ℝ u ξ = ξ * u := rfl
          rw [hinn, Complex.ofReal_mul (u ^ 2 / 2) (Real.exp (-2 * u)), Complex.ofReal_exp]
          have hmul : Complex.exp (((-2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I) *
              (((u ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (((-2 * u : ℝ) : ℂ))) =
              ((u ^ 2 / 2 : ℝ) : ℂ) *
                (Complex.exp (((-2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-2 * u : ℝ) : ℂ))) := by ring
          rw [hmul, ← Complex.exp_add]; congr 2; push_cast; ring
        · simp [f, ite_eq_right hu, Set.indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu)]
      rw [hind, integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [heq1]
    exact integral_Ioi_sq_exp_neg ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) (by simp)
  have hF_int : Integrable (𝓕 f) := by
    have hdom : Integrable (fun ξ : ℝ => (1 : ℝ) / (1 + ξ ^ 2)) := by
      simpa [one_div] using integrable_inv_one_add_sq
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (𝓕 f) := by
        have heq_inv : 𝓕 f = fun ξ => (((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 3)⁻¹ :=
          funext fun ξ => by rw [hF_eq ξ, one_div]
        rw [heq_inv]
        have hbase : Continuous (fun ξ : ℝ => (2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
        have hpow3 : Continuous (fun ξ : ℝ => ((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ 3) :=
          hbase.pow 3
        refine hpow3.inv₀ fun ξ => ?_
        apply pow_ne_zero 3
        intro h; have := congrArg Complex.re h; simp at this
      exact hcont.aestronglyMeasurable
    · rw [hF_eq ξ, norm_div, norm_one, norm_pow]
      have hn : Real.sqrt (1 + ξ ^ 2) ≤ ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        apply Real.sqrt_le_sqrt
        simp only [Complex.add_re, Complex.re_ofNat, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.add_im, Complex.im_ofNat, Complex.ofReal_im, Complex.mul_im,
          mul_zero, sub_zero, add_zero, zero_add, mul_one]
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hpi2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
        have hsq_pi : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
          have : (2 * Real.pi * ξ) ^ 2 - ξ ^ 2 = ((2 * Real.pi) ^ 2 - 1) * ξ ^ 2 := by ring
          nlinarith [sq_nonneg ξ, hpi2]
        nlinarith [hsq_pi]
      have hn1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg ξ]
      have hcube : 1 + ξ ^ 2 ≤ ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 3 := by
        have hsq : 1 + ξ ^ 2 = (Real.sqrt (1 + ξ ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        calc 1 + ξ ^ 2 = (Real.sqrt (1 + ξ ^ 2)) ^ 2 * 1 := by rw [mul_one]; exact hsq
          _ ≤ (Real.sqrt (1 + ξ ^ 2)) ^ 2 * Real.sqrt (1 + ξ ^ 2) :=
              mul_le_mul_of_nonneg_left hn1 (sq_nonneg _)
          _ = (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by ring
          _ ≤ ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 3 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 3
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hcube
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) v
  rw [Real.fourierInv_eq'] at hinv
  have hrew : (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ v : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 := by
    have h1 : ∀ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ v : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ =
        (fun t : ℝ => Complex.exp ((t * v : ℝ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)
          (2 * Real.pi * ξ) := fun ξ => by
      have hinn : inner ℝ ξ v = v * ξ := rfl
      rw [hF_eq ξ, smul_eq_mul, mul_one_div, hinn]
      congr 2; push_cast; ring
    simp_rw [h1]
    rw [MeasureTheory.Measure.integral_comp_mul_left (g := fun t : ℝ =>
      Complex.exp ((t * v : ℝ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) (2 * Real.pi)]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul]
    push_cast; rw [one_div]
  rw [hrew] at hinv
  exact hinv

lemma mellin_inv_cube {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
      if 1 ≤ y then (((Real.log y) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  have h := congrArg (fun z : ℂ => ((y ^ 2 : ℝ) : ℂ) * z) (mellin_inv_cube_aux (Real.log y))
  have hlhs : ((y ^ 2 : ℝ) : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, Complex.exp ((t * Real.log y : ℝ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 := by
    rw [mul_left_comm, ← integral_const_mul]
    refine congrArg ((1 / (2 * Real.pi : ℂ)) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    dsimp only
    rw [mul_div_assoc', Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    have hy2 : ((y ^ 2 : ℝ) : ℂ) = Complex.exp ((2 : ℂ) * ((Real.log y : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 1
      rw [show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [hy2, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hlhs] at h
  rw [h]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [ite_eq_left hlog_nn, ite_eq_left hy1, ← Complex.ofReal_mul]
    congr 1
    have hcan : y ^ 2 * Real.exp (-2 * Real.log y) = 1 := by
      rw [show -2 * Real.log y = -(((2 : ℕ) : ℝ) * Real.log y) by norm_num, ← Real.log_pow,
        Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
    calc y ^ 2 * (Real.log y ^ 2 / 2 * Real.exp (-2 * Real.log y))
        = Real.log y ^ 2 / 2 * (y ^ 2 * Real.exp (-2 * Real.log y)) := by ring
      _ = Real.log y ^ 2 / 2 := by rw [hcan, mul_one]
  · have hlog_neg : ¬ 0 ≤ Real.log y := by
      rw [not_le]; exact Real.log_neg hy (lt_of_not_ge hy1)
    rw [ite_eq_right hlog_neg, ite_eq_right hy1, mul_zero]

noncomputable def W2 (δ : ℝ) (s : ℂ) : ℂ :=
  (1 - 2 * Complex.exp (-((δ : ℂ) * s)) + Complex.exp (-((2 * δ : ℝ) : ℂ) * s)) /
    (((δ ^ 2 : ℝ) : ℂ) * s ^ 3)

lemma W2_eq_factored {δ : ℝ} (hδ : δ ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    W2 δ s = (1 / s) * ((1 - Complex.exp (-((δ : ℂ) * s))) / ((δ : ℂ) * s)) ^ 2 := by
  unfold W2
  have h2 : Complex.exp (-((2 * δ : ℝ) : ℂ) * s) = Complex.exp (-((δ : ℂ) * s)) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  push_cast; field_simp [hδc, hs]; ring

lemma norm_one_sub_exp_div_le_one {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ‖(1 - Complex.exp (-w)) / w‖ ≤ 1 := by
  have hint : (1 - Complex.exp (-w)) / w = ∫ u in (0 : ℝ)..1, Complex.exp (-(u : ℂ) * w) := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -Complex.exp (-(x : ℂ) * w) / w) (Complex.exp (-(u : ℂ) * w)) u := by
      intro u _
      have hu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * w))
          (Complex.exp (-(u : ℂ) * w) * (-(1 : ℂ) * w)) u := ((hu.neg).mul_const w).cexp
      refine (h1.neg.div_const w).congr_deriv ?_
      field_simp [hw0]
    have hcont_e : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * w)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_e.intervalIntegrable 0 1)
    rw [hftc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      neg_mul, one_mul]
    field_simp [hw0]; ring
  rw [hint]
  have hcont_en : Continuous (fun u : ℝ => ‖Complex.exp (-(u : ℂ) * w)‖) :=
    continuous_norm.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const))
  calc ‖∫ u in (0 : ℝ)..1, Complex.exp (-(u : ℂ) * w)‖
      ≤ ∫ u in (0 : ℝ)..1, ‖Complex.exp (-(u : ℂ) * w)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_en.intervalIntegrable 0 1)
          intervalIntegrable_const fun u hu => ?_
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        nlinarith [hu.1]
    _ = 1 := by simp

lemma norm_W2_le_inv {δ σ t : ℝ} (hδ : 0 < δ) (hσ : 1 / 2 ≤ σ) :
    ‖W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 3 / (1 + |t|) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  rw [W2_eq_factored hδ.ne' hs0, norm_mul, norm_div, norm_one, norm_pow]
  have h1 : ‖(1 - Complex.exp (-((δ : ℂ) * s))) / ((δ : ℂ) * s)‖ ≤ 1 := by
    apply norm_one_sub_exp_div_le_one
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hs_re]
      nlinarith
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') hs0
  have hsq : ‖(1 - Complex.exp (-((δ : ℂ) * s))) / ((δ : ℂ) * s)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((1 - Complex.exp (-((δ : ℂ) * s))) / ((δ : ℂ) * s))]
  have hsn : (1 + |t|) / 3 ≤ ‖s‖ := by
    have hre : 1 / 2 ≤ ‖s‖ := by linarith [Complex.abs_re_le_norm s, abs_of_nonneg (show 0 ≤ s.re by linarith)]
    have him : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
    linarith
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  calc 1 / ‖s‖ * ‖(1 - Complex.exp (-((δ : ℂ) * s))) / ((δ : ℂ) * s)‖ ^ 2
      ≤ 1 / ‖s‖ * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / ‖s‖ := mul_one _
    _ ≤ 1 / ((1 + |t|) / 3) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsn
    _ = 3 / (1 + |t|) := by field_simp

lemma norm_W2_le_cube {δ σ t : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (ht : t ≠ 0) :
    ‖W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 / (δ ^ 2 * |t| ^ 3) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have ht0 : 0 < |t| := abs_pos.mpr ht
  have him : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
  unfold W2
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ), norm_pow]
  have hnum : ‖(1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * s)) + Complex.exp (-((2 * δ : ℝ) : ℂ) * s)‖ ≤ 4 := by
    have he1 : ‖Complex.exp (-((δ : ℂ) * s))‖ ≤ 1 := by
      rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hs_re]
      nlinarith
    have he2 : ‖Complex.exp (-((2 * δ : ℝ) : ℂ) * s)‖ ≤ 1 := by
      rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero, hs_re]
      nlinarith
    calc ‖(1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * s)) + Complex.exp (-((2 * δ : ℝ) : ℂ) * s)‖
        ≤ ‖(1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * s))‖ + ‖Complex.exp (-((2 * δ : ℝ) : ℂ) * s)‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖2 * Complex.exp (-((δ : ℂ) * s))‖ + 1 := by linarith [norm_sub_le (1 : ℂ) (2 * Complex.exp (-((δ : ℂ) * s)))]
      _ ≤ 1 + 2 * 1 + 1 := by rw [norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
      _ = 4 := by norm_num
  have hden : δ ^ 2 * |t| ^ 3 ≤ δ ^ 2 * ‖s‖ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le him 3) (sq_nonneg δ)
  exact div_le_div₀ (by norm_num) hnum (by positivity) hden

lemma mellin_W2_indicator {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let δ : ℝ := 1 / (8 * z)
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) =
      if n ≤ ⌊x⌋₊ then (1 : ℂ) else 0 := by
  intro z δ
  have hz : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have heq : ∀ t : ℝ,
      ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
        ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) =
      (1 / ((δ ^ 2 : ℝ) : ℂ)) * (
        (((z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 -
        2 * ((((Real.exp (-δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
        ((((Real.exp (-2 * δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hpow_zn (a : ℝ) (ha : 0 < a) :
        ((a * z / n : ℝ) : ℂ) ^ s = Complex.exp ((Real.log a : ℂ) * s) * ((z : ℂ) ^ s * (n : ℂ) ^ (-s)) := by
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
      have hazn_pos : 0 < a * z / n := by positivity
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hazn_pos.ne'),
        Complex.cpow_def_of_ne_zero hz_ne, Complex.cpow_def_of_ne_zero hn_ne,
        ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hazn_pos.le, ← Complex.ofReal_log hz0.le, ← Complex.ofReal_log hn0.le,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlog : Real.log (a * z / n) = Real.log a + Real.log z - Real.log n := by
        rw [Real.log_div (mul_pos ha hz0).ne' hn0.ne', Real.log_mul ha.ne' hz0.ne']
      rw [hlog]; push_cast; ring
    have h1 := hpow_zn 1 zero_lt_one
    simp only [one_mul, Real.log_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    have h2 := hpow_zn (Real.exp (-δ)) (Real.exp_pos _)
    rw [Real.log_exp] at h2
    have h3 := hpow_zn (Real.exp (-2 * δ)) (Real.exp_pos _)
    rw [Real.log_exp] at h3
    rw [h1, h2, h3]
    unfold W2
    have he2 : Complex.exp (((-δ : ℝ) : ℂ) * s) = Complex.exp (-((δ : ℂ) * s)) := by congr 1; push_cast; ring
    have he3 : Complex.exp (((-2 * δ : ℝ) : ℂ) * s) = Complex.exp (-((2 * δ : ℝ) : ℂ) * s) := by congr 1; push_cast; ring
    rw [he2, he3]
    have hδc : ((δ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ0.ne')
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
    field_simp [hδc, hs0]
  have hint_cube (y : ℝ) (hy : 0 < y) :
      Integrable (fun t : ℝ => ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
    have hdom : Integrable (fun t : ℝ => y ^ 2 / (1 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (y ^ 2)
    have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hnum : Continuous (fun t : ℝ => (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have heq_e : (fun t : ℝ => (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
        funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') _
      rw [heq_e]
      exact Complex.continuous_exp.comp (continuous_const.mul hline)
    have hden : Continuous (fun t : ℝ => (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹) :=
      (hline.pow 3).inv₀ fun t => pow_ne_zero 3 (fun h => by have := congrArg Complex.re h; simp at this)
    have hcont : Continuous (fun t : ℝ => ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
      have heq_d : (fun t : ℝ => ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) =
          fun t : ℝ => ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹ :=
        funext fun t => div_eq_mul_inv _ _
      rw [heq_d]
      exact hnum.mul hden
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    · rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
      rw [hre, Real.rpow_two]
      have hn : Real.sqrt (1 + t ^ 2) ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        apply Real.sqrt_le_sqrt; simp; nlinarith
      have hn1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg t]
      have hcube : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
        have hsq : 1 + t ^ 2 = (Real.sqrt (1 + t ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        calc 1 + t ^ 2 = (Real.sqrt (1 + t ^ 2)) ^ 2 * 1 := by rw [mul_one]; exact hsq
          _ ≤ (Real.sqrt (1 + t ^ 2)) ^ 2 * Real.sqrt (1 + t ^ 2) := mul_le_mul_of_nonneg_left hn1 (sq_nonneg _)
          _ = (Real.sqrt (1 + t ^ 2)) ^ 3 := by ring
          _ ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 3
      exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hcube
  have hi1 := hint_cube (z / n) (by positivity)
  have hi2 := (hint_cube (Real.exp (-δ) * z / n) (by positivity)).const_mul (2 : ℂ)
  have hi3 := hint_cube (Real.exp (-2 * δ) * z / n) (by positivity)
  have hi12 : Integrable (fun t : ℝ =>
      (((z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3 -
      2 * ((((Real.exp (-δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)) :=
    hi1.sub hi2
  simp_rw [heq]
  rw [integral_const_mul, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  have hm1 := mellin_inv_cube (y := z / n) (by positivity)
  have hm2 := mellin_inv_cube (y := Real.exp (-δ) * z / n) (by positivity)
  have hm3 := mellin_inv_cube (y := Real.exp (-2 * δ) * z / n) (by positivity)
  have hdist : (1 / (2 * Real.pi : ℂ)) * ((1 / ((δ ^ 2 : ℝ) : ℂ)) *
      ((∫ t : ℝ, ((z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) -
       2 * (∫ t : ℝ, ((Real.exp (-δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
       (∫ t : ℝ, ((Real.exp (-2 * δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3))) =
      (1 / ((δ ^ 2 : ℝ) : ℂ)) * (
        ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) -
        2 * ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((Real.exp (-δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3) +
        ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((Real.exp (-2 * δ) * z / n : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) / ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
    ring
  rw [hdist, hm1, hm2, hm3]
  by_cases hle : n ≤ ⌊x⌋₊
  · rw [ite_eq_left hle]
    have hnr : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
    have h3 : 1 ≤ Real.exp (-2 * δ) * z / n := by
      rw [one_le_div hn0]
      have hexp : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
      have hmul : (1 - 2 * δ) * z = z - 1 / 4 := by dsimp [δ]; field_simp [hz0.ne']; ring
      have hle2 : (1 - 2 * δ) * z ≤ Real.exp (-2 * δ) * z := mul_le_mul_of_nonneg_right hexp hz0.le
      dsimp [z] at hmul hle2 ⊢; linarith
    have h2 : 1 ≤ Real.exp (-δ) * z / n :=
      h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hz0.le) hn0.le)
    have h1 : 1 ≤ z / n := by
      rw [one_le_div hn0]; dsimp [z]; linarith
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    have hl2 : Real.log (Real.exp (-δ) * z / n) = Real.log (z / n) - δ := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
    have hl3 : Real.log (Real.exp (-2 * δ) * z / n) = Real.log (z / n) - 2 * δ := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
    rw [hl2, hl3]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
    push_cast; field_simp [hδc]; ring
  · rw [ite_eq_right hle]
    have hgt : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ n by omega)
    have h1 : ¬ 1 ≤ z / n := by rw [not_le, div_lt_one hn0]; dsimp [z]; linarith
    have h2 : ¬ 1 ≤ Real.exp (-δ) * z / n := by
      rw [not_le, div_lt_one hn0]
      have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [show z < n by dsimp [z]; linarith]
    have h3 : ¬ 1 ≤ Real.exp (-2 * δ) * z / n := by
      rw [not_le, div_lt_one hn0]
      have : Real.exp (-2 * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [show z < n by dsimp [z]; linarith]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; simp

def arithCoeff (flag : Bool) (n : ℕ) : ℝ :=
  if flag then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ)

lemma abs_arithCoeff_le_one (flag : Bool) (n : ℕ) : |arithCoeff flag n| ≤ 1 := by
  cases flag
  · simp only [arithCoeff, Bool.false_eq_true, ite_false]
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hsf : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
  · simp only [arithCoeff, ite_true]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ArithmeticFunction.liouville_apply hn]; push_cast; simp

noncomputable def Fg {N : ℕ} [NeZero N] (flag : Bool) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  if flag then DirichletCharacter.LFunction (χ ^ 2) (2 * s) / DirichletCharacter.LFunction χ s
  else (DirichletCharacter.LFunction χ s)⁻¹

lemma liouville_eq_sq_conv_moebius (n : ℕ) (_hn : 1 ≤ n) :
    (ArithmeticFunction.liouville n : ℤ) =
      ∑ d ∈ n.divisors, (if IsSquare d then (1 : ℤ) else 0) * ArithmeticFunction.moebius (n / d) := by
  let sqF : ArithmeticFunction ℤ :=
    ⟨fun k => if k ≠ 0 ∧ IsSquare k then 1 else 0, by simp⟩
  have hsq_mul : sqF.IsMultiplicative := by
    refine ⟨by simp [sqF, IsSquare.one], fun {a b} hab => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp [sqF]
    by_cases hb : b = 0
    · subst hb; simp [sqF]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    have hiff : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      constructor
      · intro h
        have heven : ∀ p, Even ((a * b).factorization p) := by
          obtain ⟨k, hk⟩ := h
          intro p
          by_cases hk0 : k = 0
          · subst hk0; simp at hk; omega
          rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
          exact ⟨k.factorization p, rfl⟩
        have hsq_of_even : ∀ m, m ≠ 0 → (∀ p, Even (m.factorization p)) → IsSquare m := by
          intro m hm hev
          refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
          rw [← sq, ← Finset.prod_pow]
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
          rw [Finsupp.prod]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul]
          obtain ⟨r, hr⟩ := hev p
          congr 1; omega
        refine ⟨hsq_of_even a ha fun p => ?_, hsq_of_even b hb fun p => ?_⟩
        · have hp := heven p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at hp
          by_cases hpr : p.Prime
          · by_cases hpa : p ∣ a
            · have hpb : ¬ p ∣ b := fun h =>
                hpr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
              have h0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
              rwa [h0, add_zero] at hp
            · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact ⟨0, rfl⟩
          · rw [Nat.factorization_eq_zero_of_not_prime a hpr]; exact ⟨0, rfl⟩
        · have hp := heven p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at hp
          by_cases hpr : p.Prime
          · by_cases hpb : p ∣ b
            · have hpa : ¬ p ∣ a := fun h =>
                hpr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h hpb)
              have h0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
              rwa [h0, zero_add] at hp
            · rw [Nat.factorization_eq_zero_of_not_dvd hpb]; exact ⟨0, rfl⟩
          · rw [Nat.factorization_eq_zero_of_not_prime b hpr]; exact ⟨0, rfl⟩
      · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact ⟨x * y, by ring⟩
    simp only [sqF, ArithmeticFunction.coe_mk, ne_eq, hab0, not_false_eq_true, true_and, ha, hb]
    by_cases hsa : IsSquare a <;> by_cases hsb : IsSquare b
    · rw [ite_eq_left (hiff.mpr ⟨hsa, hsb⟩), ite_eq_left hsa, ite_eq_left hsb, mul_one]
    · rw [ite_eq_right (fun h => hsb (hiff.mp h).2), ite_eq_left hsa, ite_eq_right hsb, mul_zero]
    · rw [ite_eq_right (fun h => hsa (hiff.mp h).1), ite_eq_right hsa, zero_mul]
    · rw [ite_eq_right (fun h => hsa (hiff.mp h).1), ite_eq_right hsa, zero_mul]
  have hconv_mul : (sqF * ArithmeticFunction.moebius).IsMultiplicative :=
    hsq_mul.mul ArithmeticFunction.isMultiplicative_moebius
  have heq : sqF * ArithmeticFunction.moebius = ArithmeticFunction.liouville := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (sqF * ArithmeticFunction.moebius) hconv_mul
      ArithmeticFunction.liouville ArithmeticFunction.isMultiplicative_liouville).mpr fun p k hpr => ?_
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y => sqF x * ArithmeticFunction.moebius y),
      Nat.divisors_prime_pow hpr, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hliouv : ArithmeticFunction.liouville (p ^ k) = (-1 : ℤ) ^ k := by
      rw [ArithmeticFunction.liouville_apply (pow_ne_zero k hpr.ne_zero),
        ArithmeticFunction.cardFactors_apply_prime_pow hpr]
    rw [hliouv]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        sqF (p ^ j) * ArithmeticFunction.moebius (p ^ k / p ^ j) =
          if j = k then (if Even k then 1 else 0)
          else if j + 1 = k then (if Even j then -1 else 0) else 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.pow_div hjk hpr.pos]
      have hsq_p : IsSquare (p ^ j) ↔ Even j := by
        constructor
        · rintro ⟨m, hm⟩
          have hm0 : m ≠ 0 := fun h0 => by subst h0; simp at hm; exact hpr.ne_zero hm.1
          have hfac := congrArg (fun x => x.factorization p) hm
          simp only [Nat.Prime.factorization_pow hpr, Finsupp.single_eq_same,
            Nat.factorization_mul hm0 hm0, Finsupp.add_apply] at hfac
          exact ⟨m.factorization p, hfac⟩
        · rintro ⟨r, rfl⟩; exact ⟨p ^ r, by rw [← pow_add]⟩
      have hpj0 : p ^ j ≠ 0 := pow_ne_zero j hpr.ne_zero
      by_cases h1 : j = k
      · subst h1
        rw [ite_eq_left rfl, Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, mul_one]
        simp only [sqF, ArithmeticFunction.coe_mk, ne_eq, hpj0, not_false_eq_true, true_and, hsq_p]
      · rw [ite_eq_right h1]
        by_cases h2 : j + 1 = k
        · rw [ite_eq_left h2, show k - j = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hpr]
          simp only [sqF, ArithmeticFunction.coe_mk, ne_eq, hpj0, not_false_eq_true, true_and, hsq_p]
          split_ifs <;> ring
        · rw [ite_eq_right h2]
          have hge2 : 2 ≤ k - j := by omega
          have hnsf : ¬ Squarefree (p ^ (k - j)) := by
            intro hsf
            have h2 : p * p ∣ p ^ (k - j) := by
              rw [← sq]; exact pow_dvd_pow p hge2
            exact hpr.ne_one (Nat.isUnit_iff.mp (hsf p h2))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.even_or_odd k with hk_ev | ⟨r, rfl⟩
    · have hsum_ev : ∑ j ∈ Finset.range (k + 1),
          (if j = k then (if Even k then (1 : ℤ) else 0)
           else if j + 1 = k then (if Even j then -1 else 0) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, ite_eq_left hk_ev]
        · intro j _ hjk
          rw [ite_eq_right hjk]
          by_cases h2 : j + 1 = k
          · rw [ite_eq_left h2]
            have hnev : ¬ Even j := by obtain ⟨m, hm⟩ := hk_ev; rintro ⟨t, ht⟩; omega
            rw [ite_eq_right hnev]
          · rw [ite_eq_right h2]
        · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
      rw [hsum_ev, hk_ev.neg_one_pow]
    · have hsum_odd : ∑ j ∈ Finset.range (2 * r + 1 + 1),
          (if j = 2 * r + 1 then (if Even (2 * r + 1) then (1 : ℤ) else 0)
           else if j + 1 = 2 * r + 1 then (if Even j then -1 else 0) else 0) = -1 := by
        rw [Finset.sum_eq_single (2 * r)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (even_two_mul r)]
        · intro j _ hjne
          by_cases h1 : j = 2 * r + 1
          · rw [ite_eq_left h1, ite_eq_right (by rintro ⟨t, ht⟩; omega)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      rw [hsum_odd, pow_succ, pow_mul]; norm_num
  have hval := congrArg (fun f : ArithmeticFunction ℤ => f n) heq
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y => sqF x * ArithmeticFunction.moebius y)] at hval
  rw [← hval]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [sqF, hd0]

lemma Fg_series_eq {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, if 1 ≤ n then ((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod N) * ((n : ℂ) ^ (-s)) else 0) =
      Fg flag ψ s := by
  have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re ψ hs
  have hmu : (∑' n : ℕ, if 1 ≤ n then ((ArithmeticFunction.moebius n : ℝ) : ℂ) * ψ (n : ZMod N) * ((n : ℂ) ^ (-s)) else 0) =
      (DirichletCharacter.LFunction ψ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    have hmul := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs
    have heq : LSeries ((fun n : ℕ => ψ (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s =
        (LSeries (fun n : ℕ => ψ (n : ZMod N)) s)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    rw [← heq, LSeries]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.le_add_left, ite_true, LSeries.term_of_ne_zero (Nat.succ_ne_zero k),
        Pi.mul_apply, Complex.cpow_neg, div_eq_mul_inv]
      push_cast; ring
  cases flag
  · simpa only [arithCoeff, Fg, Bool.false_eq_true, ite_false] using hmu
  · simp only [arithCoeff, Fg, ite_true]
    rw [DirichletCharacter.LFunction_eq_LSeries (ψ ^ 2) (by simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith),
      DirichletCharacter.LFunction_eq_LSeries ψ hs, div_eq_mul_inv]
    have hmul_mu := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs
    rw [← eq_inv_of_mul_eq_one_right hmul_mu]
    let fSq : ℕ → ℂ := fun n => if n ≠ 0 ∧ IsSquare n then ψ (n : ZMod N) else 0
    have hLsq : LSeries fSq s = LSeries (fun n : ℕ => (ψ ^ 2) (n : ZMod N)) (2 * s) := by
      have hsum_sq : LSeriesSummable (fun n : ℕ => (ψ ^ 2) (n : ZMod N)) (2 * s) :=
        DirichletCharacter.LSeriesSummable_of_one_lt_re (ψ ^ 2) (by simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith)
      have hinj : Function.Injective (fun k : ℕ => k ^ 2) := fun a b hab => by
        have := congrArg Nat.sqrt hab; simpa [Nat.sqrt_eq] using this
      have hzero_out : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => k ^ 2) → LSeries.term fSq s n = 0 := by
        intro n hn
        by_cases hn0 : n = 0
        · simp [hn0, LSeries.term]
        · simp only [LSeries.term_of_ne_zero hn0, fSq, ne_eq, hn0, not_false_eq_true, true_and]
          have hnsq : ¬ IsSquare n := fun ⟨k, hk⟩ => hn ⟨k, by dsimp only; rw [sq, hk]⟩
          simp [hnsq]
      have hcomp_eq : (LSeries.term fSq s) ∘ (fun k : ℕ => k ^ 2) =
          LSeries.term (fun n : ℕ => (ψ ^ 2) (n : ZMod N)) (2 * s) := by
        ext k
        simp only [Function.comp_apply]
        cases k with
        | zero => simp [LSeries.term]
        | succ m =>
          have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
          have hm2 : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hm0
          rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm0]
          have hfSq_v : fSq ((m + 1) ^ 2) = ψ (((m + 1) ^ 2 : ℕ) : ZMod N) := by
            simp only [fSq, ne_eq, hm2, not_false_eq_true, IsSquare.sq, and_self, ite_true]
          have hψ2 : (ψ ^ 2) ((m + 1 : ℕ) : ZMod N) = ψ (((m + 1) ^ 2 : ℕ) : ZMod N) := by
            rw [sq, MulChar.mul_apply, ← map_mul, ← Nat.cast_mul, sq]
          have hpow : (((m + 1) ^ 2 : ℕ) : ℂ) ^ s = (((m + 1 : ℕ) : ℂ) ^ (2 * s)) := by
            have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm2),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hm0)]
            congr 1
            rw [← Complex.ofReal_natCast ((m + 1) ^ 2), ← Complex.ofReal_natCast (m + 1),
              ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hm_pos.le]
            rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
          rw [hfSq_v, hψ2, hpow]
      have hhas : HasSum (LSeries.term fSq s) (LSeries (fun n : ℕ => (ψ ^ 2) (n : ZMod N)) (2 * s)) := by
        rw [← Function.Injective.hasSum_iff hinj hzero_out, hcomp_eq]
        exact hsum_sq.hasSum
      exact hhas.tsum_eq
    have hconv_summ1 : LSeriesSummable fSq s := by
      have h1 : Summable (fun n => ‖LSeries.term (fun k : ℕ => ψ (k : ZMod N)) s n‖) :=
        (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hs).norm
      exact Summable.of_norm_bounded h1 fun n => by
        cases n with
        | zero => simp [LSeries.term]
        | succ k =>
          simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), norm_div, fSq]
          apply div_le_div_of_nonneg_right _ (norm_nonneg _)
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
    have hconv_summ2 : LSeriesSummable
        ((fun n : ℕ => ψ (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s :=
      DirichletCharacter.LSeriesSummable_mul ψ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
    rw [← hLsq, ← LSeries_convolution' hconv_summ1 hconv_summ2]
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [Nat.le_add_left, ite_true, LSeries.term_of_ne_zero hk0,
        Complex.cpow_neg, div_eq_mul_inv]
      congr 1
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun x y => fSq x * ((fun n : ℕ => ψ (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) y)]
      have hli := liouville_eq_sq_conv_moebius (k + 1) (Nat.succ_pos k)
      have hli_c : ((ArithmeticFunction.liouville (k + 1) : ℝ) : ℂ) =
          ∑ d ∈ (k + 1).divisors, (if IsSquare d then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius ((k + 1) / d) : ℝ) : ℂ) := by
        have h1 : ((ArithmeticFunction.liouville (k + 1) : ℤ) : ℂ) =
            ((∑ d ∈ (k + 1).divisors, (if IsSquare d then (1 : ℤ) else 0) * ArithmeticFunction.moebius ((k + 1) / d) : ℤ) : ℂ) := by
          exact_mod_cast hli
        simpa only [Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
          Complex.ofReal_intCast] using h1
      rw [hli_c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdvd : d ∣ k + 1 := Nat.dvd_of_mem_divisors hd
      have hmul_ψ : ψ (d : ZMod N) * ψ (((k + 1) / d : ℕ) : ZMod N) = ψ ((k + 1 : ℕ) : ZMod N) := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      simp only [fSq, ne_eq, hd0, not_false_eq_true, true_and, Pi.mul_apply]
      by_cases hsq_d : IsSquare d
      · rw [ite_eq_left hsq_d, ite_eq_left hsq_d, one_mul, ← hmul_ψ]
        push_cast; ring
      · rw [ite_eq_right hsq_d, ite_eq_right hsq_d]; simp

lemma Fg_changeLevel_norm_le {l q : ℕ} [NeZero l] [NeZero q] (hlq : l ∣ q)
    (flag : Bool) (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : χ ≠ 1 ∨ s ≠ 1) :
    ‖Fg flag (DirichletCharacter.changeLevel hlq χ) s‖ ≤ Aql q l * ‖Fg flag χ s‖ := by
  have hch := DirichletCharacter.LFunction_changeLevel hlq χ hs1
  have hprod_filt : ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s)) =
      ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => ¬ p ∣ l)]
    have h1 : ∏ p ∈ q.primeFactors.filter (fun p => ¬ ¬ p ∣ l), (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hpl : p ∣ l := not_not.mp (Finset.mem_filter.mp hp).2
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hnu : ¬ IsUnit (p : ZMod l) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpl)
      rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]
    rw [h1, mul_one]
  have hfactor_ne : ∀ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
      1 - χ (p : ZMod l) * (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hlt : ‖χ (p : ZMod l) * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
      have hle1 : ‖χ (p : ZMod l)‖ ≤ 1 := χ.norm_le_one _
      have hrp : (p : ℝ) ^ (-s.re) ≤ (Real.sqrt (p : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hsq : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; linarith)
      calc ‖χ (p : ZMod l)‖ * (p : ℝ) ^ (-s.re)
          ≤ 1 * (Real.sqrt (p : ℝ))⁻¹ := mul_le_mul hle1 hrp (Real.rpow_nonneg hp0.le _) zero_le_one
        _ < 1 := by linarith
    intro h0
    have h1 : χ (p : ZMod l) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hlt; linarith
  cases flag
  · simp only [Fg, Bool.false_eq_true, ite_false]
    rw [hch, hprod_filt, mul_inv, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    unfold Aql
    refine prod_le_prod_real (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hsq_lt : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; linarith)
    apply inv_anti₀ (by linarith)
    have htri := norm_sub_norm_le (1 : ℂ) (χ (p : ZMod l) * (p : ℂ) ^ (-s))
    have hnp : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    rw [norm_one, norm_mul, hnp] at htri
    have hbound : ‖χ (p : ZMod l)‖ * (p : ℝ) ^ (-s.re) ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      have hrp : (p : ℝ) ^ (-s.re) ≤ (Real.sqrt (p : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact (mul_le_mul (χ.norm_le_one _) hrp (Real.rpow_nonneg hp0.le _) zero_le_one).trans_eq (one_mul _)
    linarith
  · simp only [Fg, ite_true]
    have h2s_ne : 2 * s ≠ 1 := by
      intro h; have := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.one_re] at this
      linarith
    have hprod2 : ∏ p ∈ q.primeFactors, (1 - (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s))) =
        ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => ¬ p ∣ l)]
      have h1 : ∏ p ∈ q.primeFactors.filter (fun p => ¬ ¬ p ∣ l),
          (1 - (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s))) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have hpl : p ∣ l := not_not.mp (Finset.mem_filter.mp hp).2
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hnu : ¬ IsUnit (p : ZMod l) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpl)
        rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]
      rw [h1, mul_one]
    have hch2 : DirichletCharacter.LFunction ((DirichletCharacter.changeLevel hlq χ) ^ 2) (2 * s) =
        DirichletCharacter.LFunction (χ ^ 2) (2 * s) *
          ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s))) := by
      have hpow_ch : (DirichletCharacter.changeLevel hlq χ) ^ 2 = DirichletCharacter.changeLevel hlq (χ ^ 2) :=
        (map_pow (DirichletCharacter.changeLevel hlq) χ 2).symm
      have hraw := DirichletCharacter.LFunction_changeLevel hlq (χ ^ 2) (Or.inr h2s_ne)
      rw [hpow_ch, hraw, hprod2]
    have hratio : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
        (1 - (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s)))) /
        (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
        (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s))) =
        ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 + χ (p : ZMod l) * (p : ℂ) ^ (-s)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne := hfactor_ne p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      have hsq_p : (χ ^ 2) (p : ZMod l) * (p : ℂ) ^ (-(2 * s)) = (χ (p : ZMod l) * (p : ℂ) ^ (-s)) ^ 2 := by
        rw [sq, MulChar.mul_apply, ← sq, mul_pow, Complex.cpow_def_of_ne_zero hp_ne,
          Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [div_eq_iff hne, hsq_p]; ring
    rw [hch2, hch, hprod_filt, mul_div_mul_comm, hratio, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_prod]
    unfold Aql
    refine prod_le_prod_real (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hsq_lt : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; linarith)
    have hbound : ‖χ (p : ZMod l) * (p : ℂ) ^ (-s)‖ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
      have hrp : (p : ℝ) ^ (-s.re) ≤ (Real.sqrt (p : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact (mul_le_mul (χ.norm_le_one _) hrp (Real.rpow_nonneg hp0.le _) zero_le_one).trans_eq (one_mul _)
    have hle1 : ‖1 + χ (p : ZMod l) * (p : ℂ) ^ (-s)‖ ≤ 1 + (Real.sqrt (p : ℝ))⁻¹ :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    refine hle1.trans ?_
    rw [inv_eq_one_div (1 - (Real.sqrt (p : ℝ))⁻¹), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((Real.sqrt (p : ℝ))⁻¹)]

lemma GRH_implies_RH
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  have hlt1 : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz
  have hgt0 : 0 < s.re := by
    by_contra hle
    have h0 := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hz
    obtain ⟨n, rfl⟩ := h0
    exact htriv ⟨n, by ring⟩
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
    rwa [DirichletCharacter.LFunction_modOne_eq]
  exact hGRH 1 (1 : DirichletCharacter ℂ 1) s hgt0 hlt1 hL

lemma LFunction_ne_zero_of_GRH
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hre1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hs1 hre1
  · intro hz
    have h := hGRH N χ s (by linarith) (not_le.mp hre1) hz
    linarith

lemma LFunction_conj_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ (star s) = star (DirichletCharacter.LFunction χ⁻¹ s) := by
  have hconj_eq_on : ∀ z : ℂ, 1 < z.re →
      DirichletCharacter.LFunction χ (star z) = star (DirichletCharacter.LFunction χ⁻¹ z) := by
    intro z hz
    have hz' : 1 < (star z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz', DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz]
    unfold LSeries
    rw [Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [LSeries.term_of_ne_zero hk0, map_div₀]
      have hchar : (starRingEnd ℂ) ((χ⁻¹) ((k + 1 : ℕ) : ZMod N)) = χ ((k + 1 : ℕ) : ZMod N) := by
        by_cases hu : IsUnit ((k + 1 : ℕ) : ZMod N)
        · have h1 : (χ⁻¹) ((k + 1 : ℕ) : ZMod N) * χ ((k + 1 : ℕ) : ZMod N) = 1 := by
            have := MulChar.mul_apply (χ⁻¹) χ ((k + 1 : ℕ) : ZMod N)
            rw [inv_mul_cancel, MulChar.one_apply hu] at this
            exact this.symm
          have h2 : (starRingEnd ℂ) ((χ⁻¹) ((k + 1 : ℕ) : ZMod N)) * (χ⁻¹) ((k + 1 : ℕ) : ZMod N) = 1 := by
            rw [← Complex.star_def, star_dirichlet_apply χ⁻¹ hu, ← map_mul,
              (ZMod.inv_mul_eq_one_of_isUnit hu _).mpr rfl, map_one]
          have hne0 : (χ⁻¹) ((k + 1 : ℕ) : ZMod N) ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at h1; exact zero_ne_one h1
          exact mul_right_cancel₀ hne0 (h2.trans (by rw [mul_comm]; exact h1.symm))
        · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, map_zero]
      have hpow : (starRingEnd ℂ) (((k + 1 : ℕ) : ℂ) ^ z) = ((k + 1 : ℕ) : ℂ) ^ (star z) := by
        have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk0), Complex.cpow_def_of_ne_zero (by exact_mod_cast hk0),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hk_pos.le,
          Complex.conj_ofReal, Complex.star_def]
      rw [hchar, hpow, Complex.star_def]
  have hχ_cases : χ = 1 ∨ χ ≠ 1 := eq_or_ne χ 1
  rcases hχ_cases with rfl | hne
  · have hs_ne1 : s ≠ 1 := hs1.resolve_left (not_not.mpr rfl)
    have hs_star_ne1 : star s ≠ 1 := fun h => hs_ne1 (by simpa using congrArg star h)
    have hL1 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (star s) =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(star s)))) * riemannZeta (star s) :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs_star_ne1
    have hL2 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs_ne1
    rw [inv_one, hL1, hL2]
    have hzeta : riemannZeta (star s) = star (riemannZeta s) := by
      rw [Complex.star_def, riemannZeta_conj]
    have hprod_conj : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(star s)))) =
        star (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) := by
      rw [Complex.star_def, map_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [map_sub, map_one, Complex.cpow_def_of_ne_zero (by exact_mod_cast hpr.ne_zero),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hpr.ne_zero),
        ← Complex.exp_conj, map_mul, map_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le, Complex.conj_ofReal]
    rw [hzeta, hprod_conj, Complex.star_def, map_mul]
  · have hinv_ne : χ⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg Inv.inv h)
    let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    let f1 : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ z
    let f2 : ℂ → ℂ := fun z => star (DirichletCharacter.LFunction χ⁻¹ (star z))
    have hf1_an : AnalyticOnNhd ℂ f1 U :=
      (DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd hU_open
    have hf2_diff : Differentiable ℂ f2 := by
      intro z
      have hderiv := (DirichletCharacter.differentiable_LFunction hinv_ne (star z)).hasDerivAt
      have hf2_d : HasDerivAt f2 (star (deriv (DirichletCharacter.LFunction χ⁻¹) (star z))) z := by
        rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv ⊢
        have hcomp : Tendsto (fun t : ℂ => star (t⁻¹ • (DirichletCharacter.LFunction χ⁻¹ (star z + t) -
            DirichletCharacter.LFunction χ⁻¹ (star z)))) (𝓝[≠] 0)
            (𝓝 (star (deriv (DirichletCharacter.LFunction χ⁻¹) (star z)))) :=
          (Complex.continuous_conj.tendsto _).comp hderiv
        have hstar0 : Tendsto (fun t : ℂ => star t) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
          intro h0; exact ht (by simpa using congrArg star h0)
        refine (hcomp.comp hstar0).congr fun t => ?_
        simp only [Function.comp_apply, f2, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub,
          map_add, Complex.conj_conj]
      exact hf2_d.differentiableAt
    have hf2_an : AnalyticOnNhd ℂ f2 U := hf2_diff.differentiableOn.analyticOnNhd hU_open
    have heq_U : Set.EqOn f1 f2 U := by
      have h2U : (2 : ℂ) ∈ U := by
        show (1 / 2 : ℝ) < (2 : ℂ).re
        norm_num
      have hev : f1 =ᶠ[𝓝 (2 : ℂ)] f2 := by
        have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
        filter_upwards [hnhds] with z hz
        show DirichletCharacter.LFunction χ z = star (DirichletCharacter.LFunction χ⁻¹ (star z))
        have hz' : 1 < (star z).re := by simpa using hz
        have h := hconj_eq_on (star z) hz'
        rw [star_star] at h
        exact h
      exact hf1_an.eqOn_of_preconnected_of_eventuallyEq hf2_an hU_conn h2U hev
    have hs_star : star s ∈ U := by
      show (1 / 2 : ℝ) < (star s).re
      simpa using hs
    have hres := heq_U hs_star
    dsimp only [f1, f2] at hres
    rw [star_star] at hres
    exact hres

lemma norm_Fg_neg_t {N : ℕ} [NeZero N] (flag : Bool) (χ : DirichletCharacter ℂ N)
    {σ t : ℝ} (hσ : 1 / 2 < σ) (hs1 : χ ≠ 1 ∨ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1) :
    ‖Fg flag χ ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ =
      ‖Fg flag χ⁻¹ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hstar : ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = star ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hstar]
  have hre_gt : (1 / 2 : ℝ) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact hσ
  have h1 := LFunction_conj_inv χ hre_gt hs1
  cases flag
  · simp only [Fg, Bool.false_eq_true, ite_false, h1, norm_inv, norm_star]
  · simp only [Fg, ite_true, h1]
    have h2s_ne : 2 * ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 := LFunction_conj_inv (χ ^ 2) (by simp; linarith) (Or.inr h2s_ne)
    have hstar2 : 2 * star ((σ : ℂ) + (t : ℂ) * Complex.I) = star (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      simp
    rw [hstar2, h2, inv_pow, norm_div, norm_div, norm_star, norm_star]

noncomputable def FgExt {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  if ψ = 1 ∧ s = 1 then 0 else Fg flag ψ s

lemma FgExt_differentiableOn
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N) :
    DifferentiableOn ℂ (FgExt flag ψ) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs_re : 1 / 2 < s.re := hs
  have h2s_ne : 2 * s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  by_cases hψ1 : ψ = 1
  · subst hψ1
    let g1 : ℂ → ℂ := fun z =>
      if flag then DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) ^ 2) (2 * z) *
        ((z - 1) / DirichletCharacter.LFunctionTrivChar₁ N z)
      else (z - 1) / DirichletCharacter.LFunctionTrivChar₁ N z
    have h_eq : ∀ z ∈ {z : ℂ | 1 / 2 < z.re}, FgExt flag (1 : DirichletCharacter ℂ N) z = g1 z := by
      intro z hz
      by_cases hz1 : z = 1
      · subst hz1; simp [FgExt, g1]
      · simp only [FgExt, g1, true_and, ite_eq_right hz1, Fg]
        have htriv : DirichletCharacter.LFunctionTrivChar₁ N z = (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z :=
          Function.update_of_ne hz1 _ _
        rw [htriv]
        have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        cases flag
        · simp only [Bool.false_eq_true, ite_false]
          rw [div_mul_eq_div_div, div_self hz_sub, one_div]
        · simp only [ite_true]
          rw [div_mul_eq_div_div, div_self hz_sub, one_div, div_eq_mul_inv]
    have hg1_diff : DifferentiableAt ℂ g1 s := by
      have hden_ne : DirichletCharacter.LFunctionTrivChar₁ N s ≠ 0 := by
        by_cases hs1 : s = 1
        · subst hs1; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
        · have htriv : DirichletCharacter.LFunctionTrivChar₁ N s =
              (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s :=
            Function.update_of_ne hs1 _ _
          rw [htriv]
          exact mul_ne_zero (sub_ne_zero.mpr hs1) (LFunction_ne_zero_of_GRH hGRH 1 hs_re (Or.inr hs1))
      have hq : DifferentiableAt ℂ (fun z => (z - 1) / DirichletCharacter.LFunctionTrivChar₁ N z) s :=
        (differentiableAt_id.sub_const 1).div (DirichletCharacter.differentiable_LFunctionTrivChar₁ N s) hden_ne
      cases flag
      · simpa only [g1, Bool.false_eq_true, ite_false] using hq
      · simp only [g1, ite_true]
        have hnum : DifferentiableAt ℂ (fun z => DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) ^ 2) (2 * z)) s :=
          (DirichletCharacter.differentiableAt_LFunction _ (2 * s) (Or.inl h2s_ne)).comp s (differentiableAt_id.const_mul 2)
        exact hnum.mul hq
    exact (hg1_diff.differentiableWithinAt).congr h_eq (h_eq s hs)
  · have h_eq : ∀ z ∈ {z : ℂ | 1 / 2 < z.re}, FgExt flag ψ z = Fg flag ψ z := fun z _ => by
      simp [FgExt, hψ1]
    have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := LFunction_ne_zero_of_GRH hGRH ψ hs_re (Or.inl hψ1)
    have hL_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
      DirichletCharacter.differentiable_LFunction hψ1 s
    have hFg_diff : DifferentiableAt ℂ (Fg flag ψ) s := by
      cases flag
      · exact hL_diff.inv hL_ne
      · have hnum : DifferentiableAt ℂ (fun z => DirichletCharacter.LFunction (ψ ^ 2) (2 * z)) s :=
          (DirichletCharacter.differentiableAt_LFunction (ψ ^ 2) (2 * s) (Or.inl h2s_ne)).comp s
            (differentiableAt_id.const_mul 2)
        exact hnum.div hL_diff hL_ne
    exact hFg_diff.differentiableWithinAt.congr h_eq (h_eq s hs)

lemma norm_LFunction_le_one_add_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ t : ℝ} (hσ : 1 < σ) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 + 1 / (σ - 1) := by
  have hs_re : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs_re]
  have hsum : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => χ (k : ZMod N)) ((σ : ℂ) + (t : ℂ) * Complex.I) n‖) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs_re).norm
  have hbound : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := Real.summable_nat_rpow_inv.mpr hσ
    refine h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg _)]
  have hle : ‖LSeries (fun k : ℕ => χ (k : ZMod N)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun n => ?_) hbound)
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [LSeries.term_of_ne_zero hk0, ite_eq_right hk0, norm_div,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkp]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre, Real.rpow_neg hkp.le, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans_eq (one_mul _)
  refine hle.trans ?_
  have htail : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
    have hshift : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
      rw [hbound.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
      have hb1 : Summable (fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
        (summable_nat_add_iff 1).mpr hbound
      rw [hb1.tsum_eq_zero_add]
      simp only [Nat.succ_ne_zero, ite_false, zero_add, Nat.cast_one, Real.one_rpow]
    rw [hshift]
    have hmono : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ) := by
      intro k
      have hle_i : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ k + 2 by omega)
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
        refine ContinuousOn.rpow_const (continuousOn_id) fun u hu => Or.inl ?_
        rw [Set.uIcc_of_le hle_i] at hu
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith [hu.1]
      have h1 : (∫ _u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-σ)) ≤
          ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ) :=
        intervalIntegral.integral_mono_on hle_i (continuous_const.intervalIntegrable _ _)
          hcont.intervalIntegrable fun u hu => by
            have hku : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hku hu.1) hu.2 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at h1
      exact h1
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ) =
        ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), u ^ (-σ) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ m + 2 by omega)
        have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-σ)) volume 1 ((m + 1 : ℕ) : ℝ) := by
          refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
          rw [Set.uIcc_of_le h1m] at hu; dsimp only [id]; linarith [hu.1]
        have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-σ)) volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
          refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
          rw [Set.uIcc_of_le hm2] at hu; dsimp only [id]; linarith [hu.1]
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsum_int : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
      intro N
      have h1 : ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤
          ∑ k ∈ Finset.range N, ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-σ) :=
        Finset.sum_le_sum fun k _ => hmono k
      have hcalc : ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), u ^ (-σ) =
          (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        have hne : -σ ≠ -1 := by linarith
        rw [integral_rpow (Or.inr ⟨hne, fun h => by rw [Set.uIcc_of_le h1N] at h; linarith [h.1]⟩)]
        rw [Real.one_rpow]
        have h1s' : -σ + 1 = 1 - σ := by ring
        rw [h1s']; field_simp [show σ - 1 ≠ 0 by linarith, show 1 - σ ≠ 0 by linarith]; ring
      refine (h1.trans_eq ((htele N).trans hcalc)).trans ?_
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity) (1 - σ)]
    have hsum_k : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-σ)) := by
      have h1 := (summable_nat_add_iff 2).mpr hbound
      refine h1.congr fun k => ?_; simp
    have hle_lim : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) :=
      hsum_k.tsum_le_of_sum_range_le hsum_int
    linarith
  exact htail

lemma norm_inv_LFunction_le_of_re_ge_three_halves {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ t : ℝ} (hσ : 3 / 2 ≤ σ) :
    ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ 3 := by
  have hs_re : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs_re]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs_re
  rw [← eq_inv_of_mul_eq_one_right hmul]
  have hsum : Summable (fun n : ℕ => ‖LSeries.term
      ((fun k : ℕ => χ (k : ZMod N)) * (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)))
      ((σ : ℂ) + (t : ℂ) * Complex.I) n‖) :=
    (DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs_re)).norm
  have hbound : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg _)]
  have hle : ‖LSeries ((fun k : ℕ => χ (k : ZMod N)) * (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)))
      ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun n => ?_) hbound)
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      rw [LSeries.term_of_ne_zero hk0, ite_eq_right hk0, norm_div, Pi.mul_apply, norm_mul,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkp]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre, div_eq_mul_inv, ← Real.rpow_neg hkp.le]
      have hμ1 : ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ ≤ 1 := by
        have := abs_arithCoeff_le_one false (k + 1)
        simp only [arithCoeff, Bool.false_eq_true, ite_false] at this
        simpa [Complex.norm_intCast] using this
      have h1 : ‖χ ((k + 1 : ℕ) : ZMod N)‖ * ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ ≤ 1 :=
        (mul_le_mul (χ.norm_le_one _) hμ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hrp : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      exact (mul_le_mul h1 hrp (by positivity) zero_le_one).trans_eq (one_mul _)
  refine hle.trans ?_
  have h1 : ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (((3 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I)‖ ≤
      1 + 1 / ((3 / 2 : ℝ) - 1) := norm_LFunction_le_one_add_inv 1 (by norm_num)
  have htsum_eq : ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (((3 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I) := by
    rw [DirichletCharacter.LFunction_eq_LSeries 1 (by simp; norm_num), LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      simp only [LSeries.term_of_ne_zero hk0, ite_eq_right hk0, zero_mul, add_zero]
      have h1_c : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ) : ZMod 1) = 1 := by
        rw [MulChar.one_apply (isUnit_of_subsingleton _)]
      rw [h1_c, one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        Complex.ofReal_cpow hkp.le, Complex.ofReal_neg]
  have hnn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun n => by split_ifs <;> positivity
  have hnorm_eq : ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (((3 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I)‖ =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← htsum_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  linarith

lemma Fg_poly_growth_prim
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive)
    (flag : Bool) {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖Fg flag χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C1BS, C2BS, C3BS, _, hC2BS, _, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  have hnum_le : ∀ σ t : ℝ, 1 / 2 + η ≤ σ →
      (if flag then ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ else 1) ≤
        1 + 1 / (2 * η) := by
    intro σ t hσ
    cases flag
    · simp only [Bool.false_eq_true, ite_false]; linarith [div_pos zero_lt_one (by linarith : 0 < 2 * η)]
    · simp only [ite_true]
      have heq : 2 * ((σ : ℂ) + (t : ℂ) * Complex.I) = (((2 * σ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq]
      have h1 := norm_LFunction_le_one_add_inv (χ ^ 2) (t := 2 * t) (by linarith : 1 < 2 * σ)
      have h2 : 1 / (2 * σ - 1) ≤ 1 / (2 * η) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
      linarith
  have hinv_poly : ∃ M0 : ℝ, 0 < M0 ∧ ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ M0 * (2 + |t|) ^ (1 / 4 : ℝ) := by
    have hcases : l = 1 ∨ 3 ≤ l := by
      have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (NeZero.ne l)
      by_cases h1 : l = 1
      · exact Or.inl h1
      · by_cases h2 : l = 2
        · subst h2
          exfalso
          have h1c : χ = 1 := by
            ext u
            have hu : (u : ZMod 2) = 1 := by
              have hval : (u : ZMod 2).val < 2 := ZMod.val_lt _
              have hne : (u : ZMod 2) ≠ 0 := u.ne_zero
              have hv1 : (u : ZMod 2).val = 1 := by
                have h0 : (u : ZMod 2).val ≠ 0 := fun h0 =>
                  hne (by rw [← ZMod.natCast_zmod_val (u : ZMod 2), h0]; rfl)
                omega
              rw [← ZMod.natCast_zmod_val (u : ZMod 2), hv1]; rfl
            rw [hu, map_one, map_one]
          have hcond := hprim
          rw [DirichletCharacter.isPrimitive_def, h1c, DirichletCharacter.conductor_one] at hcond
          omega
        · exact Or.inr (by omega)
    set h : ℝ := 1 / η
    have hh0 : 0 < h := div_pos zero_lt_one hη0
    have hh4 : 4 ≤ h := by dsimp [h]; rw [le_div_iff₀ hη0]; linarith
    have hH1_le : ∀ η' : ℝ, η ≤ η' → -Real.log (1 - Real.exp (-(η' * h))) ≤ 1 := by
      intro η' hη'
      have h1 : 1 ≤ η' * h := by dsimp [h]; rw [mul_one_div, one_le_div hη0]; exact hη'
      have he : Real.exp (-(η' * h)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have he_lt : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hlog : -Real.log (1 - Real.exp (-(η' * h))) ≤ Real.log 2 := by
        rw [neg_le, ← Real.log_inv]
        apply Real.log_le_log (by norm_num)
        linarith
      linarith [Real.log_two_lt_d9]
    have hsum_bd : ∃ S0 : ℝ, 0 ≤ S0 ∧ ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
        ∀ t : ℝ, -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          (((SingleModulusHybrid.gwWeight η' h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))).re ≤ S0 := by
      refine ⟨∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          (2 * C2BS) * (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))),
        Finset.sum_nonneg fun n hn => by
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)),
        fun η' hη' hη'1 t => ?_⟩
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hle_eh : (n : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hn).2
      have hln_h : Real.log (n : ℝ) ≤ h := by have := Real.log_le_log hnp hle_eh; rwa [Real.log_exp] at this
      have hbs := (hBS η' h (lt_of_lt_of_le hη0 hη') hη'1 hh0).2.2.2.2 (Real.log (n : ℝ)) hl0 hln_h
      have hgw_eq : SingleModulusHybrid.gwWeight η' h (Real.log (n : ℝ)) =
          Real.log (n : ℝ) *
            (if |Real.log (n : ℝ)| ≤ h then
              2 * Real.pi * ∫ u in Icc η' 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1)
            else 0) / (2 * Real.pi) := by
        unfold SingleModulusHybrid.gwWeight
        rw [ite_eq_left (by rwa [abs_of_pos hl0]), ite_eq_left (by rwa [abs_of_pos hl0])]
        field_simp [Real.pi_ne_zero]
      have hgw_nn : 0 ≤ SingleModulusHybrid.gwWeight η' h (Real.log (n : ℝ)) := by rw [hgw_eq]; exact hbs.1
      have hgw_le : SingleModulusHybrid.gwWeight η' h (Real.log (n : ℝ)) ≤ 2 * C2BS := by
        rw [hgw_eq]
        refine hbs.2.1.trans ?_
        have hH1 := hH1_le η' hη'
        have hf0 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hl0.le hh0.le
        have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_h
        have hpr : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith only [hf0, hf1]
        have hH0 : 0 ≤ -Real.log (1 - Real.exp (-(η' * h))) := by
          have hlt1 : Real.exp (-(η' * h)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [lt_of_lt_of_le hη0 hη', hh0])
          have hlog_np : Real.log (1 - Real.exp (-(η' * h))) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(η' * h))])
          linarith
        have hpr_nn : 0 ≤ Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) := by nlinarith only [hf0, hf1]
        have hprod1 : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) * (-Real.log (1 - Real.exp (-(η' * h)))) ≤ 1 := by
          nlinarith only [hpr, hpr_nn, hH1, hH0]
        nlinarith only [hC2BS, hprod1]
      have hnw : ‖((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
        simp
      rw [norm_mul, norm_mul, hnw, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hgw_nn ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl0.le (Real.sqrt_nonneg _))), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hgw_le (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    obtain ⟨S0, hS0_nn, hS0⟩ := hsum_bd
    rcases hcases with rfl | hl3
    · obtain ⟨CZ, hCZ, hZGW⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality (GRH_implies_RH hGRH)
      let B0 : ℝ := S0 + CZ * (3 + 1 + 2 * (1 + Real.exp (h / 2)))
      refine ⟨max 3 (Real.exp B0), by positivity, fun σ t hσ hσ2 ht10 => ?_⟩
      by_cases hσ32 : 3 / 2 ≤ σ
      · refine (norm_inv_LFunction_le_of_re_ge_three_halves χ hσ32).trans ?_
        have h1 : (1 : ℝ) ≤ (2 + |t|) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        exact le_trans (le_max_left 3 (Real.exp B0)) (le_mul_of_one_le_right (by positivity) h1)
      · set η' : ℝ := σ - 1 / 2
        have hη'_ge : η ≤ η' := by dsimp [η']; linarith
        have hη'_le1 : η' ≤ 1 := by dsimp [η']; linarith
        have hη'0 : 0 < η' := lt_of_lt_of_le hη0 hη'_ge
        have hgw := hZGW η' h t hη'0 hη'_le1 hh0 ht10
        dsimp only at hgw
        have hH1 := hH1_le η' hη'_ge
        have hH1_nn : 0 ≤ -Real.log (1 - Real.exp (-(η' * h))) := by
          have hlt1 : Real.exp (-(η' * h)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          have hlog_np : Real.log (1 - Real.exp (-(η' * h))) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(η' * h))])
          linarith
        have hDt : Real.log (2 + |t|) * (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤ (1 / 4 : ℝ) * Real.log (2 + |t|) := by
          have hlog_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith)
          have h1 : (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤ 1 / 4 := by
            rw [div_le_iff₀ hh0]; linarith
          calc Real.log (2 + |t|) * (-Real.log (1 - Real.exp (-(η' * h)))) / h
              = Real.log (2 + |t|) * ((-Real.log (1 - Real.exp (-(η' * h)))) / h) := by ring
            _ ≤ Real.log (2 + |t|) * (1 / 4) := mul_le_mul_of_nonneg_left h1 hlog_nn
            _ = (1 / 4 : ℝ) * Real.log (2 + |t|) := by ring
        have hsum_eq : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η' 2,
                Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
              ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ S0 := by
          have hS0' : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η' 2,
                Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
              ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
              χ (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ S0 := hS0 η' hη'_ge hη'_le1 t
          refine le_trans ?_ hS0'
          apply le_of_eq; congr 2; refine Finset.sum_congr rfl fun n _ => ?_
          have h1c : χ (n : ZMod 1) = 1 := by
            have hχ1 : χ = 1 := Subsingleton.elim χ 1
            rw [hχ1, MulChar.one_apply (isUnit_of_subsingleton _)]
          rw [h1c, mul_one]
        have hPt : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2) ≤
            1 + 2 * (1 + Real.exp (h / 2)) := by
          have htinv : |t| ^ (-2 : ℤ) ≤ 1 := by
            rw [zpow_neg, zpow_two, inv_le_one_iff₀]; right; nlinarith
          have hh2 : 1 ≤ h ^ 2 := by nlinarith
          have hdiv : (1 + Real.exp (h / 2)) * (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2 ≤
              2 * (1 + Real.exp (h / 2)) := by
            refine (div_le_self (by positivity) hh2).trans ?_; nlinarith [Real.exp_pos (h / 2)]
          have hnn : 0 ≤ 1 + (1 + Real.exp (h / 2)) * (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2 := by positivity
          exact (mul_le_of_le_one_left hnn htinv).trans (by linarith)
        have hCpart : CZ * (1 + (-Real.log (1 - Real.exp (-(η' * h)))) / h +
            (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2 +
            |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2)) ≤
            CZ * (3 + 1 + 2 * (1 + Real.exp (h / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hCZ.le
          have h1 : (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤ 1 := by rw [div_le_one hh0]; linarith
          have h2 : (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith
        have hlog_le : -Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            B0 + (1 / 4 : ℝ) * Real.log (2 + |t|) := by
          have heq_s : ((1 / 2 + η' : ℝ) : ℂ) + (t : ℂ) * Complex.I = (σ : ℂ) + (t : ℂ) * Complex.I := by
            dsimp [η']; congr 1; push_cast; ring
          rw [heq_s] at hgw
          dsimp [B0]; linarith
        have hL_eq : DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) := congrFun DirichletCharacter.LFunction_modOne_eq _
        have hne : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
          rw [← hL_eq]
          exact LFunction_ne_zero_of_GRH hGRH χ (by simp; linarith)
            (Or.inr fun h => by have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10)
        have hpos : 0 < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hne
        rw [hL_eq, norm_inv]
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_neg, Real.exp_log hpos, Real.exp_add,
          show Real.exp ((1 / 4 : ℝ) * Real.log (2 + |t|)) = (2 + |t|) ^ (1 / 4 : ℝ) by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]] at hexp
        exact hexp.trans (mul_le_mul_of_nonneg_right (le_max_right 3 (Real.exp B0)) (by positivity))
    · obtain ⟨CGW, hCGW, hDGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
      let B0 : ℝ := (1 / 4 : ℝ) * Real.log (l : ℝ) + S0 + 3 * CGW
      refine ⟨max 3 (Real.exp B0), by positivity, fun σ t hσ hσ2 ht10 => ?_⟩
      by_cases hσ32 : 3 / 2 ≤ σ
      · refine (norm_inv_LFunction_le_of_re_ge_three_halves χ hσ32).trans ?_
        have h1 : (1 : ℝ) ≤ (2 + |t|) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        exact le_trans (le_max_left 3 (Real.exp B0)) (le_mul_of_one_le_right (by positivity) h1)
      · set η' : ℝ := σ - 1 / 2
        have hη'_ge : η ≤ η' := by dsimp [η']; linarith
        have hη'_le1 : η' ≤ 1 := by dsimp [η']; linarith
        have hη'0 : 0 < η' := lt_of_lt_of_le hη0 hη'_ge
        have hgw := hDGW l χ η' h t hl3 hprim hη'0 hη'_le1 hh0
        dsimp only at hgw
        have hH1 := hH1_le η' hη'_ge
        have hH1_nn : 0 ≤ -Real.log (1 - Real.exp (-(η' * h))) := by
          have hlt1 : Real.exp (-(η' * h)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          have hlog_np : Real.log (1 - Real.exp (-(η' * h))) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(η' * h))])
          linarith
        have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
        have hDt : Real.log ((l : ℝ) * (2 + |t|)) * (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤
            (1 / 4 : ℝ) * Real.log (l : ℝ) + (1 / 4 : ℝ) * Real.log (2 + |t|) := by
          have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (2 + |t|)) := Real.log_nonneg (by
            have : (3 : ℝ) ≤ l := by exact_mod_cast hl3
            nlinarith)
          have h1 : (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤ 1 / 4 := by rw [div_le_iff₀ hh0]; linarith
          calc Real.log ((l : ℝ) * (2 + |t|)) * (-Real.log (1 - Real.exp (-(η' * h)))) / h
              = Real.log ((l : ℝ) * (2 + |t|)) * ((-Real.log (1 - Real.exp (-(η' * h)))) / h) := by ring
            _ ≤ Real.log ((l : ℝ) * (2 + |t|)) * (1 / 4) := mul_le_mul_of_nonneg_left h1 hlog_nn
            _ = (1 / 4 : ℝ) * Real.log (l : ℝ) + (1 / 4 : ℝ) * Real.log (2 + |t|) := by
                rw [Real.log_mul hl0.ne' (by linarith)]; ring
        have hCpart : CGW * (1 + (-Real.log (1 - Real.exp (-(η' * h)))) / h +
            (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2) ≤ 3 * CGW := by
          rw [mul_comm 3 CGW]
          apply mul_le_mul_of_nonneg_left _ hCGW.le
          have h1 : (-Real.log (1 - Real.exp (-(η' * h)))) / h ≤ 1 := by rw [div_le_one hh0]; linarith
          have h2 : (1 + -Real.log (1 - Real.exp (-(η' * h)))) / h ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith
        have hS0' : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η' 2,
                Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
              ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
              χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ S0 := hS0 η' hη'_ge hη'_le1 t
        have hlog_le : -Real.log ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            B0 + (1 / 4 : ℝ) * Real.log (2 + |t|) := by
          have heq_s : ((1 / 2 + η' : ℝ) : ℂ) + (t : ℂ) * Complex.I = (σ : ℂ) + (t : ℂ) * Complex.I := by
            dsimp [η']; congr 1; push_cast; ring
          rw [heq_s] at hgw
          dsimp [B0]; linarith
        have hne : DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
          LFunction_ne_zero_of_GRH hGRH χ (by simp; linarith)
            (Or.inr fun h => by have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10)
        have hpos : 0 < ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hne
        rw [norm_inv]
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_neg, Real.exp_log hpos, Real.exp_add,
          show Real.exp ((1 / 4 : ℝ) * Real.log (2 + |t|)) = (2 + |t|) ^ (1 / 4 : ℝ) by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]] at hexp
        exact hexp.trans (mul_le_mul_of_nonneg_right (le_max_right 3 (Real.exp B0)) (by positivity))
  obtain ⟨M0, hM0, hinv⟩ := hinv_poly
  refine ⟨(1 + 1 / (2 * η)) * M0, by positivity, fun σ t hσ hσ2 ht10 => ?_⟩
  cases flag
  · simp only [Fg, Bool.false_eq_true, ite_false]
    have h1 := hinv σ t hσ hσ2 ht10
    have hge1 : (1 : ℝ) ≤ 1 + 1 / (2 * η) := by linarith [div_pos zero_lt_one (by linarith : 0 < 2 * η)]
    calc ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        ≤ M0 * (2 + |t|) ^ (1 / 4 : ℝ) := h1
      _ = 1 * (M0 * (2 + |t|) ^ (1 / 4 : ℝ)) := (one_mul _).symm
      _ ≤ (1 + 1 / (2 * η)) * (M0 * (2 + |t|) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hge1 (by positivity)
      _ = (1 + 1 / (2 * η)) * M0 * (2 + |t|) ^ (1 / 4 : ℝ) := by ring
  · simp only [Fg, ite_true]
    rw [div_eq_mul_inv, norm_mul]
    have hnum := hnum_le σ t hσ
    simp only [ite_true] at hnum
    have h1 := hinv σ t hσ hσ2 ht10
    calc ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
          ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        ≤ (1 + 1 / (2 * η)) * (M0 * (2 + |t|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hnum h1 (norm_nonneg _) (by positivity)
      _ = (1 + 1 / (2 * η)) * M0 * (2 + |t|) ^ (1 / 4 : ℝ) := by ring

private lemma contour_line2_eq
    {q : ℕ} [NeZero q] (flag : Bool) (ψ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 ≤ x) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let δ : ℝ := 1 / (8 * z)
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          FgExt flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  intro z δ
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  let term (n : ℕ) (t : ℝ) : ℂ :=
    if 1 ≤ n then ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q) * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))))
    else 0
  have htsum_eq : ∀ t : ℝ,
      ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
        FgExt flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) = ∑' n : ℕ, term n t := by
    intro t
    have hne1 : ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hFg : FgExt flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) = Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      unfold FgExt; rw [ite_eq_right (fun h => hne1 h.2)]
    rw [hFg, ← Fg_series_eq flag ψ (by simp : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [term]; split_ifs <;> simp
  have hW2_bound : ∀ t : ℝ, ‖W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (8 / δ ^ 2 + 6) / (1 + t ^ 2) := by
    intro t
    by_cases ht1 : 1 ≤ |t|
    · have ht_ne : t ≠ 0 := fun h => by subst h; norm_num at ht1
      have h1 := norm_W2_le_cube hδ0 (by norm_num : (0 : ℝ) ≤ 2) ht_ne
      have h2 : 1 + t ^ 2 ≤ 2 * |t| ^ 3 := by
        rw [← sq_abs]
        have hsq1 : 1 ≤ |t| ^ 2 := by nlinarith
        have hcube : |t| ^ 2 ≤ |t| ^ 3 := by nlinarith
        nlinarith
      calc ‖W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ 4 / (δ ^ 2 * |t| ^ 3) := h1
        _ = (4 / δ ^ 2) / |t| ^ 3 := by ring
        _ ≤ (8 / δ ^ 2) / (1 + t ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : (0 : ℝ) < 4 / δ ^ 2 := by positivity
            have h8 : 8 / δ ^ 2 = 2 * (4 / δ ^ 2) := by ring
            rw [h8]; nlinarith [h2, h4]
        _ ≤ (8 / δ ^ 2 + 6) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have h1 := norm_W2_le_inv (t := t) hδ0 (by norm_num : (1 / 2 : ℝ) ≤ 2)
      have ht_lt : |t| < 1 := lt_of_not_ge ht1
      have h1t : 1 + t ^ 2 ≤ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      have hinv1 : 3 / (1 + |t|) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith [abs_nonneg t]
      have h2 : (3 : ℝ) ≤ 6 / (1 + t ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc ‖W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ 3 := h1.trans hinv1
        _ ≤ 6 / (1 + t ^ 2) := h2
        _ ≤ (8 / δ ^ 2 + 6) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hδ0)]) (by positivity)
  have hterm_pt : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
      ‖term n t‖ ≤ (z ^ 2 * (8 / δ ^ 2 + 6) * ((n : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2)) := by
    intro n hn t
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [term, ite_eq_left hn, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp,
      Complex.norm_real, Real.norm_eq_abs]
    have hre2 : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
    have hre_neg : (-((2 : ℂ) + (t : ℂ) * Complex.I)).re = -2 := by simp
    rw [hre2, hre_neg, Real.rpow_two, Real.rpow_neg (Nat.cast_nonneg _)]
    have hcoeff : |arithCoeff flag n| * ‖ψ (n : ZMod q)‖ ≤ 1 :=
      (mul_le_mul (abs_arithCoeff_le_one flag n) (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hW2_bound t) (sq_nonneg z))
      (mul_le_mul_of_nonneg_right hcoeff (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) 2)))
      (by positivity) (by positivity)
    refine h1.trans_eq ?_; ring
  have hterm_int : ∀ n : ℕ, Integrable (term n) := by
    intro n
    by_cases hn : 1 ≤ n
    · have hdom : Integrable (fun t : ℝ => (z ^ 2 * (8 / δ ^ 2 + 6) * ((n : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2))) := by
        simpa [one_div] using integrable_inv_one_add_sq.const_mul (z ^ 2 * (8 / δ ^ 2 + 6) * ((n : ℝ) ^ (2 : ℝ))⁻¹)
      have hcont : Continuous (term n) := by
        have : term n = fun t : ℝ => ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q) * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
          ext t; simp [term, hn]
        rw [this]
        have hline2c : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hW2c : Continuous (fun t : ℝ => W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
          have hnum : Continuous (fun t : ℝ => (1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) +
              Complex.exp (-((2 * δ : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) :=
            (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul hline2c).neg)))).add
              (Complex.continuous_exp.comp (continuous_const.mul hline2c))
          have hden : Continuous (fun t : ℝ => (((δ ^ 2 : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹) :=
            (continuous_const.mul (hline2c.pow 3)).inv₀ fun t =>
              mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ0.ne'))
                (pow_ne_zero 3 fun h => by have := congrArg Complex.re h; simp at this)
          have heq_w : (fun t : ℝ => W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ =>
              ((1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) +
                Complex.exp (-((2 * δ : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) *
              (((δ ^ 2 : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹ :=
            funext fun t => by unfold W2; exact div_eq_mul_inv _ _
          rw [heq_w]; exact hnum.mul hden
        have hz_c : Continuous (fun t : ℝ => (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
          have heq_z : (fun t : ℝ => (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
              fun t : ℝ => Complex.exp (Complex.log (z : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
            funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz0.ne') _
          rw [heq_z]; exact Complex.continuous_exp.comp (continuous_const.mul hline2c)
        have hn_c : Continuous (fun t : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
          have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have heq_n : (fun t : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (-((2 : ℂ) + (t : ℂ) * Complex.I))) :=
            funext fun t => Complex.cpow_def_of_ne_zero hn_ne _
          rw [heq_n]; exact Complex.continuous_exp.comp (continuous_const.mul hline2c.neg)
        exact (hz_c.mul hW2c).mul (continuous_const.mul hn_c)
      exact hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (hterm_pt n hn))
    · simp [term, ite_eq_right hn]
  have hsum_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖term n t‖) := by
    have hdom_sum : Summable (fun n : ℕ =>
        (z ^ 2 * (8 / δ ^ 2 + 6) * ∫ t : ℝ, (1 : ℝ) / (1 + t ^ 2)) * ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left _
    refine hdom_sum.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : 1 ≤ n
    · have hint_dom : Integrable (fun t : ℝ => (z ^ 2 * (8 / δ ^ 2 + 6) * ((n : ℝ) ^ (2 : ℝ))⁻¹) * (1 / (1 + t ^ 2))) := by
        simpa [one_div] using integrable_inv_one_add_sq.const_mul (z ^ 2 * (8 / δ ^ 2 + 6) * ((n : ℝ) ^ (2 : ℝ))⁻¹)
      have hmono := integral_mono (hterm_int n).norm hint_dom (hterm_pt n hn)
      rw [integral_const_mul] at hmono
      refine hmono.trans_eq ?_; ring
    · simp only [term, ite_eq_right hn, norm_zero, integral_zero]
      have hint_nn : 0 ≤ ∫ t : ℝ, (1 : ℝ) / (1 + t ^ 2) := integral_nonneg fun _ => by positivity
      positivity
  simp_rw [htsum_eq]
  rw [MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable)
    (by
      have h1 : ∀ n : ℕ, ∫⁻ t : ℝ, ‖term n t‖ₑ ∂volume = ENNReal.ofReal (∫ t : ℝ, ‖term n t‖) := fun n =>
        (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)).symm
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top)]
  rw [← tsum_mul_left]
  have hterm_val : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, term n t =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q) else 0 := by
    intro n
    by_cases hn : 1 ≤ n
    · have hpull : (∫ t : ℝ, term n t) =
          (((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q)) *
            ∫ t : ℝ, ((z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * W2 δ ((2 : ℂ) + (t : ℂ) * Complex.I) *
              ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [term, ite_eq_left hn]; ring
      rw [hpull, mul_left_comm, mellin_W2_indicator hx hn]
      by_cases hle : n ≤ ⌊x⌋₊
      · rw [ite_eq_left hle, ite_eq_left (Finset.mem_Icc.mpr ⟨hn, hle⟩), mul_one]
      · rw [ite_eq_right hle, ite_eq_right (fun h => hle (Finset.mem_Icc.mp h).2), mul_zero]
    · simp only [term, ite_eq_right hn, integral_zero, mul_zero]
      rw [ite_eq_right (fun h => hn (Finset.mem_Icc.mp h).1)]
  simp_rw [hterm_val]
  symm
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => ite_eq_right hn]
  exact Finset.sum_congr rfl fun n hn => ite_eq_left hn

lemma contour_shift_exact
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (flag : Bool) (ψ : DirichletCharacter ℂ q)
    {x η : ℝ} (hx : 1 ≤ x) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let δ : ℝ := 1 / (8 * z)
    Integrable (fun t : ℝ =>
        ((z : ℂ) ^ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          W2 δ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Fg flag ψ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        ((z : ℂ) ^ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          W2 δ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Fg flag ψ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  intro z δ
  have hz_ge : 3 / 2 ≤ z := by
    have hfl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  set l := ψ.conductor
  have hlq : l ∣ q := ψ.conductor_dvd_level
  have : NeZero l := ⟨ψ.conductor_ne_zero⟩
  set χ : DirichletCharacter ℂ l := ψ.primitiveCharacter
  have hprim : χ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ_eq : ψ = DirichletCharacter.changeLevel hlq χ := ψ.changeLevel_primitiveCharacter.symm
  obtain ⟨M0, hM0, hpoly_χ⟩ := Fg_poly_growth_prim hGRH χ hprim flag hη0 hη_hi
  let M : ℝ := Aql q l * M0
  have hM0_pos : 0 < M := mul_pos (Aql_pos q l) hM0
  have hpoly_ψ : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ (1 / 4 : ℝ) := by
    intro σ t hσ hσ2 ht10
    have hs1 : χ ≠ 1 ∨ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 :=
      Or.inr fun h => by have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10
    rw [hψ_eq]
    refine ((Fg_changeLevel_norm_le hlq flag χ (by simp; linarith) hs1).trans
      (mul_le_mul_of_nonneg_left (hpoly_χ σ t hσ hσ2 ht10) (Aql_pos q l).le)).trans_eq ?_
    dsimp [M]; ring
  let G : ℂ → ℂ := fun s => ((z : ℂ) ^ s) * W2 δ s * FgExt flag ψ s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hs; norm_num at hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ => (z : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hz0.ne'))
    have hW2 : DifferentiableAt ℂ (W2 δ) s := by
      have he1 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-((δ : ℂ) * s))) s :=
        ((differentiableAt_id.const_mul (δ : ℂ)).neg).cexp
      have he2 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-((2 * δ : ℝ) : ℂ) * s)) s :=
        ((differentiableAt_id.const_mul (-((2 * δ : ℝ) : ℂ)))).cexp
      have hnum : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * s)) + Complex.exp (-((2 * δ : ℝ) : ℂ) * s)) s :=
        ((differentiableAt_const (1 : ℂ)).sub (he1.const_mul 2)).add he2
      have hden_d : DifferentiableAt ℂ (fun s : ℂ => ((δ ^ 2 : ℝ) : ℂ) * s ^ 3) s :=
        (differentiableAt_id.pow 3).const_mul ((δ ^ 2 : ℝ) : ℂ)
      have hden : ((δ ^ 2 : ℝ) : ℂ) * s ^ 3 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ0.ne')) (pow_ne_zero 3 hs0)
      exact hnum.div hden_d hden
    exact ((hpow.mul hW2).differentiableWithinAt).mul (FgExt_differentiableOn hGRH flag ψ s hs)
  have hG_int_line : ∀ σ : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → σ ≠ 1 →
      Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ hσ2 hσ1
    have hcont : Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine hG_diff.continuousOn.comp_continuous hline fun t => ?_
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      linarith
    have hbound_tail : ∀ t : ℝ, 10 ≤ |t| →
        ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (z ^ σ * (4 / δ ^ 2) * M * 2) / (1 + t ^ 2) := by
      intro t ht10
      have ht_ne : t ≠ 0 := fun h => by subst h; norm_num at ht10
      have hs_ne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; exact hσ1 this
      have hFg_eq : FgExt flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) = Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        unfold FgExt; rw [ite_eq_right (fun h => hs_ne1 h.2)]
      dsimp [G]
      rw [hFg_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre]
      have hW := norm_W2_le_cube hδ0 (by linarith : 0 ≤ σ) ht_ne
      have hF := hpoly_ψ σ t hσ hσ2 ht10
      have h2t : (2 + |t|) ^ (1 / 4 : ℝ) ≤ |t| := by
        have h1 : 2 + |t| ≤ |t| ^ (4 : ℕ) := by
          have : |t| ^ 2 ≥ 100 := by nlinarith
          have : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
          nlinarith
        have h2 := Real.rpow_le_rpow (by linarith) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)] at h2
        norm_num at h2; exact h2
      have h1t : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by
        have htsq : 1 ≤ |t| ^ 2 := by nlinarith
        rw [← sq_abs]; linarith
      calc z ^ σ * ‖W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * ‖Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ z ^ σ * (4 / (δ ^ 2 * |t| ^ 3)) * (M * |t|) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hz0.le _))
              (hF.trans (mul_le_mul_of_nonneg_left h2t hM0_pos.le)) (norm_nonneg _) (by positivity)
        _ = (z ^ σ * (4 / δ ^ 2) * M) / |t| ^ 2 := by field_simp [hδ0.ne', (show |t| ≠ 0 by positivity)]
        _ ≤ (z ^ σ * (4 / δ ^ 2) * M * 2) / (1 + t ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hnn : 0 ≤ z ^ σ * (4 / δ ^ 2) * M := by positivity
            nlinarith
    have hcomp : IsCompact (Icc (-10 : ℝ) 10) := isCompact_Icc
    obtain ⟨B_in, hB_in⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    let K_dom : ℝ := max (z ^ σ * (4 / δ ^ 2) * M * 2) (101 * max 0 B_in)
    have hdom : Integrable (fun t : ℝ => K_dom / (1 + t ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul K_dom
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht10 : 10 ≤ |t|
    · exact (hbound_tail t ht10).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hmem : t ∈ Icc (-10 : ℝ) 10 := abs_le.mp (le_of_not_ge ht10)
      have h1 := hB_in t hmem
      have h1t : 1 + t ^ 2 ≤ 101 := by nlinarith [hmem.1, hmem.2]
      calc ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ max 0 B_in := h1.trans (le_max_right _ _)
        _ ≤ (101 * max 0 B_in) / (1 + t ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_left h1t (le_max_left 0 B_in)]
        _ ≤ K_dom / (1 + t ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hint_left : Integrable (fun t : ℝ =>
      ((z : ℂ) ^ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        W2 δ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        Fg flag ψ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have h1 := hG_int_line (1 / 2 + η) le_rfl (by linarith) (by linarith)
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    have hne1 : ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    dsimp only [G, FgExt]; rw [ite_eq_right (fun h => hne1 h.2)]
  refine ⟨hint_left, ?_⟩
  have hline2 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((arithCoeff flag n : ℝ) : ℂ) * ψ (n : ZMod q)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    contour_line2_eq flag ψ hx
  -- Shift the vertical line from Re(s) = 2 to Re(s) = 1/2 + η via Cauchy rectangle theorem
  have hshift : (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    have hint2 := hG_int_line 2 (by linarith) le_rfl (by norm_num)
    have hintL := hG_int_line (1 / 2 + η) le_rfl (by linarith) (by linarith)
    have htend2 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I)) atTop
        (𝓝 (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
    have htendL : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop
        (𝓝 (∫ t : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hintL tendsto_neg_atTop_atBot tendsto_id
    have hhoriz_tend : ∀ sign : ℝ, |sign| = 1 →
        Tendsto (fun R : ℝ => ∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sign hsign
      have hbd : ∀ᶠ R : ℝ in atTop,
          ‖∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ ≤
            (2 * z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2 := by
        filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with R hR
        have hR0 : 0 < R := by linarith
        have hsR_abs : |sign * R| = R := by rw [abs_mul, hsign, one_mul, abs_of_pos hR0]
        have hle_ab : (1 / 2 + η : ℝ) ≤ 2 := by linarith
        have hpt : ∀ σ ∈ Icc (1 / 2 + η : ℝ) 2,
            ‖G ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ ≤ (z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2 := by
          intro σ hσ
          have hsR_ne : sign * R ≠ 0 := fun h => by have := congrArg abs h; rw [hsR_abs, abs_zero] at this; linarith
          have hs_ne1 : (σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I ≠ 1 := fun h => by
            have := congrArg Complex.im h; simp at this; exact hsR_ne (mul_eq_zero.mpr this)
          have hFg_eq : FgExt flag ψ ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I) =
              Fg flag ψ ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I) := by
            unfold FgExt; rw [ite_eq_right (fun h => hs_ne1 h.2)]
          dsimp [G]
          rw [hFg_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz0]
          have hre : ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I).re = σ := by simp
          rw [hre]
          have hz_le : z ^ σ ≤ z ^ 2 := by
            rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
          have hW := norm_W2_le_cube (σ := σ) hδ0 (by linarith [hσ.1]) hsR_ne
          rw [hsR_abs] at hW
          have hF := hpoly_ψ σ (sign * R) hσ.1 hσ.2 (by rw [hsR_abs]; exact hR)
          rw [hsR_abs] at hF
          have h2R : (2 + R) ^ (1 / 4 : ℝ) ≤ R := by
            have h1 : 2 + R ≤ R ^ (4 : ℕ) := by
              have : R ^ 2 ≥ 100 := by nlinarith
              have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
              nlinarith
            have h2 := Real.rpow_le_rpow (by linarith) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le] at h2
            norm_num at h2; exact h2
          calc z ^ σ * ‖W2 δ ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ *
                ‖Fg flag ψ ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖
              ≤ z ^ 2 * (4 / (δ ^ 2 * R ^ 3)) * (M * R) :=
                mul_le_mul (mul_le_mul hz_le hW (norm_nonneg _) (sq_nonneg z))
                  (hF.trans (mul_le_mul_of_nonneg_left h2R hM0_pos.le)) (norm_nonneg _) (by positivity)
            _ = (z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2 := by field_simp [hδ0.ne', hR0.ne']
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun σ : ℝ =>
            G ((σ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I))
          (C := (z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2) (fun σ hσ => by
            rw [Set.uIoc_of_le hle_ab] at hσ
            exact hpt σ ⟨hσ.1.le, hσ.2⟩)
        refine h1.trans ?_
        rw [abs_of_nonneg (by linarith)]
        have hlen : 2 - (1 / 2 + η) ≤ 2 := by linarith
        have hm := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ (z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2)
        refine hm.trans_eq ?_; ring
      have htend_rhs : Tendsto (fun R : ℝ => (2 * z ^ 2 * (4 / δ ^ 2) * M) / R ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have h1 := hinv.const_mul (2 * z ^ 2 * (4 / δ ^ 2) * M)
        rw [mul_zero] at h1
        exact h1.congr fun R => by ring
      exact squeeze_zero_norm' hbd htend_rhs
    have hdiff_tend : Tendsto (fun R : ℝ =>
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) atTop (𝓝 0) := by
      have hrect : ∀ R : ℝ, 1 ≤ R →
          (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          Complex.I * ((∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + (((-1 : ℝ) * R : ℝ) : ℂ) * Complex.I)) -
            (∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + (((1 : ℝ) * R : ℝ) : ℂ) * Complex.I))) := by
        intro R _
        let z0 : ℂ := ((1 / 2 + η : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
        let w0 : ℂ := (2 : ℂ) + (R : ℂ) * Complex.I
        have hsub : (uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im) ⊆ {s : ℂ | 1 / 2 < s.re} := by
          intro s hs
          have hz_re : z0.re = 1 / 2 + η := by simp [z0]
          have hw_re : w0.re = 2 := by simp [w0]
          have hmem : s.re ∈ uIcc (1 / 2 + η) 2 := by simpa [hz_re, hw_re] using hs.1
          rw [Set.uIcc_of_le (by linarith)] at hmem
          show (1 / 2 : ℝ) < s.re
          linarith [hmem.1]
        have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z0 w0 (hG_diff.mono hsub)
        have hz_re : z0.re = 1 / 2 + η := by simp [z0]
        have hw_re : w0.re = 2 := by simp [w0]
        have hz_im : z0.im = -R := by simp [z0]
        have hw_im : w0.im = R := by simp [w0]
        simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul] at h0
        have h1 : Complex.I * ((∫ y in (-R)..R, G ((2 : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (-R)..R, G (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
            -((∫ x in (1 / 2 + η : ℝ)..(2 : ℝ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
              (∫ x in (1 / 2 + η : ℝ)..(2 : ℝ), G ((x : ℂ) + (R : ℂ) * Complex.I))) := by
          linear_combination h0
        have h2 := congrArg (fun u : ℂ => (-Complex.I) * u) h1
        have hII : (-Complex.I) * Complex.I = 1 := by simp
        have hrew_neg : (-1 : ℝ) * R = -R := by ring
        have hrew_pos : (1 : ℝ) * R = R := by ring
        rw [← mul_assoc, hII, one_mul] at h2
        rw [h2, hrew_neg, hrew_pos]; ring
      have hcomb : Tendsto (fun R : ℝ =>
          Complex.I * ((∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + (((-1 : ℝ) * R : ℝ) : ℂ) * Complex.I)) -
            (∫ σ in (1 / 2 + η : ℝ)..(2 : ℝ), G ((σ : ℂ) + (((1 : ℝ) * R : ℝ) : ℂ) * Complex.I)))) atTop (𝓝 0) := by
        have h1 := ((hhoriz_tend (-1) (by norm_num)).sub (hhoriz_tend 1 (by norm_num))).const_mul Complex.I
        simpa only [sub_zero, mul_zero] using h1
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hrect R hR).symm
    have hsub_tend := htend2.sub htendL
    have heq0 := tendsto_nhds_unique hsub_tend hdiff_tend
    exact sub_eq_zero.mp heq0
  rw [hline2, hshift]
  refine congrArg ((1 / (2 * Real.pi : ℂ)) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hne1 : ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  dsimp only [G, FgExt]; rw [ite_eq_right (fun h => hne1 h.2)]

end ApAllModuli

/-! ### Section 3: Low-Height Sharp Hybrid Moment on `[-10, 10]` -/

namespace SharpLow

open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology ArithmeticFunction.Moebius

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
    have hle : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hcast]
      have h1 : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, hn_pos.ne']
        ring
      rw [h1]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) hn_pos) (by nlinarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith [htele, hle, div_pos one_pos hN_pos]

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

private lemma pointwise_Y_cap_low
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 1 ≤ b → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) →
        Dcap ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * b) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨Dcap, hDcap_e100, hDcap_ev⟩ := pointwise_Y_cap_threshold (c := c) (C2BS := C2BS) (CGW := CGW)
  let K : ℝ := Real.log (1 + 1 / c)
  have hK_nn : 0 ≤ K := Real.log_nonneg (by have h1c : (0 : ℝ) < 1 / c := (by positivity); linarith)
  refine ⟨Dcap, hDcap_e100, ?_⟩
  intro q _ T b η hq hb hDt_win hD hη_lo hη_hi flag χ hprim t ht
  set D : ℝ := Real.log ((q : ℝ) * b)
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
    have h2t : 2 + |t| ≤ 3 * b := hDt_win t ht
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * b)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * b) := by
          rw [show (q : ℝ) * (3 * b) = 3 * ((q : ℝ) * b) by ring, Real.log_mul (by norm_num) (by positivity)]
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
    (hV_hi : V ≤ 2 * LLayer D i) (hJ4 : 4 ≤ J) (_hη0 : 0 < η)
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

private lemma residual_deterministic_le_low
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
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b)) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    have h2t : 2 + |t| ≤ 3 * b := hDt_win t ht
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * b)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * b) := by
          rw [show (q : ℝ) * (3 * b) = 3 * ((q : ℝ) * b) by ring, Real.log_mul (by norm_num) (by positivity)]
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

private lemma residual_cover_low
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
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) ≤ V / (J : ℝ))
    (flag : Bool) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {t : ℝ} (ht : t ∈ Icc T (T + b))
    (hR : V < RVal flag (Real.log ((q : ℝ) * b)) η i χ t) :
    let D : ℝ := Real.log ((q : ℝ) * b)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ := by
  intro D w h
  have hdet := residual_deterministic_le_low hCGW hC2BS hC3BS hGW hBS hGRH hq hb hDt_win hc hD hη_lo hη_hi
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


private lemma integrableOn_ite_continuous {T b : ℝ} {P : ℝ → Prop} [DecidablePred P]
    {f : ℝ → ℝ} (hf : Continuous f) (hP : MeasurableSet {t : ℝ | P t}) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc T (T + b)) := by
  have heq : (fun t => if P t then f t else 0) = Set.indicator {t | P t} f := by
    ext t; simp [Set.indicator]
  rw [heq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hP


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
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hθ0 : 0 < θ) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H)
    (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hm0_pos : 1 ≤ m0) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_ov : 28 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hUov_base : (1024 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ^ 2 /
      (LLayer (Real.log ((q : ℝ) * b)) i) ^ 2) * (C2H * (140 * C3BS ^ 2 / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 5)) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      |gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 + HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hl2_ov : ∑ n ∈ (dirMul (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * b)) η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) i) m0)).support,
      ‖dirMul (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * b)) η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) i) m0) n‖ ^ 2 ≤
      Mbound * (C2H * ((m0 : ℝ) * (∑ p ∈ PLayer (Real.log ((q : ℝ) * b)) i,
        ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) p‖ ^ 2) +
        (∑ p ∈ PLayer (Real.log ((q : ℝ) * b)) i,
          ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hθ0 : 0 < θ) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hm0_le : (m0 : ℝ) ≤ (θ - 1 / Real.log V) * V) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hU0_base : 1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ^ 2 *
      (8 + 6 * Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) / (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) /
        (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤ 1)
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * b) / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * b) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) /
        (LLayer (Real.log ((q : ℝ) * b)) i / 2) ≤ 1)
    (hJ_exp : (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i) ≤
      Real.exp ((LLayer (Real.log ((q : ℝ) * b)) i / 2) /
        ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i))))
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * b) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * b) / V))) *
            HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * b) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η ε (r / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hDt_win : ∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((q : ℝ) * b))
    (hη_lo : c / Real.log ((q : ℝ) * b) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * b) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * b)) i)) ≤ V / (J : ℝ))
    (flag : Bool) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
  have hb0 : 0 < b := by linarith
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
    have hcov := residual_cover_low hCGW hC2BS hC3BS hGW hBS hGRH hq hb hDt_win hc hD hη_lo hη_hi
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

private lemma weighted_tail_bound_low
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
        3 ≤ q → 1 ≤ b → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) → 0 < (primSet q).card →
        Real.exp 100 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        Ltail ≤ LLayer (Real.log ((q : ℝ) * b)) i →
        LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V →
        V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i →
        let D : ℝ := Real.log ((q : ℝ) * b)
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
  intro q _ T b η V i flag hq hb hDt_win hprim hDb_e100 hθD_Db hη_lo hη_hi hL_ge hV_lo hV_hi
  dsimp only
  set D : ℝ := Real.log ((q : ℝ) * b)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith only [hb]
  have hDb_le_D : Db ≤ D := le_rfl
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
  have hunion := weighted_tail_union (r := r) hCGW hC2BS hC3BS hGW_raw hBS_conv hGRH hq hb hDt_win hc
    hD_ge10 hη_lo hη_hi hL_ge10 hV_lo hV_hi hJ4 hJH hdet_small flag
  dsimp only at hunion
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov_bound, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    weighted_tail_m0_prep hθ0 hθ1 hr0 hDb_e100 hDb_le_D hθD_Db hL_ge100 hV_lo hV_hi hV_le_4D hJ4
      (hSWA1 D Db hDb_e100 hDb_le_D) hlen_26 hlen_28 h1s_le hθ4V
  have hη_le1 : η ≤ 1 := by linarith only [hη_hi]
  have hB_ov := weighted_tail_UOv (T := T) (r := r) (θ := θ) (C3BS := C3BS) (C2H := C2H) (Mbound := Mbound) (ε := ε)
    hq hb hprim hDb_e100 hD_ge10 hη0 hη_hi hθ0 hC3BS hC2H hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hm0_pos hm0_le_V hlen_ov_bound hJ_le_Jmax hUov_base hexp_m0
    (fun y hy hyh => (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.2)
    (hP_l2.2 (dOv η h) _ hm0_pos)
  dsimp only at hB_ov
  have hB_0 := weighted_tail_ULong0 (T := T) (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hq hb hprim hDb_e100 hD_ge10 hθ0 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH hθms_nn hm0_le hm0_le_V
    hlen_main hJ_le_Jmax hU0_base hexp_m0
    (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    hP_l2.1
  dsimp only at hB_0
  have hB_J := weighted_tail_ULongJ (T := T) (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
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
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hθ0 : 0 < θ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hθD_Db : θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 100 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hlen : 26 / (LLayer (Real.log ((q : ℝ) * b)) i) ^ 3 ≤ θ / 2)
    (h40 : 40 / LLayer (Real.log ((q : ℝ) * b)) i ≤ Real.exp (-3))
    (hexp : 32 * Real.pi * Real.exp 4 * Real.exp (-2 * LLayer (Real.log ((q : ℝ) * b)) i) ≤
      1 / LLayer (Real.log ((q : ℝ) * b)) i)
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly (Real.log ((q : ℝ) * b)) η (if flag then 1 else -1) (r / 2) j).support,
      ‖PPoly (Real.log ((q : ℝ) * b)) η (if flag then 1 else -1) (r / 2) j n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
  have hDb_le_D : Db ≤ D := le_rfl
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
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * b)) i)
    (hdecay : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * LLayer (Real.log ((q : ℝ) * b)) i) *
      Real.exp (-(3 * (r / θ) / 2) * LLayer (Real.log ((q : ℝ) * b)) i /
        Real.log (2 * LLayer (Real.log ((q : ℝ) * b)) i)) ≤
      1 / LLayer (Real.log ((q : ℝ) * b)) i)
    (htail : ∀ V : ℝ, LLayer (Real.log ((q : ℝ) * b)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * b)) i →
      let D := Real.log ((q : ℝ) * b)
      let L := LLayer D i
      let ε := if flag then (1 : ℝ) else -1
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (r / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L))) :
    let D : ℝ := Real.log ((q : ℝ) * b)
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
    have hLL : LLayer (Real.log ((q : ℝ) * b)) i = L := rfl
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
      have hLL : LLayer (Real.log ((q : ℝ) * b)) i = L := rfl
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

private lemma halving_tree_moment_low
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c)
    (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), 3 ≤ q → 1 ≤ b → (∀ t ∈ Icc T (T + b), 2 + |t| ≤ 3 * b) →
        0 < (primSet q).card → D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * b) ≤ η → η ≤ 1 / 4 →
        hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤ C * η ^ (-(r ^ 2 / 4)) := by
  have hr1 : r ≤ 1 := hrθ.trans hθ1
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap⟩ := pointwise_Y_cap_low hGRH hc
  obtain ⟨Ltail, hLtail_ge, htail_bound⟩ :=
    weighted_tail_bound_low hGRH hθ0 hθ1 hr0 hrθ hc hC1H hC2H hHTH_raw
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds hθ0 hr0 hr1 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max Dcap (max (Real.exp 100) L_star)
  refine ⟨C, D0, by positivity, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro q _ T b η hq hb hDt_win hprim hDb_D0 hθD_Db hη_lo hη_hi
  classical
  set D : ℝ := Real.log ((q : ℝ) * b)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := le_rfl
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
      (hYcap q T b η hq hb hDt_win hD_Dcap hη_lo hη_hi flag χ hprim_χ t ht) I _ (Real.exp_pos _).le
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
      have hB := block_exit_bound hGRH (T := T) flag hq hb hprim hθ0 hr0 hr1 hDb_e100 hθD_Db hη0 hη_hi hM_nn
        (by linarith) hs1 hs2 hs3 hP_l2
      have hR := residual_exit_bound hGRH flag hb0 hr0 hr1 hD_ge10 hη0 hη_hi hM_nn (by linarith) hs4
        (fun V hVlo hVhi => htail_bound q T b η V i flag hq hb hDt_win hprim hDb_e100 hθD_Db hη_lo hη_hi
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

lemma sharp_moment_low
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (l : ℕ) [NeZero l] (η : ℝ), 3 ≤ l →
        0 < (ApAllModuli.primSet l).card → D0 ≤ Real.log ((l : ℝ) * 20) →
        1 / Real.log ((l : ℝ) * 20) ≤ η → η ≤ 1 / 4 →
        (1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10,
            ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, D0, hC, hD0, hM⟩ :=
    halving_tree_moment_low hGRH (r := 1) (θ := 1) (c := 1)
      zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one flag
  refine ⟨C, D0, hC, hD0, fun l _ η hl hpr hD hη_lo hη_hi => ?_⟩
  have hDt_win : ∀ t ∈ Icc (-10 : ℝ) ((-10 : ℝ) + 20), 2 + |t| ≤ 3 * (20 : ℝ) := by
    intro t ht
    have habs : |t| ≤ 10 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hD_pos : 0 < Real.log ((l : ℝ) * 20) :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 100) hD0) hD
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hD_pos) hη_lo
  have h1 := hM l (-10) 20 η hl (by norm_num) hDt_win hpr hD (by linarith) hη_lo hη_hi
  have hrew_int : ∀ χ ∈ ApAllModuli.primSet l,
      (∫ t in Icc (-10 : ℝ) 10, ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) =
      ∫ t in Icc (-10 : ℝ) ((-10 : ℝ) + 20), Real.exp (1 * YVal flag χ η t) := by
    intro χ _
    have hI : Icc (-10 : ℝ) 10 = Icc (-10 : ℝ) ((-10 : ℝ) + 20) := by norm_num
    rw [hI]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hexp := exp_r_YVal_eq hGRH flag χ (r := 1) hη0 hη_hi t
    rw [hexp]
    cases flag <;> simp [ApAllModuli.Fg, lineS]
  have hrew_sum : (∑ χ ∈ ApAllModuli.primSet l,
        ∫ t in Icc (-10 : ℝ) 10, ‖ApAllModuli.Fg flag χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) =
      ∑ χ ∈ SingleModulusHybrid.primSet l,
        ∫ t in Icc (-10 : ℝ) ((-10 : ℝ) + 20), Real.exp (1 * YVal flag χ η t) :=
    Finset.sum_congr rfl hrew_int
  rw [hrew_sum]
  have hpow : (-(1 ^ 2 / 4 : ℝ)) = -(1 / 4 : ℝ) := by norm_num
  rw [hpow] at h1
  simpa [hybridAvg, ApAllModuli.primSet] using h1

end SharpLow


/-! ### Section 4: Dyadic Vertical Integration and Coarse Single-Line Bounds -/

namespace CoarseBounds

open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

lemma norm_W2_neg_t {δ σ t : ℝ} :
    ‖ApAllModuli.W2 δ ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ =
      ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = star s := by
    apply Complex.ext <;> simp [s]
  rw [hs]
  have hw : ApAllModuli.W2 δ (star s) = star (ApAllModuli.W2 δ s) := by
    unfold ApAllModuli.W2
    simp only [Complex.star_def, map_div₀, map_add, map_sub, map_one, map_mul, map_pow,
      map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]
  rw [hw, norm_star]

lemma continuous_norm_Fg_lineS
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {l : ℕ} [NeZero l] (flag : Bool) (χ : DirichletCharacter ℂ l)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
  have heq : (fun t : ℝ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
      fun t : ℝ => Real.exp (1 * SingleModulusHybrid.YVal flag χ η t) := by
    funext t
    have h1 := SingleModulusHybrid.exp_r_YVal_eq hGRH flag χ (r := 1) hη0 hη1 t
    rw [h1]
    cases flag <;> simp [ApAllModuli.Fg]
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul (SingleModulusHybrid.continuous_YVal hGRH flag χ hη0 hη1))

lemma primSet_inv_sum_eq (l : ℕ) (f : DirichletCharacter ℂ l → ℝ) :
    ∑ χ ∈ ApAllModuli.primSet l, f χ⁻¹ = ∑ χ ∈ ApAllModuli.primSet l, f χ := by
  classical
  refine Finset.sum_nbij' (fun χ => χ⁻¹) (fun χ => χ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2.inv⟩
  · intro χ hχ
    unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hχ).2.inv⟩
  · intro χ _; exact inv_inv χ
  · intro χ _; exact inv_inv χ
  · intro _ _; rfl

lemma norm_Fg_le_factor_mul_inv {l : ℕ} [NeZero l] (flag : Bool) (χ : DirichletCharacter ℂ l)
    {η : ℝ} (hη0 : 0 < η) (t : ℝ) :
    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
      (1 + 1 / (2 * η)) * ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ := by
  cases flag
  · simp only [ApAllModuli.Fg, Bool.false_eq_true, ite_false]
    have hge1 : 1 ≤ 1 + 1 / (2 * η) := by linarith [div_pos one_pos (by linarith : 0 < 2 * η)]
    simpa using mul_le_mul_of_nonneg_right hge1
      (norm_nonneg (DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹)
  · simp only [ApAllModuli.Fg, ite_true]
    rw [norm_div, div_eq_mul_inv, ← norm_inv]
    have h2 : 2 * SingleModulusHybrid.lineS η t = (((1 + 2 * η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) := by
      unfold SingleModulusHybrid.lineS
      push_cast; ring
    rw [h2]
    have hle := ApAllModuli.norm_LFunction_le_one_add_inv (χ ^ 2) (t := 2 * t) (by linarith : (1 : ℝ) < 1 + 2 * η)
    have hsub : (1 + 2 * η : ℝ) - 1 = 2 * η := by ring
    rw [hsub] at hle
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

lemma dyadic_W2_vertical_bound {g : ℝ → ℝ} {δ σ M : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hσ : 1 / 2 ≤ σ) (hM : 0 ≤ M)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_even : ∀ t, g (-t) = g t) (hg_cont : Continuous g)
    (hint : Integrable (fun t : ℝ => ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * g t))
    (hlow : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * M)
    (hdyad : ∀ m : ℕ, ∫ t in Icc (10 * (2 : ℝ) ^ m) (2 * (10 * (2 : ℝ) ^ m)), g t ≤
      (10 * (2 : ℝ) ^ m) * M) :
    ∫ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * g t ≤
      (90 + 12 * Real.log (1 / δ)) * M := by
  set F : ℝ → ℝ := fun t => ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * g t
  have hF_nn : ∀ t, 0 ≤ F t := fun t => mul_nonneg (norm_nonneg _) (hg_nn t)
  have hF_even : ∀ t, F (-t) = F t := fun t => by
    simp only [F, norm_W2_neg_t, hg_even]
  -- Split ℝ = Iio (-10) ∪ Icc (-10) 10 ∪ Ioi 10
  have hsplit_univ : ∫ t : ℝ, F t =
      (∫ t in Icc (-10 : ℝ) 10, F t) + 2 * (∫ t in Ioi (10 : ℝ), F t) := by
    have hunion1 : (Iic (10 : ℝ)) ∪ (Ioi (10 : ℝ)) = univ := Iic_union_Ioi
    have hdisj1 : Disjoint (Iic (10 : ℝ)) (Ioi (10 : ℝ)) := Iic_disjoint_Ioi le_rfl
    have h1 : ∫ t : ℝ, F t = (∫ t in Iic (10 : ℝ), F t) + (∫ t in Ioi (10 : ℝ), F t) := by
      rw [← setIntegral_univ, ← hunion1,
        setIntegral_union hdisj1 measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hunion2 : (Iio (-10 : ℝ)) ∪ (Icc (-10 : ℝ) 10) = Iic (10 : ℝ) := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
      constructor
      · rintro (h | ⟨_, h⟩) <;> linarith
      · intro h
        by_cases h10 : x < -10
        · exact Or.inl h10
        · exact Or.inr ⟨le_of_not_gt h10, h⟩
    have hdisj2 : Disjoint (Iio (-10 : ℝ)) (Icc (-10 : ℝ) 10) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1
    have h2 : ∫ t in Iic (10 : ℝ), F t =
        (∫ t in Iio (-10 : ℝ), F t) + (∫ t in Icc (-10 : ℝ) 10, F t) := by
      rw [← hunion2, setIntegral_union hdisj2 measurableSet_Icc hint.integrableOn hint.integrableOn]
    have hneg : ∫ t in Iio (-10 : ℝ), F t = ∫ t in Ioi (10 : ℝ), F t := by
      have hsub := integral_comp_neg_Ioi (10 : ℝ) F
      rw [integral_Iic_eq_integral_Iio] at hsub
      simpa only [hF_even] using hsub.symm
    linarith
  -- Low integral bound: ∫_{[-10, 10]} F ≤ 60 * M
  have hlow_F : ∫ t in Icc (-10 : ℝ) 10, F t ≤ 60 * M := by
    have hle : ∫ t in Icc (-10 : ℝ) 10, F t ≤ ∫ t in Icc (-10 : ℝ) 10, 3 * g t := by
      refine setIntegral_mono_on hint.integrableOn (hg_cont.integrableOn_Icc.const_mul 3) measurableSet_Icc ?_
      intro t _
      have hw := ApAllModuli.norm_W2_le_inv (σ := σ) (t := t) hδ0 hσ
      have h3 : (3 : ℝ) / (1 + |t|) ≤ 3 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [abs_nonneg t])
      exact mul_le_mul_of_nonneg_right (hw.trans h3) (hg_nn t)
    rw [integral_const_mul] at hle
    linarith
  -- Dyadic decomposition on Ioi 10
  let s : ℕ → Set ℝ := fun m => Ioc (10 * (2 : ℝ) ^ m) (10 * (2 : ℝ) ^ (m + 1))
  have hs_meas : ∀ m, MeasurableSet (s m) := fun _ => measurableSet_Ioc
  have hs_disj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : x ≤ 10 * (2 : ℝ) ^ (i + 1) := hxi.2
    have h2 : 10 * (2 : ℝ) ^ j < x := hxj.1
    linarith
  have hs_union : (⋃ m : ℕ, s m) = Ioi (10 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, s, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨m, hm1, _⟩
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    · intro hx
      have hpos : 0 < x / 10 := by linarith
      have hgt1 : 1 < x / 10 := by linarith
      have hlog_pos : 0 < Real.log (x / 10) := Real.log_pos hgt1
      -- Pick m = ⌈log(x/10)/log 2⌉ - 1 so 2^m < x/10 ≤ 2^(m+1)
      let k : ℕ := Nat.ceil (Real.log (x / 10) / Real.log 2)
      have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hlog_pos (Real.log_pos (by norm_num)))
      refine ⟨k - 1, ?_, ?_⟩
      · have hlt_ceil : ((k - 1 : ℕ) : ℝ) < Real.log (x / 10) / Real.log 2 := by
          have hk1 : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
          exact (Nat.lt_ceil.mp hk1)
        have hlt_mul : ((k - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (x / 10) :=
          (lt_div_iff₀ (Real.log_pos (by norm_num))).mp hlt_ceil
        have hexp := Real.exp_lt_exp.mpr hlt_mul
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hpos] at hexp
        linarith
      · have hle_ceil : Real.log (x / 10) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
        have hle_mul : Real.log (x / 10) ≤ (k : ℝ) * Real.log 2 :=
          (div_le_iff₀ (Real.log_pos (by norm_num))).mp hle_ceil
        have hexp := Real.exp_le_exp.mpr hle_mul
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hpos] at hexp
        have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        rw [hk_eq]
        linarith
  have hiUnion : ∫ t in Ioi (10 : ℝ), F t = ∑' m : ℕ, ∫ t in s m, F t := by
    rw [← hs_union]
    exact MeasureTheory.integral_iUnion hs_meas hs_disj (hs_union.symm ▸ hint.integrableOn)
  -- Per-block bounds: ≤ 3 * M and ≤ 4 * M / (δ * 10 * 2^m)^2
  have hblk_small : ∀ m : ℕ, ∫ t in s m, F t ≤ 3 * M := by
    intro m
    set T : ℝ := 10 * (2 : ℝ) ^ m
    have hT0 : 0 < T := by dsimp [T]; positivity
    have h2T : 10 * (2 : ℝ) ^ (m + 1) = 2 * T := by dsimp [T]; ring
    have heq_Icc : ∫ t in s m, F t = ∫ t in Icc T (2 * T), F t := by
      simp only [s, h2T]
      exact (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
    rw [heq_Icc]
    have hle : ∫ t in Icc T (2 * T), F t ≤ ∫ t in Icc T (2 * T), (3 / T) * g t := by
      refine setIntegral_mono_on hint.integrableOn (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc ?_
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT0 ht.1
      have hw := ApAllModuli.norm_W2_le_inv (σ := σ) (t := t) hδ0 hσ
      have h3 : (3 : ℝ) / (1 + |t|) ≤ 3 / T := by
        rw [abs_of_pos ht_pos]
        exact div_le_div_of_nonneg_left (by norm_num) hT0 (by linarith [ht.1])
      exact mul_le_mul_of_nonneg_right (hw.trans h3) (hg_nn t)
    rw [integral_const_mul] at hle
    have hdm := hdyad m
    calc ∫ t in Icc T (2 * T), F t
        ≤ (3 / T) * ∫ t in Icc T (2 * T), g t := hle
      _ ≤ (3 / T) * (T * M) := mul_le_mul_of_nonneg_left hdm (by positivity)
      _ = 3 * M := by field_simp [hT0.ne']
  have hblk_large : ∀ m : ℕ, ∫ t in s m, F t ≤ 4 / (δ * (10 * (2 : ℝ) ^ m)) ^ 2 * M := by
    intro m
    set T : ℝ := 10 * (2 : ℝ) ^ m
    have hT0 : 0 < T := by dsimp [T]; positivity
    have h2T : 10 * (2 : ℝ) ^ (m + 1) = 2 * T := by dsimp [T]; ring
    have heq_Icc : ∫ t in s m, F t = ∫ t in Icc T (2 * T), F t := by
      simp only [s, h2T]
      exact (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
    rw [heq_Icc]
    have hle : ∫ t in Icc T (2 * T), F t ≤ ∫ t in Icc T (2 * T), (4 / (δ ^ 2 * T ^ 3)) * g t := by
      refine setIntegral_mono_on hint.integrableOn (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc ?_
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hT0 ht.1
      have hw := ApAllModuli.norm_W2_le_cube (σ := σ) (t := t) hδ0 (by linarith) ht_pos.ne'
      have h4 : (4 : ℝ) / (δ ^ 2 * |t| ^ 3) ≤ 4 / (δ ^ 2 * T ^ 3) := by
        rw [abs_of_pos ht_pos]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0.le ht.1 3) (sq_nonneg δ))
      exact mul_le_mul_of_nonneg_right (hw.trans h4) (hg_nn t)
    rw [integral_const_mul] at hle
    have hdm := hdyad m
    calc ∫ t in Icc T (2 * T), F t
        ≤ (4 / (δ ^ 2 * T ^ 3)) * ∫ t in Icc T (2 * T), g t := hle
      _ ≤ (4 / (δ ^ 2 * T ^ 3)) * (T * M) := mul_le_mul_of_nonneg_left hdm (by positivity)
      _ = 4 / (δ * T) ^ 2 * M := by field_simp [hδ0.ne', hT0.ne']
  -- Split tsum at K_cut = ⌊log(1/δ) / log 2⌋₊ + 1
  let K : ℕ := ⌊Real.log (1 / δ) / Real.log 2⌋₊ + 1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact he1
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hinv_ge : (10 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos (by linarith)
  have hK_le : (K : ℝ) ≤ 2 * Real.log (1 / δ) + 1 := by
    have hfl : (⌊Real.log (1 / δ) / Real.log 2⌋₊ : ℝ) ≤ Real.log (1 / δ) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlog_inv_pos.le (by linarith))
    have hdiv : Real.log (1 / δ) / Real.log 2 ≤ 2 * Real.log (1 / δ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith
    push_cast [K]
    linarith
  have h2K_ge : 1 / δ ≤ (2 : ℝ) ^ K := by
    have hlt : Real.log (1 / δ) / Real.log 2 < (K : ℝ) := by
      dsimp [K]; exact_mod_cast Nat.lt_floor_add_one (Real.log (1 / δ) / Real.log 2)
    have hmul : Real.log (1 / δ) < (K : ℝ) * Real.log 2 :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    exact hexp.le
  -- Bound the tail ∑' k, ∫_{s (K + k)} F ≤ (16 / 3) * M
  have hterm_nn : ∀ m : ℕ, 0 ≤ ∫ t in s m, F t := fun m =>
    MeasureTheory.setIntegral_nonneg (hs_meas m) fun t _ => hF_nn t
  have htail_le_geo : ∀ k : ℕ, ∫ t in s (K + k), F t ≤ (4 * M) * (1 / 4 : ℝ) ^ k := by
    intro k
    refine (hblk_large (K + k)).trans ?_
    have h1 : (2 : ℝ) ^ k ≤ δ * (10 * (2 : ℝ) ^ (K + k)) := by
      rw [pow_add]
      have hδK : 1 ≤ δ * (2 : ℝ) ^ K := by
        have := mul_le_mul_of_nonneg_left h2K_ge hδ0.le
        rwa [mul_one_div_cancel hδ0.ne'] at this
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (δ * (10 * (2 : ℝ) ^ (K + k))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hdiv : 4 / (δ * (10 * (2 : ℝ) ^ (K + k))) ^ 2 ≤ 4 / ((2 : ℝ) ^ k) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have hrw : (4 : ℝ) / ((2 : ℝ) ^ k) ^ 2 * M = (4 * M) * (1 / 4 : ℝ) ^ k := by
      rw [div_pow, one_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm k 2, pow_mul]
      ring
    rw [← hrw]
    exact mul_le_mul_of_nonneg_right hdiv hM
  have hsum_geo : Summable (fun k : ℕ => (4 * M) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_tail : Summable (fun k : ℕ => ∫ t in s (K + k), F t) :=
    hsum_geo.of_nonneg_of_le (fun k => hterm_nn (K + k)) htail_le_geo
  have hsum_all : Summable (fun m : ℕ => ∫ t in s m, F t) :=
    (summable_nat_add_iff K).mp (hsum_tail.congr fun k => by rw [add_comm])
  have htsum_split : (∑' m : ℕ, ∫ t in s m, F t) =
      (∑ m ∈ Finset.range K, ∫ t in s m, F t) + ∑' k : ℕ, ∫ t in s (K + k), F t := by
    rw [← hsum_all.sum_add_tsum_nat_add K]
    congr 1; exact tsum_congr fun k => by rw [add_comm]
  have hhead_le : ∑ m ∈ Finset.range K, ∫ t in s m, F t ≤ (K : ℝ) * (3 * M) := by
    calc ∑ m ∈ Finset.range K, ∫ t in s m, F t
        ≤ ∑ _m ∈ Finset.range K, (3 * M) := Finset.sum_le_sum fun m _ => hblk_small m
      _ = (K : ℝ) * (3 * M) := by simp
  have htail_tsum : ∑' k : ℕ, ∫ t in s (K + k), F t ≤ (16 / 3) * M := by
    calc ∑' k : ℕ, ∫ t in s (K + k), F t
        ≤ ∑' k : ℕ, (4 * M) * (1 / 4 : ℝ) ^ k := hsum_tail.tsum_le_tsum htail_le_geo hsum_geo
      _ = (4 * M) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := tsum_mul_left
      _ = (4 * M) * (1 - (1 / 4 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (16 / 3) * M := by ring
  have hIoi_le : ∫ t in Ioi (10 : ℝ), F t ≤ (6 * Real.log (1 / δ) + 9) * M := by
    rw [hiUnion, htsum_split]
    have hK3 : (K : ℝ) * (3 * M) ≤ (2 * Real.log (1 / δ) + 1) * (3 * M) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    linarith
  calc ∫ t : ℝ, F t
      = (∫ t in Icc (-10 : ℝ) 10, F t) + 2 * (∫ t in Ioi (10 : ℝ), F t) := hsplit_univ
    _ ≤ 60 * M + 2 * ((6 * Real.log (1 / δ) + 9) * M) := by linarith
    _ = (78 + 12 * Real.log (1 / δ)) * M := by ring
    _ ≤ (90 + 12 * Real.log (1 / δ)) * M := by linarith

/-! #### Part 4A: `l = 1` (Riemann Zeta) Coarse Vertical Integral -/

private lemma zeta_compact_lower (rh : RiemannHypothesis) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ η t : ℝ, 0 < η → η ≤ 1 / 4 → |t| ≤ 10 →
      ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ C / η ^ k := by
  let U0 : Set ℂ := {z : ℂ | z.re < 1}
  have hU0_open : IsOpen U0 := isOpen_lt Complex.continuous_re continuous_const
  have hU0_conv : Convex ℝ U0 := by
    intro x hx y hy a b ha hb hab
    show (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re < 1 := hx
    have hy' : y.re < 1 := hy
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith
  have hU0_preconn : IsPreconnected U0 := hU0_conv.isPreconnected
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U0 := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU0_open
    have hne : z ≠ 1 := fun h => by subst h; norm_num [U0] at hz
    exact (differentiableAt_riemannZeta hne).differentiableWithinAt
  have h34_mem : ((3 / 4 : ℝ) : ℂ) ∈ U0 := by show ((3 / 4 : ℝ) : ℂ).re < 1; norm_num
  have h34_ne : riemannZeta ((3 / 4 : ℝ) : ℂ) ≠ 0 := by
    intro hz
    have htriv : ¬ ∃ n : ℕ, ((3 / 4 : ℝ) : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : ((3 / 4 : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have := rh _ hz htriv hne1
    norm_num at this
  have hzone_ne : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0 := by
    intro z h1 h2 hz
    have htriv : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : z ≠ 1 := fun h => by subst h; norm_num at h2
    have := rh z hz htriv hne1
    linarith
  let S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Icc (-10 : ℝ) 10)
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hS_sub : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 3 / 4 := by
    rintro z ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact hx
  let P : Set ℂ → Prop := fun U => ∃ (k : ℕ) (C : ℝ), 0 < C ∧
    ∀ z ∈ U, 1 / 2 < z.re → z.re ≤ 3 / 4 → (z.re - 1 / 2) ^ k ≤ C * ‖riemannZeta z‖
  have hPS : P S := by
    apply hS_comp.induction_on (p := P)
    · exact ⟨0, 1, zero_lt_one, by simp⟩
    · intro U V huv ⟨k, C, hC, H⟩
      exact ⟨k, C, hC, fun z hz => H z (huv hz)⟩
    · intro U V ⟨k, C, hC, H⟩ ⟨j, D, hD, G⟩
      refine ⟨k + j, C + D, by positivity, fun z hz hz1 hz2 => ?_⟩
      have h0 : 0 ≤ z.re - 1 / 2 := by linarith
      have h1 : z.re - 1 / 2 ≤ 1 := by linarith
      rcases hz with hz | hz
      · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right k j)).trans
          ((H z hz hz1 hz2).trans (by gcongr; linarith))
      · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_left j k)).trans
          ((G z hz hz1 hz2).trans (by gcongr; linarith))
    · intro w hw
      have hw_mem : w ∈ U0 := by
        show w.re < 1; linarith [(hS_sub w hw).2]
      have horder : analyticOrderAt riemannZeta w ≠ ⊤ :=
        hzeta_an.analyticOrderAt_ne_top_of_isPreconnected hU0_preconn h34_mem hw_mem
          (by rw [analyticOrderAt_eq_zero.mpr (.inr h34_ne)]; simp)
      let k := analyticOrderNatAt riemannZeta w
      have ht := (hzeta_an w hw_mem).isTheta_pow_sub horder
      obtain ⟨C, hC, H⟩ := ht.2.exists_pos
      have hb : ∀ᶠ z in 𝓝 w, ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖ := by
        simpa only [k, Asymptotics.IsBigOWith, norm_pow] using H
      rcases (hS_sub w hw).1.eq_or_lt with he | hl
      · refine ⟨{z : ℂ | ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖},
          mem_nhdsWithin_of_mem_nhds hb, k, C, hC, fun z hz hzr _ => ?_⟩
        apply le_trans _ hz
        apply pow_le_pow_left₀ (by linarith)
        simpa [Complex.sub_re, ← he] using (Complex.re_le_norm (z - w))
      · have hne : riemannZeta w ≠ 0 := hzone_ne w hl (by linarith [(hS_sub w hw).2])
        let δ0 := ‖riemannZeta w‖ / 2
        have hδ0 : 0 < δ0 := by dsimp [δ0]; positivity
        have hmem : ∀ᶠ z in 𝓝 w, δ0 < ‖riemannZeta z‖ :=
          (hzeta_an w hw_mem).continuousAt.norm
            (lt_mem_nhds (by dsimp [δ0]; linarith [norm_pos_iff.mpr hne] : δ0 < ‖riemannZeta w‖))
        refine ⟨{z : ℂ | δ0 < ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hmem, 0, δ0⁻¹,
          inv_pos.mpr hδ0, fun z hz _ _ => ?_⟩
        rw [pow_zero, ← div_eq_inv_mul]
        exact (one_le_div hδ0).mpr hz.le
  obtain ⟨k, C, hC, H⟩ := hPS
  refine ⟨k, C, hC, fun η t hη0 hη1 ht => ?_⟩
  have hmem : SingleModulusHybrid.lineS η t ∈ S := by
    refine ⟨(1 / 2 + η, t), ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩, rfl⟩
  have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by
    simp [SingleModulusHybrid.lineS]
  have hle := H _ hmem (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [hre, show (1 / 2 + η : ℝ) - 1 / 2 = η by ring] at hle
  have hne : riemannZeta (SingleModulusHybrid.lineS η t) ≠ 0 :=
    hzone_ne _ (by rw [hre]; linarith) (by rw [hre]; linarith)
  have hpos : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hpos (pow_pos hη0 k)]
  linarith

private lemma dir_logH_bound {a h : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ h) :
    SingleLineWeight.H (Real.exp (-a) * h) ≤ a + 1 := by
  let u := Real.exp (-a)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hug : u ≤ u * h := le_mul_of_one_le_right hu.le hh
  have hanti := MertensRH.H_strictAnti.antitoneOn hu (hu.trans_le hug) hug
  apply hanti.trans
  change -Real.log (1 - Real.exp (-u)) ≤ a + 1
  have he := Real.add_one_le_exp u
  have hdiv : u / 2 ≤ 1 - Real.exp (-u) := by
    rw [Real.exp_neg, le_sub_comm, inv_le_comm₀ (Real.exp_pos _) (by linarith : 0 < 1 - u / 2),
      inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - u / 2)]
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - u / 2),
      mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have hl := Real.log_le_log (by positivity : 0 < u / 2) hdiv
  rw [Real.log_div hu.ne' (by norm_num), show Real.log u = -a from Real.log_exp _] at hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

noncomputable def dirFull {l : ℕ} (χ : DirichletCharacter ℂ l) (η h t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
    (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t

noncomputable def dirBlock {l : ℕ} (χ : DirichletCharacter ℂ l) (η h w : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ SingleLineMass.primes (j * w) ((j + 1) * w),
    SingleLineMass.primeCoeff η h p * χ (p : ZMod l) * SingleLinePrime.wave p t

noncomputable def dirY {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (η t : ℝ) : ℝ :=
  -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖

private lemma dirFull_bound {l : ℕ} (χ : DirichletCharacter ℂ l) {η h : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(dirFull χ η h t).re ≤ Real.exp h * (4 + 18 * SingleLineWeight.H (η * h)) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let B := 4 + 18 * SingleLineWeight.H (η * h)
  have hL : 0 ≤ SingleLineWeight.H (η * h) := (MertensRH.H_pos (mul_pos hη hh)).le
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm : ∀ n ∈ S, ‖(SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t‖ ≤ B := by
    intro n hn
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp : (0 : ℝ) < n := by linarith
    let y := Real.log (n : ℝ)
    have hy : 0 < y := Real.log_pos hn1
    have hyh : y ≤ h := (Real.log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hv := SingleLineWeight.weight_bound hh hy hyh hη hη2
    have he : Real.exp (-(η * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y / h - 1 / 2)] : y / h * (1 - y / h) ≤ 1) hL
    have hb : SingleLineWeight.weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4 * he + 18 * hcor
    have hlog : ArithmeticFunction.vonMangoldt n ≤ y := ArithmeticFunction.vonMangoldt_le_log
    have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1.le
    have hnw := SingleLineWeight.weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (Real.sqrt_nonneg _))
    have hphase : ‖SingleLinePrime.wave n t‖ = 1 :=
      SingleModulusHybrid.norm_dirWave (by omega) t
    have hχle : ‖χ (n : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    rw [norm_mul, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    have h1 : SingleLineMass.term η h n * ‖χ (n : ZMod l)‖ ≤ SingleLineMass.term η h n :=
      mul_le_of_le_one_right hpos hχle
    refine h1.trans ?_
    unfold SingleLineMass.term
    rw [div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr hp))]
    exact (mul_le_mul hb hlog ArithmeticFunction.vonMangoldt_nonneg hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le hs) hB)
  have hcard : (S.card : ℝ) ≤ Real.exp h := by
    apply le_trans _ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast (show S.card ≤ ⌊Real.exp h⌋₊ by simp [S, Nat.card_Icc])
  apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply le_trans (norm_sum_le ..)
  apply le_trans (Finset.sum_le_sum hterm)
  simpa using mul_le_mul_of_nonneg_right hcard hB

private lemma zeta_mid_pointwise (rh : RiemannHypothesis) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ a t : ℝ, a0 ≤ a → 10 ≤ t → Real.log t ≤ MertensRH.E 1 a + 2 →
      ‖(riemannZeta (SingleModulusHybrid.lineS (Real.exp (-a)) t))⁻¹‖ ≤ Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality rh
  have hev : ∀ᶠ a : ℝ in atTop,
      20 ≤ a ∧ Real.exp 4 ≤ MertensRH.E 1 a ∧ a / 2 ≤ Real.log (MertensRH.E 1 a) ∧
      (4 + 18 * (a + 1)) ^ 2 ≤ MertensRH.E 1 a := by
    filter_upwards [eventually_ge_atTop (20 : ℝ),
      SingleLineMass.eventual_scales zero_lt_one 0 (Real.exp 4),
      SingleLineMass.eventual_scales zero_lt_one 2 400,
      MertensRH.eventually_linear_log (show (0 : ℝ) < 1 / 2 by norm_num) 2 0] with a ha hE4 hE2 hlin
    have hlogE : Real.log (MertensRH.E 1 a) = a - 2 * Real.log a := by
      have := MertensRH.log_E (r := 1) (a := a)
      linarith
    refine ⟨ha, by simpa using hE4, ?_, ?_⟩
    · have hlin' : 2 * Real.log a ≤ a / 2 := by linarith [hlin]
      linarith
    · nlinarith [hE2]
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  refine ⟨15 + 10 * CGW, max 2 a0, by positivity, le_max_left .., fun a t ha ht hlogt => ?_⟩
  obtain ⟨ha20, hE4, hlogE_lo, hsq_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  set E : ℝ := MertensRH.E 1 a
  have hE_pos : 0 < E := MertensRH.E_pos 1 a
  have hE_ge : 4 ≤ E := by
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans hE4
  set η : ℝ := Real.exp (-a)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set h : ℝ := Real.log E / 2
  have hh_lo : a / 4 ≤ h := by dsimp [h]; linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hgw := hGW η h t hη0 hη1 hh0 (by rw [abs_of_pos (by linarith : 0 < t)]; exact ht)
  dsimp only at hgw
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      dirFull (1 : DirichletCharacter ℂ 1) η h t := by
    unfold dirFull
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn1
    have hlog' : Real.log (n : ℝ) ≤ h :=
      (Real.log_le_iff_le_exp (by linarith)).mpr
        ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
    have h1char : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1)) = 1 := by
      have hunit : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      exact MulChar.one_apply hunit
    rw [h1char, mul_one]
    simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]
  rw [hsum_eq] at hgw
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
  have hH1_eq : H1 = SingleLineWeight.H (η * h) := rfl
  have hH1_nn : 0 ≤ H1 := (MertensRH.H_pos (mul_pos hη0 hh0)).le
  have hH1_le : H1 ≤ a + 1 := dir_logH_bound (by linarith) hh1
  have hH1_div_h : H1 / h ≤ 5 := by
    rw [div_le_iff₀ hh0]; linarith
  have hDt_le : Real.log (2 + |t|) ≤ E + 3 := by
    rw [abs_of_pos (by linarith : 0 < t)]
    have hle : 2 + t ≤ 2 * t := by linarith
    have h1 := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmain : Real.log (2 + |t|) * H1 / h ≤ 10 * E := by
    have hDt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    rw [mul_div_assoc]
    have h1 := mul_le_mul hDt_le hH1_div_h (by positivity) (by linarith)
    linarith
  have hfull : -(dirFull (1 : DirichletCharacter ℂ 1) η h t).re ≤ E := by
    have hf := dirFull_bound (1 : DirichletCharacter ℂ 1) hη0 (by linarith) hh0 t
    have hexp_h : Real.exp h = Real.sqrt E := by
      dsimp [h]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hE_pos]; ring_nf
    rw [hexp_h, ← hH1_eq] at hf
    have h418 : 4 + 18 * H1 ≤ Real.sqrt E := by
      have hsq : (4 + 18 * H1) ^ 2 ≤ E :=
        (pow_le_pow_left₀ (by linarith) (by linarith : 4 + 18 * H1 ≤ 4 + 18 * (a + 1)) 2).trans hsq_E
      exact Real.le_sqrt_of_sq_le hsq
    calc -(dirFull (1 : DirichletCharacter ℂ 1) η h t).re
        ≤ Real.sqrt E * (4 + 18 * H1) := hf
      _ ≤ Real.sqrt E * Real.sqrt E := mul_le_mul_of_nonneg_left h418 (Real.sqrt_nonneg _)
      _ = E := Real.mul_self_sqrt hE_pos.le
  have h1H1_h2 : (1 + H1) / h ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hh0)]
    nlinarith
  have hPt : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ E := by
    have hexp_h2 : Real.exp (h / 2) ≤ E := by
      have h1 : Real.exp (h / 2) ≤ Real.exp (Real.log E) :=
        Real.exp_le_exp.mpr (by dsimp [h]; linarith [Real.log_pos (by linarith : (1 : ℝ) < E)])
      rwa [Real.exp_log hE_pos] at h1
    have hbr : 1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 ≤ 2 + E := by
      rw [mul_div_assoc]
      have h1 := mul_le_mul_of_nonneg_left h1H1_h2 (by positivity : 0 ≤ 1 + Real.exp (h / 2))
      linarith
    have h2E : (2 + E : ℝ) / 100 ≤ E := by linarith
    have htinv100 : |t| ^ (-2 : ℤ) ≤ 1 / 100 := by
      rw [zpow_neg, zpow_ofNat, abs_of_pos (by linarith : 0 < t), one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    have hbr_nn : 0 ≤ 1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 := by positivity
    calc |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)
        ≤ (1 / 100) * (2 + E) := mul_le_mul htinv100 hbr hbr_nn (by norm_num)
      _ = (2 + E) / 100 := by ring
      _ ≤ E := h2E
  have herr : CGW * (1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤ 10 * CGW * E := by
    have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 10 * E := by linarith
    have := mul_le_mul_of_nonneg_left hbr hCGW.le
    linarith
  have hlog_bd : -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤ (15 + 10 * CGW) * E := by
    change -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤ _ at hgw
    linarith
  have hne : riemannZeta (SingleModulusHybrid.lineS η t) ≠ 0 := by
    have hre : 1 / 2 < (SingleModulusHybrid.lineS η t).re := by simp [SingleModulusHybrid.lineS]; exact hη0
    have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun he => by
      have := congrArg Complex.im he; simp [SingleModulusHybrid.lineS] at this; linarith
    intro hz
    have htriv : ¬ ∃ n : ℕ, SingleModulusHybrid.lineS η t = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩
      have := congrArg Complex.re he; simp [SingleModulusHybrid.lineS] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have := rh _ hz htriv hne1
    linarith
  have hpos : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
  rw [norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
  exact Real.exp_le_exp.mpr hlog_bd

theorem zeta_coarse_vertical_integral
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (a x : ℝ), a0 ≤ a → 2 ≤ x →
      let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
      let δ : ℝ := 1 / (8 * z)
      ∫ t : ℝ, ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ *
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ ≤
        (90 + 12 * Real.log (8 * z)) * Real.exp (C * MertensRH.E 1 a) := by
  have rh : RiemannHypothesis := ApAllModuli.GRH_implies_RH hGRH
  obtain ⟨k_lo, C_lo, hC_lo, hlo⟩ := zeta_compact_lower rh
  obtain ⟨C_mid, a0_mid, hC_mid, ha0_mid, hmid⟩ := zeta_mid_pointwise rh
  obtain ⟨C_hi, a0_hi, hC_hi, ha0_hi, hhi⟩ := Conjectures.NegMoments.ZetaSingleLineMoment rh 1 zero_lt_one
  have hev : ∀ᶠ a : ℝ in atTop,
      Real.log 4 ≤ a ∧ a0_mid ≤ a ∧ a0_hi ≤ a ∧
      Real.log C_lo + (k_lo : ℝ) * a ≤ MertensRH.E 1 a ∧
      1 + Real.exp a / 2 ≤ Real.exp (MertensRH.E 1 a) := by
    filter_upwards [eventually_ge_atTop (max (Real.log 4) (max a0_mid a0_hi)),
      eventually_ge_atTop (2 : ℝ),
      SingleLineMass.eventual_scales zero_lt_one 1 ((k_lo : ℝ) + |Real.log C_lo| + 3)] with a ha1 ha2 hE
    have hE' : ((k_lo : ℝ) + |Real.log C_lo| + 3) * a ≤ MertensRH.E 1 a := by simpa using hE
    refine ⟨(le_max_left ..).trans ha1, ((le_max_left ..).trans (le_max_right ..)).trans ha1,
      ((le_max_right ..).trans (le_max_right ..)).trans ha1, ?_, ?_⟩
    · have h1 : Real.log C_lo ≤ |Real.log C_lo| * a := by
        nlinarith [le_abs_self (Real.log C_lo), abs_nonneg (Real.log C_lo)]
      nlinarith
    · have haE : a + 1 ≤ MertensRH.E 1 a := by nlinarith [abs_nonneg (Real.log C_lo)]
      have h1 : 1 + Real.exp a / 2 ≤ Real.exp (a + 1) := by
        rw [Real.exp_add]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hea : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
        nlinarith
      exact h1.trans (Real.exp_le_exp.mpr haE)
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  let C_base : ℝ := max 1 (max C_mid C_hi)
  refine ⟨C_base + 1, max 2 a0, by positivity, le_max_left .., fun flag a x ha hx => ?_⟩
  intro z δ
  obtain ⟨ha_log4, ha_mid, ha_hi, hlow_E, hfac_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  set η : ℝ := Real.exp (-a)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have h1 : Real.exp (-a) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h1.trans_eq h2
  have hz_ge : 5 / 2 ≤ z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 10 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcs := ApAllModuli.contour_shift_exact hGRH flag (1 : DirichletCharacter ℂ 1) (x := x) (by linarith) hη0 hη1
  have hz_pos : 0 < z := by linarith
  have hz_pow_pos : 0 < z ^ (1 / 2 + η) := Real.rpow_pos_of_pos hz_pos _
  have hint_g : Integrable (fun t : ℝ =>
      ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
        ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖) := by
    have h1 := hcs.1.norm.const_mul (z ^ (1 / 2 + η))⁻¹
    refine h1.congr (Eventually.of_forall fun t => ?_)
    have hzn : ‖(z : ℂ) ^ (SingleModulusHybrid.lineS η t)‖ = z ^ (1 / 2 + η) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp [SingleModulusHybrid.lineS]
    simp only [norm_mul, SingleModulusHybrid.lineS] at hzn ⊢
    rw [hzn, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz_pow_pos.ne', one_mul]
  have hfac_le : 1 + 1 / (2 * η) ≤ Real.exp (MertensRH.E 1 a) := by
    have heq : 1 + 1 / (2 * η) = 1 + Real.exp a / 2 := by
      dsimp [η]; rw [Real.exp_neg]; field_simp
    rw [heq]; exact hfac_E
  set M : ℝ := Real.exp ((C_base + 1) * MertensRH.E 1 a)
  have hM_nn : 0 ≤ M := (Real.exp_pos _).le
  have hE_pos : 0 < MertensRH.E 1 a := MertensRH.E_pos 1 a
  have hpt_fg : ∀ t : ℝ, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
      Real.exp (MertensRH.E 1 a) * ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ := fun t => by
    have h1 := norm_Fg_le_factor_mul_inv flag (1 : DirichletCharacter ℂ 1) hη0 t
    have hz_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t) =
        riemannZeta (SingleModulusHybrid.lineS η t) := congrFun DirichletCharacter.LFunction_modOne_eq _
    rw [hz_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _))
  have hcont : Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖) :=
    continuous_norm_Fg_lineS hGRH flag (1 : DirichletCharacter ℂ 1) hη0 hη1
  have heven : ∀ t : ℝ, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η (-t))‖ =
      ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ := fun t => by
    have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
    have h1 := ApAllModuli.norm_Fg_neg_t flag (1 : DirichletCharacter ℂ 1) (σ := 1 / 2 + η) (t := t)
      (by linarith) (Or.inr hne1)
    simpa [SingleModulusHybrid.lineS] using h1
  have hlow_int : ∫ t in Icc (-10 : ℝ) 10,
      ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤ 20 * M := by
    have hpt : ∀ t ∈ Icc (-10 : ℝ) 10,
        ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤ M := by
      intro t ht
      have habs : |t| ≤ 10 := abs_le.mpr ht
      have h1 := (hpt_fg t).trans (mul_le_mul_of_nonneg_left (hlo η t hη0 hη1 habs) (Real.exp_pos _).le)
      have h2 : C_lo / η ^ k_lo ≤ Real.exp (MertensRH.E 1 a) := by
        rw [← Real.exp_log (div_pos hC_lo (pow_pos hη0 k_lo)), Real.log_div hC_lo.ne' (pow_pos hη0 k_lo).ne',
          Real.log_pow]
        have hlη : Real.log η = -a := Real.log_exp _
        rw [hlη]
        exact Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (MertensRH.E 1 a) * Real.exp (MertensRH.E 1 a) ≤ M := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hC1 : 1 ≤ C_base := le_max_left ..
        nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h3)
    calc ∫ t in Icc (-10 : ℝ) 10,
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖
        ≤ ∫ _t in Icc (-10 : ℝ) 10, M :=
          setIntegral_mono_on hcont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hpt
      _ = 20 * M := by simp [Measure.real, Real.volume_Icc]; norm_num
  have hdyad_int : ∀ m : ℕ, ∫ t in Icc (10 * (2 : ℝ) ^ m) (2 * (10 * (2 : ℝ) ^ m)),
      ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
      (10 * (2 : ℝ) ^ m) * M := by
    intro m
    set T : ℝ := 10 * (2 : ℝ) ^ m
    have hT10 : 10 ≤ T := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp [T]; linarith
    have hT0 : 0 < T := by linarith
    by_cases hE_le : MertensRH.E 1 a ≤ Real.log T
    · have hE_eq : Real.exp (1 * a) / a ^ ((1 : ℝ) + 1) = MertensRH.E 1 a :=
        (MertensRH.E_eq_exp_div_rpow (r := 1) (by linarith : 0 < a)).symm
      have hzm := hhi a T ha_hi hT10 (by rwa [hE_eq])
      rw [hE_eq, div_le_iff₀ hT0] at hzm
      have hrew : ∫ t in Icc T (2 * T), ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ =
          ∫ t in Icc T (2 * T), ‖riemannZeta ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [norm_inv, Real.rpow_neg_one]; rfl
      have hcont_inv : Continuous (fun t : ℝ => ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖) := by
        have hc := continuous_norm_Fg_lineS hGRH false (1 : DirichletCharacter ℂ 1) hη0 hη1
        refine hc.congr fun t => ?_
        simp only [ApAllModuli.Fg, Bool.false_eq_true, ite_false]
        rw [congrFun DirichletCharacter.LFunction_modOne_eq]
      have hmono : ∫ t in Icc T (2 * T),
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
          ∫ t in Icc T (2 * T), Real.exp (MertensRH.E 1 a) *
            ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ :=
        setIntegral_mono_on hcont.integrableOn_Icc
          (hcont_inv.integrableOn_Icc.const_mul (Real.exp (MertensRH.E 1 a))) measurableSet_Icc
          fun t _ => hpt_fg t
      rw [integral_const_mul, hrew] at hmono
      have hC_le : C_hi ≤ C_base := (le_max_right ..).trans (le_max_right ..)
      calc ∫ t in Icc T (2 * T),
            ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖
          ≤ Real.exp (MertensRH.E 1 a) * (Real.exp (C_hi * MertensRH.E 1 a) * T) :=
            hmono.trans (mul_le_mul_of_nonneg_left hzm (Real.exp_pos _).le)
        _ = T * Real.exp ((C_hi + 1) * MertensRH.E 1 a) := by
            rw [mul_comm (Real.exp (C_hi * MertensRH.E 1 a)) T, ← mul_assoc, mul_comm _ T,
              mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ T * M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hT0.le
    · have hlogT_lt : Real.log T < MertensRH.E 1 a := lt_of_not_ge hE_le
      have hC_le : C_mid ≤ C_base := (le_max_left ..).trans (le_max_right ..)
      have hpt : ∀ t ∈ Icc T (2 * T),
          ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤ M := by
        intro t ht
        have ht10 : 10 ≤ t := hT10.trans ht.1
        have hlogt : Real.log t ≤ MertensRH.E 1 a + 2 := by
          have h1 := Real.log_le_log (by linarith) ht.2
          rw [Real.log_mul (by norm_num) hT0.ne'] at h1
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h1 := (hpt_fg t).trans (mul_le_mul_of_nonneg_left (hmid a t ha_mid ht10 hlogt) (Real.exp_pos _).le)
        rw [← Real.exp_add] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
      calc ∫ t in Icc T (2 * T),
            ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖
          ≤ ∫ _t in Icc T (2 * T), M :=
            setIntegral_mono_on hcont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt
        _ = T * M := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
            ring
  have hdyad_bound := dyadic_W2_vertical_bound hδ0 hδ1 (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + η)
    hM_nn (fun _ => norm_nonneg _) heven hcont hint_g hlow_int hdyad_int
  have h1δ : 1 / δ = 8 * z := by dsimp [δ]; field_simp
  rwa [h1δ] at hdyad_bound

/-! #### Part 4B: `l ≥ 3` Primitive Dirichlet Coarse Single-Block and Vertical Integral -/

private lemma dir_gw
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} {η h t T b K : ℝ},
      3 ≤ l → χ.IsPrimitive → 1 ≤ b → (∀ u ∈ Icc T (T + b), 2 + |u| ≤ 3 * b) →
      t ∈ Icc T (T + b) → 0 < η → η ≤ 1 → 0 < h → 1 ≤ K → h⁻¹ ≤ K →
      dirY χ η t ≤ Real.log ((l : ℝ) * b) * SingleLineWeight.H (η * h) / h -
        (dirFull χ η h t).re + A * (1 + SingleLineWeight.H (η * h)) * K ^ 2 := by
  obtain ⟨C, hC, hGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  refine ⟨10 * (C + 1), by linarith, fun {l _ χ η h t T b K} hl hprim hb hwin ht hη hη1 hh hK hi => ?_⟩
  have hv := hGW l χ η h t hl hprim hη hη1 hh
  dsimp only at hv
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      dirFull χ η h t := by
    unfold dirFull
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn1
    have hlog' : Real.log (n : ℝ) ≤ h :=
      (Real.log_le_iff_le_exp (by linarith)).mpr
        ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
    simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]
  rw [hsum_eq] at hv
  set L : ℝ := SingleLineWeight.H (η * h)
  have hL : 0 ≤ L := (MertensRH.H_pos (mul_pos hη hh)).le
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hb_pos : 0 < b := by linarith
  have hlog_le : Real.log ((l : ℝ) * (2 + |t|)) ≤ Real.log ((l : ℝ) * b) + 2 := by
    have h1 := Real.log_le_log (mul_pos hl_pos (by positivity))
      (mul_le_mul_of_nonneg_left (hwin t ht) hl_pos.le)
    rw [show (l : ℝ) * (3 * b) = ((l : ℝ) * b) * 3 by ring,
      Real.log_mul (mul_pos hl_pos hb_pos).ne' (by norm_num)] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have := Real.log_le_log (by norm_num) h3e
      rwa [Real.log_exp] at this
    linarith
  set Z0 : ℝ := (1 + L) * K ^ 2
  have hKsq : K ≤ K ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (by linarith : 0 ≤ K)]
  have hZ0 : 1 ≤ Z0 := one_le_mul_of_one_le_of_one_le (by linarith) (hK.trans hKsq)
  have h1 : L / h ≤ Z0 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith : L ≤ 1 + L) (hi.trans hKsq) (by positivity) (by linarith)
  have h2 : (1 + L) / h ^ 2 ≤ Z0 := by
    dsimp [Z0]; rw [div_eq_mul_inv, ← inv_pow]; gcongr
  have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog_le hL) hh.le
  rw [add_mul, add_div] at hmain
  have herr := mul_le_mul_of_nonneg_left (show 1 + L / h + (1 + L) / h ^ 2 ≤ 3 * Z0 by linarith) hC.le
  change dirY χ η t ≤ Real.log ((l : ℝ) * (2 + |t|)) * L / h - (dirFull χ η h t).re +
      C * (1 + L / h + (1 + L) / h ^ 2) at hv
  change dirY χ η t ≤ Real.log ((l : ℝ) * b) * L / h - (dirFull χ η h t).re + 10 * (C + 1) * (1 + L) * K ^ 2
  rw [mul_assoc (10 * (C + 1)) (1 + L)]
  change dirY χ η t ≤ Real.log ((l : ℝ) * b) * L / h - (dirFull χ η h t).re + 10 * (C + 1) * Z0
  linarith [hv, hmain, herr, h1, show 2 * L / h = 2 * (L / h) by ring,
    mul_nonneg hC.le (by linarith : 0 ≤ Z0), hZ0]

private lemma dir_cutoff
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ᶠ a : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l)
      (T b t : ℝ), 3 ≤ l → χ.IsPrimitive → 1 ≤ b → (∀ u ∈ Icc T (T + b), 2 + |u| ≤ 3 * b) →
      t ∈ Icc T (T + b) → MertensRH.E 1 a ≤ Real.log ((l : ℝ) * b) →
      dirY χ (Real.exp (-a)) t ≤ C0 * Real.log ((l : ℝ) * b) := by
  obtain ⟨A, hA, Hg⟩ := dir_gw hGRH
  refine ⟨8 + 40 + 4 * A, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), SingleLineMass.eventual_scales zero_lt_one 2 4,
    SingleLineMass.eventual_scales zero_lt_one 0 (Real.exp 2),
    MertensRH.eventually_linear_log (show (0 : ℝ) < 1 / 2 by norm_num) 2 0] with a ha hE h2 hl
  intro l _ χ T b t hl3 hprim hb hwin ht hD
  set D : ℝ := Real.log ((l : ℝ) * b)
  have hD2 : Real.exp 2 ≤ D := by simpa using h2.trans hD
  have hDp : 0 < D := (Real.exp_pos _).trans_le hD2
  set h : ℝ := Real.log D / 2
  have hh : 1 ≤ h := by dsimp [h]; linarith [Real.log_exp 2, Real.log_le_log (Real.exp_pos 2) hD2]
  have hh0 : 0 < h := by linarith
  have hlD := Real.log_le_log (MertensRH.E_pos 1 a) hD
  rw [MertensRH.log_E] at hlD
  have hscale : a / 4 ≤ h := by
    have hl' : 2 * Real.log a ≤ a / 2 := by linarith [hl]
    dsimp [h, D]; linarith only [hlD, hl']
  set η : ℝ := Real.exp (-a)
  have hη : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL := dir_logH_bound (a := a) (by linarith) hh
  have hL0 := (MertensRH.H_pos (mul_pos hη hh0)).le
  have hmain : SingleLineWeight.H (η * h) / h ≤ 8 := by
    rw [div_le_iff₀ hh0]; linarith
  have he : Real.exp h * Real.exp h = D := by
    rw [← Real.exp_add, show h + h = Real.log D by dsimp [h]; ring, Real.exp_log hDp]
  have hDa : 2 * a ≤ Real.exp h := by
    have h4 : 4 * a ^ 2 ≤ D := hE.trans hD
    nlinarith [Real.exp_pos h, sq_nonneg (Real.exp h - 2 * a), he]
  have hpoly := dirFull_bound χ hη (by linarith : η ≤ 2) hh0 t
  have hp : -(dirFull χ η h t).re ≤ 40 * D := by
    apply hpoly.trans
    rw [← he]
    have hx : 4 + 18 * SingleLineWeight.H (η * h) ≤ 40 * Real.exp h := by linarith only [hL, hDa, ha]
    nlinarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos h).le]
  have hd : a + 2 ≤ D := by have h4 : 4 * a ^ 2 ≤ D := hE.trans hD; nlinarith
  have hg := Hg hl3 hprim hb hwin ht hη hη1 hh0 (K := 1) le_rfl (inv_le_one_of_one_le₀ hh)
  simp only [one_pow, mul_one] at hg
  have hm := mul_le_mul_of_nonneg_left hmain hDp.le
  rw [← mul_div_assoc] at hm
  nlinarith only [hg, hp, hm,
    mul_le_mul_of_nonneg_left (by linarith only [hd, hL] : 1 + SingleLineWeight.H (η * h) ≤ D) (by linarith : 0 ≤ A),
    mul_nonneg (by linarith : 0 ≤ A) hDp.le]

private lemma dir_split_sum {β : Type*} [AddCommMonoid β] (u : ℕ → β) {w : ℝ} (hw : 0 ≤ w) (J : ℕ) :
    ∑ p ∈ SingleLineMass.primes 0 (J * w), u p =
      ∑ j ∈ Finset.range J, ∑ p ∈ SingleLineMass.primes (j * w) ((j + 1) * w), u p := by
  induction J with
  | zero => simp [SingleLineMass.primes]
  | succ J ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, ← ih]
    have he : SingleLineMass.primes 0 ((J + 1) * w) =
        SingleLineMass.primes 0 (J * w) ∪ SingleLineMass.primes (J * w) ((J + 1) * w) := by
      ext p
      rw [Finset.mem_union, SingleLineMass.mem_primes, SingleLineMass.mem_primes, SingleLineMass.mem_primes]
      have h0 : 0 ≤ (J : ℝ) * w := by positivity
      have h1 : (J : ℝ) * w ≤ (J + 1) * w := by linarith
      grind
    rw [he, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact not_lt_of_ge (SingleLineMass.mem_primes.mp hp).2.2 (SingleLineMass.mem_primes.mp hp').2.1

private lemma dir_decompose {l : ℕ} (χ : DirichletCharacter ℂ l) {η h w : ℝ}
    (J : ℕ) (hw : 0 < w) (he : h = J * w) (hη : 0 < η) (t : ℝ) :
    -(dirFull χ η h t).re ≤
      (∑ j ∈ Finset.range J, ‖dirBlock χ η h w j t‖) +
        ∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter (fun n => ¬ n.Prime), SingleLineMass.term η h n := by
  classical
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime
    (fun n => (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t)
  have hpS : S.filter Nat.Prime = SingleLineMass.primes 0 h := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_Icc, SingleLineMass.primes, Real.exp_zero,
      Nat.floor_one, Finset.mem_Ioc]
    change (2 ≤ p ∧ p ≤ _) ∧ p.Prime ↔ (1 < p ∧ p ≤ _) ∧ p.Prime
    rfl
  have heq : ∑ n ∈ S.filter Nat.Prime,
      (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t =
      ∑ j ∈ Finset.range J, dirBlock χ η h w j t := by
    rw [hpS]
    calc ∑ n ∈ SingleLineMass.primes 0 h,
          (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t
        = ∑ n ∈ SingleLineMass.primes 0 h,
            SingleLineMass.primeCoeff η h n * χ (n : ZMod l) * SingleLinePrime.wave n t := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hp := SingleLineMass.mem_primes.mp hn
          simp only [SingleLineMass.term, ArithmeticFunction.vonMangoldt_apply_prime hp.1,
            SingleLineMass.primeCoeff]
          rw [mul_comm (SingleLineWeight.weight η h (Real.log n)),
            mul_div_mul_left _ _ hp.2.1.ne']
      _ = ∑ j ∈ Finset.range J, dirBlock χ η h w j t := by
          conv_lhs => arg 1; rw [he]
          exact dir_split_sum _ hw.le J
  have hfull_eq : dirFull χ η h t =
      (∑ j ∈ Finset.range J, dirBlock χ η h w j t) +
      ∑ n ∈ S.filter (fun n => ¬ n.Prime),
        (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t := by
    unfold dirFull; rw [← hsplit, heq]
  rw [hfull_eq, Complex.add_re]
  have h1 : -(∑ j ∈ Finset.range J, dirBlock χ η h w j t).re ≤
      ∑ j ∈ Finset.range J, ‖dirBlock χ η h w j t‖ :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (norm_sum_le ..)
  have h2 : -(∑ n ∈ S.filter (fun n => ¬ n.Prime),
      (SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t).re ≤
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), SingleLineMass.term η h n := by
    apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    apply le_trans (norm_sum_le ..)
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hl := Real.log_pos hn1
    have hyh := (Real.log_le_iff_le_exp hnpos).mpr
      ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg (SingleLineWeight.weight_nonneg hl.le hyh hη)
        ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    have hphase : ‖SingleLinePrime.wave n t‖ = 1 := SingleModulusHybrid.norm_dirWave (by omega) t
    have hχle : ‖χ (n : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    rw [norm_mul, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos hχle
  linarith only [h1, h2]

private lemma dir_event_cover {A C0 : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C0)
    (hgw : ∀ {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} {η h t T b K : ℝ},
      3 ≤ l → χ.IsPrimitive → 1 ≤ b → (∀ u ∈ Icc T (T + b), 2 + |u| ≤ 3 * b) →
      t ∈ Icc T (T + b) → 0 < η → η ≤ 1 → 0 < h → 1 ≤ K → h⁻¹ ≤ K →
      dirY χ η t ≤ Real.log ((l : ℝ) * b) * SingleLineWeight.H (η * h) / h -
        (dirFull χ η h t).re + A * (1 + SingleLineWeight.H (η * h)) * K ^ 2) :
    ∀ᶠ a : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T b V : ℝ),
      3 ≤ l → χ.IsPrimitive → 1 ≤ b → (∀ u ∈ Icc T (T + b), 2 + |u| ≤ 3 * b) →
      MertensRH.E 1 a ≤ V → V ≤ C0 * Real.log ((l : ℝ) * b) →
      ∀ (J : ℕ), 0 < J → (J : ℝ) ≤ 2 * a →
      let w := Real.log ((l : ℝ) * b) / V
      let h := J * w
      let η := Real.exp (-a)
      SingleLineWeight.H (η * h) ≤ J - 2 →
      ∀ t ∈ Icc T (T + b), V < dirY χ η t →
        ∃ j ∈ Finset.range J, SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖ := by
  let B := 48 + 144 * Real.log 4 * (C0 + 1) + 3 * A * C0 ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), SingleLineMass.powers_cost,
    SingleLineMass.eventual_scales zero_lt_one 2 (2 * B + 2)] with a ha hp hE
  intro l _ χ T b V hl3 hprim hb hwin hEV hVC J hJ hJa w h η hH t ht hY
  have hV := (MertensRH.E_pos 1 a).trans_le hEV
  have hl1 : (3 : ℝ) ≤ l := by exact_mod_cast hl3
  have hD : 0 < Real.log ((l : ℝ) * b) := Real.log_pos (by nlinarith)
  have hw : 0 < w := div_pos hD hV
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hh : 0 < h := mul_pos hJr hw
  have hη : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL := (MertensRH.H_pos (mul_pos hη hh)).le
  have hw' : w⁻¹ ≤ C0 := by dsimp [w]; rw [inv_div, div_le_iff₀ hD]; linarith
  have hi : h⁻¹ ≤ C0 := (inv_anti₀ hw (le_mul_of_one_le_left hw.le hJ1)).trans hw'
  have hVa := hE.trans hEV
  have hg := hgw hl3 hprim hb hwin ht hη hη1 hh hC hi
  have hdc := dir_decompose χ J hw rfl hη t
  have hpp := hp h hh
  have hpt : 72 * SingleLineWeight.H (η * h) / h * Real.log 4 * (1 + h) =
      72 * SingleLineWeight.H (η * h) * Real.log 4 * (h⁻¹ + 1) := by field_simp
  have hpow : 16 * (a + 2) + 72 * SingleLineWeight.H (η * h) / h * Real.log 4 * (1 + h) ≤
      48 * a + 144 * Real.log 4 * (C0 + 1) * a := by
    rw [hpt]
    have ht1 := mul_le_mul (show SingleLineWeight.H (η * h) ≤ 2 * a by linarith)
      (show h⁻¹ + 1 ≤ C0 + 1 by linarith) (by positivity : 0 ≤ h⁻¹ + 1) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 72 * Real.log 4), ha]
  have herr : A * (1 + SingleLineWeight.H (η * h)) * C0 ^ 2 ≤ 3 * A * C0 ^ 2 * a := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : 1 + SingleLineWeight.H (η * h) ≤ 3 * a)
      (by positivity : 0 ≤ A * C0 ^ 2)]
  have hab : B * a ≤ V / J := by
    rw [le_div_iff₀ hJr]
    nlinarith [mul_le_mul_of_nonneg_left hJa (by positivity : 0 ≤ B * a)]
  have hhcalc : Real.log ((l : ℝ) * b) * SingleLineWeight.H (η * h) / h =
      (V / J) * SingleLineWeight.H (η * h) := by dsimp [h, w]; field_simp
  have hmain : Real.log ((l : ℝ) * b) * SingleLineWeight.H (η * h) / h ≤ V - 2 * (V / J) := by
    rw [hhcalc]
    have e := mul_le_mul_of_nonneg_left hH (div_nonneg hV.le hJr.le)
    nlinarith only [e, div_mul_cancel₀ V hJr.ne']
  by_contra! hn
  have hz := (Finset.sum_le_sum hn).trans (SingleLineMass.total_cut hV.le hJ)
  dsimp only [B] at hab
  linarith only [hY, hg, hdc, hpp, hpow, herr, hab, hmain, hz]

private lemma dirMul_one_left (a : ℕ →₀ ℂ) :
    SingleModulusHybrid.dirMul (Finsupp.single 1 (1 : ℂ)) a = a := by
  unfold SingleModulusHybrid.dirMul
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, Finsupp.sum_single]

private lemma dir_markov {l : ℕ} {T b X τ : ℝ} {m : ℕ} (S : Finset ℕ) (c : ℕ → ℂ)
    (hl : 3 ≤ l) (hb : 1 ≤ b) (hprim : 0 < (ApAllModuli.primSet l).card)
    (hDb : Real.exp 100 ≤ Real.log ((l : ℝ) * b))
    (hP : ∀ p ∈ S, p.Prime) (hX1 : 1 ≤ X) (hPX : ∀ p ∈ S, (p : ℝ) ≤ X)
    (hNlen : Real.log (X ^ m) ≤ Real.log ((l : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((l : ℝ) * b) / Real.log (Real.log ((l : ℝ) * b)))
    (hτ : 0 < τ) :
    (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ((volume : Measure ℝ).restrict (Icc T (T + b))).real
          {t : ℝ | τ < ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖} ≤
      32 * Real.pi * ((m : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) / τ ^ 2) ^ m := by
  classical
  let P : ℕ →₀ ℂ := Finsupp.single 1 1
  let U : ℕ →₀ ℂ := ∑ p ∈ S, Finsupp.single p (c p)
  have hP1 : ∀ n ∈ P.support, 1 ≤ n := by
    intro n hn; have : n = 1 := by simpa [P] using hn
    omega
  have hUsupp : SingleModulusHybrid.DirSuppBound U X := by
    refine SingleModulusHybrid.dirSuppBound_finset_sum S (fun p => Finsupp.single p (c p)) fun p hp => ?_
    intro n hn
    have hnp : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    rw [hnp]
    exact ⟨(hP p hp).one_le, hPX p hp⟩
  have hU1 : ∀ n ∈ U.support, 1 ≤ n := fun n hn => (hUsupp n hn).1
  have hF : SingleModulusHybrid.DirSuppBound (SingleModulusHybrid.dirMul P (SingleModulusHybrid.dirPow U m)) (X ^ m) := by
    rw [dirMul_one_left]
    exact SingleModulusHybrid.dirSuppBound_pow hX1 hUsupp m
  have hN1 : 1 ≤ X ^ m := one_le_pow₀ hX1
  have hmk := SingleModulusHybrid.hybridAvg_markov (T := T) hl hb hprim hDb hN1 hNlen hτ P U m hP1 hU1 hF
  -- Rewrite LHS of hmk
  have hdirP : ∀ (χ : DirichletCharacter ℂ l) (t : ℝ), ‖SingleModulusHybrid.dirEval l χ t P‖ ^ 2 = 1 := by
    intro χ t
    rw [SingleModulusHybrid.dirEval_single]
    have h1 : χ ((1 : ℕ) : ZMod l) = 1 := by simp
    have hw : SingleModulusHybrid.dirWave 1 t = 1 := by simp [SingleModulusHybrid.dirWave]
    rw [h1, hw]; norm_num
  have hdirU : ∀ (χ : DirichletCharacter ℂ l) (t : ℝ),
      SingleModulusHybrid.dirEval l χ t U = ∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t := by
    intro χ t
    rw [SingleModulusHybrid.dirEval_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [SingleModulusHybrid.dirEval_single]
    rfl
  have hlhs : (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ((volume : Measure ℝ).restrict (Icc T (T + b))).real
          {t : ℝ | τ < ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖} =
      SingleModulusHybrid.hybridAvg l T b
        (fun χ t => if τ < ‖SingleModulusHybrid.dirEval l χ t U‖ then
          ‖SingleModulusHybrid.dirEval l χ t P‖ ^ 2 else 0) := by
    unfold SingleModulusHybrid.hybridAvg ApAllModuli.primSet
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hcont_U : Continuous (fun t : ℝ => ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖) := by
      apply Continuous.norm
      refine continuous_finsetSum S fun p hp => ?_
      apply continuous_const.mul
      unfold SingleLinePrime.wave
      exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (hP p hp).ne_zero))
    set A : Set ℝ := {t : ℝ | τ < ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖}
    have hA_meas : MeasurableSet A := isOpen_lt continuous_const hcont_U |>.measurableSet
    have hfun : (fun t : ℝ => if τ < ‖SingleModulusHybrid.dirEval l χ t U‖ then
        ‖SingleModulusHybrid.dirEval l χ t P‖ ^ 2 else 0) = A.indicator (fun _ => (1 : ℝ)) := by
      funext t
      rw [hdirU, hdirP]
      by_cases ht : t ∈ A
      · simp [Set.indicator_of_mem ht, show τ < ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖ from ht]
      · simp [Set.indicator_of_notMem ht, show ¬ τ < ‖∑ p ∈ S, c p * χ (p : ZMod l) * SingleLinePrime.wave p t‖ from ht]
    rw [hfun]
    exact (MeasureTheory.integral_indicator_one hA_meas).symm
  rw [hlhs]
  refine hmk.trans ?_
  rw [dirMul_one_left]
  have hl2 := SingleModulusHybrid.linear_pow_l2_le hP c m
  dsimp only at hl2
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hl2' : ∑ n ∈ (SingleModulusHybrid.dirPow U m).support, ‖SingleModulusHybrid.dirPow U m n‖ ^ 2 ≤
      (m : ℝ) ^ m * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m :=
    hl2.trans (mul_le_mul_of_nonneg_right hfac (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m))
  calc (1 / τ ^ 2) ^ m * (32 * Real.pi * ∑ n ∈ (SingleModulusHybrid.dirPow U m).support,
          ‖SingleModulusHybrid.dirPow U m n‖ ^ 2)
      ≤ (1 / τ ^ 2) ^ m * (32 * Real.pi * ((m : ℝ) ^ m * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2' (by positivity)) (by positivity)
    _ = 32 * Real.pi * ((m : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) / τ ^ 2) ^ m := by
        rw [div_pow, div_pow, mul_pow, one_pow]; ring

private lemma dir_exponent_eq {C V : ℝ} {J j : ℕ} (hC : 0 < C) (hV : 0 < V) (hj : j < J) :
    let q := MertensRH.qBlock V (Real.log V) j
    Real.exp (1 * V) * (C * ((J - j : ℕ) : ℝ) ^ 6 / V) ^ q =
      Real.exp (1 * V - q * MertensRH.blockLog (Real.log V) C J j) := by
  intro q
  have hd : 0 < ((J - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have he : MertensRH.blockLog (Real.log V) C J j = -Real.log (C * ((J - j : ℕ) : ℝ) ^ 6 / V) := by
    rw [Real.log_div (by positivity) hV.ne', Real.log_mul hC.ne' (by positivity), Real.log_pow]
    unfold MertensRH.blockLog
    ring
  rw [he, mul_neg, sub_neg_eq_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

private lemma dir_q_upper {V s : ℝ} (hV : 0 ≤ V) (hs : 1 ≤ s) (j : ℕ) :
    (MertensRH.qBlock V s j : ℝ) ≤ (1 - 1 / s) * V / (j + 1) := by
  have hsp : 0 < s := by linarith
  have h1 : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hsp).mpr hs)
  exact Nat.floor_le (div_nonneg (mul_nonneg h1 hV) (by positivity))

private lemma dir_zero_order {V s : ℝ} (hV : 6 ≤ V) (hs : 4 ≤ s) :
    V / 3 ≤ MertensRH.qBlock V s 0 := by
  have H := Nat.lt_floor_add_one ((1 - 1 / s) * V / (0 + 1 : ℝ))
  have he : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [zero_add, div_one] at H
  unfold MertensRH.qBlock
  simp only [Nat.cast_zero, zero_add, div_one]
  nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ V)]

private lemma dir_block_tails {C0 C : ℝ} (hC0 : 1 ≤ C0) (hC : 0 < C)
    (hCC : SingleLineMass.longC C0 ≤ C) :
    ∀ᶠ a : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (T b V : ℝ),
      3 ≤ l → 1 ≤ b → 0 < (ApAllModuli.primSet l).card →
      MertensRH.E 1 a ≤ V → V ≤ C0 * Real.log ((l : ℝ) * b) →
      ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ 2 * a →
      let D := Real.log ((l : ℝ) * b)
      let w := D / V
      let h := J * w
      let η := Real.exp (-a)
      SingleLineWeight.H (η * h) ≤ J →
      ∀ j ∈ Finset.range J,
        Real.exp (1 * V) * ((1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l,
            ((volume : Measure ℝ).restrict (Icc T (T + b))).real
              {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖}) ≤
        if j = 0 then (32 * Real.pi) * Real.exp (-2 * V)
        else (32 * Real.pi) * Real.exp (1 * V - (MertensRH.qBlock V (Real.log V) j : ℝ) *
          MertensRH.blockLog (Real.log V) C J j) := by
  let K := SingleLineMass.shortC C0 * SingleLineMass.Z ^ 2 * 2 ^ 6
  have hshort : 0 ≤ SingleLineMass.shortC C0 := by unfold SingleLineMass.shortC; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [SingleLineMass.first_block_variance, eventually_ge_atTop (1 : ℝ),
    SingleLineMass.eventual_scales zero_lt_one 0 (max (C0 * Real.exp 100) (C0 ^ 5)),
    SingleLineMass.eventual_scales zero_lt_one 7 (K * Real.exp 9)] with a hfirst ha hVmin hbig
  intro l _ T b V hl3 hb hprim hEV hVC J hJ hJa D w h η hc j hj
  let s := Real.log V
  let q := MertensRH.qBlock V s j
  have hV := (MertensRH.E_pos 1 a).trans_le hEV
  have hmin_raw : max (C0 * Real.exp 100) (C0 ^ 5) ≤ V := by simpa using hVmin.trans hEV
  have hmin_C0e100 : C0 * Real.exp 100 ≤ V := (le_max_left ..).trans hmin_raw
  have hmin100 : Real.exp 100 ≤ V :=
    (le_mul_of_one_le_left (Real.exp_pos 100).le hC0).trans hmin_C0e100
  have hminC0 : C0 ^ 5 ≤ V := (le_max_right ..).trans hmin_raw
  have hs : 4 ≤ s := by
    have h4 : Real.exp 4 ≤ V := (Real.exp_le_exp.mpr (by norm_num)).trans hmin100
    simpa [s] using Real.log_le_log (Real.exp_pos _) h4
  have hD_ge_Vdiv : V / C0 ≤ D := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hD_ge_e100 : Real.exp 100 ≤ D := by
    have hV_ge_e100C0 : Real.exp 100 ≤ V / C0 :=
      (le_div_iff₀ (by linarith : 0 < C0)).mpr (by linarith)
    exact hV_ge_e100C0.trans hD_ge_Vdiv
  have hD : 0 < D := (Real.exp_pos _).trans_le hD_ge_e100
  have hw : 0 < w := div_pos hD hV
  have hwi : w⁻¹ ≤ C0 := by dsimp [w]; rw [inv_div, div_le_iff₀ hD]; linarith
  have hjJ := Finset.mem_range.mp hj
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  have hd : 0 < ((J - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjJ
  have hη : 0 < η := Real.exp_pos _
  have hη2 : η ≤ 2 := by dsimp [η]; linarith [Real.exp_le_one_iff.mpr (by linarith : -a ≤ 0)]
  have hq_tight : (q : ℝ) ≤ (1 - 1 / s) * V / (j + 1) := dir_q_upper hV.le (by linarith : 1 ≤ s) j
  have hq : (q : ℝ) ≤ V / (j + 1) := by
    refine hq_tight.trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith [one_div_pos.mpr (by linarith : 0 < s)]) (by positivity)
  let S := SingleLineMass.primes (j * w) ((j + 1) * w)
  let X := Real.exp ((j + 1) * w)
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hx : ∀ p ∈ S, (p : ℝ) ≤ X := fun p hp =>
    (Real.log_le_iff_le_exp (by exact_mod_cast (SingleLineMass.mem_primes.mp hp).1.pos)).mp
      (SingleLineMass.mem_primes.mp hp).2.2
  have hNlen : Real.log (X ^ q) ≤ D - (8 / 10 : ℝ) * D / Real.log D := by
    rw [Real.log_pow]
    have hlogX : Real.log X = (j + 1) * w := Real.log_exp _
    rw [hlogX]
    have h1 : (q : ℝ) * ((j + 1) * w) ≤ (1 - 1 / s) * D := by
      have hqm : (q : ℝ) * ((j : ℝ) + 1) ≤ (1 - 1 / s) * V :=
        (le_div_iff₀ (by positivity)).mp hq_tight
      dsimp [w]
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hV]
      nlinarith [mul_le_mul_of_nonneg_right hqm hD.le]
    -- Show 8/10 / log D ≤ 1 / s, i.e., s ≤ (5/4) * log D
    have hlogD_pos : 0 < Real.log D := by
      have h100 : (100 : ℝ) ≤ Real.log D := by
        simpa using Real.log_le_log (Real.exp_pos 100) hD_ge_e100
      linarith
    have hC0_4 : C0 ^ 4 ≤ D := by
      have hC0_pos : 0 < C0 := by linarith
      have : C0 ^ 4 = C0 ^ 5 / C0 := by field_simp [hC0_pos.ne']
      rw [this]
      exact (div_le_div_of_nonneg_right hminC0 hC0_pos.le).trans hD_ge_Vdiv
    have hlogC0 : 4 * Real.log C0 ≤ Real.log D := by
      have h1' := Real.log_le_log (pow_pos (by linarith) 4) hC0_4
      rwa [Real.log_pow] at h1'
    have hs_le : s ≤ (5 / 4 : ℝ) * Real.log D := by
      have h1' := Real.log_le_log hV hVC
      rw [Real.log_mul (by linarith) hD.ne'] at h1'
      dsimp [s]; linarith
    have hinv_le : (8 / 10 : ℝ) / Real.log D ≤ 1 / s := by
      rw [div_le_div_iff₀ hlogD_pos (by linarith : 0 < s)]
      linarith
    have hmul_D := mul_le_mul_of_nonneg_left hinv_le hD.le
    rw [mul_div_assoc', mul_one_div] at hmul_D
    linarith [show (1 - 1 / s) * D = D - D / s by ring,
      show D * (8 / 10 : ℝ) / Real.log D = (8 / 10 : ℝ) * D / Real.log D by ring]
  have hcut : 0 < SingleLineMass.cut V J j :=
    div_pos hV (mul_pos (mul_pos SingleLineMass.Zpos hJp) (sq_pos_of_pos hd))
  let var := ∑ p ∈ S, ‖SingleLineMass.primeCoeff η h p‖ ^ 2
  have hvar : 0 ≤ var := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_mk := dir_markov (T := T) (b := b) (X := X) (τ := SingleLineMass.cut V J j) (m := q)
    S (SingleLineMass.primeCoeff η h) hl3 hb hprim hD_ge_e100
    (fun p hp => (SingleLineMass.mem_primes.mp hp).1) hX1 hx hNlen hcut
  have hm := mul_le_mul_of_nonneg_left hb_mk (Real.exp_pos (1 * V)).le
  rw [show Real.exp (1 * V) * (32 * Real.pi * ((q : ℝ) * var / (SingleLineMass.cut V J j) ^ 2) ^ q) =
    (32 * Real.pi) * (Real.exp (1 * V) * ((q : ℝ) * var / (SingleLineMass.cut V J j) ^ 2) ^ q) by ring] at hm
  apply hm.trans
  by_cases hj0 : j = 0
  · rw [ite_eq_left hj0]
    have hq0 : (q : ℝ) ≤ V := by simpa [hj0] using hq
    have hqlo : V / 3 ≤ (q : ℝ) := by
      have e : (6 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      simpa [q, hj0] using dir_zero_order (e.trans hmin100) hs
    have hvs : var ≤ SingleLineMass.shortC C0 * a := by
      have h0 := hfirst J w (by exact_mod_cast hJ) hw hc
      have he : (1 + w) / w = 1 + w⁻¹ := by field_simp; ring
      rw [mul_div_assoc, he] at h0
      have hv0 : var ≤ 32 * (a + 2) + 648 * Real.log 4 * (1 + w⁻¹) := by simpa [var, S, hj0, h, η] using h0
      dsimp [SingleLineMass.shortC]
      have he' := mul_le_mul_of_nonneg_left
        (show 1 + w⁻¹ ≤ (1 + C0) * a by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 1 + C0)])
        (by positivity : 0 ≤ 648 * Real.log 4)
      nlinarith only [hv0, he', ha]
    have hb0 : (q : ℝ) * var / (SingleLineMass.cut V J j) ^ 2 ≤ K * a ^ 7 / V := by
      have he : SingleLineMass.cut V J j = V / (SingleLineMass.Z * (J : ℝ) ^ 3) := by
        simp [SingleLineMass.cut, hj0]; ring
      rw [he]
      have hpow := pow_le_pow_left₀ hJp.le hJa 6
      have hprod := mul_le_mul hq0 hvs hvar hV.le
      have hh := mul_le_mul hprod hpow (pow_nonneg hJp.le 6) (mul_nonneg hV.le (mul_nonneg hshort (by linarith)))
      dsimp [K]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg SingleLineMass.Z)]
    have he : K * a ^ 7 / V ≤ Real.exp (-9) := by
      rw [Real.exp_neg, div_le_iff₀ hV, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      nlinarith only [hbig.trans hEV]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hvar) (sq_nonneg _)) (hb0.trans he) q)
      (Real.exp_pos _).le).trans
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hqlo])
  · rw [ite_eq_right hj0]
    have hlong := SingleLineMass.long_block_variance hη hη2 hw
      (show (1 : ℝ) ≤ j by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)
      (show (j : ℝ) + 1 ≤ J by exact_mod_cast hjJ) hc
    have hv : var ≤ 968 * Real.log 4 * (1 + C0) * (j + 1) * (J - j : ℕ) ^ 2 / (J : ℝ) ^ 2 := by
      rw [Nat.cast_sub (by omega : j ≤ J)]
      apply hlong.trans
      gcongr
    have hZ0 : (0 : ℝ) < SingleLineMass.Z := SingleLineMass.Zpos
    have hbase : (q : ℝ) * var / (SingleLineMass.cut V J j) ^ 2 ≤ C * ((J - j : ℕ) : ℝ) ^ 6 / V := by
      have hjp : (0 : ℝ) < j + 1 := by positivity
      have hmul := mul_le_mul hq hv hvar (div_nonneg hV.le hjp.le)
      have he : (V / (j + 1)) * (968 * Real.log 4 * (1 + C0) * (j + 1) * ((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ) ^ 2) /
          (SingleLineMass.cut V J j) ^ 2 = SingleLineMass.longC C0 * ((J - j : ℕ) : ℝ) ^ 6 / V := by
        unfold SingleLineMass.cut SingleLineMass.longC; field_simp
      apply (div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans
      rw [he]
      gcongr
    rw [← dir_exponent_eq hC hV hjJ]
    gcongr

private lemma dir_combine {a D m : ℝ} (c : MertensRH.MomentConstants 1) (hp : MertensRH.GoodMomentParameter c a)
    (hD : 0 < D) (f : ℝ → ℝ) (hint : Integrable f)
    (hfejer : ∀ V : ℝ, MertensRH.E 1 a ≤ V → V ≤ c.C0 * D → ∀ hV : 0 < V,
      f V ≤ MertensRH.fejerEnvelope 1 c.B V (Real.log V) c.C (MertensRH.leastJ a D V hD hV))
    (hcutoff : ∀ V, V < MertensRH.E 1 a ∨ c.C0 * D < V → f V = 0)
    (hm : m ≤ Real.exp (1 * MertensRH.E 1 a) + 1 * ∫ V, f V) :
    m ≤ Real.exp (MertensRH.momentConstant c * MertensRH.E 1 a) := by
  have ha0 : 0 ≤ a := zero_le_one.trans hp.one_le
  have hA : 0 ≤ c.B * (2 * a + 1) * Real.exp (MertensRH.middleD c * MertensRH.E 1 a) := by
    have := c.B_pos; positivity
  have hM : 0 ≤ MertensRH.middleK c * MertensRH.U 1 a :=
    mul_nonneg (Real.exp_nonneg _) (MertensRH.U_pos 1 a).le
  have hdom : ∀ V : ℝ, f V ≤
      (Icc 0 (MertensRH.middleK c * MertensRH.U 1 a)).indicator
        (fun _ => c.B * (2 * a + 1) * Real.exp (MertensRH.middleD c * MertensRH.E 1 a)) V +
        2 * c.B * MertensRH.highKernel V := by
    intro V
    by_cases hEV : MertensRH.E 1 a ≤ V
    · have hVp : 0 < V := (MertensRH.E_pos 1 a).trans_le hEV
      by_cases hcut : V ≤ c.C0 * D
      · have hf := hfejer V hEV hcut hVp
        have hmax : V ≤ 2 * c.C0 * D := by
          have ht : 0 ≤ c.C0 * D := mul_nonneg c.C0_pos.le hD.le
          linarith only [hcut, ht]
        have hb := MertensRH.block_tail_controls c hp hD hVp hEV hmax
        have ht := hf.trans hb
        by_cases hVM : V ≤ MertensRH.middleK c * MertensRH.U 1 a
        · rw [ite_eq_left hVM] at ht
          rw [Set.indicator_of_mem (show V ∈ Icc 0 (MertensRH.middleK c * MertensRH.U 1 a) from ⟨hVp.le, hVM⟩),
            MertensRH.highKernel, Set.indicator_of_mem (show V ∈ Set.Ioi (0 : ℝ) from hVp)]
          exact ht
        · rw [ite_eq_right hVM] at ht
          rw [Set.indicator_of_notMem (show V ∉ Icc 0 (MertensRH.middleK c * MertensRH.U 1 a) from
              fun hv => hVM hv.2),
            MertensRH.highKernel, Set.indicator_of_mem (show V ∈ Set.Ioi (0 : ℝ) from hVp)]
          exact ht
      · rw [hcutoff V (Or.inr (lt_of_not_ge hcut))]
        exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
          (mul_nonneg (by have := c.B_pos; positivity) (MertensRH.highKernel_nonneg V))
    · rw [hcutoff V (Or.inl (lt_of_not_ge hEV))]
      exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
        (mul_nonneg (by have := c.B_pos; positivity) (MertensRH.highKernel_nonneg V))
  have hi := MertensRH.layered_integral_bound hint hM hdom
  have hraw : m ≤ Real.exp (1 * MertensRH.E 1 a) + 1 *
      (c.B * (2 * a + 1) * Real.exp (MertensRH.middleD c * MertensRH.E 1 a) *
        (MertensRH.middleK c * MertensRH.U 1 a) +
        2 * c.B * MertensRH.highTailMass) := by
    linarith only [hm, hi]
  exact MertensRH.absorb_layered_cost c.r_pos c.B_pos.le (Real.exp_nonneg _)
    (MertensRH.middleD_nonneg c) hp.one_le hp.le_scale hraw

theorem dirichlet_coarse_single_block
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (l : ℕ) [NeZero l] (T b a : ℝ),
      3 ≤ l → 1 ≤ b → (∀ u ∈ Icc T (T + b), 2 + |u| ≤ 3 * b) →
      0 < (ApAllModuli.primSet l).card → a0 ≤ a → MertensRH.E 1 a ≤ Real.log ((l : ℝ) * b) →
      (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ ≤
        Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨A, hA, hgw⟩ := dir_gw hGRH
  obtain ⟨C0, hC0, hmax⟩ := dir_cutoff hGRH
  let C := max 1 (SingleLineMass.longC C0)
  have hC : 1 ≤ C := le_max_left ..
  let Cp := max 0 (Real.log C + 6 * Real.log (6 / MertensRH.kappa 1) - 6 + MertensRH.kappa 1)
  let c : MertensRH.MomentConstants 1 := ⟨C0, 32 * Real.pi, C, Cp, Cp + 12, zero_lt_one,
    by linarith, by positivity, hC, le_max_left .., le_max_right .., le_rfl⟩
  have hev_all := hmax.and ((dir_event_cover hA hC0 hgw).and
    ((dir_block_tails hC0 (by linarith : 0 < C) (le_max_right ..)).and
    ((MertensRH.good_moment_eventually c).and
    ((eventually_ge_atTop (Real.log 4)).and
      (SingleLineMass.eventual_scales zero_lt_one 1 3)))))
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev_all
  refine ⟨MertensRH.momentConstant c + 2, max 2 a0,
    by linarith [MertensRH.momentConstant_nonneg c], le_max_left .., ?_⟩
  intro flag l _ T b a hl3 hb hwin hprim ha hDE
  obtain ⟨hm_cut, he_cov, hb_tail, hgood, ha_log4, ha_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  set η : ℝ := Real.exp (-a)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have h1 : Real.exp (-a) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h1.trans_eq h2
  set D : ℝ := Real.log ((l : ℝ) * b)
  have hD : 0 < D := by
    have h3 : (3 : ℝ) ≤ l := by exact_mod_cast hl3
    exact Real.log_pos (by nlinarith [h3, hb])
  have hb0 : 0 < b := by linarith
  have hcard_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hprim
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc T (T + b))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hmass : μ.real univ = b := by
    rw [show μ.real univ = volume.real (Icc T (T + b)) from measureReal_restrict_apply_univ _,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hmem_ae : ∀ᵐ t ∂μ, t ∈ Icc T (T + b) := ae_restrict_mem measurableSet_Icc
  -- Per-character cutoff and layer bound
  have hmax_χ : ∀ χ ∈ ApAllModuli.primSet l, ∀ᵐ t ∂μ, dirY χ η t ≤ c.C0 * D := by
    intro χ hχ
    have hpr : χ.IsPrimitive := by
      unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ
      classical exact (Finset.mem_filter.mp hχ).2
    filter_upwards [hmem_ae] with t ht
    exact hm_cut l χ T b t hl3 hpr hb hwin ht hDE
  have hexp_eq : ∀ (χ : DirichletCharacter ℂ l) (t : ℝ),
      Real.exp (1 * dirY χ η t) = ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ := by
    intro χ t
    have hne := SingleModulusHybrid.LFunction_lineS_ne_zero hGRH χ hη0 hη1 t
    have hpos : 0 < ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
    rw [one_mul, dirY, Real.exp_neg, Real.exp_log hpos, norm_inv]
  have hlayer_χ : ∀ χ ∈ ApAllModuli.primSet l,
      (∫ t in Icc T (T + b), ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖) / b ≤
        Real.exp (1 * MertensRH.E 1 a) +
          1 * ∫ V, SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a) V := by
    intro χ hχ
    have hcont_inv : Continuous (fun t : ℝ => ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖) := by
      simpa [ApAllModuli.Fg] using continuous_norm_Fg_lineS hGRH false χ hη0 hη1
    have hi : Integrable (fun t => Real.exp (1 * dirY χ η t)) μ := by
      have heq : (fun t => Real.exp (1 * dirY χ η t)) =
          fun t => ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ :=
        funext (hexp_eq χ)
      rw [heq]
      exact hcont_inv.integrableOn_Icc
    have hL := SingleLineLayer.layer μ (E := MertensRH.E 1 a) zero_lt_one hb0 hmass hi (hmax_χ χ hχ)
    have hint_eq : (∫ t, Real.exp (1 * dirY χ η t) ∂μ) =
        ∫ t in Icc T (T + b), ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ := by
      refine integral_congr_ae (Eventually.of_forall fun t => hexp_eq χ t)
    rwa [hint_eq] at hL
  let f : ℝ → ℝ := fun V =>
    (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a) V
  have hf_int_χ : ∀ χ ∈ ApAllModuli.primSet l,
      Integrable (SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a)) := fun χ hχ =>
    SingleLineLayer.tail_integrable μ (dirY χ η) zero_lt_one hb0 (hmax_χ χ hχ)
  have hf_int : Integrable f :=
    (integrable_finsetSum _ hf_int_χ).const_mul _
  -- Average layer bound over χ ∈ primSet l
  have hm_avg : (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
      ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
        ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ ≤
      Real.exp (1 * MertensRH.E 1 a) + 1 * ∫ V, f V := by
    have hsum := Finset.sum_le_sum hlayer_χ
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_div] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hcard_pos.le)
    have hlhs_eq : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ((∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
            ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖) / b) =
        (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
            ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ := by
      field_simp [hb0.ne', hcard_pos.ne']
    have hrhs_eq : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        (((ApAllModuli.primSet l).card : ℝ) * Real.exp (1 * MertensRH.E 1 a) +
          1 * ∑ χ ∈ ApAllModuli.primSet l,
            ∫ V, SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a) V) =
        Real.exp (1 * MertensRH.E 1 a) + 1 * ∫ V, f V := by
      have hint_sum : ∫ V, f V =
          (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l,
              ∫ V, SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a) V := by
        dsimp only [f]
        rw [MeasureTheory.integral_const_mul, integral_finsetSum _ hf_int_χ]
      rw [hint_sum, mul_add]
      congr 1
      · field_simp [hcard_pos.ne']
      · ring
    rwa [hlhs_eq, hrhs_eq] at hmul
  -- Fejer envelope bound for f V
  have hfejer : ∀ V : ℝ, MertensRH.E 1 a ≤ V → V ≤ c.C0 * D → ∀ hV : 0 < V,
      f V ≤ MertensRH.fejerEnvelope 1 c.B V (Real.log V) c.C (MertensRH.leastJ a D V hD hV) := by
    intro V hEV hVC hV
    let J := MertensRH.leastJ a D V hD hV
    let w := D / V
    let h := J * w
    have hspec := MertensRH.leastJ_spec a hD hV
    have hj4 : 4 ≤ J := hspec.1
    have hj : (0 : ℕ) < J := by omega
    have hlim : (J : ℝ) ≤ 2 * a := by
      have hd := hgood.dynamic D V hD hV (by nlinarith only [hVC, mul_nonneg c.C0_pos.le hD.le])
      have hl := Real.log_nonneg hgood.one_le
      linarith only [hd, hgood.bandwidth_le, hl]
    have hH : SingleLineWeight.H (η * h) ≤ (J : ℝ) - 2 := by
      have e : η * h = Real.exp (-a) * D * J / V := by dsimp [η, h, w]; ring
      rw [e]
      have hraw : 2 ≤ (J : ℝ) - SingleLineWeight.H (Real.exp (-a) * D * J / V) := hspec.2
      linarith only [hraw]
    have hχ_union : ∀ χ ∈ ApAllModuli.primSet l,
        μ.real {t : ℝ | V < dirY χ η t} ≤
          ∑ j ∈ Finset.range J, μ.real {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖} := by
      intro χ hχ
      have hpr : χ.IsPrimitive := by
        unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ
        classical exact (Finset.mem_filter.mp hχ).2
      have hcov := he_cov l χ T b V hl3 hpr hb hwin hEV hVC J hj hlim hH
      refine le_trans ?_ (measureReal_biUnion_finset_le (μ := μ) (Finset.range J)
        (fun j => {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖}))
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hmem_ae] with t ht htv
      obtain ⟨j, hj_mem, hjt⟩ := hcov t ht htv
      exact mem_iUnion₂.mpr ⟨j, hj_mem, hjt⟩
    have hf_le : f V ≤ ∑ j ∈ Finset.range J,
        Real.exp (1 * V) * ((1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l,
            μ.real {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖}) := by
      dsimp only [f]
      simp only [SingleLineLayer.tail, ite_eq_left hEV]
      have h1 : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, Real.exp (1 * V) / b * μ.real {t : ℝ | V < dirY χ η t} ≤
          (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, Real.exp (1 * V) / b *
            ∑ j ∈ Finset.range J, μ.real {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖} := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_left (hχ_union χ hχ) (by positivity)
      refine h1.trans_eq ?_
      have hcomm : ∑ χ ∈ ApAllModuli.primSet l,
            Real.exp (1 * V) / b * ∑ j ∈ Finset.range J,
              μ.real {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖} =
          Real.exp (1 * V) / b * ∑ j ∈ Finset.range J,
            ∑ χ ∈ ApAllModuli.primSet l,
              μ.real {t : ℝ | SingleLineMass.cut V J j < ‖dirBlock χ η h w j t‖} := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hcomm, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hb0.ne', hcard_pos.ne']
    have hbounds := hb_tail l T b V hl3 hb hprim hEV hVC J (by omega) hlim (by linarith only [hH])
    refine hf_le.trans ((Finset.sum_le_sum hbounds).trans_eq ?_)
    rw [Finset.sum_range_eq_add_Ico _ hj]
    simp only [ite_true]
    unfold MertensRH.fejerEnvelope
    congr 1
    refine Finset.sum_congr rfl fun j hj_mem => ?_
    have hj_ne : j ≠ 0 := by have := (Finset.mem_Ico.mp hj_mem).1; omega
    simp only [ite_eq_right hj_ne]
    rfl
  have hcut_zero : ∀ V, V < MertensRH.E 1 a ∨ c.C0 * D < V → f V = 0 := by
    intro V hV
    dsimp only [f]
    rcases hV with hV | hV
    · simp [SingleLineLayer.tail, not_le.mpr hV]
    · suffices h0 : ∑ χ ∈ ApAllModuli.primSet l,
          SingleLineLayer.tail μ (dirY χ η) 1 b (MertensRH.E 1 a) V = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun χ hχ => ?_
      have hnull : μ {t | V < dirY χ η t} = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hmax_χ χ hχ] with t ht
        exact not_lt.mpr (ht.trans hV.le))
      simp [SingleLineLayer.tail, measureReal_def, hnull]
  have hinv_bd := dir_combine c hgood hD f hf_int hfejer hcut_zero hm_avg
  -- Lift from (LFunction χ)⁻¹ to Fg flag χ via norm_Fg_le_factor_mul_inv
  have ha2 : 2 ≤ a := (le_max_left 2 a0).trans ha
  have hfac_le : 1 + 1 / (2 * η) ≤ Real.exp (MertensRH.E 1 a) := by
    have heq : 1 + 1 / (2 * η) = 1 + Real.exp a / 2 := by
      dsimp [η]; rw [Real.exp_neg]; field_simp
    rw [heq]
    have haE : a + 1 ≤ MertensRH.E 1 a := by
      have : 3 * a ≤ MertensRH.E 1 a := by simpa using ha_E
      linarith
    have h1 : 1 + Real.exp a / 2 ≤ Real.exp (a + 1) := by
      rw [Real.exp_add]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hea : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
      nlinarith
    exact h1.trans (Real.exp_le_exp.mpr haE)
  have hfg_int : ∀ χ ∈ ApAllModuli.primSet l,
      ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        Real.exp (MertensRH.E 1 a) *
          ∫ t in Icc T (T + b), ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ := by
    intro χ _
    have hcont1 := continuous_norm_Fg_lineS hGRH flag χ hη0 hη1
    have hcont0 : Continuous (fun t : ℝ => ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖) := by
      simpa [ApAllModuli.Fg] using continuous_norm_Fg_lineS hGRH false χ hη0 hη1
    have hmono : ∫ t in Icc T (T + b),
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        ∫ t in Icc T (T + b), Real.exp (MertensRH.E 1 a) *
          ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ :=
      setIntegral_mono_on hcont1.integrableOn_Icc
        (hcont0.integrableOn_Icc.const_mul (Real.exp (MertensRH.E 1 a))) measurableSet_Icc
        fun t _ => (norm_Fg_le_factor_mul_inv flag χ hη0 t).trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _))
    rwa [integral_const_mul] at hmono
  calc (1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
      ≤ Real.exp (MertensRH.E 1 a) * ((1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b),
            ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖) := by
        rw [← mul_assoc, mul_comm (Real.exp _) _, mul_assoc]
        have hsum_fg := Finset.sum_le_sum hfg_int
        rw [← Finset.mul_sum] at hsum_fg
        exact mul_le_mul_of_nonneg_left hsum_fg (by positivity)
    _ ≤ Real.exp (MertensRH.E 1 a) * Real.exp (MertensRH.momentConstant c * MertensRH.E 1 a) :=
        mul_le_mul_of_nonneg_left hinv_bd (Real.exp_pos _).le
    _ = Real.exp ((MertensRH.momentConstant c + 1) * MertensRH.E 1 a) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((MertensRH.momentConstant c + 2) * MertensRH.E 1 a) :=
        Real.exp_le_exp.mpr (by linarith [MertensRH.E_pos 1 a])

private lemma dir_pointwise_small_D
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l)
      (a t : ℝ), 3 ≤ l → χ.IsPrimitive → a0 ≤ a →
      Real.log ((l : ℝ) * (2 + |t|)) ≤ MertensRH.E 1 a + 2 →
      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ ≤
        Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  have hev : ∀ᶠ a : ℝ in atTop,
      20 ≤ a ∧ Real.exp 4 ≤ MertensRH.E 1 a ∧ a / 2 ≤ Real.log (MertensRH.E 1 a) ∧
      (4 + 18 * (a + 1)) ^ 2 ≤ MertensRH.E 1 a ∧
      1 + Real.exp a / 2 ≤ Real.exp (MertensRH.E 1 a) := by
    filter_upwards [eventually_ge_atTop (20 : ℝ),
      SingleLineMass.eventual_scales zero_lt_one 0 (Real.exp 4),
      SingleLineMass.eventual_scales zero_lt_one 2 400,
      MertensRH.eventually_linear_log (show (0 : ℝ) < 1 / 2 by norm_num) 2 0] with a ha hE4 hE2 hlin
    have hlogE : Real.log (MertensRH.E 1 a) = a - 2 * Real.log a := by
      have := MertensRH.log_E (r := 1) (a := a)
      linarith
    refine ⟨ha, by simpa using hE4, ?_, ?_, ?_⟩
    · have hlin' : 2 * Real.log a ≤ a / 2 := by linarith [hlin]
      linarith
    · nlinarith [hE2]
    · have haE : a + 1 ≤ MertensRH.E 1 a := by nlinarith [hE2]
      have h1 : 1 + Real.exp a / 2 ≤ Real.exp (a + 1) := by
        rw [Real.exp_add]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hea : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
        nlinarith
      exact h1.trans (Real.exp_le_exp.mpr haE)
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  refine ⟨15 + 10 * CGW, max 2 a0, by positivity, le_max_left ..,
    fun flag l _ χ a t hl3 hprim ha hDt_le => ?_⟩
  obtain ⟨ha20, hE4, hlogE_lo, hsq_E, hfac_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  set E : ℝ := MertensRH.E 1 a
  have hE_pos : 0 < E := MertensRH.E_pos 1 a
  have hE_ge : 4 ≤ E := by
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans hE4
  set η : ℝ := Real.exp (-a)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have h1 : Real.exp (-a) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by
      have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith)
    have h2 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h1.trans_eq h2
  set h : ℝ := Real.log E / 2
  have hh_lo : a / 4 ≤ h := by dsimp [h]; linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hgw := hGW l χ η h t hl3 hprim hη0 (by linarith) hh0
  dsimp only at hgw
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      dirFull χ η h t := by
    unfold dirFull
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn1
    have hlog' : Real.log (n : ℝ) ≤ h :=
      (Real.log_le_iff_le_exp (by linarith)).mpr
        ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
    simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]
  rw [hsum_eq] at hgw
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
  have hH1_eq : H1 = SingleLineWeight.H (η * h) := rfl
  have hH1_nn : 0 ≤ H1 := (MertensRH.H_pos (mul_pos hη0 hh0)).le
  have hH1_le : H1 ≤ a + 1 := dir_logH_bound (by linarith) hh1
  have hH1_div_h : H1 / h ≤ 5 := by rw [div_le_iff₀ hh0]; linarith
  have hmain : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h ≤ 10 * E := by
    have hDt_nn : 0 ≤ Real.log ((l : ℝ) * (2 + |t|)) := by
      have : (3 : ℝ) ≤ l := by exact_mod_cast hl3
      exact Real.log_nonneg (by nlinarith [abs_nonneg t])
    rw [mul_div_assoc]
    have h1 := mul_le_mul hDt_le hH1_div_h (by positivity) (by linarith)
    linarith
  have hfull : -(dirFull χ η h t).re ≤ E := by
    have hf := dirFull_bound χ hη0 (by linarith) hh0 t
    have hexp_h : Real.exp h = Real.sqrt E := by
      dsimp [h]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hE_pos]; ring_nf
    rw [hexp_h, ← hH1_eq] at hf
    have h418 : 4 + 18 * H1 ≤ Real.sqrt E := by
      have hsq : (4 + 18 * H1) ^ 2 ≤ E :=
        (pow_le_pow_left₀ (by linarith) (by linarith : 4 + 18 * H1 ≤ 4 + 18 * (a + 1)) 2).trans hsq_E
      exact Real.le_sqrt_of_sq_le hsq
    calc -(dirFull χ η h t).re
        ≤ Real.sqrt E * (4 + 18 * H1) := hf
      _ ≤ Real.sqrt E * Real.sqrt E := mul_le_mul_of_nonneg_left h418 (Real.sqrt_nonneg _)
      _ = E := Real.mul_self_sqrt hE_pos.le
  have h1H1_h2 : (1 + H1) / h ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hh0)]; nlinarith
  have herr : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 10 * CGW * E := by
    have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 ≤ 10 * E := by linarith
    have := mul_le_mul_of_nonneg_left hbr hCGW.le
    linarith
  have hlog_bd : -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      (14 + 10 * CGW) * E := by
    change -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤ _ at hgw
    linarith
  have hne := SingleModulusHybrid.LFunction_lineS_ne_zero hGRH χ hη0 hη1 t
  have hpos : 0 < ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hne
  have hinv_le : ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ ≤
      Real.exp ((14 + 10 * CGW) * E) := by
    rw [norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    exact Real.exp_le_exp.mpr hlog_bd
  have hfac_le : 1 + 1 / (2 * η) ≤ Real.exp E := by
    have heq : 1 + 1 / (2 * η) = 1 + Real.exp a / 2 := by
      dsimp [η]; rw [Real.exp_neg]; field_simp
    rw [heq]; exact hfac_E
  calc ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
      ≤ (1 + 1 / (2 * η)) * ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ :=
        norm_Fg_le_factor_mul_inv flag χ hη0 t
    _ ≤ Real.exp E * Real.exp ((14 + 10 * CGW) * E) :=
        mul_le_mul hfac_le hinv_le (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((15 + 10 * CGW) * E) := by rw [← Real.exp_add]; congr 1; ring

theorem dirichlet_coarse_vertical_integral
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (l : ℕ) [NeZero l] (a x : ℝ),
      3 ≤ l → 0 < (ApAllModuli.primSet l).card → a0 ≤ a → 2 ≤ x →
      let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
      let δ : ℝ := 1 / (8 * z)
      (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
          ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (Real.exp (-a)) t)‖ ≤
        (90 + 12 * Real.log (8 * z)) * Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨C_blk, a0_blk, hC_blk, ha0_blk, hblk⟩ := dirichlet_coarse_single_block hGRH
  obtain ⟨C_pt, a0_pt, hC_pt, ha0_pt, hpt⟩ := dir_pointwise_small_D hGRH
  refine ⟨max C_blk C_pt, max (Real.log 4) (max a0_blk a0_pt), by positivity,
    le_trans ha0_blk ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  intro flag l _ a x hl3 hprim ha hx z δ
  have ha_log4 : Real.log 4 ≤ a := (le_max_left ..).trans ha
  have ha_blk : a0_blk ≤ a := ((le_max_left ..).trans (le_max_right ..)).trans ha
  have ha_pt : a0_pt ≤ a := ((le_max_right ..).trans (le_max_right ..)).trans ha
  set η : ℝ := Real.exp (-a)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have h1 : Real.exp (-a) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h1.trans_eq h2
  have hz_ge : 5 / 2 ≤ z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz_pos : 0 < z := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 10 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcard_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hprim
  have hint_χ : ∀ χ ∈ ApAllModuli.primSet l, Integrable (fun t : ℝ =>
      ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    intro χ _
    have hcs := ApAllModuli.contour_shift_exact hGRH flag χ (x := x) (by linarith) hη0 hη1
    have hz_pow_pos : 0 < z ^ (1 / 2 + η) := Real.rpow_pos_of_pos hz_pos _
    have h1 := hcs.1.norm.const_mul (z ^ (1 / 2 + η))⁻¹
    refine h1.congr (Eventually.of_forall fun t => ?_)
    have hzn : ‖(z : ℂ) ^ (SingleModulusHybrid.lineS η t)‖ = z ^ (1 / 2 + η) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp [SingleModulusHybrid.lineS]
    simp only [norm_mul, SingleModulusHybrid.lineS] at hzn ⊢
    rw [hzn, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz_pow_pos.ne', one_mul]
  let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
    ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  have hlhs_eq : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
        ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ =
      ∫ t : ℝ, ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ * g t := by
    rw [← integral_finsetSum _ hint_χ, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    rw [← Finset.mul_sum]
    ring
  rw [hlhs_eq]
  have hint_g : Integrable (fun t : ℝ => ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ * g t) := by
    have h1 := (integrable_finsetSum _ hint_χ).const_mul (1 / ((ApAllModuli.primSet l).card : ℝ))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    rw [← Finset.mul_sum]; ring
  have hg_nn : ∀ t, 0 ≤ g t := fun t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun χ _ => continuous_norm_Fg_lineS hGRH flag χ hη0 hη1)
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    have hterm : ∀ χ ∈ ApAllModuli.primSet l,
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
          ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ _ => by
      have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
      simpa [SingleModulusHybrid.lineS] using
        ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t) (by linarith) (Or.inr hne1)
    dsimp only [g]
    rw [Finset.sum_congr rfl hterm,
      primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)]
  set M : ℝ := Real.exp (max C_blk C_pt * MertensRH.E 1 a)
  have hM_nn : 0 ≤ M := (Real.exp_pos _).le
  have hE_pos : 0 < MertensRH.E 1 a := MertensRH.E_pos 1 a
  have hlow_g : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * M := by
    by_cases hE_le : MertensRH.E 1 a ≤ Real.log ((l : ℝ) * 20)
    · have hwin : ∀ u ∈ Icc (-10 : ℝ) ((-10 : ℝ) + 20), 2 + |u| ≤ 3 * (20 : ℝ) := fun u hu => by
        have : |u| ≤ 10 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have hb1 := hblk flag l (-10) 20 a hl3 (by norm_num) hwin hprim ha_blk hE_le
      have hI : Icc (-10 : ℝ) 10 = Icc (-10 : ℝ) ((-10 : ℝ) + 20) := by norm_num
      have hint_eq : ∫ t in Icc (-10 : ℝ) 10, g t =
          20 * ((1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) *
            ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) ((-10 : ℝ) + 20),
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
        rw [hI]
        dsimp only [g]
        rw [MeasureTheory.integral_const_mul,
          integral_finsetSum _ (fun χ _ => (continuous_norm_Fg_lineS hGRH flag χ hη0 hη1).integrableOn_Icc)]
        field_simp [hcard_pos.ne']
      rw [hint_eq]
      exact mul_le_mul_of_nonneg_left
        (hb1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) hE_pos.le)))
        (by norm_num)
    · have hlog_lt : Real.log ((l : ℝ) * 20) < MertensRH.E 1 a := lt_of_not_ge hE_le
      have hpt_g : ∀ t ∈ Icc (-10 : ℝ) 10, g t ≤ M := by
        intro t ht
        have habs : |t| ≤ 10 := abs_le.mpr ht
        have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
        have hDt : Real.log ((l : ℝ) * (2 + |t|)) ≤ MertensRH.E 1 a + 2 := by
          have h1 := Real.log_le_log (mul_pos hl_pos (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith : 2 + |t| ≤ 20) hl_pos.le)
          linarith
        dsimp only [g]
        have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
            ((ApAllModuli.primSet l).card : ℝ) * M := by
          calc ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              ≤ ∑ _χ ∈ ApAllModuli.primSet l, M := by
                refine Finset.sum_le_sum fun χ hχ => ?_
                have hpr : χ.IsPrimitive := by
                  unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ
                  classical exact (Finset.mem_filter.mp hχ).2
                exact (hpt flag l χ a t hl3 hpr ha_pt hDt).trans
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hE_pos.le))
            _ = ((ApAllModuli.primSet l).card : ℝ) * M := by simp
        calc (1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            ≤ (1 / ((ApAllModuli.primSet l).card : ℝ)) * (((ApAllModuli.primSet l).card : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = M := by field_simp [hcard_pos.ne']
      calc ∫ t in Icc (-10 : ℝ) 10, g t
          ≤ ∫ _t in Icc (-10 : ℝ) 10, M :=
            setIntegral_mono_on hg_cont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt_g
        _ = 20 * M := by simp [Measure.real, Real.volume_Icc]; norm_num
  have hdyad_g : ∀ m : ℕ, ∫ t in Icc (10 * (2 : ℝ) ^ m) (2 * (10 * (2 : ℝ) ^ m)), g t ≤
      (10 * (2 : ℝ) ^ m) * M := by
    intro m
    set T : ℝ := 10 * (2 : ℝ) ^ m
    have hT10 : 10 ≤ T := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp [T]; linarith
    have hT0 : 0 < T := by linarith
    have hwin : ∀ u ∈ Icc T (T + T), 2 + |u| ≤ 3 * T := fun u hu => by
      rw [abs_of_pos (lt_of_lt_of_le hT0 hu.1)]; linarith [hu.2]
    by_cases hE_le : MertensRH.E 1 a ≤ Real.log ((l : ℝ) * T)
    · have hb1 := hblk flag l T T a hl3 (by linarith) hwin hprim ha_blk hE_le
      have hI : Icc T (2 * T) = Icc T (T + T) := by ring_nf
      have hint_eq : ∫ t in Icc T (2 * T), g t =
          T * ((1 / (T * ((ApAllModuli.primSet l).card : ℝ))) *
            ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
        rw [hI]
        dsimp only [g]
        rw [MeasureTheory.integral_const_mul,
          integral_finsetSum _ (fun χ _ => (continuous_norm_Fg_lineS hGRH flag χ hη0 hη1).integrableOn_Icc)]
        field_simp [hT0.ne', hcard_pos.ne']
      rw [hint_eq]
      exact mul_le_mul_of_nonneg_left
        (hb1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) hE_pos.le)))
        hT0.le
    · have hlog_lt : Real.log ((l : ℝ) * T) < MertensRH.E 1 a := lt_of_not_ge hE_le
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have hpt_g : ∀ t ∈ Icc T (2 * T), g t ≤ M := by
        intro t ht
        have hDt : Real.log ((l : ℝ) * (2 + |t|)) ≤ MertensRH.E 1 a + 2 := by
          have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_pos (lt_of_lt_of_le hT0 ht.1)]; linarith [ht.2]
          have h1 := Real.log_le_log (mul_pos hl_pos (by positivity))
            (mul_le_mul_of_nonneg_left h2t hl_pos.le)
          rw [show (l : ℝ) * (3 * T) = ((l : ℝ) * T) * 3 by ring,
            Real.log_mul (mul_pos hl_pos hT0).ne' (by norm_num)] at h1
          have hlog3 : Real.log 3 ≤ 2 := by
            have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
            have := Real.log_le_log (by norm_num) h3e
            rwa [Real.log_exp] at this
          linarith
        dsimp only [g]
        have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
            ((ApAllModuli.primSet l).card : ℝ) * M := by
          calc ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              ≤ ∑ _χ ∈ ApAllModuli.primSet l, M := by
                refine Finset.sum_le_sum fun χ hχ => ?_
                have hpr : χ.IsPrimitive := by
                  unfold ApAllModuli.primSet SingleModulusHybrid.primSet at hχ
                  classical exact (Finset.mem_filter.mp hχ).2
                exact (hpt flag l χ a t hl3 hpr ha_pt hDt).trans
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hE_pos.le))
            _ = ((ApAllModuli.primSet l).card : ℝ) * M := by simp
        calc (1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            ≤ (1 / ((ApAllModuli.primSet l).card : ℝ)) * (((ApAllModuli.primSet l).card : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = M := by field_simp [hcard_pos.ne']
      calc ∫ t in Icc T (2 * T), g t
          ≤ ∫ _t in Icc T (2 * T), M :=
            setIntegral_mono_on hg_cont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt_g
        _ = T * M := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
            ring
  have hdyad_bound := dyadic_W2_vertical_bound hδ0 hδ1 (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + η)
    hM_nn hg_nn hg_even hg_cont hint_g hlow_g hdyad_g
  have h1δ : 1 / δ = 8 * z := by dsimp [δ]; field_simp
  rwa [h1δ] at hdyad_bound

end CoarseBounds


/-! ### Section 5: Sharp Vertical Integral for Large Conductors -/

namespace ApClosure

open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

theorem dirichlet_sharp_vertical_integral
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C D0 : ℝ), 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (flag : Bool) (l : ℕ) [NeZero l] (η x : ℝ),
        3 ≤ l → 0 < (ApAllModuli.primSet l).card → D0 ≤ Real.log ((l : ℝ) * 10) →
        1 / Real.log ((l : ℝ) * 10) ≤ η → η ≤ 1 / 4 → 2 ≤ x →
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let δ : ℝ := 1 / (8 * z)
        (1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
            ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
          (90 + 12 * Real.log (8 * z)) * (C * η ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_lo0, D0_lo0, hClo0, hDlo0, hlo0⟩ := SharpLow.sharp_moment_low hGRH false
  obtain ⟨C_lo1, D0_lo1, hClo1, hDlo1, hlo1⟩ := SharpLow.sharp_moment_low hGRH true
  obtain ⟨C_hi, D0_hi, hChi, hDhi, hhi⟩ :=
    Conjectures.NegMoments.SingleModulusHybridMoment hGRH 1 1 1
      zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one
  let C : ℝ := max C_hi (max C_lo0 C_lo1)
  let D0 : ℝ := max D0_hi (max D0_lo0 D0_lo1)
  refine ⟨C, D0, lt_of_lt_of_le hChi (le_max_left ..), hDhi.trans (le_max_left ..), ?_⟩
  intro flag l _ η x hl3 hprim hD10 hη_lo hη_hi hx z δ
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hD10_pos : 0 < Real.log ((l : ℝ) * 10) :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 100) (hDhi.trans (le_max_left ..))) hD10
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hD10_pos) hη_lo
  have hz_ge : 5 / 2 ≤ z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have hz_pos : 0 < z := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 10 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcard_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hprim
  have hint_χ : ∀ χ ∈ ApAllModuli.primSet l, Integrable (fun t : ℝ =>
      ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    intro χ _
    have hcs := ApAllModuli.contour_shift_exact hGRH flag χ (x := x) (by linarith) hη0 hη_hi
    have hz_pow_pos : 0 < z ^ (1 / 2 + η) := Real.rpow_pos_of_pos hz_pos _
    have h1 := hcs.1.norm.const_mul (z ^ (1 / 2 + η))⁻¹
    refine h1.congr (Eventually.of_forall fun t => ?_)
    have hzn : ‖(z : ℂ) ^ (SingleModulusHybrid.lineS η t)‖ = z ^ (1 / 2 + η) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp [SingleModulusHybrid.lineS]
    simp only [norm_mul, SingleModulusHybrid.lineS] at hzn ⊢
    rw [hzn, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz_pow_pos.ne', one_mul]
  let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
    ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  have hlhs_eq : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
        ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ =
      ∫ t : ℝ, ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ * g t := by
    rw [← integral_finsetSum _ hint_χ, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    rw [← Finset.mul_sum]; ring
  rw [hlhs_eq]
  have hint_g : Integrable (fun t : ℝ => ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ * g t) := by
    have h1 := (integrable_finsetSum _ hint_χ).const_mul (1 / ((ApAllModuli.primSet l).card : ℝ))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    rw [← Finset.mul_sum]; ring
  have hg_nn : ∀ t, 0 ≤ g t := fun t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun χ _ =>
      CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    have hterm : ∀ χ ∈ ApAllModuli.primSet l,
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
          ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ _ => by
      have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
      simpa [SingleModulusHybrid.lineS] using
        ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t) (by linarith) (Or.inr hne1)
    dsimp only [g]
    rw [Finset.sum_congr rfl hterm,
      CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)]
  set M : ℝ := C * η ^ (-(1 / 4 : ℝ))
  have hM_nn : 0 ≤ M := mul_nonneg (lt_of_lt_of_le hChi (le_max_left ..)).le (Real.rpow_nonneg hη0.le _)
  have hlow_g : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * M := by
    have hlog20 : Real.log ((l : ℝ) * 10) ≤ Real.log ((l : ℝ) * 20) :=
      Real.log_le_log (by positivity) (by linarith)
    have hη_lo20 : 1 / Real.log ((l : ℝ) * 20) ≤ η :=
      (one_div_le_one_div_of_le hD10_pos hlog20).trans hη_lo
    have hint_eq : ∫ t in Icc (-10 : ℝ) 10, g t =
        20 * ((1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10,
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
      dsimp only [g]
      rw [MeasureTheory.integral_const_mul,
        integral_finsetSum _ (fun χ _ =>
          (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc)]
      field_simp [hcard_pos.ne']
    rw [hint_eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    cases flag
    · have hD20 : D0_lo0 ≤ Real.log ((l : ℝ) * 20) :=
        (((le_max_left ..).trans (le_max_right ..)).trans hD10).trans hlog20
      have h1 := hlo0 l η hl3 hprim hD20 hη_lo20 hη_hi
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) (Real.rpow_nonneg hη0.le _))
    · have hD20 : D0_lo1 ≤ Real.log ((l : ℝ) * 20) :=
        (((le_max_right ..).trans (le_max_right ..)).trans hD10).trans hlog20
      have h1 := hlo1 l η hl3 hprim hD20 hη_lo20 hη_hi
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_max_right ..)) (Real.rpow_nonneg hη0.le _))
  have hdyad_g : ∀ m : ℕ, ∫ t in Icc (10 * (2 : ℝ) ^ m) (2 * (10 * (2 : ℝ) ^ m)), g t ≤
      (10 * (2 : ℝ) ^ m) * M := by
    intro m
    set T : ℝ := 10 * (2 : ℝ) ^ m
    have hT10 : 10 ≤ T := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp [T]; linarith
    have hT0 : 0 < T := by linarith
    have hlogT : Real.log ((l : ℝ) * 10) ≤ Real.log ((l : ℝ) * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hT10 hl_pos.le)
    have hDT : D0_hi ≤ Real.log ((l : ℝ) * T) :=
      ((le_max_left ..).trans hD10).trans hlogT
    have hη_loT : 1 / Real.log ((l : ℝ) * T) ≤ η :=
      (one_div_le_one_div_of_le hD10_pos hlogT).trans hη_lo
    have hsm : (1 / (T * ((ApAllModuli.primSet l).card : ℝ))) *
          (∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖(DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))⁻¹‖ ^ (1 : ℝ)) ≤
          C_hi * η ^ (-((1 : ℝ) ^ 2 / 4)) ∧
        (1 / (T * ((ApAllModuli.primSet l).card : ℝ))) *
          (∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)) /
              DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (1 : ℝ)) ≤
          C_hi * η ^ (-((1 : ℝ) ^ 2 / 4)) := by
      letI := Classical.propDecidable
      have hprims_eq : (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive) =
          ApAllModuli.primSet l := by
        ext χ; simp only [ApAllModuli.primSet, SingleModulusHybrid.primSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
      have hprims_pos : 0 < ((Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive)).card := by
        rwa [hprims_eq]
      have hsm0 := hhi l T T η hl3 hT10 (by linarith) le_rfl hprims_pos hDT (by linarith) hη_loT hη_hi
      rwa [hprims_eq] at hsm0
    have hpow : -((1 : ℝ) ^ 2 / 4) = -(1 / 4 : ℝ) := by norm_num
    rw [hpow] at hsm
    have hI : Icc T (2 * T) = Icc T (T + T) := by ring_nf
    have hint_eq : ∫ t in Icc T (2 * T), g t =
        T * ((1 / (T * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
      rw [hI]
      dsimp only [g]
      rw [MeasureTheory.integral_const_mul,
        integral_finsetSum _ (fun χ _ =>
          (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc)]
      field_simp [hT0.ne', hcard_pos.ne']
    rw [hint_eq]
    apply mul_le_mul_of_nonneg_left _ hT0.le
    cases flag
    · have h1 := hsm.1
      have hrew : (∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖) =
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖(DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I))⁻¹‖ ^ (1 : ℝ) := by
        refine Finset.sum_congr rfl fun χ _ => setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        simp [ApAllModuli.Fg, SingleModulusHybrid.lineS]
      rw [hrew]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hη0.le _))
    · have h2 := hsm.2
      have hrew : (∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖ApAllModuli.Fg true χ (SingleModulusHybrid.lineS η t)‖) =
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + T),
            ‖DirichletCharacter.LFunction (χ ^ 2) (2 * ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)) /
              DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (1 : ℝ) := by
        refine Finset.sum_congr rfl fun χ _ => setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        simp [ApAllModuli.Fg, SingleModulusHybrid.lineS]
      rw [hrew]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hη0.le _))
  have hdyad_bound := CoarseBounds.dyadic_W2_vertical_bound hδ0 hδ1
    (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + η) hM_nn hg_nn hg_even hg_cont hint_g hlow_g hdyad_g
  have h1δ : 1 / δ = 8 * z := by dsimp [δ]; field_simp
  rwa [h1δ] at hdyad_bound

/-! ### Section 6: Master Divisor-Vertical Reduction and All-Modulus Closure -/

private lemma primSet_one_eq : ApAllModuli.primSet 1 = {(1 : DirichletCharacter ℂ 1)} := by
  have hcard_r : ((ApAllModuli.primSet 1).card : ℝ) = 1 := by
    rw [ApAllModuli.primSet_card_eq_primCount le_rfl]
    unfold ApAllModuli.primCount
    norm_num
  have hcard : (ApAllModuli.primSet 1).card = 1 := by exact_mod_cast hcard_r
  obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp hcard
  have hχ1 : χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1]
    simp
  rw [hχ, hχ1]

private lemma primSet_two_card : (ApAllModuli.primSet 2).card = 0 := by
  have hcard_r : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
    rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]
    unfold ApAllModuli.primCount
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hd, Finset.sum_pair (by decide)]
    have hm2 : ArithmeticFunction.moebius 2 = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    norm_num [hm1, hm2, Nat.totient_prime Nat.prime_two]
  exact_mod_cast hcard_r

private lemma ap_sum_le_divisor_vertical
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {x : ℝ} (hx : 2 ≤ x) {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (η_l : ℕ → ℝ) (hη_l : ∀ l ∈ q.divisors, 0 < η_l l ∧ η_l l ≤ 1 / 4) :
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let δ : ℝ := 1 / (8 * z)
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n| ≤
      ∑ l ∈ q.divisors,
        if hl : 1 ≤ l then
          haveI : NeZero l := ⟨by omega⟩
          if 0 < (ApAllModuli.primSet l).card then
            (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l *
              ((z ^ (1 / 2 + η_l l) / (2 * Real.pi)) *
                ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
                    ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖))
          else 0
        else 0 := by
  intro z δ
  haveI : NeZero q := ⟨by omega⟩
  have hz_pos : 0 < z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z]; linarith
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have horth := ApAllModuli.char_orthogonality_ap hcop (ApAllModuli.arithCoeff flag) ⌊x⌋₊
  rw [ApAllModuli.sum_all_eq_sum_divisors_prim] at horth
  have habs_eq : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n| =
      ‖((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, horth, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hnorm_sum := norm_sum_le q.divisors fun l =>
    if h : l ∣ q then
      ∑ χ ∈ ApAllModuli.primSet l,
        star ((DirichletCharacter.changeLevel h χ) (a : ZMod q)) *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            (DirichletCharacter.changeLevel h χ) (n : ZMod q)
    else 0
  refine (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl_mem => ?_
  have hlq : l ∣ q := Nat.dvd_of_mem_divisors hl_mem
  have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos hlq (by omega)
  haveI : NeZero l := ⟨by omega⟩
  simp only [hlq, hl1, dite_true]
  by_cases hpr : 0 < (ApAllModuli.primSet l).card
  · simp only [hpr, ite_true]
    obtain ⟨hη0, hη1⟩ := hη_l l hl_mem
    have hcard_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hpr
    have hcard_eq : ((ApAllModuli.primSet l).card : ℝ) = ApAllModuli.primCount l :=
      ApAllModuli.primSet_card_eq_primCount hl1
    have hχ_bd : ∀ χ ∈ ApAllModuli.primSet l,
        ‖star ((DirichletCharacter.changeLevel hlq χ) (a : ZMod q)) *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
              (DirichletCharacter.changeLevel hlq χ) (n : ZMod q)‖ ≤
          ApAllModuli.Aql q l * (z ^ (1 / 2 + η_l l) / (2 * Real.pi)) *
            ∫ t : ℝ, ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖ := by
      intro χ _
      rw [norm_mul, norm_star]
      have hψ1 : ‖(DirichletCharacter.changeLevel hlq χ) (a : ZMod q)‖ ≤ 1 :=
        (DirichletCharacter.changeLevel hlq χ).norm_le_one _
      refine (mul_le_of_le_one_left (norm_nonneg _) hψ1).trans ?_
      have hcs := ApAllModuli.contour_shift_exact hGRH flag (DirichletCharacter.changeLevel hlq χ)
        (x := x) (by linarith) hη0 hη1
      have hcs_χ := ApAllModuli.contour_shift_exact hGRH flag χ (x := x) (by linarith) hη0 hη1
      rw [hcs.2, norm_mul, norm_div, norm_one]
      have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2pi]
      have hint_norm : ‖∫ t : ℝ,
          (z : ℂ) ^ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.W2 δ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.Fg flag (DirichletCharacter.changeLevel hlq χ)
              (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ, ‖(z : ℂ) ^ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.W2 δ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.Fg flag (DirichletCharacter.changeLevel hlq χ)
              (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
      have hint_χ_real : Integrable (fun t : ℝ =>
          ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖) := by
        have hz_pow_pos : 0 < z ^ (1 / 2 + η_l l) := Real.rpow_pos_of_pos hz_pos _
        have h1 := hcs_χ.1.norm.const_mul (z ^ (1 / 2 + η_l l))⁻¹
        refine h1.congr (Eventually.of_forall fun t => ?_)
        have hzn : ‖(z : ℂ) ^ (SingleModulusHybrid.lineS (η_l l) t)‖ = z ^ (1 / 2 + η_l l) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp [SingleModulusHybrid.lineS]
        simp only [norm_mul, SingleModulusHybrid.lineS] at hzn ⊢
        rw [hzn, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz_pow_pos.ne', one_mul]
      have hpt_le : ∀ t : ℝ,
          ‖(z : ℂ) ^ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.W2 δ (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ApAllModuli.Fg flag (DirichletCharacter.changeLevel hlq χ)
              (((1 / 2 + η_l l : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (z ^ (1 / 2 + η_l l) * ApAllModuli.Aql q l) *
            (‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖) := by
        intro t
        have hzn : ‖(z : ℂ) ^ (SingleModulusHybrid.lineS (η_l l) t)‖ = z ^ (1 / 2 + η_l l) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hz_pos]; simp [SingleModulusHybrid.lineS]
        have hre : 1 / 2 < (SingleModulusHybrid.lineS (η_l l) t).re := by
          simp [SingleModulusHybrid.lineS]; exact hη0
        have hne1 : SingleModulusHybrid.lineS (η_l l) t ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
        have hch := ApAllModuli.Fg_changeLevel_norm_le hlq flag χ hre (Or.inr hne1)
        simp only [norm_mul]
        change ‖(z : ℂ) ^ (SingleModulusHybrid.lineS (η_l l) t)‖ *
            ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
            ‖ApAllModuli.Fg flag (DirichletCharacter.changeLevel hlq χ)
              (SingleModulusHybrid.lineS (η_l l) t)‖ ≤ _
        rw [hzn]
        have h1 := mul_le_mul_of_nonneg_left hch
          (mul_nonneg (Real.rpow_nonneg hz_pos.le (1 / 2 + η_l l))
            (norm_nonneg (ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t))))
        linarith [show z ^ (1 / 2 + η_l l) * ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
            (ApAllModuli.Aql q l * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖) =
            (z ^ (1 / 2 + η_l l) * ApAllModuli.Aql q l) *
              (‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
                ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖) by ring]
      have hint_mono := integral_mono hcs.1.norm
        (hint_χ_real.const_mul (z ^ (1 / 2 + η_l l) * ApAllModuli.Aql q l)) hpt_le
      rw [MeasureTheory.integral_const_mul] at hint_mono
      have hcomb := mul_le_mul_of_nonneg_left (hint_norm.trans hint_mono)
        (by positivity : 0 ≤ 1 / (2 * Real.pi))
      refine hcomb.trans_eq ?_
      ring
    have hsum_le : ‖∑ χ ∈ ApAllModuli.primSet l,
          star ((DirichletCharacter.changeLevel hlq χ) (a : ZMod q)) *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
              (DirichletCharacter.changeLevel hlq χ) (n : ZMod q)‖ ≤
        ApAllModuli.Aql q l * (z ^ (1 / 2 + η_l l) / (2 * Real.pi)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
            ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖ := by
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum hχ_bd).trans_eq ?_)
      rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (Nat.totient q : ℝ))
    refine hmul.trans_eq ?_
    rw [← hcard_eq]
    field_simp [htot_pos.ne', hcard_pos.ne']
  · simp only [hpr, ite_false]
    have hempty : ApAllModuli.primSet l = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hempty]

private lemma log_200X_le_sqrt_div_log {X : ℝ} (hX : (10 : ℝ) ^ 16 ≤ X) :
    200 * X ≤ Real.exp (Real.sqrt X / Real.log X) := by
  have hX_pos : 0 < X := by linarith
  have hX_gt1 : 1 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  -- X^(1/8) ≥ 100 since (100)^8 = 10^16 ≤ X
  have h100_le : (100 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    have h1 : (100 : ℝ) ^ (8 : ℕ) ≤ X := by norm_num at hX ⊢; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hlogX_le : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hlog200 : Real.log 200 ≤ 200 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)]
  have hlog_prod : Real.log (200 * X) ≤ 10 * X ^ (1 / 8 : ℝ) := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    linarith
  have hsq_rpow : X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) = X ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  have hsq_rpow4 : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = Real.sqrt X := by
    rw [← Real.rpow_add hX_pos, Real.sqrt_eq_rpow]; norm_num
  have hX14_ge : (100 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have := mul_le_mul h100_le h100_le (by positivity) (by positivity)
    rw [hsq_rpow] at this
    linarith
  have hprod_le : Real.log (200 * X) * Real.log X ≤ Real.sqrt X := by
    have h1 := mul_le_mul hlog_prod hlogX_le hlogX_pos.le (by positivity)
    have h2 : 10 * X ^ (1 / 8 : ℝ) * (8 * X ^ (1 / 8 : ℝ)) = 80 * X ^ (1 / 4 : ℝ) := by
      linarith [hsq_rpow]
    rw [h2] at h1
    have h3 : 80 * X ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
    rw [hsq_rpow4] at h3
    exact h1.trans h3
  have hdiv_le : Real.log (200 * X) ≤ Real.sqrt X / Real.log X :=
    (le_div_iff₀ hlogX_pos).mpr hprod_le
  have hexp := Real.exp_le_exp.mpr hdiv_le
  rwa [Real.exp_log (by positivity)] at hexp

private lemma divisor_coarse_term_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C_c x0_c : ℝ), 0 < C_c ∧ Real.exp (10 ^ 16) ≤ x0_c ∧
      ∀ (flag : Bool) (x : ℝ), x0_c ≤ x →
        let X : ℝ := Real.log x
        let a_c : ℝ := Real.log (Real.sqrt X * Real.log X)
        let η_c : ℝ := Real.exp (-a_c)
        let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let δ : ℝ := 1 / (8 * z)
        0 < η_c ∧ η_c ≤ 1 / 4 ∧
        ∀ (l : ℕ) [NeZero l], 1 ≤ l → 0 < (ApAllModuli.primSet l).card →
          (z ^ (1 / 2 + η_c) / (2 * Real.pi)) *
            ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
                ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η_c t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖) ≤
            Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X) := by
  obtain ⟨C_z, a0_z, hCz, ha0_z, hz_bd⟩ := CoarseBounds.zeta_coarse_vertical_integral hGRH
  obtain ⟨C_d, a0_d, hCd, ha0_d, hd_bd⟩ := CoarseBounds.dirichlet_coarse_vertical_integral hGRH
  let a_req : ℝ := max (Real.log 4) (max a0_z a0_d)
  let X0 : ℝ := max ((10 : ℝ) ^ 16) (Real.exp (2 * a_req))
  let C_base : ℝ := max C_z C_d
  refine ⟨4 * C_base + 4, Real.exp X0, by positivity,
    Real.exp_le_exp.mpr (le_max_left ..), ?_⟩
  intro flag x hx X a_c η_c z δ
  have hX_ge_X0 : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hX16 : (10 : ℝ) ^ 16 ≤ X := (le_max_left ..).trans hX_ge_X0
  have hX_exp : Real.exp (2 * a_req) ≤ X := (le_max_right ..).trans hX_ge_X0
  have hX_pos : 0 < X := by linarith
  have hx_ge2 : 2 ≤ x := by
    have h2 : (2 : ℝ) ≤ Real.exp X0 := by
      have : (2 : ℝ) ≤ X0 := by linarith [le_max_left ((10 : ℝ) ^ 16) (Real.exp (2 * a_req))]
      linarith [Real.add_one_le_exp X0]
    exact h2.trans hx
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he1 : Real.exp 1 ≤ X := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hsqrtX_ge : Real.exp a_req ≤ Real.sqrt X := by
    rw [Real.le_sqrt (Real.exp_pos _).le hX_pos.le, ← Real.exp_nat_mul]
    simpa [show ((2 : ℕ) : ℝ) * a_req = 2 * a_req by norm_num] using hX_exp
  have ha_ge : a_req ≤ a_c := by
    have h1 : Real.exp a_req ≤ Real.sqrt X * Real.log X :=
      hsqrtX_ge.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hlogX_ge1)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have ha_log4 : Real.log 4 ≤ a_c := (le_max_left ..).trans ha_ge
  have ha_z : a0_z ≤ a_c := ((le_max_left ..).trans (le_max_right ..)).trans ha_ge
  have ha_d : a0_d ≤ a_c := ((le_max_right ..).trans (le_max_right ..)).trans ha_ge
  have hη0 : 0 < η_c := Real.exp_pos _
  have hη1 : η_c ≤ 1 / 4 := by
    have h1 : Real.exp (-a_c) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h1.trans_eq h2
  refine ⟨hη0, hη1, fun l _ hl1 hprim => ?_⟩
  -- Compute η_c = 1 / (√X * log X) and E 1 a_c ≤ 4 * √X / log X
  have hη_eq : η_c = 1 / (Real.sqrt X * Real.log X) := by
    dsimp [η_c, a_c]
    rw [Real.exp_neg, Real.exp_log (mul_pos (Real.sqrt_pos.mpr hX_pos) hlogX_pos), one_div]
  have ha_ge_half : Real.log X / 2 ≤ a_c := by
    dsimp [a_c]
    rw [Real.log_mul (Real.sqrt_pos.mpr hX_pos).ne' hlogX_pos.ne', Real.log_sqrt hX_pos.le]
    linarith [Real.log_nonneg hlogX_ge1]
  have ha_pos : 0 < a_c := by linarith
  have hE_le : MertensRH.E 1 a_c ≤ 4 * Real.sqrt X / Real.log X := by
    rw [MertensRH.E_eq_exp_div_rpow ha_pos, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.rpow_two, Real.exp_log (mul_pos (Real.sqrt_pos.mpr hX_pos) hlogX_pos)]
    have hsq : (Real.log X) ^ 2 / 4 ≤ a_c ^ 2 := by nlinarith
    have h1 := div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg X) hlogX_pos.le)
      (by positivity : 0 < (Real.log X) ^ 2 / 4) hsq
    refine h1.trans_eq ?_
    field_simp [hlogX_pos.ne']
  -- Bound z^(1/2 + η_c) / (2π) ≤ √x * exp(2 * √X / log X)
  have hz_pos : 0 < z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx_ge2)
    dsimp [z]; linarith
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp [z]; linarith
  have hlogz_le : Real.log z ≤ 2 * X := by
    have h1 := Real.log_le_log hz_pos hz_le_2x
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz_half : z ^ (1 / 2 : ℝ) / (2 * Real.pi) ≤ Real.sqrt x := by
    have h1 : z ^ (1 / 2 : ℝ) = Real.sqrt z := (Real.sqrt_eq_rpow z).symm
    have h2 : Real.sqrt z ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hz_le_2x
    have h3 : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
    have h4 : Real.sqrt 2 ≤ 2 * Real.pi := by
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith [Real.pi_gt_three]
    rw [h1, div_le_iff₀ (by positivity)]
    calc Real.sqrt z ≤ Real.sqrt 2 * Real.sqrt x := h2.trans_eq h3
      _ ≤ (2 * Real.pi) * Real.sqrt x := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt x * (2 * Real.pi) := mul_comm _ _
  have hz_eta : z ^ η_c ≤ Real.exp (2 * Real.sqrt X / Real.log X) := by
    rw [Real.rpow_def_of_pos hz_pos]
    apply Real.exp_le_exp.mpr
    rw [hη_eq]
    have h1 := mul_le_mul_of_nonneg_right hlogz_le (by positivity : 0 ≤ 1 / (Real.sqrt X * Real.log X))
    refine h1.trans_eq ?_
    have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    field_simp [(Real.sqrt_pos.mpr hX_pos).ne', hlogX_pos.ne']
    linarith [hsqX]
  -- Bound 90 + 12 * log(8z) ≤ 200 * X ≤ exp(√X / log X)
  have h90_nn : 0 ≤ 90 + 12 * Real.log (8 * z) := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx_ge2)
    have h8z1 : (1 : ℝ) ≤ 8 * z := by dsimp [z]; linarith
    linarith [Real.log_nonneg h8z1]
  have h90_le : 90 + 12 * Real.log (8 * z) ≤ Real.exp (Real.sqrt X / Real.log X) := by
    have h8z : 8 * z ≤ 16 * x := by linarith
    have hlog8z : Real.log (8 * z) ≤ Real.log 16 + X := by
      have h1 := Real.log_le_log (by positivity) h8z
      rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by linarith)] at h1
      exact h1
    have hlog16 : Real.log 16 ≤ 16 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlin : 90 + 12 * Real.log (8 * z) ≤ 200 * X := by linarith
    exact hlin.trans (log_200X_le_sqrt_div_log hX16)
  -- Bound vertical integral by (90 + 12 * log(8z)) * exp(C_base * E 1 a_c)
  have hvert : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
        ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η_c t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖ ≤
      (90 + 12 * Real.log (8 * z)) * Real.exp (C_base * MertensRH.E 1 a_c) := by
    by_cases hl1' : l = 1
    · subst hl1'
      rw [primSet_one_eq]
      simp only [Finset.card_singleton, Nat.cast_one, div_one, one_mul, Finset.sum_singleton]
      have h1 := hz_bd flag a_c x ha_z hx_ge2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (MertensRH.E_pos 1 a_c).le))
        h90_nn)
    · have hl2_ne : l ≠ 2 := fun h => by
        subst h; rw [primSet_two_card] at hprim; omega
      have hl3 : 3 ≤ l := by omega
      have h1 := hd_bd flag l a_c x hl3 hprim ha_d hx_ge2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (MertensRH.E_pos 1 a_c).le))
        h90_nn)
  have hE_exp : Real.exp (C_base * MertensRH.E 1 a_c) ≤
      Real.exp (4 * C_base * Real.sqrt X / Real.log X) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ C_base)
    refine h1.trans_eq ?_; ring
  have hcomb_rpow : z ^ (1 / 2 + η_c) / (2 * Real.pi) =
      (z ^ (1 / 2 : ℝ) / (2 * Real.pi)) * z ^ η_c := by
    rw [Real.rpow_add hz_pos]; ring
  rw [hcomb_rpow]
  calc (z ^ (1 / 2 : ℝ) / (2 * Real.pi)) * z ^ η_c *
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
            ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η_c t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖)
      ≤ (Real.sqrt x * Real.exp (2 * Real.sqrt X / Real.log X)) *
          (Real.exp (Real.sqrt X / Real.log X) * Real.exp (4 * C_base * Real.sqrt X / Real.log X)) := by
        apply mul_le_mul
        · exact mul_le_mul hz_half hz_eta (Real.rpow_nonneg hz_pos.le _) (Real.sqrt_nonneg _)
        · exact hvert.trans (mul_le_mul h90_le hE_exp (Real.exp_pos _).le (Real.exp_pos _).le)
        · exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun χ _ => integral_nonneg fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.sqrt x * Real.exp ((4 * C_base + 3) * Real.sqrt X / Real.log X) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ Real.sqrt x * Real.exp ((4 * C_base + 4) * Real.sqrt X / Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply Real.exp_le_exp.mpr
        have hpos : 0 ≤ Real.sqrt X / Real.log X := div_nonneg (Real.sqrt_nonneg _) hlogX_pos.le
        have : (4 * C_base + 3) * (Real.sqrt X / Real.log X) ≤
            (4 * C_base + 4) * (Real.sqrt X / Real.log X) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
        linarith [show (4 * C_base + 3) * Real.sqrt X / Real.log X =
            (4 * C_base + 3) * (Real.sqrt X / Real.log X) by ring,
          show (4 * C_base + 4) * Real.sqrt X / Real.log X =
            (4 * C_base + 4) * (Real.sqrt X / Real.log X) by ring]

private lemma sharp_large_divisor_term
    {C_s D0_s C x : ℝ} {q l : ℕ} [NeZero l]
    (hCs : 0 < C_s) (hD0_s : Real.exp 100 ≤ D0_s) (h8C : 8 ≤ C)
    (hx_ge2 : 2 ≤ x) (hX16 : (10 : ℝ) ^ 16 ≤ Real.log x)
    (hq0 : (0 : ℝ) < (q : ℝ)) (hq_le : (q : ℝ) ≤ Real.sqrt x)
    (hlogq_half : Real.log (2 * (q : ℝ)) / 2 ≤ Real.log (q : ℝ))
    (hlogq_ge : max (2 * D0_s) 16 ≤ Real.log (q : ℝ))
    (hl1 : 1 ≤ l) (hl_ge_sqrt : Real.sqrt (q : ℝ) ≤ (l : ℝ))
    (hprim : 0 < (ApAllModuli.primSet l).card)
    (flag : Bool)
    (hsharp : ∀ (flag : Bool) (l : ℕ) [NeZero l] (η x : ℝ),
      3 ≤ l → 0 < (ApAllModuli.primSet l).card → D0_s ≤ Real.log ((l : ℝ) * 10) →
      1 / Real.log ((l : ℝ) * 10) ≤ η → η ≤ 1 / 4 → 2 ≤ x →
      let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
      let δ : ℝ := 1 / (8 * z)
      (1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
          ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        (90 + 12 * Real.log (8 * z)) * (C_s * η ^ (-(1 / 4 : ℝ)))) :
    let X : ℝ := Real.log x
    let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let δ : ℝ := 1 / (8 * z)
    let η_s : ℝ := 2 / Real.log (q : ℝ)
    (z ^ (1 / 2 + η_s) / (2 * Real.pi)) *
      ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
          ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η_s t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_s t)‖) ≤
      200 * C_s * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
  intro X z δ η_s
  have hX_pos : 0 < X := by linarith
  have hlogq_ge16 : 16 ≤ Real.log (q : ℝ) := (le_max_right ..).trans hlogq_ge
  have hlogq_ge2D : 2 * D0_s ≤ Real.log (q : ℝ) := (le_max_left ..).trans hlogq_ge
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : Real.exp 0 ≤ (q : ℝ) := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hq0)
      simpa using this
    exact Real.log_pos (by linarith)
  have hηs0 : 0 < η_s := div_pos (by norm_num) hlogq_pos
  have hηs1 : η_s ≤ 1 / 4 := by
    dsimp [η_s]; rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith
  have hz_pos : 0 < z := by
    have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx_ge2)
    dsimp [z]; linarith
  have hz_le_2x : z ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp [z]; linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hlogl_ge : Real.log (q : ℝ) / 2 ≤ Real.log (l : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hq0) hl_ge_sqrt
    rwa [Real.log_sqrt hq0.le] at h1
  have hlog10_ge : Real.log (l : ℝ) ≤ Real.log ((l : ℝ) * 10) :=
    Real.log_le_log hl_pos (by linarith)
  have hD10_ge_half : Real.log (q : ℝ) / 2 ≤ Real.log ((l : ℝ) * 10) := hlogl_ge.trans hlog10_ge
  have hD10_ge_D0 : D0_s ≤ Real.log ((l : ℝ) * 10) := by linarith
  have hηs_lo : 1 / Real.log ((l : ℝ) * 10) ≤ η_s := by
    dsimp [η_s]; rw [div_le_div_iff₀ (by linarith) hlogq_pos]; linarith
  have hl3 : 3 ≤ l := by
    have hexp := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ Real.log (l : ℝ) by linarith)
    rw [Real.exp_log hl_pos] at hexp
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact_mod_cast (h3e.trans hexp)
  have hsh := hsharp flag l η_s x hl3 hprim hD10_ge_D0 hηs_lo hηs1 hx_ge2
  have hlogq_le_X : Real.log (q : ℝ) ≤ X := by
    have h1 := Real.log_le_log hq0 hq_le
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hz_half : z ^ (1 / 2 : ℝ) / (2 * Real.pi) ≤ Real.sqrt x := by
    have h1 : z ^ (1 / 2 : ℝ) = Real.sqrt z := (Real.sqrt_eq_rpow z).symm
    have h2 : Real.sqrt z ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hz_le_2x
    have h3 : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
    have h4 : Real.sqrt 2 ≤ 2 * Real.pi := by
      have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith [Real.pi_gt_three]
    rw [h1, div_le_iff₀ (by positivity)]
    calc Real.sqrt z ≤ Real.sqrt 2 * Real.sqrt x := h2.trans_eq h3
      _ ≤ (2 * Real.pi) * Real.sqrt x := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt x * (2 * Real.pi) := mul_comm _ _
  have hz_etas : z ^ η_s ≤ Real.exp (C * X / Real.log (2 * (q : ℝ))) := by
    rw [Real.rpow_def_of_pos hz_pos]
    apply Real.exp_le_exp.mpr
    have hlogz_le : Real.log z ≤ 2 * X := by
      have h1 := Real.log_le_log hz_pos hz_le_2x
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hinv_le : 2 / Real.log (q : ℝ) ≤ 4 / Real.log (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hlogq_pos hlog2q_pos]; linarith
    have h1 : Real.log z * η_s ≤ (2 * X) * (4 / Real.log (2 * (q : ℝ))) :=
      mul_le_mul hlogz_le hinv_le hηs0.le (by positivity)
    calc Real.log z * η_s
        ≤ 8 * X / Real.log (2 * (q : ℝ)) := h1.trans_eq (by ring)
      _ ≤ C * X / Real.log (2 * (q : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8C hX_pos.le) hlog2q_pos.le
  have h90_le : 90 + 12 * Real.log (8 * z) ≤ 200 * X := by
    have h8z : 8 * z ≤ 16 * x := by linarith
    have hlog8z : Real.log (8 * z) ≤ Real.log 16 + X := by
      have h1 := Real.log_le_log (by positivity) h8z
      rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by linarith)] at h1
      exact h1
    have hlog16 : Real.log 16 ≤ 16 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hηs_pow : η_s ^ (-(1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) := by
    have heq : η_s ^ (-(1 / 4 : ℝ)) = (Real.log (q : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      dsimp [η_s]
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hX_comb : (200 * X) * (C_s * X ^ (1 / 4 : ℝ)) = 200 * C_s * X ^ (5 / 4 : ℝ) := by
    have hX1 : X * X ^ (1 / 4 : ℝ) = X ^ (5 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (200 * X) * (C_s * X ^ (1 / 4 : ℝ))
        = 200 * C_s * (X * X ^ (1 / 4 : ℝ)) := by ring
      _ = 200 * C_s * X ^ (5 / 4 : ℝ) := by rw [hX1]
  have hcomb_rpow : z ^ (1 / 2 + η_s) / (2 * Real.pi) =
      (z ^ (1 / 2 : ℝ) / (2 * Real.pi)) * z ^ η_s := by
    rw [Real.rpow_add hz_pos]; ring
  rw [hcomb_rpow]
  calc (z ^ (1 / 2 : ℝ) / (2 * Real.pi)) * z ^ η_s *
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
            ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS η_s t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_s t)‖)
      ≤ (Real.sqrt x * Real.exp (C * X / Real.log (2 * (q : ℝ)))) *
          ((200 * X) * (C_s * X ^ (1 / 4 : ℝ))) := by
        apply mul_le_mul
        · exact mul_le_mul hz_half hz_etas (Real.rpow_nonneg hz_pos.le _) (Real.sqrt_nonneg _)
        · exact hsh.trans (mul_le_mul h90_le
            (mul_le_mul_of_nonneg_left hηs_pow hCs.le)
            (mul_nonneg hCs.le (Real.rpow_nonneg hηs0.le _)) (by positivity))
        · exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun χ _ => integral_nonneg fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = 200 * C_s * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
        rw [hX_comb]; ring

private lemma ap_flag_closure
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C K x0 : ℝ), 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ (flag : Bool) (x : ℝ), x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x →
        Nat.Coprime a q →
        let bound : ℝ := min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * Real.exp (C * Real.log x / Real.log (2 * (q : ℝ)))))
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n| ≤
          K * bound := by
  obtain ⟨C_c, x0_c, hCc, hx0_c, hcoarse⟩ := divisor_coarse_term_bound hGRH
  obtain ⟨C_s, D0_s, hCs, hD0_s, hsharp⟩ := dirichlet_sharp_vertical_integral hGRH
  obtain ⟨C_sm, hCsm, hsmall⟩ := ApAllModuli.euler_weight_small_l_le
  -- Threshold separating coarse-wins from sharp-wins:
  -- log(2q) > K_thr * √X * log X implies:
  --   log q ≥ (1/2) * log(2q) ≥ max(2 * D0_s, 16 * C_c * √X / log X, 16)
  let K_thr : ℝ := max (16 * C_c + 16) (4 * D0_s + 100)
  have hKthr_pos : 0 < K_thr := by dsimp [K_thr]; positivity
  let C : ℝ := max 8 (max C_c (C_c * K_thr))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  let K : ℝ := max 13 (C_sm + 13 * 200 * C_s)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  refine ⟨C, K, x0_c, hC_pos, hK_pos, (Real.exp_le_exp.mpr (by norm_num)).trans hx0_c, ?_⟩
  intro flag x hx q a hq hq_le hcop bound
  have hX16 : (10 : ℝ) ^ 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) (hx0_c.trans hx)
    rwa [Real.log_exp] at this
  set X : ℝ := Real.log x
  have hX_pos : 0 < X := by linarith
  have hx_ge2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 16) := by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 16)]
    exact h1.trans (hx0_c.trans hx)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he1 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Bound 1: Trivial counting bound
  have hbd_count : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ApAllModuli.arithCoeff flag n| ≤ K * (1 + x / (q : ℝ)) := by
    have h1 := ApAllModuli.ap_counting_bound (ApAllModuli.abs_arithCoeff_le_one flag)
      (x := x) (a := a) (by linarith) hq
    have hK1 : 1 ≤ K := le_trans (by norm_num) (le_max_left 13 _)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hK1)
  -- Bound 2: Coarse bound (using η_l _ = η_c)
  obtain ⟨hηc0, hηc1, hterm_c⟩ := hcoarse flag x hx
  set a_c : ℝ := Real.log (Real.sqrt X * Real.log X)
  set η_c : ℝ := Real.exp (-a_c)
  have hbd_coarse_Cc : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ApAllModuli.arithCoeff flag n| ≤
      13 * (Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X)) := by
    have hred := ap_sum_le_divisor_vertical hGRH flag hx_ge2 hq hcop (fun _ => η_c)
      (fun _ _ => ⟨hηc0, hηc1⟩)
    dsimp only at hred
    have hsum_le : (∑ l ∈ q.divisors,
        if hl : 1 ≤ l then
          haveI : NeZero l := ⟨by omega⟩
          if 0 < (ApAllModuli.primSet l).card then
            (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l *
              ((((⌊x⌋₊ : ℝ) + 1 / 2) ^ (1 / 2 + η_c) / (2 * Real.pi)) *
                ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
                    ‖ApAllModuli.W2 (1 / (8 * ((⌊x⌋₊ : ℝ) + 1 / 2))) (SingleModulusHybrid.lineS η_c t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η_c t)‖))
          else 0
        else 0) ≤
        (∑ l ∈ q.divisors, (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l) *
          (Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl_mem => ?_
      have hlq : l ∣ q := Nat.dvd_of_mem_divisors hl_mem
      have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos hlq (by omega)
      haveI : NeZero l := ⟨by omega⟩
      have hw_nn : 0 ≤ (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l :=
        mul_nonneg (div_nonneg (ApAllModuli.primCount_nonneg hl1) (Nat.cast_nonneg _))
          (ApAllModuli.Aql_pos q l).le
      simp only [hl1, dite_true]
      by_cases hpr : 0 < (ApAllModuli.primSet l).card
      · simp only [hpr, ite_true]
        exact mul_le_mul_of_nonneg_left (hterm_c l hl1 hpr) hw_nn
      · simp only [hpr, ite_false]
        exact mul_nonneg hw_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    have heul := ApAllModuli.euler_weight_l1_le hq
    exact hred.trans (hsum_le.trans (mul_le_mul_of_nonneg_right heul
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)))
  have hbd_coarse : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ApAllModuli.arithCoeff flag n| ≤
      K * (Real.sqrt x * Real.exp (C * Real.sqrt X / Real.log X)) := by
    have hCc_C : C_c ≤ C := (le_max_left ..).trans (le_max_right ..)
    have h13_K : 13 ≤ K := le_max_left ..
    have hexp_le : Real.exp (C_c * Real.sqrt X / Real.log X) ≤
        Real.exp (C * Real.sqrt X / Real.log X) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCc_C (Real.sqrt_nonneg _)) hlogX_pos.le
    exact hbd_coarse_Cc.trans (mul_le_mul h13_K
      (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hK_pos.le)
  -- Bound 3: Sharp bound
  have hbd_sharp : |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
      ApAllModuli.arithCoeff flag n| ≤
      K * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
    have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
    by_cases hq_small : Real.log (2 * (q : ℝ)) ≤ K_thr * Real.sqrt X * Real.log X
    · -- Regime A: log(2q) ≤ K_thr * √X * log X → Coarse bound directly implies Sharp bound!
      have hX_54 : 1 ≤ X ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hexp_cmp : C_c * Real.sqrt X / Real.log X ≤ C * X / Real.log (2 * (q : ℝ)) := by
        rw [div_le_div_iff₀ hlogX_pos hlog2q_pos]
        have h1 : C_c * Real.sqrt X * Real.log (2 * (q : ℝ)) ≤
            C_c * Real.sqrt X * (K_thr * Real.sqrt X * Real.log X) :=
          mul_le_mul_of_nonneg_left hq_small (mul_nonneg hCc.le (Real.sqrt_nonneg _))
        have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
        have h2 : C_c * Real.sqrt X * (K_thr * Real.sqrt X * Real.log X) =
            (C_c * K_thr) * X * Real.log X := by
          calc C_c * Real.sqrt X * (K_thr * Real.sqrt X * Real.log X)
              = (C_c * K_thr) * (Real.sqrt X * Real.sqrt X) * Real.log X := by ring
            _ = (C_c * K_thr) * X * Real.log X := by rw [hsqX]
        rw [h2] at h1
        have hCK : C_c * K_thr ≤ C := (le_max_right ..).trans (le_max_right ..)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCK hX_pos.le) hlogX_pos.le)
      have h13_K : 13 ≤ K := le_max_left ..
      calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n|
          ≤ 13 * (Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X)) := hbd_coarse_Cc
        _ ≤ K * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
            apply mul_le_mul h13_K _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hK_pos.le
            have h1 : Real.sqrt x ≤ Real.sqrt x * X ^ (5 / 4 : ℝ) :=
              le_mul_of_one_le_right (Real.sqrt_nonneg _) hX_54
            exact mul_le_mul h1 (Real.exp_le_exp.mpr hexp_cmp) (Real.exp_pos _).le
              (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hX_pos.le _))
    · -- Regime B: K_thr * √X * log X < log(2q) → Split l < √q (at η_c) and l ≥ √q (at η_s = 2 / log q)
      have hq_large : K_thr * Real.sqrt X * Real.log X < Real.log (2 * (q : ℝ)) := lt_of_not_ge hq_small
      have hsqrtX_ge1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
      have hlog2q_ge : K_thr ≤ Real.log (2 * (q : ℝ)) := by
        have h1 : K_thr ≤ K_thr * Real.sqrt X * Real.log X := by
          have := le_mul_of_one_le_right hKthr_pos.le hsqrtX_ge1
          exact this.trans (le_mul_of_one_le_right (mul_nonneg hKthr_pos.le (Real.sqrt_nonneg _)) hlogX_ge1)
        linarith
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogq_eq : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
        Real.log_mul (by norm_num) hq0.ne'
      have hlogq_ge_half : Real.log (2 * (q : ℝ)) / 2 ≤ Real.log (q : ℝ) := by
        have hK100 : 100 ≤ K_thr := le_trans (by linarith [Real.exp_pos 100]) (le_max_right ..)
        linarith
      have hlogq_pos : 0 < Real.log (q : ℝ) := by
        have hK100 : 100 ≤ K_thr := le_trans (by linarith [Real.exp_pos 100]) (le_max_right ..)
        linarith
      set η_s : ℝ := 2 / Real.log (q : ℝ)
      have hηs0 : 0 < η_s := div_pos (by norm_num) hlogq_pos
      have hηs1 : η_s ≤ 1 / 4 := by
        dsimp [η_s]
        rw [div_le_div_iff₀ hlogq_pos (by norm_num)]
        have hK100 : 100 ≤ K_thr := le_trans (by linarith [Real.exp_pos 100]) (le_max_right ..)
        linarith
      let η_l : ℕ → ℝ := fun l => if (l : ℝ) < Real.sqrt (q : ℝ) then η_c else η_s
      have hηl_ok : ∀ l ∈ q.divisors, 0 < η_l l ∧ η_l l ≤ 1 / 4 := fun l _ => by
        dsimp [η_l]; split_ifs
        · exact ⟨hηc0, hηc1⟩
        · exact ⟨hηs0, hηs1⟩
      have hred := ap_sum_le_divisor_vertical hGRH flag hx_ge2 hq hcop η_l hηl_ok
      dsimp only at hred
      set z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
      set δ : ℝ := 1 / (8 * z)
      have hz_pos : 0 < z := by
        have hfl : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx_ge2)
        dsimp [z]; linarith
      have hz_le_2x : z ≤ 2 * x := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        dsimp [z]; linarith
      -- Split q.divisors into l < √q and l ≥ √q
      let term : ℕ → ℝ := fun l =>
        if hl : 1 ≤ l then
          haveI : NeZero l := ⟨by omega⟩
          if 0 < (ApAllModuli.primSet l).card then
            (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l *
              ((z ^ (1 / 2 + η_l l) / (2 * Real.pi)) *
                ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ,
                    ‖ApAllModuli.W2 δ (SingleModulusHybrid.lineS (η_l l) t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS (η_l l) t)‖))
          else 0
        else 0
      have hsplit : ∑ l ∈ q.divisors, term l =
          (∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)), term l) +
          (∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)), term l) :=
        (Finset.sum_filter_add_sum_filter_not q.divisors (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)) term).symm
      -- Part B1: l < √q (uses η_c and euler_weight_small_l_le)
      have hpart_sm : ∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)), term l ≤
          C_sm * Real.sqrt x := by
        have h1 : ∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)), term l ≤
            (∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)),
              (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l) *
              (Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl_mem => ?_
          have hl_div := (Finset.mem_filter.mp hl_mem).1
          have hl_lt : (l : ℝ) < Real.sqrt (q : ℝ) := (Finset.mem_filter.mp hl_mem).2
          have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl_div) (by omega)
          haveI : NeZero l := ⟨by omega⟩
          have hw_nn : 0 ≤ (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l :=
            mul_nonneg (div_nonneg (ApAllModuli.primCount_nonneg hl1) (Nat.cast_nonneg _))
              (ApAllModuli.Aql_pos q l).le
          dsimp only [term]
          simp only [hl1, dite_true]
          by_cases hpr : 0 < (ApAllModuli.primSet l).card
          · simp only [hpr, ite_true]
            have hηeq : η_l l = η_c := by simp only [η_l, hl_lt, ite_true]
            rw [hηeq]
            exact mul_le_mul_of_nonneg_left (hterm_c l hl1 hpr) hw_nn
          · simp only [hpr, ite_false]
            exact mul_nonneg hw_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        have hsm := hsmall q hq
        have hq_exp : (q : ℝ) ^ (-(1 / 8 : ℝ)) * Real.exp (C_c * Real.sqrt X / Real.log X) ≤ 1 := by
          rw [Real.rpow_def_of_pos hq0, ← Real.exp_add]
          apply Real.exp_le_one_iff.mpr
          have hK_Cc : 16 * C_c ≤ K_thr := le_trans (by linarith) (le_max_left ..)
          have h16 : 16 * C_c * Real.sqrt X * Real.log X ≤ Real.log (2 * (q : ℝ)) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_Cc (Real.sqrt_nonneg X)) hlogX_pos.le
            linarith
          have hdiv_le_mul : Real.sqrt X / Real.log X ≤ Real.sqrt X * Real.log X := by
            rw [div_le_iff₀ hlogX_pos]
            have : 1 ≤ Real.log X * Real.log X := by nlinarith
            nlinarith [Real.sqrt_nonneg X]
          have h8 : 8 * C_c * (Real.sqrt X / Real.log X) ≤ Real.log (q : ℝ) := by
            have := mul_le_mul_of_nonneg_left hdiv_le_mul (by positivity : 0 ≤ 16 * C_c)
            linarith
          have : C_c * Real.sqrt X / Real.log X = C_c * (Real.sqrt X / Real.log X) := by ring
          linarith
        calc ∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)), term l
            ≤ (C_sm * (q : ℝ) ^ (-(1 / 8 : ℝ))) *
                (Real.sqrt x * Real.exp (C_c * Real.sqrt X / Real.log X)) :=
              h1.trans (mul_le_mul_of_nonneg_right hsm
                (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
          _ = C_sm * Real.sqrt x *
                ((q : ℝ) ^ (-(1 / 8 : ℝ)) * Real.exp (C_c * Real.sqrt X / Real.log X)) := by ring
          _ ≤ C_sm * Real.sqrt x * 1 :=
              mul_le_mul_of_nonneg_left hq_exp (mul_nonneg hCsm.le (Real.sqrt_nonneg _))
          _ = C_sm * Real.sqrt x := mul_one _
      -- Part B2: l ≥ √q (uses η_s = 2 / log q and sharp_large_divisor_term)
      have hpart_lg : ∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)), term l ≤
          (13 * 200 * C_s) * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
        have hlogq_ge_max : max (2 * D0_s) 16 ≤ Real.log (q : ℝ) := by
          have hK4D : 4 * D0_s + 100 ≤ K_thr := le_max_right ..
          exact max_le (by linarith) (by linarith [Real.exp_pos 100])
        have h1 : ∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)), term l ≤
            (∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)),
              (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l) *
              (200 * C_s * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl_mem => ?_
          have hl_div := (Finset.mem_filter.mp hl_mem).1
          have hl_not_lt : ¬ (l : ℝ) < Real.sqrt (q : ℝ) := (Finset.mem_filter.mp hl_mem).2
          have hl_ge_sqrt : Real.sqrt (q : ℝ) ≤ (l : ℝ) := le_of_not_gt hl_not_lt
          have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl_div) (by omega)
          have : NeZero l := ⟨by omega⟩
          have hw_nn : 0 ≤ (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l :=
            mul_nonneg (div_nonneg (ApAllModuli.primCount_nonneg hl1) (Nat.cast_nonneg _))
              (ApAllModuli.Aql_pos q l).le
          dsimp only [term]
          simp only [hl1, dite_true]
          by_cases hpr : 0 < (ApAllModuli.primSet l).card
          · simp only [hpr, ite_true]
            have hηeq : η_l l = η_s := by simp only [η_l, hl_not_lt, ite_false]
            rw [hηeq]
            exact mul_le_mul_of_nonneg_left
              (sharp_large_divisor_term hCs hD0_s (le_max_left ..) hx_ge2 hX16 hq0 hq_le
                hlogq_ge_half hlogq_ge_max hl1 hl_ge_sqrt hpr flag hsharp)
              hw_nn
          · simp only [hpr, ite_false]
            exact mul_nonneg hw_nn (by positivity)
        have hsub_wt : ∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)),
              (ApAllModuli.primCount l / (Nat.totient q : ℝ)) * ApAllModuli.Aql q l ≤ 13 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl_mem _ => ?_).trans
            (ApAllModuli.euler_weight_l1_le hq)
          have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl_mem) (by omega)
          exact mul_nonneg (div_nonneg (ApAllModuli.primCount_nonneg hl1) (Nat.cast_nonneg _))
            (ApAllModuli.Aql_pos q l).le
        exact h1.trans ((mul_le_mul_of_nonneg_right hsub_wt (by positivity)).trans_eq (by ring))
      -- Combine B1 and B2: C_sm * √x + 13 * 200 * C_s * B_sharp ≤ K * B_sharp
      have hX_54 : 1 ≤ X ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hexp_ge1 : 1 ≤ Real.exp (C * X / Real.log (2 * (q : ℝ))) :=
        Real.one_le_exp (div_nonneg (mul_nonneg hC_pos.le hX_pos.le) hlog2q_pos.le)
      have hsqrt_le : Real.sqrt x ≤
          Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))) := by
        have h1 : Real.sqrt x ≤ Real.sqrt x * X ^ (5 / 4 : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hX_54
        exact h1.trans (le_mul_of_one_le_right
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hX_pos.le _)) hexp_ge1)
      have hB1 : C_sm * Real.sqrt x ≤
          C_sm * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hCsm.le
      have hsum_K : C_sm + 13 * 200 * C_s ≤ K := le_max_right ..
      calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), ApAllModuli.arithCoeff flag n|
          ≤ ∑ l ∈ q.divisors, term l := hred
        _ = (∑ l ∈ q.divisors.filter (fun l : ℕ => (l : ℝ) < Real.sqrt (q : ℝ)), term l) +
            (∑ l ∈ q.divisors.filter (fun l : ℕ => ¬ (l : ℝ) < Real.sqrt (q : ℝ)), term l) := hsplit
        _ ≤ C_sm * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) +
            (13 * 200 * C_s) * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by
            exact add_le_add (hpart_sm.trans hB1) hpart_lg
        _ = (C_sm + 13 * 200 * C_s) *
              (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) := by ring
        _ ≤ K * (Real.sqrt x * X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right hsum_K (by positivity)
  -- Combine all 3 bounds into K * min(...)
  dsimp only [bound]
  rw [mul_min_of_nonneg _ _ hK_pos.le, mul_min_of_nonneg _ _ hK_pos.le]
  exact le_min hbd_count (le_min hbd_coarse hbd_sharp)

end ApClosure

theorem Conjectures.NegMoments.ApAllModuliGrhClosure : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q → let bound : ℝ := min (1 + x / (q : ℝ)) (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))))); |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.moebius n : ℝ)| ≤ K * bound ∧ |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.liouville n : ℝ)| ≤ K * bound) := by
  intro hGRH
  obtain ⟨C, K, x0, hC, hK, hx0, hbd⟩ := ApClosure.ap_flag_closure hGRH
  refine ⟨C, K, x0, hC, hK, hx0, fun x hx q a hq hqle hcop => ?_⟩
  exact ⟨by simpa [ApAllModuli.arithCoeff] using hbd false x hx q a hq hqle hcop,
    by simpa [ApAllModuli.arithCoeff] using hbd true x hx q a hq hqle hcop⟩
