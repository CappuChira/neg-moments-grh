import Mathlib

namespace Conjectures.NegMoments.TruncatedPerronMobiusR_aux

open MeasureTheory Filter Topology
open scoped BigOperators

private noncomputable def μr (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p) * Ring.choose r (n.factorization p)

private lemma divisors_mul_eq_image {a b : ℕ} (hab : Nat.Coprime a b) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
  ext n
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · intro hn
    have hndvd : n ∣ a * b := Nat.dvd_of_mem_divisors hn
    have hab0 : a * b ≠ 0 := (Nat.mem_divisors.mp hn).2
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    refine ⟨Nat.gcd n a, Nat.gcd n b, ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n a, ha0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n b, hb0⟩
    · apply Nat.dvd_antisymm
      · have hcop_g : Nat.Coprime (Nat.gcd n a) (Nat.gcd n b) :=
          (hab.coprime_dvd_left (Nat.gcd_dvd_right n a)).coprime_dvd_right (Nat.gcd_dvd_right n b)
        exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left n a) (Nat.gcd_dvd_left n b)
      · set g := Nat.gcd n a
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero ha0)
        have hgn : g ∣ n := Nat.gcd_dvd_left n a
        have hga : g ∣ a := Nat.gcd_dvd_right n a
        have hcop_div : Nat.Coprime (n / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hdvd_prod : n / g ∣ (a / g) * b := by
          rcases hndvd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          calc
            g * ((a / g) * b) = (g * (a / g)) * b := by ring
            _ = a * b := by rw [Nat.mul_div_cancel' hga]
            _ = n * k := hk
            _ = g * (n / g) * k := by rw [Nat.mul_div_cancel' hgn]
            _ = g * (n / g * k) := by ring
        have hng_dvd_b : n / g ∣ b := hcop_div.dvd_of_dvd_mul_left hdvd_prod
        have hng_dvd_gb : n / g ∣ Nat.gcd n b :=
          Nat.dvd_gcd (Nat.div_dvd_of_dvd hgn) hng_dvd_b
        have hmul := mul_dvd_mul_left g hng_dvd_gb
        rwa [Nat.mul_div_cancel' hgn] at hmul
  · rintro ⟨d1, d2, ⟨hd1, hd2⟩, rfl⟩
    have ha0 : a ≠ 0 := (Nat.mem_divisors.mp hd1).2
    have hb0 : b ≠ 0 := (Nat.mem_divisors.mp hd2).2
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),
        mul_ne_zero ha0 hb0⟩

private lemma injOn_mul_divisors {a b : ℕ} (hab : Nat.Coprime a b) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  simp only [Finset.mem_coe, Finset.mem_product] at hx hy
  have hx1 : x.1 ∣ a := Nat.dvd_of_mem_divisors hx.1
  have hx2 : x.2 ∣ b := Nat.dvd_of_mem_divisors hx.2
  have hy1 : y.1 ∣ a := Nat.dvd_of_mem_divisors hy.1
  have hy2 : y.2 ∣ b := Nat.dvd_of_mem_divisors hy.2
  have h1 : x.1 = y.1 := by
    apply Nat.dvd_antisymm
    · have hdx : x.1 ∣ y.1 * y.2 := hxy ▸ dvd_mul_right x.1 x.2
      exact ((hab.coprime_dvd_left hx1).coprime_dvd_right hy2).dvd_of_dvd_mul_right hdx
    · have hdy : y.1 ∣ x.1 * x.2 := hxy.symm ▸ dvd_mul_right y.1 y.2
      exact ((hab.coprime_dvd_left hy1).coprime_dvd_right hx2).dvd_of_dvd_mul_right hdy
  have h2 : x.2 = y.2 := by
    have hx1_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx.1
    rw [h1] at hxy
    exact Nat.eq_of_mul_eq_mul_left (h1 ▸ hx1_pos) hxy
  exact Prod.ext h1 h2

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hpt : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hgt) hpt (le_trans hfa hga)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt,
      Real.mul_rpow (hf x (Finset.mem_insert_self x t))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_primeFactors_pow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  have h1 := Nat.factorization_prod_pow_eq_self (f := n.factorization) (fun p hp =>
    Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
  have hne : (n.factorization.prod fun p k => p ^ k) ≠ 0 := by
    rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have heq : (n.factorization.prod fun p k => p ^ k) = n :=
    Nat.eq_of_factorization_eq hne hn (fun p => congrArg (fun f => f p) h1)
  simpa [Finsupp.prod, Nat.support_factorization] using heq

private lemma descPochhammer_smeval_eq_prod (r : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ j ∈ Finset.range k, (r - (j : ℝ)) := by
  induction k with
  | zero => simp [descPochhammer]
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    congr 1
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma factorial_eq_prod_succ (k : ℕ) :
    (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma prod_add_eq_factorial_choose {M : ℕ} (hM1 : 1 ≤ M) (k : ℕ) :
    ∏ j ∈ Finset.range k, (M + j) = k.factorial * Nat.choose (M + k - 1) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hch := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ M + m by omega)
    have hch2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ M + m - 1 by omega)
    have hsub1 : M + (m + 1) - 1 = M + m := by omega
    have hsub2 : M + m - (m + 1) = M - 1 := by omega
    have hsub3 : M + m - 1 - m = M - 1 := by omega
    rw [hsub1]
    have hfac_sub : (M + m).factorial = (M + m) * (M + m - 1).factorial := by
      have : M + m = (M + m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hpos_m1 : 0 < (M - 1).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos_m1
    calc
      m.factorial * Nat.choose (M + m - 1) m * (M + m) * (M - 1).factorial
          = (M + m) * (Nat.choose (M + m - 1) m * m.factorial * (M + m - 1 - m).factorial) := by
            rw [hsub3]; ring
      _ = (M + m) * (M + m - 1).factorial := by rw [hch2]
      _ = (M + m).factorial := hfac_sub.symm
      _ = Nat.choose (M + m) (m + 1) * (m + 1).factorial * (M + m - (m + 1)).factorial := hch.symm
      _ = (m + 1).factorial * Nat.choose (M + m) (m + 1) * (M - 1).factorial := by
            rw [hsub2]; ring

private lemma abs_ring_choose_eq_prod (r : ℝ) (k : ℕ) :
    |Ring.choose r k| = ∏ j ∈ Finset.range k, |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r k
  rw [descPochhammer_smeval_eq_prod, nsmul_eq_mul] at h1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have habs := congrArg abs h1
  rw [abs_mul, abs_of_pos hfac_pos, Finset.abs_prod] at habs
  rw [Finset.prod_div_distrib, ← factorial_eq_prod_succ k]
  exact eq_div_of_mul_eq hfac_pos.ne' (by linarith)

private lemma abs_ring_choose_le_nat_choose {r : ℝ} (hr : 0 < r) (k : ℕ) :
    |Ring.choose r k| ≤ (Nat.choose (Nat.ceil r + k - 1) k : ℝ) := by
  set M : ℕ := Nat.ceil r
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil r
    rw [show Nat.ceil r = M from rfl, h0, Nat.cast_zero] at this
    linarith)
  have hrM : r ≤ (M : ℝ) := Nat.le_ceil r
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r k
  rw [descPochhammer_smeval_eq_prod, nsmul_eq_mul] at h1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod_le :
      ∏ j ∈ Finset.range k, |r - (j : ℝ)| ≤ ∏ j ∈ Finset.range k, ((M + j : ℕ) : ℝ) := by
    apply prod_le_prod_nonneg
    · intro j _; exact abs_nonneg _
    · intro j _
      rw [abs_le]
      push_cast
      constructor <;> linarith
  have hcast_prod :
      (∏ j ∈ Finset.range k, ((M + j : ℕ) : ℝ)) =
        (k.factorial : ℝ) * (Nat.choose (M + k - 1) k : ℝ) := by
    rw [← Nat.cast_prod, prod_add_eq_factorial_choose hM1 k, Nat.cast_mul]
  have habs := congrArg abs h1
  rw [abs_mul, abs_of_pos hfac_pos, Finset.abs_prod] at habs
  have hle : (k.factorial : ℝ) * |Ring.choose r k| ≤ (k.factorial : ℝ) * (Nat.choose (M + k - 1) k : ℝ) := by
    rw [← habs, ← hcast_prod]
    exact hprod_le
  exact le_of_mul_le_mul_left hle hfac_pos

private def dM : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | M + 1, n => ∑ k ∈ n.divisors, dM M k

private lemma dM_one (M : ℕ) : dM M 1 = 1 := by
  induction M with
  | zero => simp [dM]
  | succ m ih => simp [dM, ih]

private lemma dM_mul_of_coprime (M : ℕ) :
    ∀ {a b : ℕ}, Nat.Coprime a b → dM M (a * b) = dM M a * dM M b := by
  induction M with
  | zero =>
    intro a b _
    simp only [dM]
    split_ifs with h1 h2 h3
    all_goals simp_all [mul_eq_one]
  | succ m ih =>
    intro a b hab
    simp only [dM]
    rw [Finset.sum_mul_sum, divisors_mul_eq_image hab, Finset.sum_image (injOn_mul_divisors hab),
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d1 hd1
    apply Finset.sum_congr rfl
    intro d2 hd2
    exact ih ((hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd2))

private lemma sum_range_choose_hockey (m k : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (m + j - 1) j = Nat.choose (m + k) k := by
  induction k with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (l + 1) - 1 = m + l := by omega
    have h2 : m + (l + 1) = (m + l) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private lemma dM_prime_pow :
    ∀ (M : ℕ), 1 ≤ M → ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, dM M (p ^ k) = Nat.choose (M + k - 1) k := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ m ih =>
    intro _ p hp k
    by_cases hm0 : m = 0
    · subst hm0
      simp only [dM]
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ j ∈ Finset.range (k + 1), (if p ^ j = 1 then 1 else 0) = if j = 0 then 1 else 0 := by
        intro j _
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, hp.ne_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Nat.choose_self]
    · have hm1 : 1 ≤ m := by omega
      simp only [dM]
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ j ∈ Finset.range (k + 1), dM m (p ^ j) = Nat.choose (m + j - 1) j :=
        fun j _ => ih hm1 hp j
      rw [Finset.sum_congr rfl hterm, sum_range_choose_hockey m k hm1]
      have hsub : m + 1 + k - 1 = m + k := by omega
      rw [hsub]

private lemma abs_mu_le_dM {r : ℝ} (hr : 0 < r) :
    ∀ n : ℕ, 1 ≤ n → |μr r n| ≤ (dM (Nat.ceil r) n : ℝ) := by
  set M : ℕ := Nat.ceil r
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil r
    rw [show Nat.ceil r = M from rfl, h0, Nat.cast_zero] at this
    linarith)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp [μr, dM_one]
    · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      set e := n.factorization p
      have he : 1 ≤ e :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e
      have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h
        push Not at h
        interval_cases m
        omega
      have hcop : Nat.Coprime (p ^ e) m := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [pow_succ, ← hnm]
          exact mul_dvd_mul_left (p ^ e) hd
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpe1
        omega
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hmu_split : μr r n = μr r (p ^ e) * μr r m := by
        unfold μr
        have hn0 : n ≠ 0 := by omega
        have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
        have hm0 : m ≠ 0 := by omega
        simp only [hn0, hpe0, hm0, ↓reduceIte]
        have hpf : n.primeFactors = insert p m.primeFactors := by
          rw [← hnm, Nat.primeFactors_mul hpe0 hm0, Nat.primeFactors_prime_pow (by omega) hp]
          ext x; simp
        have hp_not_m : p ∉ m.primeFactors := by
          intro hpm
          have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
          have hcop_pm : Nat.Coprime p m :=
            Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hcop
          exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd)
        rw [hpf, Finset.prod_insert hp_not_m, Nat.primeFactors_prime_pow (by omega) hp,
          Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
        congr 1
        apply Finset.prod_congr rfl
        intro l hl
        have hlp : l ≠ p := fun h => hp_not_m (h ▸ hl)
        have hfac : m.factorization l = n.factorization l := by
          rw [← hnm, Nat.factorization_mul hpe0 hm0, Finsupp.add_apply, hp.factorization_pow]
          simp [hlp.symm]
        rw [hfac]
      have hpe_bound : |μr r (p ^ e)| ≤ (dM M (p ^ e) : ℝ) := by
        unfold μr
        have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
        rw [ite_eq_right (fun h => (hpe0 h).elim), Nat.primeFactors_prime_pow (by omega) hp,
          Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, dM_prime_pow M hM1 hp e]
        exact abs_ring_choose_le_nat_choose hr e
      rw [hmu_split, abs_mul, ← hnm, dM_mul_of_coprime M hcop, Nat.cast_mul]
      exact mul_le_mul hpe_bound (ih m hm_lt hm_pos) (abs_nonneg _) (Nat.cast_nonneg _)

private lemma sum_dM_rpow_le (M : ℕ) {c : ℝ} (_hc : 1 < c) :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (dM M n : ℝ) * (n : ℝ) ^ (-c) ≤
      (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-c)) ^ M := by
  induction M with
  | zero =>
    intro N
    simp only [pow_zero]
    by_cases hN : 1 ≤ N
    · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      have hterm : ∀ n ∈ Finset.Icc 1 N, (dM 0 n : ℝ) * (n : ℝ) ^ (-c) = if n = 1 then 1 else 0 := by
        intro n _
        by_cases hn1 : n = 1
        · subst hn1; simp [dM]
        · simp [dM, hn1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [h1mem]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      norm_num
  | succ m ih =>
    intro N
    have hsplit :
        ∑ n ∈ Finset.Icc 1 N, (dM (m + 1) n : ℝ) * (n : ℝ) ^ (-c) ≤
          (∑ k ∈ Finset.Icc 1 N, (dM m k : ℝ) * (k : ℝ) ^ (-c)) *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c)) := by
      let S1 : Finset (ℕ × ℕ) :=
        (Finset.Icc 1 N).biUnion (fun n => n.divisors.image (fun k => (k, n / k)))
      have hS1_eq :
          ∑ n ∈ Finset.Icc 1 N, (dM (m + 1) n : ℝ) * (n : ℝ) ^ (-c) =
            ∑ x ∈ S1, (dM m x.1 : ℝ) * (x.1 : ℝ) ^ (-c) * (x.2 : ℝ) ^ (-c) := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          simp only [dM, Nat.cast_sum, Finset.sum_mul]
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors hk
            have hn_eq : n = k * (n / k) := (Nat.mul_div_cancel' hk_dvd).symm
            have hpow : (n : ℝ) ^ (-c) = (k : ℝ) ^ (-c) * ((n / k : ℕ) : ℝ) ^ (-c) := by
              conv_lhs => rw [hn_eq, Nat.cast_mul]
              exact Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg _)
            rw [hpow]; ring
          · intro k1 _ k2 _ heq
            exact congrArg Prod.fst heq
        · intro n1 _ n2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨k2, hk2, heq⟩
          have hf : k2 = k1 := congrArg Prod.fst heq
          have hs : n2 / k2 = n1 / k1 := congrArg Prod.snd heq
          have e1 : k1 * (n1 / k1) = n1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk1)
          have e2 : k2 * (n2 / k2) = n2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk2)
          rw [hs, hf] at e2
          exact hne (e1.symm.trans e2)
      have hS1_sub : S1 ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨n, hn, hx'⟩
        rcases Finset.mem_image.mp hx' with ⟨k, hk, rfl⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors hk
        have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
        have hk_le : k ≤ n := Nat.le_of_dvd (by omega) hk_dvd
        have hq_pos : 0 < n / k := Nat.div_pos hk_le hk_pos
        have hq_le : n / k ≤ n := Nat.div_le_self n k
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk_pos, le_trans hk_le hnN⟩,
            Finset.mem_Icc.mpr ⟨hq_pos, le_trans hq_le hnN⟩⟩
      rw [hS1_eq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg hS1_sub
      intro x _ _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c) :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      ∑ n ∈ Finset.Icc 1 N, (dM (m + 1) n : ℝ) * (n : ℝ) ^ (-c)
          ≤ (∑ k ∈ Finset.Icc 1 N, (dM m k : ℝ) * (k : ℝ) ^ (-c)) *
              (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c)) := hsplit
      _ ≤ (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c)) ^ m *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c)) := mul_le_mul_of_nonneg_right (ih N) hsum_nn
      _ = (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-c)) ^ (m + 1) := (pow_succ _ m).symm

private lemma tel_rpow_sub (c : ℝ) (N : ℕ) (h2N : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 2 N, (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c)) =
      1 - (N : ℝ) ^ (1 - c) := by
  induction N, h2N using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_inv_rpow_le {c : ℝ} (hc : 1 < c) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-c) ≤ 1 + 1 / (c - 1) := by
  have hc1 : 0 < c - 1 := by linarith
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty]
    positivity
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.one_rpow]
    have hterm : ∀ m ∈ Finset.Icc 2 N,
        (m : ℝ) ^ (-c) ≤ (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c)) / (c - 1) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      let f : ℝ → ℝ := fun t => -t ^ (1 - c) / (c - 1)
      have hf_cont : ContinuousOn f (Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ)) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hm1_pos ht.1
        exact (((Real.continuousAt_rpow_const t (1 - c) (Or.inl ht_pos.ne')).neg).div_const _).continuousWithinAt
      have hf_deriv : ∀ t ∈ Set.Ioo ((m - 1 : ℕ) : ℝ) (m : ℝ), HasDerivAt f (t ^ (-c)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hm1_pos ht.1
        have hd := (Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl ht_pos.ne')).neg.div_const (c - 1)
        exact hd.congr_deriv (by
          have hexp : 1 - c - 1 = -c := by ring
          rw [hexp]
          field_simp [hc1.ne']
          ring)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-c)) hlt hf_cont hf_deriv
      have hsub1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      rw [hsub1, div_one] at hslope
      have hξ_pos : 0 < ξ := lt_trans hm1_pos hξ.1
      have hmon : (m : ℝ) ^ (-c) ≤ ξ ^ (-c) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos c)
          (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
      have hfeq : f (m : ℝ) - f ((m - 1 : ℕ) : ℝ) =
          (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c)) / (c - 1) := by
        simp only [f]; ring
      linarith
    have hsum1 :
        ∑ m ∈ Finset.Icc 2 N, (m : ℝ) ^ (-c) ≤
          (∑ m ∈ Finset.Icc 2 N, (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c))) / (c - 1) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have htel :
        ∑ m ∈ Finset.Icc 2 N, (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c)) ≤ 1 := by
      by_cases h2N : 2 ≤ N
      · rw [tel_rpow_sub c N h2N]
        linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1 - c)]
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        norm_num
    have hdiv : (∑ m ∈ Finset.Icc 2 N, (((m - 1 : ℕ) : ℝ) ^ (1 - c) - (m : ℝ) ^ (1 - c))) / (c - 1) ≤
        1 / (c - 1) := div_le_div_of_nonneg_right htel hc1.le
    linarith

private lemma summable_and_tsum_abs_mu {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    Summable (fun n : ℕ => if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) ∧
      (∑' n : ℕ, (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0)) ≤
        (1 + 1 / (c - 1)) ^ (Nat.ceil r) := by
  let f : ℕ → ℝ := fun n => if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    simp only [f]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ (1 + 1 / (c - 1)) ^ (Nat.ceil r) := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0; simp; positivity
    · have hEq : ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.Icc 1 (N - 1), |μr r n| * (n : ℝ) ^ (-c) := by
        have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : ¬ (1 ≤ 0) := by omega
        simp only [f, h0, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        simp [hn1]
      rw [hEq]
      have h1 :
          ∑ n ∈ Finset.Icc 1 (N - 1), |μr r n| * (n : ℝ) ^ (-c) ≤
            ∑ n ∈ Finset.Icc 1 (N - 1), (dM (Nat.ceil r) n : ℝ) * (n : ℝ) ^ (-c) := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right (abs_mu_le_dM hr n (Finset.mem_Icc.mp hn).1)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h2 := sum_dM_rpow_le (Nat.ceil r) hc (N - 1)
      have h3 := sum_inv_rpow_le hc (N - 1)
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (N - 1), (m : ℝ) ^ (-c) :=
        Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact le_trans h1 (le_trans h2 (pow_le_pow_left₀ hsum_nn h3 _))
  have hs : Summable f := summable_of_sum_range_le hf_nn hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

private lemma abs_mu_le_rpow_eighth {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → |μr r n| ≤ B * (n : ℝ) ^ (1 / 8 : ℝ) := by
  set M : ℕ := Nat.ceil r
  set J0 : ℕ := Nat.ceil (16 * r) + 16
  set P0 : ℕ := (M + 1) ^ 8
  set B0 : ℝ := (r + 1) ^ J0
  have hB0_ge1 : 1 ≤ B0 := one_le_pow₀ (by linarith)
  set B : ℝ := B0 ^ P0
  have hB_pos : 0 < B := pow_pos (by linarith) P0
  refine ⟨B, hB_pos, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfac_prod :
      (n : ℝ) ^ (1 / 8 : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p) := by
    conv_lhs => rw [← prod_primeFactors_pow_eq hn0, Nat.cast_prod]
    rw [finset_prod_rpow_nonneg _ _ _ (fun p _ => by positivity)]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ (1 / 8 : ℝ)),
      ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  have hmu_abs : |μr r n| = ∏ p ∈ n.primeFactors, |Ring.choose r (n.factorization p)| := by
    unfold μr
    simp only [hn0, ↓reduceIte, Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hlarge : ∀ p : ℕ, p.Prime → P0 ≤ p → ∀ k : ℕ,
      |Ring.choose r k| ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
    intro p _ hpP k
    rw [abs_ring_choose_eq_prod]
    calc
      ∏ j ∈ Finset.range k, |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ)
          ≤ ∏ _j ∈ Finset.range k, (p : ℝ) ^ (1 / 8 : ℝ) := by
            apply prod_le_prod_nonneg
            · intro j _; exact div_nonneg (abs_nonneg _) (by positivity)
            · intro j _
              have hnum : |r - (j : ℝ)| ≤ (r + 1) * ((j + 1 : ℕ) : ℝ) := by
                rw [abs_le]; push_cast; constructor <;> nlinarith
              have h1 : |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) ≤ r + 1 := (div_le_iff₀ (by positivity)).mpr hnum
              have h2 : r + 1 ≤ (M + 1 : ℝ) := by linarith [Nat.le_ceil r]
              have h3 : (M + 1 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
                have hP : ((M + 1 : ℝ)) ^ (8 : ℕ) ≤ (p : ℝ) := by
                  have : (M + 1) ^ 8 ≤ p := hpP
                  exact_mod_cast this
                calc
                  (M + 1 : ℝ) = (((M + 1 : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                    norm_num
                  _ ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hP (by norm_num)
              linarith
      _ = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := by simp
  have hsmall : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |Ring.choose r k| ≤ B0 * ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
    intro p hp k
    rw [abs_ring_choose_eq_prod]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp18_ge : (17 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
      have h17 : ((17 / 16 : ℝ)) ^ (8 : ℕ) ≤ (p : ℝ) := by
        have : ((17 / 16 : ℝ)) ^ (8 : ℕ) ≤ 2 := by norm_num
        linarith
      calc
        (17 / 16 : ℝ) = (((17 / 16 : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h17 (by norm_num)
    have hsplit_k :
        ∏ j ∈ Finset.range k, |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) =
          (∏ j ∈ (Finset.range k).filter (fun j => j < J0), |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ)) *
            (∏ j ∈ (Finset.range k).filter (fun j => ¬ j < J0), |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ)) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun j => j < J0) _).symm
    have hA :
        ∏ j ∈ (Finset.range k).filter (fun j => j < J0), |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) ≤
          B0 * ((p : ℝ) ^ (1 / 8 : ℝ)) ^ ((Finset.range k).filter (fun j => j < J0)).card := by
      have hcard : ((Finset.range k).filter (fun j => j < J0)).card ≤ J0 := by
        have hsub : (Finset.range k).filter (fun j => j < J0) ⊆ Finset.range J0 := by
          intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        simpa using Finset.card_le_card hsub
      have hprod1 :
          ∏ j ∈ (Finset.range k).filter (fun j => j < J0), |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) ≤
            (r + 1) ^ ((Finset.range k).filter (fun j => j < J0)).card := by
        rw [← Finset.prod_const]
        apply prod_le_prod_nonneg
        · intro j _; exact div_nonneg (abs_nonneg _) (by positivity)
        · intro j _
          have hnum : |r - (j : ℝ)| ≤ (r + 1) * ((j + 1 : ℕ) : ℝ) := by
            rw [abs_le]; push_cast; constructor <;> nlinarith
          exact (div_le_iff₀ (by positivity)).mpr hnum
      have hpow_le : (r + 1) ^ ((Finset.range k).filter (fun j => j < J0)).card ≤ B0 :=
        pow_le_pow_right₀ (by linarith) hcard
      have hp_pow_ge1 : 1 ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ ((Finset.range k).filter (fun j => j < J0)).card :=
        one_le_pow₀ (by linarith)
      nlinarith
    have hB :
        ∏ j ∈ (Finset.range k).filter (fun j => ¬ j < J0), |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ (1 / 8 : ℝ)) ^ ((Finset.range k).filter (fun j => ¬ j < J0)).card := by
      rw [← Finset.prod_const]
      apply prod_le_prod_nonneg
      · intro j _; exact div_nonneg (abs_nonneg _) (by positivity)
      · intro j hj
        have hj_ge : J0 ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        have hj16 : 16 * r ≤ (j : ℝ) := by
          have h1 : 16 * r ≤ (Nat.ceil (16 * r) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (16 * r) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : Nat.ceil (16 * r) ≤ j)
          linarith
        have hnum : |r - (j : ℝ)| ≤ (17 / 16 : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          rw [abs_le]; push_cast; constructor <;> linarith
        have h1 : |r - (j : ℝ)| / ((j + 1 : ℕ) : ℝ) ≤ 17 / 16 := (div_le_iff₀ (by positivity)).mpr hnum
        linarith
    rw [hsplit_k]
    have hmul := mul_le_mul hA hB (Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (by positivity)))
      (by positivity)
    have hcard_sum :
        ((Finset.range k).filter (fun j => j < J0)).card +
          ((Finset.range k).filter (fun j => ¬ j < J0)).card = k := by
      have hdisj : Disjoint ((Finset.range k).filter (fun j => j < J0))
          ((Finset.range k).filter (fun j => ¬ j < J0)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : ((Finset.range k).filter (fun j => j < J0)) ∪
          ((Finset.range k).filter (fun j => ¬ j < J0)) = Finset.range k := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    rw [mul_assoc, ← pow_add, hcard_sum] at hmul
    exact hmul
  rw [hmu_abs, hfac_prod]
  have hsplit_p :
      (∏ p ∈ n.primeFactors, |Ring.choose r (n.factorization p)|) =
        (∏ p ∈ n.primeFactors.filter (fun p => p < P0), |Ring.choose r (n.factorization p)|) *
          (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0), |Ring.choose r (n.factorization p)|) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P0) _).symm
  have hsplit_n :
      (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p)) =
        (∏ p ∈ n.primeFactors.filter (fun p => p < P0), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p)) *
          (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p)) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P0) _).symm
  rw [hsplit_p, hsplit_n]
  have hp1 :
      (∏ p ∈ n.primeFactors.filter (fun p => p < P0), |Ring.choose r (n.factorization p)|) ≤
        B * (∏ p ∈ n.primeFactors.filter (fun p => p < P0), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p)) := by
    have h1 :
        (∏ p ∈ n.primeFactors.filter (fun p => p < P0), |Ring.choose r (n.factorization p)|) ≤
          ∏ p ∈ n.primeFactors.filter (fun p => p < P0), (B0 * ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p)) := by
      apply prod_le_prod_nonneg
      · intro p _; exact abs_nonneg _
      · intro p hp
        exact hsmall p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard : (n.primeFactors.filter (fun p => p < P0)).card ≤ P0 := by
      have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 := by
        intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card hsub
    have hB0_pow : B0 ^ (n.primeFactors.filter (fun p => p < P0)).card ≤ B :=
      pow_le_pow_right₀ hB0_ge1 hcard
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < P0), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p) :=
      Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hB0_pow hnn)
  have hp2 :
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0), |Ring.choose r (n.factorization p)|) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0), ((p : ℝ) ^ (1 / 8 : ℝ)) ^ (n.factorization p) := by
    apply prod_le_prod_nonneg
    · intro p _; exact abs_nonneg _
    · intro p hp
      exact hlarge p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2) _
  have hmul := mul_le_mul hp1 hp2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (mul_nonneg hB_pos.le (Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)))
  linarith

-- ============================================================
-- Section 2: Elementary Perron Integral Bounds
-- ============================================================

private noncomputable def perronInt (c H u : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-H)..H, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
      ((c : ℂ) + (t : ℂ) * Complex.I)

private lemma hasDerivAt_inv_vert {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ => ((Real.arctan (y / a) : ℝ) : ℂ) -
        (Complex.I / 2) * ((Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ))
      (1 / ((a : ℂ) + (t : ℂ) * Complex.I)) t := by
  have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
  have hd1 : HasDerivAt (fun y : ℝ => Real.arctan (y / a)) (a / (a ^ 2 + t ^ 2)) t := by
    have hlin : HasDerivAt (fun y : ℝ => y / a) (1 / a) t := by
      simpa using (hasDerivAt_id t).div_const a
    have hcomp := (Real.hasDerivAt_arctan (t / a)).comp t hlin
    change HasDerivAt (fun y : ℝ => Real.arctan (y / a)) _ t at hcomp
    exact hcomp.congr_deriv (by field_simp [ha, hden_pos.ne'])
  have hd2 : HasDerivAt (fun y : ℝ => Real.log (a ^ 2 + y ^ 2)) ((2 * t) / (a ^ 2 + t ^ 2)) t := by
    have hinner : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)
      exact h.congr_deriv (by ring)
    exact hinner.log hden_pos.ne'
  have hc1 := hd1.ofReal_comp
  have hc2 := (hd2.ofReal_comp).const_mul (Complex.I / 2)
  refine (hc1.sub hc2).congr_deriv ?_
  have hcne : ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hden_c_ne : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hden_eq : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := hden_eq ▸ hden_c_ne
  push_cast
  field_simp [hcne, hden_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasDerivAt_inv_horiz {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => (1 / 2 : ℂ) * ((Real.log (s ^ 2 + y ^ 2) : ℝ) : ℂ) -
        Complex.I * ((Real.arctan (s / y) : ℝ) : ℂ))
      (1 / ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hden_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd1 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + y ^ 2)) ((2 * x) / (x ^ 2 + y ^ 2)) x := by
    have hinner : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))
      exact h.congr_deriv (by ring)
    exact hinner.log hden_pos.ne'
  have hd2 : HasDerivAt (fun s : ℝ => Real.arctan (s / y)) (y / (x ^ 2 + y ^ 2)) x := by
    have hlin : HasDerivAt (fun s : ℝ => s / y) (1 / y) x := by
      simpa using (hasDerivAt_id x).div_const y
    have hcomp := (Real.hasDerivAt_arctan (x / y)).comp x hlin
    change HasDerivAt (fun s : ℝ => Real.arctan (s / y)) _ x at hcomp
    exact hcomp.congr_deriv (by field_simp [hy, hden_pos.ne']; ring)
  have hc1 := (hd1.ofReal_comp).const_mul (1 / 2 : ℂ)
  have hc2 := (hd2.ofReal_comp).const_mul Complex.I
  refine (hc1.sub hc2).congr_deriv ?_
  have hcne : ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hden_c_ne : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hden_eq : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := hden_eq ▸ hden_c_ne
  push_cast
  field_simp [hcne, hden_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cont_inv_vert {a : ℝ} (ha : a ≠ 0) :
    Continuous (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hlin : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hinv : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  simpa only [one_div] using hinv

private lemma cont_inv_horiz {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro x h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hinv : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  simpa only [one_div] using hinv

private lemma cont_exp_div_vert {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
      ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hlin : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hexp : Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) :=
    Complex.continuous_exp.comp (hlin.mul continuous_const)
  have hinv : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  have hmul : Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) *
      ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hexp.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma cont_exp_div_horiz {y : ℝ} (hy : y ≠ 0) (u : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) /
      ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro x h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hexp : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) :=
    Complex.continuous_exp.comp (hlin.mul continuous_const)
  have hinv : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  have hmul : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hexp.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma integral_inv_vert {a H : ℝ} (ha : a ≠ 0) :
    (∫ t in (-H)..H, (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ((2 * Real.arctan (H / a) : ℝ) : ℂ) := by
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
    (cont_inv_vert ha).intervalIntegrable (-H) H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_inv_vert ha t) hint]
  simp only [neg_div, Real.arctan_neg, neg_sq, Complex.ofReal_neg]
  push_cast
  ring

private lemma integral_inv_horiz_diff {R c H : ℝ} (hH : H ≠ 0) :
    (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) =
      Complex.I * ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) := by
  have hint1 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
    (cont_inv_horiz (neg_ne_zero.mpr hH)).intervalIntegrable (-R) c
  have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
    (cont_inv_horiz hH).intervalIntegrable (-R) c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_horiz (neg_ne_zero.mpr hH) x) hint1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_horiz hH x) hint2]
  simp only [neg_sq, div_neg, neg_div, Real.arctan_neg, neg_neg, Complex.ofReal_neg]
  push_cast
  ring

private lemma boundary_rect_inv_eq {R c H : ℝ} (hR : 0 < R) (hc : 0 < c) (hH : 0 < H) :
    (((∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
        ∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) +
      Complex.I • ∫ t in (-H)..H, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) -
    Complex.I • ∫ t in (-H)..H, (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
    2 * (Real.pi : ℂ) * Complex.I := by
  rw [integral_inv_horiz_diff hH.ne', integral_inv_vert hc.ne', integral_inv_vert (neg_ne_zero.mpr hR.ne')]
  simp only [smul_eq_mul, div_neg, Real.arctan_neg]
  have h1 : Real.arctan (c / H) + Real.arctan (H / c) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hc hH)
    rw [inv_div] at this
    linarith
  have h2 : Real.arctan (R / H) + Real.arctan (H / R) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hR hH)
    rw [inv_div] at this
    linarith
  have hsum :
      ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
        ((2 * Real.arctan (H / c) : ℝ) : ℂ) -
        ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub]
    have hr : 2 * (Real.arctan (c / H) + Real.arctan (R / H)) + 2 * Real.arctan (H / c) -
        2 * (-Real.arctan (H / R)) = 2 * Real.pi := by linarith
    rw [hr]
    push_cast
    ring
  calc
    Complex.I * ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.arctan (H / c) : ℝ) : ℂ) -
        Complex.I * ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ)
        = Complex.I * (((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
            ((2 * Real.arctan (H / c) : ℝ) : ℂ) - ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ)) := by ring
    _ = Complex.I * (2 * (Real.pi : ℂ)) := by rw [hsum]
    _ = 2 * (Real.pi : ℂ) * Complex.I := by ring

private lemma norm_exp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp |w.re| := by
  have hint : IntervalIntegrable (fun s : ℝ => w * Complex.exp ((s : ℂ) * w)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) (w * Complex.exp ((s : ℂ) * w)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
    simpa [mul_comm] using h1.cexp
  have hftc : (∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w)) = Complex.exp w - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [← hftc]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ ‖w‖ * Real.exp |w.re| := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * w).re = s * w.re := by simp
    rw [hre]
    have hle : s * w.re ≤ |w.re| := by
      calc
        s * w.re ≤ |s * w.re| := le_abs_self _
        _ = |s| * |w.re| := abs_mul s w.re
        _ = s * |w.re| := by rw [abs_of_pos hs.1]
        _ ≤ 1 * |w.re| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ = |w.re| := one_mul _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg w)
  have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖ * Real.exp |w.re|) (fun s hs => hbound s (by simpa [Set.uIoc_of_le zero_le_one] using hs))
  simpa using hnb

private lemma perronInt_small_bound {c H u : ℝ}
    (hc : 0 < c) (hc2 : c ≤ 2) (hH : 2 ≤ H) (hu : H * |u| ≤ 1) :
    ‖perronInt c H u‖ ≤ 2 := by
  have h0 : perronInt c H 0 = ((Real.arctan (H / c) / Real.pi : ℝ) : ℂ) := by
    unfold perronInt
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [integral_inv_vert hc.ne']
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  have hnorm0 : ‖perronInt c H 0‖ ≤ 1 / 2 := by
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    rw [div_le_iff₀ Real.pi_pos]
    have habs : |Real.arctan (H / c)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    linarith
  have hne_c : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have hint_u : IntervalIntegrable
      (fun t : ℝ => Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) / ((c : ℂ) + (t : ℂ) * Complex.I))
      volume (-H) H :=
    (cont_exp_div_vert hc.ne' u).intervalIntegrable (-H) H
  have hint_0 : IntervalIntegrable
      (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
    (cont_inv_vert hc.ne').intervalIntegrable (-H) H
  have hdiff :
      perronInt c H u - perronInt c H 0 =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in (-H)..H, (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) - 1) /
            ((c : ℂ) + (t : ℂ) * Complex.I) := by
    unfold perronInt
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_u hint_0]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hnorm_diff : ‖perronInt c H u - perronInt c H 0‖ ≤ 1 := by
    rw [hdiff, norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcoef]
    have hcu : c * |u| ≤ 1 := by
      have h1 : |u| ≤ 1 / H := (le_div_iff₀' (by linarith)).mpr hu
      have h2 : c * |u| ≤ 2 * (1 / H) := mul_le_mul hc2 h1 (abs_nonneg u) (by norm_num)
      have h3 : 2 * (1 / H) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; exact hH
      linarith
    have hexp1 : Real.exp (c * |u|) ≤ 3 := by
      have h1 : Real.exp (c * |u|) ≤ Real.exp 1 := Real.exp_le_exp.mpr hcu
      linarith [Real.exp_one_lt_d9]
    have hpt : ∀ t ∈ Set.uIoc (-H) H,
        ‖(Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) - 1) /
          ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 3 * |u| := by
      intro t _
      rw [norm_div]
      have h1 := norm_exp_sub_one_le (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))
      have hre : (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = c * u := by simp
      rw [hre, abs_mul, abs_of_pos hc, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      rw [div_le_iff₀ (norm_pos_iff.mpr (hne_c t))]
      calc
        ‖Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) - 1‖
            ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * |u| * Real.exp (c * |u|) := h1
        _ ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * |u| * 3 :=
            mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        _ = 3 * |u| * ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_le
    have h1 : 1 / (2 * Real.pi) * ‖∫ t in (-H)..H,
        (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) - 1) /
          ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 3 * (H * |u|) / Real.pi := by
      have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hrew : 1 / (2 * Real.pi) * (3 * |u| * (2 * H)) = 3 * (H * |u|) / Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith
    have h2 : 3 * (H * |u|) / Real.pi ≤ 3 / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    have h3 : 3 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    linarith
  have htri := norm_add_le (perronInt c H u - perronInt c H 0) (perronInt c H 0)
  rw [sub_add_cancel] at htri
  linarith

private lemma integral_exp_div_eq {a b H u : ℝ} (hH : 0 < H) (hu : u ≠ 0) :
    (∫ x in a..b, Real.exp (x * u) / H) = (Real.exp (b * u) - Real.exp (a * u)) / (H * u) := by
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => Real.exp (s * u) / (H * u)) (Real.exp (x * u) / H) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ => s * u) u x := by simpa using (hasDerivAt_id x).mul_const u
    have hd := (hlin.exp).div_const (H * u)
    exact hd.congr_deriv (by field_simp [hH.ne', hu])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
  ring

private lemma norm_horiz_exp_int_le {a b H u : ℝ} (hab : a ≤ b) (hH : 0 < H) (hu : u ≠ 0) :
    ‖∫ x in a..b, Complex.exp (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (H : ℂ) * Complex.I)‖ ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
  have hpt : ∀ x ∈ Set.Ioc a b,
      ‖Complex.exp (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)) / ((x : ℂ) + (H : ℂ) * Complex.I)‖ ≤
        Real.exp (x * u) / H := by
    intro x _
    rw [norm_div, Complex.norm_exp]
    have hre : (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)).re = x * u := by simp
    rw [hre]
    have hden : H ≤ ‖(x : ℂ) + (H : ℂ) * Complex.I‖ := by
      have him : ((x : ℂ) + (H : ℂ) * Complex.I).im = H := by simp
      calc
        H = |((x : ℂ) + (H : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hH]
        _ ≤ ‖(x : ℂ) + (H : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hH hden
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hnb := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt) hint_exp
  rw [integral_exp_div_eq hH hu] at hnb
  have hle_abs : (Real.exp (b * u) - Real.exp (a * u)) / (H * u) ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
    calc
      (Real.exp (b * u) - Real.exp (a * u)) / (H * u)
          ≤ |(Real.exp (b * u) - Real.exp (a * u)) / (H * u)| := le_abs_self _
      _ = |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
            rw [abs_div, abs_mul, abs_of_pos hH]
  exact le_trans hnb hle_abs

private lemma norm_horiz_exp_int_neg_le {a b H u : ℝ} (hab : a ≤ b) (hH : 0 < H) (hu : u ≠ 0) :
    ‖∫ x in a..b, Complex.exp (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)‖ ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
  have hpt : ∀ x ∈ Set.Ioc a b,
      ‖Complex.exp (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (x * u) / H := by
    intro x _
    rw [norm_div, Complex.norm_exp]
    have hre : (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)).re = x * u := by simp
    rw [hre]
    have hden : H ≤ ‖(x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I‖ := by
      have him : ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im = -H := by simp
      calc
        H = |((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im| := by rw [him, abs_neg, abs_of_pos hH]
        _ ≤ ‖(x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hH hden
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hnb := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt) hint_exp
  rw [integral_exp_div_eq hH hu] at hnb
  have hle_abs : (Real.exp (b * u) - Real.exp (a * u)) / (H * u) ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
    calc
      (Real.exp (b * u) - Real.exp (a * u)) / (H * u)
          ≤ |(Real.exp (b * u) - Real.exp (a * u)) / (H * u)| := le_abs_self _
      _ = |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
            rw [abs_div, abs_mul, abs_of_pos hH]
  exact le_trans hnb hle_abs

private lemma perronInt_neg_bound {c H u : ℝ} (hc : 0 < c) (hH : 0 < H) (hu : u < 0) :
    ‖perronInt c H u‖ ≤ Real.exp (c * u) / (Real.pi * H * |u|) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set R : ℝ := max (c + 1) (H / (Real.pi * ε) + 1)
  have hRc : c < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hc hRc
  let f : ℂ → ℂ := fun s => Complex.exp (s * (u : ℂ)) / s
  have hdiff : DifferentiableOn ℂ f
      (Set.uIcc ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).re ((R : ℂ) + (H : ℂ) * Complex.I).re ×ℂ
        Set.uIcc ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im ((R : ℂ) + (H : ℂ) * Complex.I).im) := by
    intro s hs
    have hs_re : c ≤ s.re := by
      have h1 := hs.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.uIcc_of_le hRc.le] at h1
      exact h1.1
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    exact ((differentiableAt_id.mul_const (u : ℂ)).cexp.div differentiableAt_id hs_ne).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((R : ℂ) + (H : ℂ) * Complex.I) hdiff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hrect
  set IC : ℂ := ∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)
  set IR : ℂ := ∫ t in (-H)..H, f ((R : ℂ) + (t : ℂ) * Complex.I)
  set IB : ℂ := ∫ x in c..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)
  set IT : ℂ := ∫ x in c..R, f ((x : ℂ) + (H : ℂ) * Complex.I)
  have hEq :
      perronInt c H u =
        (1 / (2 * Real.pi : ℂ)) * IR +
        (1 / (2 * Real.pi * Complex.I)) * IB -
        (1 / (2 * Real.pi * Complex.I)) * IT := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsolve : Complex.I * IC = Complex.I * IR + IB - IT := by linear_combination -hrect
    have hper : perronInt c H u = (1 / (2 * Real.pi : ℂ)) * IC := rfl
    rw [hper]
    field_simp [hI, hpi]
    linear_combination hsolve
  have hvert_norm : ‖(1 / (2 * Real.pi : ℂ)) * IR‖ ≤ ε := by
    rw [norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcoef]
    have hpt : ∀ t ∈ Set.uIoc (-H) H, ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / R := by
      intro t _
      simp only [f, norm_div, Complex.norm_exp]
      have hre : (((R : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = R * u := by simp
      rw [hre]
      have hexp : Real.exp (R * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hre2 : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
        calc
          R = |((R : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre2, abs_of_pos hR_pos]
          _ ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      exact div_le_div₀ zero_le_one hexp hR_pos hden
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_le
    have h1 : 1 / (2 * Real.pi) * ‖IR‖ ≤ H / (Real.pi * R) := by
      have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hrew : 1 / (2 * Real.pi) * (1 / R * (2 * H)) = H / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hR_pos.ne']
      linarith
    have hR_big : H / (Real.pi * ε) ≤ R := le_trans (by linarith) (le_max_right _ _)
    have h2 : H / (Real.pi * R) ≤ ε := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hR_pos)]
      have := (div_le_iff₀ (mul_pos Real.pi_pos hε)).mp hR_big
      linarith
    linarith
  have hcoef_I : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_diff : |Real.exp (R * u) - Real.exp (c * u)| ≤ Real.exp (c * u) := by
    have hle : Real.exp (R * u) ≤ Real.exp (c * u) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (by linarith)]
    linarith [Real.exp_pos (R * u)]
  have hhor1 : ‖(1 / (2 * Real.pi * Complex.I)) * IB‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_neg_le hRc.le hH hu.ne
    have h2 : |Real.exp (R * u) - Real.exp (c * u)| / (H * |u|) ≤ Real.exp (c * u) / (H * |u|) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * |u|)) = Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
      ring
    linarith
  have hhor2 : ‖(1 / (2 * Real.pi * Complex.I)) * IT‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_le hRc.le hH hu.ne
    have h2 : |Real.exp (R * u) - Real.exp (c * u)| / (H * |u|) ≤ Real.exp (c * u) / (H * |u|) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * |u|)) = Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
      ring
    linarith
  rw [hEq]
  have htri1 := norm_sub_le ((1 / (2 * Real.pi : ℂ)) * IR + (1 / (2 * Real.pi * Complex.I)) * IB)
    ((1 / (2 * Real.pi * Complex.I)) * IT)
  have htri2 := norm_add_le ((1 / (2 * Real.pi : ℂ)) * IR) ((1 / (2 * Real.pi * Complex.I)) * IB)
  have hsum_eq : Real.exp (c * u) / (2 * Real.pi * H * |u|) + Real.exp (c * u) / (2 * Real.pi * H * |u|) =
      Real.exp (c * u) / (Real.pi * H * |u|) := by ring
  linarith

private lemma perronInt_pos_bound {c H u : ℝ} (hc : 0 < c) (hH : 0 < H) (hu : 0 < u) :
    ‖perronInt c H u - 1‖ ≤ Real.exp (c * u) / (Real.pi * H * u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set R : ℝ := max 1 (H / (Real.pi * ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : ℂ → ℂ := fun s => if s = 0 then (u : ℂ) else (Complex.exp (s * (u : ℂ)) - 1) / s
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [continuousAt_iff_punctured_nhds]
      have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (z * (u : ℂ))) (u : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (u : ℂ)).cexp
      have hsl := hderiv.tendsto_slope_zero
      simpa [g] using hsl.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
        simp [hz, smul_eq_mul, div_eq_inv_mul])
    · have hopen : {z : ℂ | z ≠ 0} ∈ 𝓝 s := isOpen_ne.mem_nhds hs
      have hd : ContinuousAt (fun z : ℂ => (Complex.exp (z * (u : ℂ)) - 1) / z) s :=
        ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousAt.div
          continuousAt_id hs
      exact hd.congr (by filter_upwards [hopen] with z hz; simp [g, hz])
  have hg_diff : ∀ s ∈ (Set.Ioo (-R) c ×ℂ Set.Ioo (-H) H) \ ({0} : Set ℂ), DifferentiableAt ℂ g s := by
    intro s hs
    have hs0 : s ≠ 0 := by simpa using hs.2
    have hopen : {z : ℂ | z ≠ 0} ∈ 𝓝 s := isOpen_ne.mem_nhds hs0
    have hd : DifferentiableAt ℂ (fun z : ℂ => (Complex.exp (z * (u : ℂ)) - 1) / z) s :=
      (((differentiableAt_id.mul_const (u : ℂ)).cexp).sub (differentiableAt_const 1)).div differentiableAt_id hs0
    exact hd.congr_of_eventuallyEq (by filter_upwards [hopen] with z hz; simp [g, hz])
  have hrect_g := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
    (((-R : ℝ) : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((c : ℂ) + (H : ℂ) * Complex.I)
    ({0} : Set ℂ) (Set.countable_singleton 0) hg_cont.continuousOn (by
      intro x hx
      apply hg_diff x
      simpa [min_eq_left (by linarith : -R ≤ c), max_eq_right (by linarith : -R ≤ c),
        min_eq_left (by linarith : -H ≤ H), max_eq_right (by linarith : -H ≤ H)] using hx)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hrect_g
  let f : ℂ → ℂ := fun s => Complex.exp (s * (u : ℂ)) / s
  have hedge1 : (∫ x in (-R)..c, g ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) =
      (∫ x in (-R)..c, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) := by
    have hne : ∀ x : ℝ, ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro x h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hint1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
      (cont_exp_div_horiz (neg_ne_zero.mpr hH.ne') u).intervalIntegrable (-R) c
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
      (cont_inv_horiz (neg_ne_zero.mpr hH.ne')).intervalIntegrable (-R) c
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, f, hne x, ↓reduceIte, sub_div]
  have hedge2 : (∫ x in (-R)..c, g ((x : ℂ) + (H : ℂ) * Complex.I)) =
      (∫ x in (-R)..c, f ((x : ℂ) + (H : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) := by
    have hne : ∀ x : ℝ, ((x : ℂ) + (H : ℂ) * Complex.I) ≠ 0 := by
      intro x h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hint1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
      (cont_exp_div_horiz hH.ne' u).intervalIntegrable (-R) c
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
      (cont_inv_horiz hH.ne').intervalIntegrable (-R) c
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, f, hne x, ↓reduceIte, sub_div]
  have hedge3 : (∫ t in (-H)..H, g ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-H)..H, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_exp_div_vert hc.ne' u).intervalIntegrable (-H) H
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_inv_vert hc.ne').intervalIntegrable (-H) H
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g, f, hne t, ↓reduceIte, sub_div]
  have hedge4 : (∫ t in (-H)..H, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-H)..H, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-H)..H, (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hne : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_exp_div_vert (neg_ne_zero.mpr hR_pos.ne') u).intervalIntegrable (-H) H
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_inv_vert (neg_ne_zero.mpr hR_pos.ne')).intervalIntegrable (-H) H
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g, f, hne t, ↓reduceIte, sub_div]
  rw [hedge1, hedge2, hedge3, hedge4] at hrect_g
  have hinv_rect := boundary_rect_inv_eq hR_pos hc hH
  simp only [smul_eq_mul] at hinv_rect
  set IC : ℂ := ∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)
  set IL : ℂ := ∫ t in (-H)..H, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  set IB : ℂ := ∫ x in (-R)..c, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)
  set IT : ℂ := ∫ x in (-R)..c, f ((x : ℂ) + (H : ℂ) * Complex.I)
  have hrect_f : ((IB - IT) + Complex.I * IC) - Complex.I * IL = 2 * (Real.pi : ℂ) * Complex.I := by
    linear_combination hrect_g + hinv_rect
  have hEq :
      perronInt c H u - 1 =
        (1 / (2 * Real.pi : ℂ)) * IL +
        (1 / (2 * Real.pi * Complex.I)) * IT -
        (1 / (2 * Real.pi * Complex.I)) * IB := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsolve : Complex.I * IC - 2 * (Real.pi : ℂ) * Complex.I = Complex.I * IL + IT - IB := by
      linear_combination hrect_f
    have hper : perronInt c H u = (1 / (2 * Real.pi : ℂ)) * IC := rfl
    rw [hper]
    field_simp [hI, hpi]
    linear_combination hsolve
  have hvert_norm : ‖(1 / (2 * Real.pi : ℂ)) * IL‖ ≤ ε := by
    rw [norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcoef]
    have hpt : ∀ t ∈ Set.uIoc (-H) H, ‖f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / R := by
      intro t _
      simp only [f, norm_div, Complex.norm_exp]
      have hre : ((((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = -R * u := by simp
      rw [hre]
      have hexp : Real.exp (-R * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hre2 : (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -R := by simp
        calc
          R = |(((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre2, abs_neg, abs_of_pos hR_pos]
          _ ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      exact div_le_div₀ zero_le_one hexp hR_pos hden
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_le
    have h1 : 1 / (2 * Real.pi) * ‖IL‖ ≤ H / (Real.pi * R) := by
      have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hrew : 1 / (2 * Real.pi) * (1 / R * (2 * H)) = H / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hR_pos.ne']
      linarith
    have hR_big : H / (Real.pi * ε) ≤ R := le_trans (by linarith) (le_max_right _ _)
    have h2 : H / (Real.pi * R) ≤ ε := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hR_pos)]
      have := (div_le_iff₀ (mul_pos Real.pi_pos hε)).mp hR_big
      linarith
    linarith
  have hcoef_I : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_diff : |Real.exp (c * u) - Real.exp (-R * u)| ≤ Real.exp (c * u) := by
    have hle : Real.exp (-R * u) ≤ Real.exp (c * u) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-R * u)]
  have hhor1 : ‖(1 / (2 * Real.pi * Complex.I)) * IT‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * u) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_le (by linarith : -R ≤ c) hH hu.ne'
    rw [abs_of_pos hu] at h1
    have h2 : |Real.exp (c * u) - Real.exp (-R * u)| / (H * u) ≤ Real.exp (c * u) / (H * u) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le hu.le)
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * u)) = Real.exp (c * u) / (2 * Real.pi * H * u) := by
      ring
    linarith
  have hhor2 : ‖(1 / (2 * Real.pi * Complex.I)) * IB‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * u) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_neg_le (by linarith : -R ≤ c) hH hu.ne'
    rw [abs_of_pos hu] at h1
    have h2 : |Real.exp (c * u) - Real.exp (-R * u)| / (H * u) ≤ Real.exp (c * u) / (H * u) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le hu.le)
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * u)) = Real.exp (c * u) / (2 * Real.pi * H * u) := by
      ring
    linarith
  rw [hEq]
  have htri1 := norm_sub_le ((1 / (2 * Real.pi : ℂ)) * IL + (1 / (2 * Real.pi * Complex.I)) * IT)
    ((1 / (2 * Real.pi * Complex.I)) * IB)
  have htri2 := norm_add_le ((1 / (2 * Real.pi : ℂ)) * IL) ((1 / (2 * Real.pi * Complex.I)) * IT)
  have hsum_eq : Real.exp (c * u) / (2 * Real.pi * H * u) + Real.exp (c * u) / (2 * Real.pi * H * u) =
      Real.exp (c * u) / (Real.pi * H * u) := by ring
  linarith

-- ============================================================
-- Section 3: Main Truncated Perron Assembly
-- ============================================================

private lemma tel_log_sub (N : ℕ) (h2N : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (N : ℝ) := by
  induction N, h2N using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma harmonic_sum_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, div_one]
    have hterm : ∀ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have h1 : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have hsub : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hk_pos.ne']
        ring
      linarith
    have hsum1 :
        ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 N, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum hterm
    have htel :
        ∑ k ∈ Finset.Icc 2 N, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (N : ℝ) := by
      by_cases h2N : 2 ≤ N
      · exact tel_log_sub N h2N
      · have hN1 : N = 1 := by omega
        subst hN1; simp
    have hmax : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ N))
    rw [hmax]
    linarith [hsum1, htel]

private lemma log_pow_le_rpow {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : Real.exp 2 ≤ x) :
    (1 + Real.log x) ^ M ≤ ((8 * (M : ℝ)) ^ M) * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlog_ge2 : 2 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 2) hx
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : Real.log x ≤ (4 * (M : ℝ)) * x ^ (1 / (4 * (M : ℝ))) := by
    have h1 : Real.log (x ^ (1 / (4 * (M : ℝ)))) ≤ x ^ (1 / (4 * (M : ℝ))) :=
      Real.log_le_self (Real.rpow_nonneg hx_pos.le _)
    rw [Real.log_rpow hx_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (M : ℝ))
    have hrew : (4 * (M : ℝ)) * (1 / (4 * (M : ℝ)) * Real.log x) = Real.log x := by
      field_simp [hM_pos.ne']
    linarith
  have hbase : 1 + Real.log x ≤ (8 * (M : ℝ)) * x ^ (1 / (4 * (M : ℝ))) := by linarith
  calc
    (1 + Real.log x) ^ M ≤ ((8 * (M : ℝ)) * x ^ (1 / (4 * (M : ℝ)))) ^ M :=
      pow_le_pow_left₀ (by linarith) hbase M
    _ = ((8 * (M : ℝ)) ^ M) * (x ^ (1 / (4 * (M : ℝ)))) ^ M := mul_pow _ _ M
    _ = ((8 * (M : ℝ)) ^ M) * x ^ (1 / 4 : ℝ) := by
      congr 1
      rw [← Real.rpow_natCast (x ^ (1 / (4 * (M : ℝ)))) M, ← Real.rpow_mul hx_pos.le]
      congr 1
      field_simp [hM_pos.ne']

private lemma log_le_rpow_eighth {x : ℝ} (hx : Real.exp 2 ≤ x) :
    1 + Real.log (2 * x) ≤ 32 * x ^ (1 / 8 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlog2 : Real.log 2 ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa using Real.log_le_log (by norm_num) h1
  have hlog_ge2 : 2 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 2) hx
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
    Real.log_le_self (Real.rpow_nonneg hx_pos.le _)
  rw [Real.log_rpow hx_pos] at h1
  rw [Real.log_mul (by norm_num) hx_pos.ne']
  linarith

private lemma abs_log_div_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 2 * x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  by_cases hle : y ≤ x
  · have hge1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog_nn : 0 ≤ Real.log (x / y) := Real.log_nonneg hge1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog_nn]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h1
    rw [Real.log_div hx.ne' hy.ne']
    have h2 : (x - y) / x ≤ Real.log x - Real.log y := by
      have : y / x - 1 = -((x - y) / x) := by field_simp [hx.ne']; ring
      linarith
    have h3 : (x - y) / (2 * x) ≤ (x - y) / x := by
      rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith
    linarith
  · push Not at hle
    have hlt1 : x / y < 1 := (div_lt_one hy).mpr hle
    have hlog_np : Real.log (x / y) ≤ 0 := (Real.log_nonpos_iff (div_pos hx hy).le).mpr hlt1.le
    rw [abs_of_neg (by linarith), abs_of_nonpos hlog_np]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have h2 : (y - x) / y ≤ -Real.log (x / y) := by
      have : x / y - 1 = -((y - x) / y) := by field_simp [hy.ne']; ring
      linarith
    have h3 : (y - x) / (2 * x) ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (by linarith) hy hyx
    have hneg : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    rw [hneg]
    linarith

private lemma err_pointwise_bound {r B x H c : ℝ}
    (hB_pos : 0 < B) (hB : ∀ n : ℕ, 1 ≤ n → |μr r n| ≤ B * (n : ℝ) ^ (1 / 8 : ℝ))
    (hx_16 : 16 ≤ x) (hc_gt1 : 1 < c) (hc_le2 : c ≤ 2) (hH_ge2 : 2 ≤ H)
    (hxc_div_H : x ^ c / H ≤ 3) (n : ℕ) :
    let nearSet : Finset ℕ := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 2)
    let midSet : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 4)).filter
      (fun k => x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x ∧ k ∉ nearSet)
    let err : ℂ :=
      (if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) -
        (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H (Real.log (x / (n : ℝ))) else 0)
    ‖err‖ ≤
      (if 1 ≤ n then 4 * |μr r n| * (n : ℝ) ^ (-c) else 0) +
      (if n ∈ midSet then (16 * B * (2 * x) ^ (1 / 8 : ℝ)) / |x - (n : ℝ)| else 0) +
      (if n ∈ nearSet then 4 * B * (2 * x) ^ (1 / 8 : ℝ) else 0) := by
  dsimp only
  set nearSet : Finset ℕ := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 2)
  set midSet : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 4)).filter
    (fun k => x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x ∧ k ∉ nearSet)
  have hx_pos : 0 < x := by linarith
  have hH_pos : 0 < H := by linarith
  have hc_pos : 0 < c := by linarith
  have hbF_nn : 0 ≤ (if 1 ≤ n then 4 * |μr r n| * (n : ℝ) ^ (-c) else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hbM_nn : 0 ≤ (if n ∈ midSet then (16 * B * (2 * x) ^ (1 / 8 : ℝ)) / |x - (n : ℝ)| else 0) := by
    split_ifs
    · exact div_nonneg (by positivity) (abs_nonneg _)
    · exact le_rfl
  have hbN_nn : 0 ≤ (if n ∈ nearSet then 4 * B * (2 * x) ^ (1 / 8 : ℝ) else 0) := by
    split_ifs
    · positivity
    · exact le_rfl
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [h0, false_and, ↓reduceIte, sub_self, norm_zero]
    linarith [hbF_nn, hbM_nn, hbN_nn]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set u : ℝ := Real.log (x / (n : ℝ))
  have hexp_cu : Real.exp (c * u) = x ^ c * (n : ℝ) ^ (-c) := by
    simp only [u]
    rw [Real.log_div hx_pos.ne' hn_pos.ne', mul_sub, Real.exp_sub, div_eq_mul_inv,
      ← Real.exp_neg, Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hn_pos]
    congr 1 <;> ring_nf
  by_cases hnear : n ∈ nearSet
  · have hn_le_2x : (n : ℝ) ≤ 2 * x := by
      have h1 : n ≤ ⌊x⌋₊ + 2 := (Finset.mem_Icc.mp hnear).2
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have h3 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + 2 := by exact_mod_cast h1
      linarith
    have hmu_le : |μr r n| ≤ B * (2 * x) ^ (1 / 8 : ℝ) := by
      have h1 := hB n hn1
      have h2 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 * x) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hn_pos.le hn_le_2x (by norm_num)
      nlinarith
    have hper_err :
        ‖(if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) -
            (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H u else 0)‖ ≤ 4 * |μr r n| := by
      by_cases hsmall_u : H * |u| ≤ 1
      · have hp := perronInt_small_bound hc_pos hc_le2 hH_ge2 hsmall_u
        simp only [hn1, true_and, ↓reduceIte]
        split_ifs
        · have hrew : ((μr r n : ℝ) : ℂ) - ((μr r n : ℝ) : ℂ) * perronInt c H u =
              ((μr r n : ℝ) : ℂ) * (1 - perronInt c H u) := by ring
          rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖(1 : ℂ) - perronInt c H u‖ ≤ 3 := by
            have := norm_sub_le (1 : ℂ) (perronInt c H u); simp at this; linarith
          nlinarith [abs_nonneg (μr r n)]
        · rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [abs_nonneg (μr r n)]
      · push Not at hsmall_u
        have hu_ne : u ≠ 0 := by intro h0; rw [h0, abs_zero, mul_zero] at hsmall_u; linarith
        have hn_ge_half : x / 2 ≤ (n : ℝ) := by
          have h1 : ⌊x⌋₊ - 1 ≤ n := (Finset.mem_Icc.mp hnear).1
          have h2 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
          have hfl_ge2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
          have hsub : ((⌊x⌋₊ - 1 : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ ⌊x⌋₊)
          have h4 : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hxc_nc : Real.exp (c * u) ≤ 4 := by
          rw [hexp_cu]
          have hnc : (n : ℝ) ^ (-c) ≤ (x / 2) ^ (-c) := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) c)
              (Real.rpow_le_rpow (by linarith) hn_ge_half hc_pos.le)
          have hprod : x ^ c * (x / 2) ^ (-c) = 2 ^ c := by
            rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ x / 2), Real.div_rpow hx_pos.le (by norm_num),
              inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx_pos c).ne']
          have h2c : (2 : ℝ) ^ c ≤ 4 := by
            calc
              (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le2
              _ = 4 := by norm_num
          have hmul := mul_le_mul_of_nonneg_left hnc (Real.rpow_nonneg hx_pos.le c)
          linarith
        rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
        · have hxn : x < (n : ℝ) := by
            by_contra hle; push Not at hle
            have : 0 ≤ u := Real.log_nonneg ((one_le_div hn_pos).mpr hle)
            linarith
          have hnot_le : ¬ n ≤ ⌊x⌋₊ := by
            intro h
            have h1 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
            linarith [Nat.floor_le hx_pos.le]
          simp only [hn1, hnot_le, and_false, ↓reduceIte, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have hp := perronInt_neg_bound hc_pos hH_pos hu_neg
          have hbound : Real.exp (c * u) / (Real.pi * H * |u|) ≤ 4 := by
            rw [div_le_iff₀ (by positivity)]
            have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left (le_trans hp hbound) (abs_nonneg (μr r n))
          linarith
        · have hnx : (n : ℝ) < x := by
            by_contra hle; push Not at hle
            have : u ≤ 0 := (Real.log_nonpos_iff (div_pos hx_pos hn_pos).le).mpr ((div_le_one hn_pos).mpr hle)
            linarith
          have hle_fl : n ≤ ⌊x⌋₊ := Nat.le_floor hnx.le
          simp only [hn1, hle_fl, and_self, ↓reduceIte]
          have hrew : ((μr r n : ℝ) : ℂ) - ((μr r n : ℝ) : ℂ) * perronInt c H u =
              -((μr r n : ℝ) : ℂ) * (perronInt c H u - 1) := by ring
          rw [hrew, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          have hp := perronInt_pos_bound hc_pos hH_pos hu_pos
          have hbound : Real.exp (c * u) / (Real.pi * H * u) ≤ 4 := by
            rw [abs_of_pos hu_pos] at hsmall_u
            rw [div_le_iff₀ (by positivity)]
            have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left (le_trans hp hbound) (abs_nonneg (μr r n))
          linarith
    have hnb_eq : (if n ∈ nearSet then 4 * B * (2 * x) ^ (1 / 8 : ℝ) else 0) =
        4 * B * (2 * x) ^ (1 / 8 : ℝ) := by simp [hnear]
    linarith [hper_err, hmu_le, hnb_eq, hbF_nn, hbM_nn]
  -- Case B: n ∉ nearSet
  have hxn_ne : (n : ℝ) ≠ x := by
    intro heq
    apply hnear
    have hfl : ⌊x⌋₊ = n := by rw [← heq]; exact Nat.floor_natCast n
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 : x / (n : ℝ) = 1 := by
      have := congrArg Real.exp h0
      rw [Real.exp_log (div_pos hx_pos hn_pos), Real.exp_zero] at this
      exact this
    exact hxn_ne ((div_eq_one_iff_eq hn_pos.ne').mp h1).symm
  have hper_gen :
      ‖(if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) -
          (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H u else 0)‖ ≤
        |μr r n| * (x ^ c * (n : ℝ) ^ (-c) / (Real.pi * H * |u|)) := by
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have hxn : x < (n : ℝ) := by
        by_contra hle; push Not at hle
        have : 0 ≤ u := Real.log_nonneg ((one_le_div hn_pos).mpr hle)
        linarith
      have hnot_le : ¬ n ≤ ⌊x⌋₊ := by
        intro h
        have h1 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
        linarith [Nat.floor_le hx_pos.le]
      simp only [hn1, hnot_le, and_false, ↓reduceIte, zero_sub, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hp := perronInt_neg_bound hc_pos hH_pos hu_neg
      rw [hexp_cu] at hp
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    · have hnx : (n : ℝ) < x := by
        by_contra hle; push Not at hle
        have : u ≤ 0 := (Real.log_nonpos_iff (div_pos hx_pos hn_pos).le).mpr ((div_le_one hn_pos).mpr hle)
        linarith
      have hle_fl : n ≤ ⌊x⌋₊ := Nat.le_floor hnx.le
      simp only [hn1, hle_fl, and_self, ↓reduceIte]
      have hrew : ((μr r n : ℝ) : ℂ) - ((μr r n : ℝ) : ℂ) * perronInt c H u =
          -((μr r n : ℝ) : ℂ) * (perronInt c H u - 1) := by ring
      rw [hrew, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hp : ‖perronInt c H u - 1‖ ≤ x ^ c * (n : ℝ) ^ (-c) / (Real.pi * H * |u|) := by
        rw [abs_of_pos hu_pos, ← hexp_cu]
        exact perronInt_pos_bound hc_pos hH_pos hu_pos
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  by_cases hmid_cond : x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  · have hmem_mid : n ∈ midSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, ?_⟩, hmid_cond.1, hmid_cond.2, hnear⟩
      have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hn_lt : (n : ℝ) < (2 * ⌊x⌋₊ + 4 : ℕ) := by push_cast; linarith
      exact Nat.le_of_lt (by exact_mod_cast hn_lt)
    have hlog_ge := abs_log_div_ge hx_pos hn_pos hmid_cond.2
    have hxn_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hxn_ne.symm)
    have hnc_le : (n : ℝ) ^ (-c) ≤ 2 / x := by
      have h1 : (n : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      rw [Real.rpow_neg_one] at h1
      have h2 : (n : ℝ)⁻¹ ≤ (x / 2)⁻¹ := inv_anti₀ (by linarith) hmid_cond.1
      rw [inv_div] at h2
      linarith
    have hmu_le : |μr r n| ≤ B * (2 * x) ^ (1 / 8 : ℝ) := by
      have h1 := hB n hn1
      have h2 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 * x) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hn_pos.le hmid_cond.2 (by norm_num)
      nlinarith
    have h1 : x ^ c * (n : ℝ) ^ (-c) / (Real.pi * H * |u|) ≤
        (x ^ c / H) * (2 / x) / (Real.pi * (|x - (n : ℝ)| / (2 * x))) := by
      have hrew : x ^ c * (n : ℝ) ^ (-c) / (Real.pi * H * |u|) =
          (x ^ c / H) * (n : ℝ) ^ (-c) / (Real.pi * |u|) := by ring
      rw [hrew]
      have hnum : (x ^ c / H) * (n : ℝ) ^ (-c) ≤ (x ^ c / H) * (2 / x) :=
        mul_le_mul_of_nonneg_left hnc_le (by positivity)
      have hden : Real.pi * (|x - (n : ℝ)| / (2 * x)) ≤ Real.pi * |u| :=
        mul_le_mul_of_nonneg_left hlog_ge Real.pi_pos.le
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have h2 : (x ^ c / H) * (2 / x) / (Real.pi * (|x - (n : ℝ)| / (2 * x))) ≤
        16 / |x - (n : ℝ)| := by
      have hsimp : (x ^ c / H) * (2 / x) / (Real.pi * (|x - (n : ℝ)| / (2 * x))) =
          (4 * (x ^ c / H) / Real.pi) / |x - (n : ℝ)| := by
        field_simp [hx_pos.ne', Real.pi_ne_zero, hxn_pos.ne']
        ring
      rw [hsimp]
      apply div_le_div_of_nonneg_right _ hxn_pos.le
      rw [div_le_iff₀ Real.pi_pos]
      have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
      linarith
    have h3 := mul_le_mul hmu_le (le_trans h1 h2) (by positivity) (by positivity)
    have hrew : B * (2 * x) ^ (1 / 8 : ℝ) * (16 / |x - (n : ℝ)|) =
        16 * B * (2 * x) ^ (1 / 8 : ℝ) / |x - (n : ℝ)| := by ring
    have hbm_eq : (if n ∈ midSet then (16 * B * (2 * x) ^ (1 / 8 : ℝ)) / |x - (n : ℝ)| else 0) =
        16 * B * (2 * x) ^ (1 / 8 : ℝ) / |x - (n : ℝ)| := by simp [hmem_mid]
    linarith [hper_gen, h3, hrew, hbm_eq, hbF_nn, hbN_nn]
  · have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
      linarith
    have habs_u_ge : (1 / 2 : ℝ) ≤ |u| := by
      have hcases : (n : ℝ) < x / 2 ∨ 2 * x < (n : ℝ) := by
        by_contra h; push Not at h; exact hmid_cond h
      rcases hcases with hlt | hgt
      · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
        have hl := Real.log_le_log (by norm_num) h2
        have hu_nn : 0 ≤ u := le_trans (by linarith) hl
        rw [abs_of_nonneg hu_nn]
        linarith
      · have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        have hl := Real.log_le_log (by norm_num) h2
        have hu_eq : -u = Real.log ((n : ℝ) / x) := by
          simp only [u]; rw [Real.log_div hx_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hx_pos.ne']; ring
        have hu_np : u ≤ 0 := by linarith
        rw [abs_of_nonpos hu_np, hu_eq]
        linarith
    have h1 : x ^ c / (Real.pi * H * |u|) ≤ 4 := by
      have hrew : x ^ c / (Real.pi * H * |u|) = (x ^ c / H) / (Real.pi * |u|) := by ring
      rw [hrew, div_le_iff₀ (mul_pos Real.pi_pos (by linarith))]
      have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg (μr r n)) (Real.rpow_nonneg hn_pos.le (-c)))
    have hrew1 : x ^ c / (Real.pi * H * |u|) * (|μr r n| * (n : ℝ) ^ (-c)) =
        |μr r n| * (x ^ c * (n : ℝ) ^ (-c) / (Real.pi * H * |u|)) := by ring
    have hrew2 : 4 * (|μr r n| * (n : ℝ) ^ (-c)) = 4 * |μr r n| * (n : ℝ) ^ (-c) := by ring
    have hbf_eq : (if 1 ≤ n then 4 * |μr r n| * (n : ℝ) ^ (-c) else 0) = 4 * |μr r n| * (n : ℝ) ^ (-c) := by
      simp [hn1]
    linarith [hper_gen, h2, hrew1, hrew2, hbf_eq, hbM_nn, hbN_nn]

private lemma mid_harmonic_bound {x : ℝ} (hx_e2 : Real.exp 2 ≤ x) (hx_16 : 16 ≤ x) :
    let nearSet : Finset ℕ := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 2)
    let midSet : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 4)).filter
      (fun k => x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x ∧ k ∉ nearSet)
    ∑ n ∈ midSet, (1 : ℝ) / |x - (n : ℝ)| ≤ 64 * x ^ (1 / 8 : ℝ) := by
  dsimp only
  set nearSet : Finset ℕ := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 2)
  set midSet : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 4)).filter
    (fun k => x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x ∧ k ∉ nearSet)
  have hx_pos : 0 < x := by linarith
  set midL := midSet.filter (fun n => n < ⌊x⌋₊)
  set midR := midSet.filter (fun n => ¬ n < ⌊x⌋₊)
  have hmid_split :
      (∑ n ∈ midSet, (1 : ℝ) / |x - (n : ℝ)|) =
        (∑ n ∈ midL, (1 : ℝ) / |x - (n : ℝ)|) + (∑ n ∈ midR, (1 : ℝ) / |x - (n : ℝ)|) :=
    (Finset.sum_filter_add_sum_filter_not midSet (fun n => n < ⌊x⌋₊) _).symm
  have hL_le : ∑ n ∈ midL, (1 : ℝ) / |x - (n : ℝ)| ≤ 1 + Real.log (2 * x) := by
    have hterm : ∀ n ∈ midL, (1 : ℝ) / |x - (n : ℝ)| ≤ (1 : ℝ) / ((⌊x⌋₊ - n : ℕ) : ℝ) := by
      intro n hn
      have hn_lt : n < ⌊x⌋₊ := (Finset.mem_filter.mp hn).2
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hpos : (0 : ℝ) < ((⌊x⌋₊ - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊ - n)
      have hle : ((⌊x⌋₊ - n : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
        rw [Nat.cast_sub hn_lt.le, abs_of_nonneg (by linarith [show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hn_lt.le])]
        linarith
      exact div_le_div_of_nonneg_left zero_le_one hpos hle
    have h1 := Finset.sum_le_sum hterm
    have hinj : Set.InjOn (fun n : ℕ => ⌊x⌋₊ - n) (midL : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a < ⌊x⌋₊ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' : b < ⌊x⌋₊ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      omega
    have himg : midL.image (fun n => ⌊x⌋₊ - n) ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hn_lt : n < ⌊x⌋₊ := (Finset.mem_filter.mp hn).2
      have hfl_le : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : ∑ n ∈ midL, (1 : ℝ) / ((⌊x⌋₊ - n : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (1 : ℝ) / (k : ℝ) := by
      have hsum_img : ∑ n ∈ midL, (1 : ℝ) / ((⌊x⌋₊ - n : ℕ) : ℝ) =
          ∑ k ∈ midL.image (fun n => ⌊x⌋₊ - n), (1 : ℝ) / (k : ℝ) :=
        (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have h3 := harmonic_sum_le ⌊2 * x⌋₊
    have hlog_le : Real.log (max 1 (⌊2 * x⌋₊ : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) (max_le (by linarith) (Nat.floor_le (by linarith)))
    linarith
  have hR_le : ∑ n ∈ midR, (1 : ℝ) / |x - (n : ℝ)| ≤ 1 + Real.log (2 * x) := by
    have hterm : ∀ n ∈ midR, (1 : ℝ) / |x - (n : ℝ)| ≤ (1 : ℝ) / ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      intro n hn
      have hmem_mid : n ∈ midSet := (Finset.mem_filter.mp hn).1
      have hn_ge : ⌊x⌋₊ ≤ n := Nat.le_of_not_lt (Finset.mem_filter.mp hn).2
      have hn_not_near : n ∉ nearSet := (Finset.mem_filter.mp hmem_mid).2.2.2
      have hn_ge3 : ⌊x⌋₊ + 3 ≤ n := by
        by_contra hlt; push Not at hlt
        exact hn_not_near (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hpos : (0 : ℝ) < ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - (⌊x⌋₊ + 1))
      have hfl_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hle : ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
        rw [Nat.cast_sub (by omega : ⌊x⌋₊ + 1 ≤ n), Nat.cast_add, Nat.cast_one]
        have hnx : x < (n : ℝ) := by
          have : (⌊x⌋₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge3
          linarith
        rw [abs_of_neg (by linarith)]
        linarith
      exact div_le_div_of_nonneg_left zero_le_one hpos hle
    have h1 := Finset.sum_le_sum hterm
    have hinj : Set.InjOn (fun n : ℕ => n - (⌊x⌋₊ + 1)) (midR : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha_mid : a ∈ midSet := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have hb_mid : b ∈ midSet := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      have ha_ge : ⌊x⌋₊ ≤ a := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb_ge : ⌊x⌋₊ ≤ b := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have ha_nn : a ∉ nearSet := (Finset.mem_filter.mp ha_mid).2.2.2
      have hb_nn : b ∉ nearSet := (Finset.mem_filter.mp hb_mid).2.2.2
      have ha3 : ⌊x⌋₊ + 3 ≤ a := by
        by_contra h; push Not at h; exact ha_nn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hb3 : ⌊x⌋₊ + 3 ≤ b := by
        by_contra h; push Not at h; exact hb_nn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      omega
    have himg : midR.image (fun n => n - (⌊x⌋₊ + 1)) ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hmem_mid : n ∈ midSet := (Finset.mem_filter.mp hn).1
      have hn_ge : ⌊x⌋₊ ≤ n := Nat.le_of_not_lt (Finset.mem_filter.mp hn).2
      have hn_nn : n ∉ nearSet := (Finset.mem_filter.mp hmem_mid).2.2.2
      have hn_le : n ≤ ⌊2 * x⌋₊ := Nat.le_floor (Finset.mem_filter.mp hmem_mid).2.2.1
      have hn3 : ⌊x⌋₊ + 3 ≤ n := by
        by_contra h; push Not at h; exact hn_nn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : ∑ n ∈ midR, (1 : ℝ) / ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (1 : ℝ) / (k : ℝ) := by
      have hsum_img : ∑ n ∈ midR, (1 : ℝ) / ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) =
          ∑ k ∈ midR.image (fun n => n - (⌊x⌋₊ + 1)), (1 : ℝ) / (k : ℝ) :=
        (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have h3 := harmonic_sum_le ⌊2 * x⌋₊
    have hlog_le : Real.log (max 1 (⌊2 * x⌋₊ : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) (max_le (by linarith) (Nat.floor_le (by linarith)))
    linarith
  linarith [hmid_split, hL_le, hR_le, log_le_rpow_eighth hx_e2]

private lemma main_bound (r : ℝ) (hr : 0 < r) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x H : ℝ, x0 ≤ x → x ≤ H → H ≤ 2 * x →
        let c : ℝ := 1 + 1 / Real.log x
        let F (s : ℂ) : ℂ := ∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) else 0
        ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μr r n : ℝ) : ℂ) -
          (1 / (2 * Real.pi)) *
            ∫ t in Set.Icc (-H) H,
              F ((c : ℂ) + (t : ℂ) * Complex.I) *
                ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * x ^ (1 / 4 : ℝ) := by
  obtain ⟨B, hB_pos, hB⟩ := abs_mu_le_rpow_eighth hr
  set M : ℕ := Nat.ceil r
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil r
    rw [show Nat.ceil r = M from rfl, h0, Nat.cast_zero] at this
    linarith)
  set C_far : ℝ := 4 * ((8 * (M : ℝ)) ^ M)
  set C_mid : ℝ := 1280 * B
  set C_near : ℝ := 20 * B
  set C : ℝ := C_far + C_mid + C_near
  have hC_pos : 0 < C := by positivity
  refine ⟨C, max (Real.exp 2) 16, hC_pos, le_max_left _ _, fun x H hx hH1 _ => ?_⟩
  dsimp only
  set c : ℝ := 1 + 1 / Real.log x
  have hx_e2 : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx_16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 2) hx_e2
  have hc_gt1 : 1 < c := by
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hH_ge2 : 2 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hxc : x ^ c = Real.exp 1 * x := by
    have h1 : x ^ c = x ^ (1 : ℝ) * x ^ (1 / Real.log x) := by
      rw [← Real.rpow_add hx_pos]
    rw [h1, Real.rpow_one, Real.rpow_def_of_pos hx_pos]
    have h2 : Real.log x * (1 / Real.log x) = 1 := by field_simp [(by linarith : Real.log x ≠ 0)]
    rw [h2, mul_comm]
  have hxc_div_H : x ^ c / H ≤ 3 := by
    rw [hxc]
    have h1 : Real.exp 1 * x / H ≤ Real.exp 1 := by
      rw [div_le_iff₀ hH_pos]
      exact mul_le_mul_of_nonneg_left hH1 (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  obtain ⟨hsum_mu, htsum_mu⟩ := summable_and_tsum_abs_mu hr hc_gt1
  have htsum_mu_bound :
      (∑' n : ℕ, (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0)) ≤
        ((8 * (M : ℝ)) ^ M) * x ^ (1 / 4 : ℝ) := by
    have h1 : 1 / (c - 1) = Real.log x := by
      have : c - 1 = 1 / Real.log x := by ring
      rw [this, one_div_one_div]
    rw [h1] at htsum_mu
    exact le_trans htsum_mu (log_pow_le_rpow hM1 hx_e2)
  let g : ℕ → ℝ → ℂ := fun n t =>
    if 1 ≤ n then
      ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)
    else 0
  have hgn_eq : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
      g n t = ((μr r n : ℝ) : ℂ) *
        (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log (x / (n : ℝ)) : ℂ)) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    intro n hn t
    simp only [g, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_cne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hx_cne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hn_cne, Complex.cpow_def_of_ne_zero hx_cne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hx_pos.le,
      Real.log_div hx_pos.ne' hn_pos.ne', Complex.ofReal_sub]
    have hexp : Complex.exp ((Real.log (n : ℝ) : ℂ) * -((c : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      ((μr r n : ℝ) : ℂ) * Complex.exp ((Real.log (n : ℝ) : ℂ) * -((c : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)
          = ((μr r n : ℝ) : ℂ) *
              (Complex.exp ((Real.log (n : ℝ) : ℂ) * -((c : ℂ) + (t : ℂ) * Complex.I)) *
                Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) /
              ((c : ℂ) + (t : ℂ) * Complex.I) := by ring
      _ = ((μr r n : ℝ) : ℂ) *
            (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) /
              ((c : ℂ) + (t : ℂ) * Complex.I)) := by rw [hexp]; ring
  have hgn_norm : ∀ n t, ‖g n t‖ ≤ (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c / c) := by
    intro n t
    by_cases hn : 1 ≤ n
    · rw [hgn_eq n hn t]
      simp only [hn, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hre : (((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log (x / (n : ℝ)) : ℂ)).re =
          c * Real.log (x / (n : ℝ)) := by simp
      rw [hre]
      have hexp : Real.exp (c * Real.log (x / (n : ℝ))) = x ^ c * (n : ℝ) ^ (-c) := by
        rw [Real.log_div hx_pos.ne' hn_pos.ne', mul_sub, Real.exp_sub, div_eq_mul_inv,
          ← Real.exp_neg, Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hn_pos]
        congr 1 <;> ring_nf
      rw [hexp]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hre2 : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
        calc
          c = |((c : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre2, abs_of_pos (by linarith)]
          _ ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      have hdiv : x ^ c * (n : ℝ) ^ (-c) / ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ x ^ c * (n : ℝ) ^ (-c) / c :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden
      have hmul := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (μr r n))
      linarith [show |μr r n| * (x ^ c * (n : ℝ) ^ (-c) / c) = |μr r n| * (n : ℝ) ^ (-c) * (x ^ c / c) by ring]
    · simp [g, hn]
  have hF_eq : ∀ t : ℝ,
      (∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I) =
        ∑' n : ℕ, g n t := by
    intro t
    have h1 : (∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
        (((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
        ∑' n : ℕ, (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
          (((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      tsum_mul_right.symm
    rw [mul_div_assoc, h1]
    congr 1; ext n; simp only [g]; split_ifs <;> ring
  have hint_tsum :
      (∫ t in Set.Icc (-H) H, ∑' n : ℕ, g n t) = ∑' n : ℕ, ∫ t in Set.Icc (-H) H, g n t := by
    apply MeasureTheory.integral_tsum
    · intro n
      by_cases hn : 1 ≤ n
      · have hcont : Continuous (g n) := by
          have heq : g n = fun t : ℝ => ((μr r n : ℝ) : ℂ) *
              (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log (x / (n : ℝ)) : ℂ)) /
                ((c : ℂ) + (t : ℂ) * Complex.I)) := funext (hgn_eq n hn)
          rw [heq]
          exact continuous_const.mul (cont_exp_div_vert (by linarith) (Real.log (x / (n : ℝ))))
        exact hcont.aestronglyMeasurable
      · have heq : g n = 0 := by ext t; simp [g, hn]
        rw [heq]; exact aestronglyMeasurable_zero
    · have hmeas : volume (Set.Icc (-H) H) = ENNReal.ofReal (2 * H) := by
        rw [Real.volume_Icc]; congr 1; ring
      have hterm_le : ∀ n : ℕ,
          ∫⁻ t in Set.Icc (-H) H, ‖g n t‖ₑ ≤
            ENNReal.ofReal ((if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c / c) * (2 * H)) := by
        intro n
        set K : ℝ := (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c / c)
        have hK_nn : 0 ≤ K := by
          simp only [K]; split_ifs
          · exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (div_nonneg (Real.rpow_nonneg hx_pos.le c) (by linarith))
          · simp
        calc
          ∫⁻ t in Set.Icc (-H) H, ‖g n t‖ₑ
              ≤ ∫⁻ _t in Set.Icc (-H) H, ENNReal.ofReal K := by
                apply setLIntegral_mono' measurableSet_Icc
                intro t _
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hgn_norm n t)
          _ = ENNReal.ofReal K * volume (Set.Icc (-H) H) := by rw [setLIntegral_const]
          _ = ENNReal.ofReal (K * (2 * H)) := by rw [hmeas, ENNReal.ofReal_mul hK_nn]
      have hsum_scaled :
          Summable (fun n : ℕ => (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c / c) * (2 * H)) :=
        (hsum_mu.mul_right (x ^ c / c)).mul_right (2 * H)
      have hlt_top :
          (∑' n : ℕ, ENNReal.ofReal ((if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c / c) * (2 * H))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (div_nonneg (Real.rpow_nonneg hx_pos.le c) (by linarith))) (by linarith)
          · simp) hsum_scaled]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hlt_top (tsum_le_tsum hterm_le)
  have hperron_term : ∀ n : ℕ,
      (1 / (2 * Real.pi : ℂ)) * (∫ t in Set.Icc (-H) H, g n t) =
        if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H (Real.log (x / (n : ℝ))) else 0 := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
      have hrew : (∫ t in (-H)..H, g n t) = ((μr r n : ℝ) : ℂ) *
          ∫ t in (-H)..H, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log (x / (n : ℝ)) : ℂ)) /
            ((c : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _; exact hgn_eq n hn t
      rw [hrew]; unfold perronInt; ring
    · have hg0 : g n = 0 := by ext t; simp [g, hn]
      simp [hn, hg0]
  have hrhs_eq :
      (1 / (2 * Real.pi : ℂ)) *
          (∫ t in Set.Icc (-H) H,
            (∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
              ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
        ∑' n : ℕ, (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H (Real.log (x / (n : ℝ))) else 0) := by
    have hcongr :
        (∫ t in Set.Icc (-H) H,
          (∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
            ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t in Set.Icc (-H) H, ∑' n : ℕ, g n t := by
      congr 1; ext t; exact hF_eq t
    rw [hcongr, hint_tsum, ← tsum_mul_left]
    congr 1; ext n; exact hperron_term n
  have hlhs_eq :
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μr r n : ℝ) : ℂ) =
        ∑' n : ℕ, (if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have h := Finset.mem_Icc.mp hn
      simp [h.1, h.2]
    · intro n hn; rw [Finset.mem_Icc] at hn; simp [hn]
  let err : ℕ → ℂ := fun n =>
    (if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) -
      (if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H (Real.log (x / (n : ℝ))) else 0)
  have hsummable_P :
      Summable (fun n : ℕ => if 1 ≤ n then ((μr r n : ℝ) : ℂ) * perronInt c H (Real.log (x / (n : ℝ))) else 0) := by
    apply Summable.of_norm_bounded (g := fun n => (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) * (x ^ c * H / Real.pi))
    · exact hsum_mu.mul_right _
    · intro n
      by_cases hn : 1 ≤ n
      · rw [← hperron_term n, norm_mul]
        have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
          rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [hcoef]
        have hint_le : ‖∫ t in Set.Icc (-H) H, g n t‖ ≤ (|μr r n| * (n : ℝ) ^ (-c) * (x ^ c / c)) * (2 * H) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -H) (b := H)
            (C := |μr r n| * (n : ℝ) ^ (-c) * (x ^ c / c))
            (fun t _ => by simpa [hn] using hgn_norm n t)
          have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
          rwa [hlen] at h1
        simp only [hn, ↓reduceIte]
        have hdiv_c : x ^ c / c ≤ x ^ c := div_le_self (Real.rpow_nonneg hx_pos.le c) hc_gt1.le
        have hnn : 0 ≤ |μr r n| * (n : ℝ) ^ (-c) := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        have hstep1 := mul_le_mul_of_nonneg_left hdiv_c hnn
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 (by linarith : 0 ≤ 2 * H)
        have hstep3 := mul_le_mul_of_nonneg_left (le_trans hint_le hstep2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
        have hrew : 1 / (2 * Real.pi) * (|μr r n| * (n : ℝ) ^ (-c) * x ^ c * (2 * H)) =
            |μr r n| * (n : ℝ) ^ (-c) * (x ^ c * H / Real.pi) := by
          field_simp [Real.pi_ne_zero]
        linarith
      · simp [hn]
  have hsummable_L :
      Summable (fun n : ℕ => if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then ((μr r n : ℝ) : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => by rw [Finset.mem_Icc] at hn; simp [hn])
  have hdiff_eq :
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μr r n : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in Set.Icc (-H) H,
            (∑' n : ℕ, if 1 ≤ n then ((μr r n : ℝ) : ℂ) * ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) else 0) *
              ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, err n := by
    rw [hlhs_eq, hrhs_eq, ← hsummable_L.tsum_sub hsummable_P]
  rw [hdiff_eq]
  let nearSet : Finset ℕ := Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 2)
  let midSet : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 4)).filter
    (fun k => x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x ∧ k ∉ nearSet)
  let bFar : ℕ → ℝ := fun n => if 1 ≤ n then 4 * |μr r n| * (n : ℝ) ^ (-c) else 0
  let bMid : ℕ → ℝ := fun n => if n ∈ midSet then (16 * B * (2 * x) ^ (1 / 8 : ℝ)) / |x - (n : ℝ)| else 0
  let bNear : ℕ → ℝ := fun n => if n ∈ nearSet then 4 * B * (2 * x) ^ (1 / 8 : ℝ) else 0
  have herr_le : ∀ n : ℕ, ‖err n‖ ≤ bFar n + bMid n + bNear n := fun n =>
    err_pointwise_bound hB_pos hB hx_16 hc_gt1 hc_le2 hH_ge2 hxc_div_H n
  have hsum_bFar : Summable bFar := by
    have hEq : bFar = fun n => 4 * (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) := by
      ext n; simp only [bFar]; split_ifs <;> ring
    rw [hEq]; exact hsum_mu.mul_left 4
  have hsum_bMid : Summable bMid :=
    summable_of_ne_finset_zero (s := midSet) (fun n hn => by simp [bMid, hn])
  have hsum_bNear : Summable bNear :=
    summable_of_ne_finset_zero (s := nearSet) (fun n hn => by simp [bNear, hn])
  have hsum_tot : Summable (fun n => bFar n + bMid n + bNear n) :=
    (hsum_bFar.add hsum_bMid).add hsum_bNear
  have hnorm_tsum : ‖∑' n : ℕ, err n‖ ≤ (∑' n, bFar n) + (∑' n, bMid n) + (∑' n, bNear n) := by
    have h1 : Summable (fun n => ‖err n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) herr_le hsum_tot
    calc
      ‖∑' n : ℕ, err n‖ ≤ ∑' n : ℕ, ‖err n‖ := norm_tsum_le_tsum_norm h1
      _ ≤ ∑' n : ℕ, (bFar n + bMid n + bNear n) := h1.tsum_le_tsum herr_le hsum_tot
      _ = (∑' n, bFar n) + (∑' n, bMid n) + (∑' n, bNear n) := by
          rw [(hsum_bFar.add hsum_bMid).tsum_add hsum_bNear, hsum_bFar.tsum_add hsum_bMid]
  have h2pow : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 5 / 4 := by
    have h54 : (2 : ℝ) ≤ ((5 / 4 : ℝ)) ^ (8 : ℕ) := by norm_num
    calc
      (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (((5 / 4 : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h54 (by norm_num)
      _ = 5 / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2x_tight : (2 * x) ^ (1 / 8 : ℝ) ≤ (5 / 4 : ℝ) * x ^ (1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hx_pos.le _)
  have hx_8_8 : x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hx_8_le_4 : x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hFar_le : (∑' n, bFar n) ≤ C_far * x ^ (1 / 4 : ℝ) := by
    have hEq : bFar = fun n => 4 * (if 1 ≤ n then |μr r n| * (n : ℝ) ^ (-c) else 0) := by
      ext n; simp only [bFar]; split_ifs <;> ring
    rw [hEq, tsum_mul_left]
    have h1 := mul_le_mul_of_nonneg_left htsum_mu_bound (by norm_num : (0 : ℝ) ≤ 4)
    simpa [C_far, mul_assoc] using h1
  have hNear_le : (∑' n, bNear n) ≤ C_near * x ^ (1 / 4 : ℝ) := by
    rw [tsum_eq_sum (s := nearSet) (fun n hn => by simp [bNear, hn])]
    have hsum_eq : ∑ n ∈ nearSet, bNear n = (nearSet.card : ℝ) * (4 * B * (2 * x) ^ (1 / 8 : ℝ)) := by
      rw [← nsmul_eq_mul]
      simp [bNear]
    rw [hsum_eq]
    have hcard : nearSet.card ≤ 4 := by
      simp only [nearSet, Nat.card_Icc]
      have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hcard_r : (nearSet.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have h1 := mul_le_mul_of_nonneg_right hcard_r (by positivity : 0 ≤ 4 * B * (2 * x) ^ (1 / 8 : ℝ))
    have h2 : 16 * B * (2 * x) ^ (1 / 8 : ℝ) ≤ 20 * B * x ^ (1 / 4 : ℝ) := by
      nlinarith [hB_pos, h2x_tight, hx_8_le_4]
    linarith [h1, h2]
  have hMid_le : (∑' n, bMid n) ≤ C_mid * x ^ (1 / 4 : ℝ) := by
    rw [tsum_eq_sum (s := midSet) (fun n hn => by simp [bMid, hn])]
    have hfactor :
        ∑ n ∈ midSet, bMid n = (16 * B * (2 * x) ^ (1 / 8 : ℝ)) * ∑ n ∈ midSet, (1 : ℝ) / |x - (n : ℝ)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [bMid, hn, ↓reduceIte]; ring
    rw [hfactor]
    have hsum_mid_le : ∑ n ∈ midSet, (1 : ℝ) / |x - (n : ℝ)| ≤ 64 * x ^ (1 / 8 : ℝ) :=
      mid_harmonic_bound hx_e2 hx_16
    have h1 : 16 * B * (2 * x) ^ (1 / 8 : ℝ) ≤ 20 * B * x ^ (1 / 8 : ℝ) := by nlinarith [hB_pos, h2x_tight]
    have hmul := mul_le_mul h1 hsum_mid_le (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have hprod_eq : (20 * B * x ^ (1 / 8 : ℝ)) * (64 * x ^ (1 / 8 : ℝ)) = C_mid * x ^ (1 / 4 : ℝ) := by
      calc
        (20 * B * x ^ (1 / 8 : ℝ)) * (64 * x ^ (1 / 8 : ℝ))
            = C_mid * (x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by simp only [C_mid]; ring
        _ = C_mid * x ^ (1 / 4 : ℝ) := by rw [hx_8_8]
    linarith [hmul, hprod_eq]
  have hC_eq : C * x ^ (1 / 4 : ℝ) =
      C_far * x ^ (1 / 4 : ℝ) + C_mid * x ^ (1 / 4 : ℝ) + C_near * x ^ (1 / 4 : ℝ) := by
    simp only [C]; ring
  linarith [hnorm_tsum, hFar_le, hMid_le, hNear_le, hC_eq]

end Conjectures.NegMoments.TruncatedPerronMobiusR_aux

theorem Conjectures.NegMoments.TruncatedPerronMobiusR : (open MeasureTheory in ∀ r : ℝ, 0 < r → let μr (n : ℕ) : ℝ := if n = 0 then 0 else ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p) * Ring.choose r (n.factorization p); ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x → x ≤ H → H ≤ 2 * x → let c : ℝ := 1 + 1 / Real.log x; let F (s : ℂ) : ℂ := ∑' n : ℕ, if 1 ≤ n then ((μr n : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) else 0; ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μr n : ℝ) : ℂ) - (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-H) H, F ((c : ℂ) + (t : ℂ) * Complex.I) * ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * x ^ (1 / 4 : ℝ)) := by
  intro r hr
  exact Conjectures.NegMoments.TruncatedPerronMobiusR_aux.main_bound r hr
