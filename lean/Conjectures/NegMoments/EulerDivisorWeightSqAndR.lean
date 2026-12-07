import Mathlib

namespace Conjectures.NegMoments.EulerDivisorWeightSqAndR_aux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def primCount (l : ℕ) : ℝ :=
  ∑ d ∈ l.divisors, (ArithmeticFunction.moebius (l / d) : ℝ) * (Nat.totient d : ℝ)

private noncomputable def A (q l : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹

private def totientAF : ArithmeticFunction ℤ :=
  ⟨fun n => (Nat.totient n : ℤ), by simp⟩

private lemma totientAF_isMultiplicative : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF], fun {m n} hcop => ?_⟩
  simp only [totientAF, coe_mk]
  exact_mod_cast Nat.totient_mul hcop

private def primCountAF : ArithmeticFunction ℤ :=
  (μ : ArithmeticFunction ℤ) * totientAF

private lemma primCountAF_isMultiplicative : primCountAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.mul totientAF_isMultiplicative

private lemma primCount_eq_cast (l : ℕ) : primCount l = (primCountAF l : ℝ) := by
  unfold primCount primCountAF
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y => μ x * totientAF y)]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [totientAF]

private lemma primCount_one : primCount 1 = 1 := by
  simp [primCount]

private lemma primCount_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    primCount (a * b) = primCount a * primCount b := by
  rw [primCount_eq_cast, primCount_eq_cast, primCount_eq_cast]
  have h := primCountAF_isMultiplicative.map_mul_of_coprime hcop
  exact_mod_cast h

private lemma sum_divisors_primCount (q : ℕ) :
    (∑ l ∈ q.divisors, primCount l) = (Nat.totient q : ℝ) := by
  have hconv : primCountAF * (ζ : ArithmeticFunction ℤ) = totientAF := by
    calc primCountAF * (ζ : ArithmeticFunction ℤ)
        = (totientAF * (μ : ArithmeticFunction ℤ)) * (ζ : ArithmeticFunction ℤ) := by
            simp only [primCountAF, mul_comm]
      _ = totientAF * ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) := mul_assoc _ _ _
      _ = totientAF * 1 := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = totientAF := mul_one _
  have hq := congrArg (fun f : ArithmeticFunction ℤ => (f q : ℝ)) hconv
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hq
  simpa only [primCount_eq_cast, totientAF, coe_mk, Int.cast_sum, Int.cast_natCast] using hq

private lemma inv_one_sub_inv_sqrt_gt_one_of_two_le {p : ℕ} (hp2 : 2 ≤ p) :
    1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hsq_gt1 : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hinv_pos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt1
  have hden_pos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
  exact (one_lt_inv₀ hden_pos).mpr (by linarith)

private lemma inv_one_sub_inv_sqrt_gt_one {p : ℕ} (hp : p.Prime) :
    1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
  inv_one_sub_inv_sqrt_gt_one_of_two_le hp.two_le

private lemma A_pos (q l : ℕ) : 0 < A q l := by
  unfold A
  refine Finset.prod_pos fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact lt_trans zero_lt_one (inv_one_sub_inv_sqrt_gt_one hp')

private lemma A_mul {a b l₁ l₂ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (hl₁ : l₁ ∣ a) (hl₂ : l₂ ∣ b) :
    A (a * b) (l₁ * l₂) = A a l₁ * A b l₂ := by
  unfold A
  rw [Nat.primeFactors_mul ha hb, Finset.filter_union]
  have hdisj : Disjoint
      (a.primeFactors.filter (fun p => ¬ p ∣ l₁ * l₂))
      (b.primeFactors.filter (fun p => ¬ p ∣ l₁ * l₂)) :=
    (Nat.Coprime.disjoint_primeFactors hcop).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_ndvd_l₂ : ¬ p ∣ l₂ := by
      intro hd
      have hpb : p ∣ b := dvd_trans hd hl₂
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hpb
      exact hp_prime.not_dvd_one hp1
    simp [hp_prime.dvd_mul, hp_ndvd_l₂]
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hp_ndvd_l₁ : ¬ p ∣ l₁ := by
      intro hd
      have hpa : p ∣ a := dvd_trans hd hl₁
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hp_dvd_b
      exact hp_prime.not_dvd_one hp1
    simp [hp_prime.dvd_mul, hp_ndvd_l₁]

private noncomputable def F (r : ℝ) (q : ℕ) : ℝ :=
  ∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (A q l) ^ r

private lemma F_mul (r : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    F r (a * b) = F r a * F r b := by
  unfold F
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
  · rintro ⟨l₁, l₂⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h₁) (Nat.dvd_of_mem_divisors h₂),
      mul_ne_zero ha hb⟩
  · rintro ⟨l₁, l₂⟩ hxy ⟨l₁', l₂'⟩ hxy' heq
    rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
    rcases Finset.mem_product.mp hxy' with ⟨h₁', h₂'⟩
    have hl₁ : l₁ ∣ a := Nat.dvd_of_mem_divisors h₁
    have hl₂ : l₂ ∣ b := Nat.dvd_of_mem_divisors h₂
    have hl₁' : l₁' ∣ a := Nat.dvd_of_mem_divisors h₁'
    have hl₂' : l₂' ∣ b := Nat.dvd_of_mem_divisors h₂'
    have hcop1 : Nat.Coprime l₁ l₂' := (hcop.coprime_dvd_left hl₁).coprime_dvd_right hl₂'
    have hcop2 : Nat.Coprime l₁' l₂ := (hcop.coprime_dvd_left hl₁').coprime_dvd_right hl₂
    have hd1 : l₁ ∣ l₁' := hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right l₁ l₂)
    have hd2 : l₁' ∣ l₁ := hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right l₁' l₂')
    have h1eq : l₁ = l₁' := Nat.dvd_antisymm hd1 hd2
    have hl1pos : 0 < l₁ := Nat.pos_of_mem_divisors h₁
    have h2eq : l₂ = l₂' := Nat.eq_of_mul_eq_mul_left hl1pos (by simpa [h1eq] using heq)
    exact Prod.ext h1eq h2eq
  · intro l hl
    have hldvd : l ∣ a * b := Nat.dvd_of_mem_divisors hl
    refine ⟨(Nat.gcd l a, Nat.gcd l b), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l a, ha⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l b, hb⟩⟩
    · rw [← Nat.Coprime.gcd_mul l hcop, Nat.gcd_eq_left hldvd]
  · rintro ⟨l₁, l₂⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
    have hl₁ : l₁ ∣ a := Nat.dvd_of_mem_divisors h₁
    have hl₂ : l₂ ∣ b := Nat.dvd_of_mem_divisors h₂
    have hcop_l : Nat.Coprime l₁ l₂ := (hcop.coprime_dvd_left hl₁).coprime_dvd_right hl₂
    rw [primCount_mul hcop_l, Nat.totient_mul hcop, Nat.cast_mul,
        A_mul ha hb hcop hl₁ hl₂, Real.mul_rpow (A_pos a l₁).le (A_pos b l₂).le]
    ring

private lemma F_prime_pow (r : ℝ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    F r (p ^ k) = 1 + ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1) / ((Nat.totient (p ^ k) : ℝ)) := by
  unfold F
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have h1mem : 1 ∈ (p ^ k).divisors := Nat.one_mem_divisors.mpr hpk_ne
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hA1 : A (p ^ k) 1 = (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    unfold A
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.filter_singleton]
    have hnd : ¬ p ∣ 1 := hp.not_dvd_one
    simp [hnd]
  have hAother : ∀ l ∈ (p ^ k).divisors.erase 1, A (p ^ k) l = 1 := by
    intro l hl
    have hl_ne1 : l ≠ 1 := (Finset.mem_erase.mp hl).1
    have hl_dvd : l ∣ p ^ k := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hl).2
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hl_dvd
    have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd rfl hl_ne1
      · exact hj
    have hpdvd : p ∣ p ^ j := dvd_pow_self p hj.ne'
    unfold A
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.filter_singleton]
    simp [hpdvd]
  have hsum_other :
      (∑ l ∈ (p ^ k).divisors.erase 1, (primCount l / ((p ^ k).totient : ℝ)) * (A (p ^ k) l) ^ r) =
      (((p ^ k).totient : ℝ) - 1) / ((p ^ k).totient : ℝ) := by
    calc
      ∑ l ∈ (p ^ k).divisors.erase 1, (primCount l / ((p ^ k).totient : ℝ)) * (A (p ^ k) l) ^ r
          = ∑ l ∈ (p ^ k).divisors.erase 1, primCount l / ((p ^ k).totient : ℝ) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [hAother l hl, Real.one_rpow, mul_one]
      _ = (∑ l ∈ (p ^ k).divisors.erase 1, primCount l) / ((p ^ k).totient : ℝ) := by
            rw [Finset.sum_div]
      _ = (((p ^ k).totient : ℝ) - 1) / ((p ^ k).totient : ℝ) := by
            have htot := sum_divisors_primCount (p ^ k)
            rw [← Finset.add_sum_erase _ _ h1mem, primCount_one] at htot
            congr 1
            linarith
  have hφpos : (0 : ℝ) < ((p ^ k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hpk_ne)
  rw [hA1, primCount_one, hsum_other]
  field_simp [hφpos.ne']
  ring

private noncomputable def localTerm (r : ℝ) (p : ℕ) : ℝ :=
  ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1) / ((p : ℝ) - 1)

private lemma localTerm_nonneg_of_two_le {r : ℝ} (hr : 0 < r) {p : ℕ} (hp2 : 2 ≤ p) :
    0 ≤ localTerm r p := by
  unfold localTerm
  have hbase : 1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := inv_one_sub_inv_sqrt_gt_one_of_two_le hp2
  have hpow : 1 ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r := Real.one_le_rpow hbase.le hr.le
  have hden : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  exact div_nonneg (by linarith) hden.le

private lemma localTerm_nonneg {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : p.Prime) :
    0 ≤ localTerm r p :=
  localTerm_nonneg_of_two_le hr hp.two_le

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_f : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hfgt) hprod_f (le_trans hfa hga)

private lemma prod_subset_le_of_one_le {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  have hd_ge1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    calc (1 : ℝ) = ∏ _x ∈ t \ s, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ x ∈ t \ s, f x := prod_le_prod_of_nonneg (t \ s) (fun _ _ => zero_le_one)
          (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  nlinarith

private lemma F_le_euler_prod {r : ℝ} (hr : 0 < r) (q : ℕ) (hq : 1 ≤ q) :
    0 ≤ F r q ∧ F r q ≤ ∏ p ∈ q.primeFactors, (1 + localTerm r p) := by
  revert hq
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => 1 ≤ n → 0 ≤ F r n ∧ F r n ≤ ∏ p ∈ n.primeFactors, (1 + localTerm r p)) ?_ ?_ ?_ ?_ q
  · intro p k hp hk _
    rw [F_prime_pow r hp hk, Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.prod_singleton]
    have hbase : 1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := inv_one_sub_inv_sqrt_gt_one hp
    have hnum : 0 ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1 := by
      have := Real.one_le_rpow hbase.le hr.le
      linarith
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hφ_eq : ((p ^ k).totient : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow hp hk]
      push_cast [Nat.cast_sub hp.one_le]
      rfl
    have hφ_ge : (p : ℝ) - 1 ≤ ((p ^ k).totient : ℝ) := by
      rw [hφ_eq]
      have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hp.one_le)
      nlinarith
    have hφ_pos : 0 < ((p ^ k).totient : ℝ) := lt_of_lt_of_le hp_sub_pos hφ_ge
    refine ⟨by positivity, ?_⟩
    unfold localTerm
    have hdiv : ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1) / ((p ^ k).totient : ℝ) ≤
        ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_left hnum hp_sub_pos hφ_ge
    linarith
  · intro h0; omega
  · intro _
    have hF1 : F r 1 = 1 := by simp [F, primCount_one, A]
    simp [hF1]
  · intro a b ha hb hcop iha ihb _
    have ⟨ha0, hale⟩ := iha (by omega)
    have ⟨hb0, hble⟩ := ihb (by omega)
    have ha_ne : a ≠ 0 := by omega
    have hb_ne : b ≠ 0 := by omega
    rw [F_mul r ha_ne hb_ne hcop, Nat.primeFactors_mul ha_ne hb_ne,
        Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
    refine ⟨mul_nonneg ha0 hb0, mul_le_mul hale hble hb0 ?_⟩
    exact Finset.prod_nonneg fun p hp => by
      have := localTerm_nonneg hr (Nat.prime_of_mem_primeFactors hp)
      linarith

private lemma inv_sqrt_cube_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹ ≤
      (Real.sqrt ((2 * m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  have ha_pos : 0 < Real.sqrt ((2 * m - 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 1 ≤ 2 * m - 1 := by omega
    exact_mod_cast this
  have hb_pos : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hab : Real.sqrt ((2 * m - 1 : ℕ) : ℝ) ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : 2 * m - 1 ≤ 2 * m + 1 := by omega
    exact_mod_cast this
  have hsq_diff :
      Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt ((2 * m - 1 : ℕ) : ℝ) ^ 2 = 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    push_cast
    rw [hcast]
    ring
  set a := Real.sqrt ((2 * m - 1 : ℕ) : ℝ)
  set b := Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
  have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  have h2 : (b - a) * (b + a) = 2 := by
    have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    linarith
  have hden_le : a * b * (b + a) ≤ 2 * b ^ 3 := by
    have hba : b + a ≤ 2 * b := by linarith
    have hab2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb_pos.le
    have hpos_ba : 0 ≤ b + a := by linarith
    calc a * b * (b + a) ≤ (b * b) * (2 * b) := mul_le_mul hab2 hba hpos_ba (by positivity)
      _ = 2 * b ^ 3 := by ring
  rw [h1]
  have h3 : (b ^ 3)⁻¹ ≤ (b - a) / (a * b) ↔ a * b ≤ b ^ 3 * (b - a) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (mul_pos ha_pos hb_pos)]
    ring_nf
  rw [h3]
  have h4 : a * b * (b + a) ≤ b ^ 3 * (b - a) * (b + a) := by
    calc a * b * (b + a) ≤ 2 * b ^ 3 := hden_le
      _ = b ^ 3 * ((b - a) * (b + a)) := by rw [h2]; ring
      _ = b ^ 3 * (b - a) * (b + a) := by ring
  exact le_of_mul_le_mul_right h4 (by linarith : 0 < b + a)

private lemma sum_Ico_telescope (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (∑ m ∈ Finset.Ico M N, ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ≤
      (Real.sqrt ((2 * M - 1 : ℕ) : ℝ))⁻¹ := by
  have htel :
      (∑ m ∈ Finset.Ico M N,
        ((Real.sqrt ((2 * m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹)) =
      (Real.sqrt ((2 * M - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((2 * N - 1 : ℕ) : ℝ))⁻¹ := by
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hMk ih =>
      rw [Finset.sum_Ico_succ_top hMk, ih]
      have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [heq]
      ring
  have hstep :
      (∑ m ∈ Finset.Ico M N, ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ≤
      ∑ m ∈ Finset.Ico M N,
        ((Real.sqrt ((2 * m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
    refine Finset.sum_le_sum fun m hm => inv_sqrt_cube_le_telescope m ?_
    have := (Finset.mem_Ico.mp hm).1
    omega
  rw [htel] at hstep
  have hnonneg : 0 ≤ (Real.sqrt ((2 * N - 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

private lemma sum_odd_primes_inv_sqrt_cube {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 * M < p) :
    (∑ p ∈ S, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) ≤ (Real.sqrt ((2 * M - 1 : ℕ) : ℝ))⁻¹ := by
  let N : ℕ := max M (S.sup id + 1)
  have hMN : M ≤ N := le_max_left _ _
  have hinj : Set.InjOn (fun p => p / 2) (S : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have hp_pr := (hS p hp).1
    have hq_pr := (hS q hq).1
    have hp_gt2 : 2 < p := by have := (hS p hp).2; omega
    have hq_gt2 : 2 < q := by have := (hS q hq).2; omega
    have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_pr |>.resolve_left (by omega)
    have hq_odd : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq_pr |>.resolve_left (by omega)
    omega
  have hmaps : ∀ p ∈ S, p / 2 ∈ Finset.Ico M N := by
    intro p hp
    have hp_gt : 2 * M < p := (hS p hp).2
    have hp_le : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum_img :
      (∑ p ∈ S, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) =
      ∑ m ∈ S.image (fun p => p / 2), ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := (hS p hp).1
    have hp_gt : 2 * M < p := (hS p hp).2
    have hp_odd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_pr |>.resolve_left (by omega)
    have heq : 2 * (p / 2) + 1 = p := by omega
    rw [heq]
  rw [hsum_img]
  have hsub : S.image (fun p => p / 2) ⊆ Finset.Ico M N := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    exact hmaps p hp
  have hle :
      (∑ m ∈ S.image (fun p => p / 2), ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ≤
      ∑ m ∈ Finset.Ico M N, ((Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 3)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact le_trans hle (sum_Ico_telescope M N hM hMN)

-- Part 1: Explicit 37-prime certificate for p ≤ 160 and tail bound for p > 160

private def primeCert160 : List (ℕ × ℕ × ℕ) := [
  (2, 1414, 116654), (3, 1732, 384873), (5, 2236, 603549), (7, 2645, 763022),
  (11, 3316, 843139), (13, 3605, 907437), (17, 4123, 949573), (19, 4358, 985672),
  (23, 4795, 1012395), (29, 5385, 1030767), (31, 5567, 1047461), (37, 6082, 1060039),
  (41, 6403, 1070757), (43, 6557, 1080759), (47, 6855, 1089470), (53, 7280, 1096674),
  (59, 7681, 1102758), (61, 7810, 1108553), (67, 8185, 1113554), (71, 8426, 1118127),
  (73, 8544, 1122517), (79, 8888, 1126398), (83, 9110, 1129995), (89, 9433, 1133221),
  (97, 9848, 1136041), (101, 10049, 1138691), (103, 10148, 1141266), (107, 10344, 1143694),
  (109, 10440, 1146057), (113, 10630, 1148293), (127, 11269, 1150155), (131, 11445, 1151931),
  (137, 11704, 1153588), (139, 11789, 1155210), (149, 12206, 1156666), (151, 12288, 1158093),
  (157, 12529, 1159437)
]

private def checkCert : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | B, [] => decide (B ≤ 1160000)
  | B, (p, k, Bnext) :: rest =>
      decide (2 ≤ p) &&
      decide (1000 < k) &&
      decide (k * k ≤ 1000000 * p) &&
      decide (B * ((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000) ≤
        Bnext * ((k - 1000) * (k - 1000) * (p - 1))) &&
      checkCert Bnext rest

private lemma checkCert_primeCert160 : checkCert 10000 primeCert160 = true := by
  decide

private def primeList160 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private lemma primeList160_eq : primeCert160.map (·.1) = primeList160 := rfl

private def sieveCond (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
  (decide (p = 2) || decide (p = 3) || decide (p = 5) || decide (p = 7) || decide (p = 11) ||
    (decide (Nat.mod p 2 ≠ 0) && decide (Nat.mod p 3 ≠ 0) && decide (Nat.mod p 5 ≠ 0) &&
     decide (Nat.mod p 7 ≠ 0) && decide (Nat.mod p 11 ≠ 0)))

private def checkSieveUpTo : ℕ → Bool
  | 0 => true
  | n + 1 => (!(sieveCond (n + 1)) || primeList160.contains (n + 1)) && checkSieveUpTo n

private lemma checkSieveUpTo_160 : checkSieveUpTo 160 = true := by
  decide

private lemma checkSieveUpTo_sound :
    ∀ N, checkSieveUpTo N = true → ∀ p, 1 ≤ p → p ≤ N → sieveCond p = true → p ∈ primeList160 := by
  intro N
  induction N with
  | zero => intro _ p hp1 hp0 _; omega
  | succ n ih =>
    intro hcheck p hp1 hp_le hcond
    simp only [checkSieveUpTo, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨hcur, hprev⟩
    by_cases hpeq : p = n + 1
    · subst hpeq
      rcases hcur with hf | hmem
      · rw [hcond] at hf; cases hf
      · exact List.mem_of_elem_eq_true hmem
    · exact ih hprev p hp1 (by omega) hcond

private lemma primes_le_160_mem_cert {p : ℕ} (hp : p.Prime) (hle : p ≤ 160) :
    p ∈ (primeCert160.map (·.1)).toFinset := by
  rw [primeList160_eq, List.mem_toFinset]
  refine checkSieveUpTo_sound 160 checkSieveUpTo_160 p hp.one_le hle ?_
  simp only [sieveCond, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  by_cases h2 : p = 2
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
  by_cases h3 : p = 3
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
  by_cases h5 : p = 5
  · exact Or.inl (Or.inl (Or.inl (Or.inr h5)))
  by_cases h7 : p = 7
  · exact Or.inl (Or.inl (Or.inr h7))
  by_cases h11 : p = 11
  · exact Or.inl (Or.inr h11)
  refine Or.inr ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro h; exact h2 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  · intro h; exact h3 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  · intro h; exact h5 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  · intro h; exact h7 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  · intro h; exact h11 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm

private lemma localTerm_two_le_rat {p k : ℕ} (hp2 : 2 ≤ p) (hk : 1000 < k)
    (hksq : k * k ≤ 1000000 * p) :
    1 + localTerm 2 p ≤
      (((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000 : ℕ) : ℝ) /
      (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ) := by
  have hk_real : (1000 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hs_le : (k : ℝ) / 1000 ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hksq_r : ((k : ℝ) * (k : ℝ)) ≤ 1000000 * (p : ℝ) := by exact_mod_cast hksq
    nlinarith
  have hs_gt1 : (1 : ℝ) < (k : ℝ) / 1000 := by linarith
  have hinv_le : (Real.sqrt (p : ℝ))⁻¹ ≤ ((k : ℝ) / 1000)⁻¹ :=
    inv_anti₀ (by linarith) hs_le
  have hsub_ge : 1 - ((k : ℝ) / 1000)⁻¹ ≤ 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
  have hsub_pos : 0 < 1 - ((k : ℝ) / 1000)⁻¹ := by
    have : ((k : ℝ) / 1000)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt1
    linarith
  have hbase_le : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ (1 - ((k : ℝ) / 1000)⁻¹)⁻¹ :=
    inv_anti₀ hsub_pos hsub_ge
  have hbase_nonneg : 0 ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hsq_le : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ (2 : ℝ) ≤ (1 - ((k : ℝ) / 1000)⁻¹)⁻¹ ^ (2 : ℕ) := by
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ hbase_nonneg hbase_le 2
  have hrat_eq : (1 - ((k : ℝ) / 1000)⁻¹)⁻¹ = (k : ℝ) / ((k : ℝ) - 1000) := by
    field_simp [(by linarith : (k : ℝ) - 1000 ≠ 0), (by linarith : (k : ℝ) ≠ 0)]
  have hkm1 : ((k - 1000 : ℕ) : ℝ) = (k : ℝ) - 1000 := by
    rw [Nat.cast_sub (by omega : 1000 ≤ k)]; norm_num
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have h2000 : (1000000 : ℕ) ≤ (k - 1000) * (k - 1000) * (p - 1) + 2000 * k := by
    have : 2000 * 1000 ≤ 2000 * k := Nat.mul_le_mul_left 2000 (by omega)
    omega
  have hrhs_eq :
      (((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000 : ℕ) : ℝ) /
      (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ) =
      1 + (((k : ℝ) / ((k : ℝ) - 1000)) ^ 2 - 1) / ((p : ℝ) - 1) := by
    rw [Nat.cast_sub h2000]
    push_cast
    rw [hkm1, hpm1]
    field_simp [(by linarith : (k : ℝ) - 1000 ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    ring
  rw [hrhs_eq]
  unfold localTerm
  rw [hrat_eq] at hsq_le
  have hden_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hdiv : ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ (2 : ℝ) - 1) / ((p : ℝ) - 1) ≤
      (((k : ℝ) / ((k : ℝ) - 1000)) ^ 2 - 1) / ((p : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) hden_pos.le
  linarith

private lemma prod_cert_nonneg :
    ∀ (L : List (ℕ × ℕ × ℕ)) (B : ℕ), checkCert B L = true →
      0 ≤ (L.map (fun t => 1 + localTerm 2 t.1)).prod := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons hd tl ih =>
    rcases hd with ⟨p, k, Bnext⟩
    intro B hB
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hB
    rcases hB with ⟨⟨⟨⟨hp2, _⟩, _⟩, _⟩, hrest⟩
    simp only [List.map_cons, List.prod_cons]
    have h1 : 0 ≤ 1 + localTerm 2 p := by
      have := localTerm_nonneg_of_two_le (by norm_num : (0 : ℝ) < 2) hp2
      linarith
    exact mul_nonneg h1 (ih Bnext hrest)

private lemma prod_cert_bound :
    ∀ (L : List (ℕ × ℕ × ℕ)) (B : ℕ), checkCert B L = true →
      (B : ℝ) * (L.map (fun t => 1 + localTerm 2 t.1)).prod ≤ (1160000 : ℝ) := by
  intro L
  induction L with
  | nil =>
    intro B hB
    simp only [checkCert, decide_eq_true_eq] at hB
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact_mod_cast hB
  | cons hd tl ih =>
    rcases hd with ⟨p, k, Bnext⟩
    intro B hB
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hB
    rcases hB with ⟨⟨⟨⟨hp2, hk⟩, hksq⟩, hchain⟩, hrest⟩
    have hfac := localTerm_two_le_rat hp2 hk hksq
    have hden_pos : (0 : ℝ) < (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ) := by
      have : 0 < (k - 1000) * (k - 1000) * (p - 1) := by
        have h1 : 0 < k - 1000 := by omega
        have h2 : 0 < p - 1 := by omega
        positivity
      exact_mod_cast this
    have hstep : (B : ℝ) * (1 + localTerm 2 p) ≤ (Bnext : ℝ) := by
      have h1 : (B : ℝ) * (1 + localTerm 2 p) ≤
          (B : ℝ) * ((((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000 : ℕ) : ℝ) /
            (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg B)
      have hchain_r :
          (B : ℝ) * (((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000 : ℕ) : ℝ) ≤
          (Bnext : ℝ) * (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hchain
      have h2 :
          (B : ℝ) * ((((k - 1000) * (k - 1000) * (p - 1) + 2000 * k - 1000000 : ℕ) : ℝ) /
            (((k - 1000) * (k - 1000) * (p - 1) : ℕ) : ℝ)) ≤ (Bnext : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hden_pos]
        exact hchain_r
      exact le_trans h1 h2
    have hprod_nonneg := prod_cert_nonneg tl Bnext hrest
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right hstep hprod_nonneg) (ih Bnext hrest)

private lemma primeCert160_nodup : (primeCert160.map (·.1)).Nodup := by
  decide

private lemma primeCert160_ge_two : ∀ x ∈ primeCert160.map (·.1), 2 ≤ x := by
  decide

private lemma prod_small_primes_le_116 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 160) :
    (∏ p ∈ S, (1 + localTerm 2 p)) ≤ 116 := by
  have hsub : S ⊆ (primeCert160.map (·.1)).toFinset := by
    intro p hp
    exact primes_le_160_mem_cert (hS p hp).1 (hS p hp).2
  have hge1 : ∀ p ∈ (primeCert160.map (·.1)).toFinset, 1 ≤ 1 + localTerm 2 p := by
    intro p hp
    have hp2 : 2 ≤ p := primeCert160_ge_two p (List.mem_toFinset.mp hp)
    have := localTerm_nonneg_of_two_le (by norm_num : (0 : ℝ) < 2) hp2
    linarith
  have hle1 : (∏ p ∈ S, (1 + localTerm 2 p)) ≤
      ∏ p ∈ (primeCert160.map (·.1)).toFinset, (1 + localTerm 2 p) :=
    prod_subset_le_of_one_le hsub hge1
  have hfin_eq :
      (∏ p ∈ (primeCert160.map (·.1)).toFinset, (1 + localTerm 2 p)) =
      (primeCert160.map (fun t => 1 + localTerm 2 t.1)).prod := by
    rw [List.prod_toFinset _ primeCert160_nodup, List.map_map]
    rfl
  have hcert := prod_cert_bound primeCert160 10000 checkCert_primeCert160
  norm_num at hcert
  rw [hfin_eq] at hle1
  linarith

private lemma localTerm_two_tail_bound {p : ℕ} (hgt : 160 < p) :
    localTerm 2 p ≤ (13 / 5 : ℝ) * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹ := by
  unfold localTerm
  rw [Real.rpow_two]
  set u := Real.sqrt (p : ℝ)
  have hp161 : (161 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 161 ≤ p by omega)
  have hu_ge : (63 / 5 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_sub1_pos : 0 < u - 1 := by linarith
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hlhs_eq : ((1 - u⁻¹)⁻¹ ^ 2 - 1) / ((p : ℝ) - 1) =
      (2 * u - 1) / ((u - 1) ^ 3 * (u + 1)) := by
    rw [← hu_sq]
    field_simp [hu_pos.ne', hu_sub1_pos.ne', (by linarith : u + 1 ≠ 0), (by nlinarith : u ^ 2 - 1 ≠ 0)]
    ring
  rw [hlhs_eq]
  have h1 : (2 * u - 1) / ((u - 1) ^ 3 * (u + 1)) ≤ 2 / (u - 1) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (u - 1) ^ 3 := by positivity
    nlinarith
  have h2 : (58 / 63 : ℝ) * u ≤ u - 1 := by linarith
  have h3 : (58 / 63 : ℝ) ^ 3 * u ^ 3 ≤ (u - 1) ^ 3 := by
    calc (58 / 63 : ℝ) ^ 3 * u ^ 3 = ((58 / 63 : ℝ) * u) ^ 3 := by ring
      _ ≤ (u - 1) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : 2 / (u - 1) ^ 3 ≤ (13 / 5 : ℝ) * (u ^ 3)⁻¹ := by
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hconst : (2 : ℝ) ≤ (13 / 5 : ℝ) * (58 / 63 : ℝ) ^ 3 := by norm_num
    have hu3_pos : 0 < u ^ 3 := by positivity
    nlinarith
  exact le_trans h1 h4

private lemma part1_lt_149 (q : ℕ) (hq : 1 ≤ q) :
    (∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (A q l) ^ 2) < 149 := by
  have hF_eq : (∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (A q l) ^ 2) = F 2 q := by
    unfold F
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.rpow_two]
  rw [hF_eq]
  have hle := (F_le_euler_prod (by norm_num : (0 : ℝ) < 2) q hq).2
  set S_lo := q.primeFactors.filter (fun p => p ≤ 160)
  set S_hi := q.primeFactors.filter (fun p => ¬ p ≤ 160)
  have hsplit : (∏ p ∈ q.primeFactors, (1 + localTerm 2 p)) =
      (∏ p ∈ S_lo, (1 + localTerm 2 p)) * (∏ p ∈ S_hi, (1 + localTerm 2 p)) :=
    (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ 160) _).symm
  rw [hsplit] at hle
  have hlo : (∏ p ∈ S_lo, (1 + localTerm 2 p)) ≤ 116 := by
    refine prod_small_primes_le_116 S_lo fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpf, hle160⟩
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hle160⟩
  have hhi : (∏ p ∈ S_hi, (1 + localTerm 2 p)) ≤ 63 / 50 := by
    have hexp1 : (∏ p ∈ S_hi, (1 + localTerm 2 p)) ≤
        ∏ p ∈ S_hi, Real.exp (localTerm 2 p) := by
      refine prod_le_prod_of_nonneg S_hi (fun p hp => ?_) (fun p _ => ?_)
      · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have := localTerm_nonneg (by norm_num : (0 : ℝ) < 2) hp_pr
        linarith
      · linarith [Real.add_one_le_exp (localTerm 2 p)]
    rw [← Real.exp_sum] at hexp1
    have hsum_le : (∑ p ∈ S_hi, localTerm 2 p) ≤ 13 / 63 := by
      have h1 : (∑ p ∈ S_hi, localTerm 2 p) ≤
          ∑ p ∈ S_hi, (13 / 5 : ℝ) * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨_, hgt⟩
        exact localTerm_two_tail_bound (by omega)
      rw [← Finset.mul_sum] at h1
      have h2 := sum_odd_primes_inv_sqrt_cube (M := 80) (by norm_num) S_hi (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpf, hgt⟩
        exact ⟨Nat.prime_of_mem_primeFactors hpf, by omega⟩)
      have hsq159 : (63 / 5 : ℝ) ≤ Real.sqrt ((2 * 80 - 1 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
      have hinv159 : (Real.sqrt ((2 * 80 - 1 : ℕ) : ℝ))⁻¹ ≤ 5 / 63 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 63 / 5) hsq159
        simpa using this
      have h3 : (13 / 5 : ℝ) * (∑ p ∈ S_hi, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) ≤ (13 / 5 : ℝ) * (5 / 63) :=
        mul_le_mul_of_nonneg_left (le_trans h2 hinv159) (by norm_num)
      linarith
    have hexp2 : Real.exp (13 / 63) ≤ 63 / 50 := by
      have hneg : (50 / 63 : ℝ) ≤ Real.exp (-(13 / 63 : ℝ)) := by
        have := Real.add_one_le_exp (-(13 / 63 : ℝ))
        linarith
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 50 / 63) hneg
      rw [← Real.exp_neg, neg_neg] at hinv
      norm_num at hinv
      exact hinv
    exact le_trans hexp1 (le_trans (Real.exp_le_exp.mpr hsum_le) hexp2)
  have hhi_nonneg : 0 ≤ ∏ p ∈ S_hi, (1 + localTerm 2 p) :=
    Finset.prod_nonneg fun p hp => by
      have := localTerm_nonneg (by norm_num : (0 : ℝ) < 2) (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      linarith
  have hprod_le : (∏ p ∈ S_lo, (1 + localTerm 2 p)) * (∏ p ∈ S_hi, (1 + localTerm 2 p)) ≤ 116 * (63 / 50) :=
    mul_le_mul hlo hhi hhi_nonneg (by norm_num)
  linarith

-- Part 2: General r > 0 uniform bound

private lemma one_add_pow_sub_one_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ m : ℕ, (1 + y) ^ m - 1 ≤ (m : ℝ) * (2 : ℝ) ^ m * y := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have h1y : 1 + y ≤ 2 := by linarith
    have hpow_nonneg : 0 ≤ (1 + y) ^ k - 1 := by
      have : (1 : ℝ) ≤ (1 + y) ^ k := one_le_pow₀ (by linarith)
      linarith
    have hstep : (1 + y) ^ (k + 1) - 1 = (1 + y) * ((1 + y) ^ k - 1) + y := by
      rw [pow_succ']
      ring
    rw [hstep]
    have hmul : (1 + y) * ((1 + y) ^ k - 1) ≤ 2 * ((k : ℝ) * 2 ^ k * y) :=
      mul_le_mul h1y ih hpow_nonneg (by norm_num)
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    nlinarith

private lemma localTerm_nat_tail_bound (m : ℕ) {p : ℕ} (hgt : 4 < p) :
    localTerm (m : ℝ) p ≤ ((m : ℝ) * (2 : ℝ) ^ (m + 2)) * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹ := by
  unfold localTerm
  rw [Real.rpow_natCast]
  set u := Real.sqrt (p : ℝ)
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
  have hu_ge2 : (2 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_sub1_pos : 0 < u - 1 := by linarith
  set y : ℝ := (u - 1)⁻¹
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [inv_le_one_iff₀]
    right; linarith
  have hbase_eq : (1 - u⁻¹)⁻¹ = 1 + y := by
    dsimp only [y]
    field_simp [hu_pos.ne', hu_sub1_pos.ne']
    ring
  rw [hbase_eq]
  have hnum : (1 + y) ^ m - 1 ≤ (m : ℝ) * 2 ^ m * y := one_add_pow_sub_one_le hy0 hy1 m
  have hy_le : y ≤ 2 * u⁻¹ := by
    dsimp only [y]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hu_sub1_pos hu_pos]
    linarith
  have hnum2 : (1 + y) ^ m - 1 ≤ (m : ℝ) * 2 ^ (m + 1) * u⁻¹ := by
    have h1 : (m : ℝ) * 2 ^ m * y ≤ (m : ℝ) * 2 ^ m * (2 * u⁻¹) :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    have h2 : (m : ℝ) * 2 ^ m * (2 * u⁻¹) = (m : ℝ) * 2 ^ (m + 1) * u⁻¹ := by
      rw [pow_succ]; ring
    linarith
  have hp_sub1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
  have hp_sub1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hdiv : ((1 + y) ^ m - 1) / ((p : ℝ) - 1) ≤
      ((m : ℝ) * 2 ^ (m + 1) * u⁻¹) / ((p : ℝ) / 2) := by
    calc ((1 + y) ^ m - 1) / ((p : ℝ) - 1)
        ≤ ((m : ℝ) * 2 ^ (m + 1) * u⁻¹) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right hnum2 hp_sub1_pos.le
      _ ≤ ((m : ℝ) * 2 ^ (m + 1) * u⁻¹) / ((p : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp_sub1
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hrhs_eq : ((m : ℝ) * 2 ^ (m + 1) * u⁻¹) / ((p : ℝ) / 2) =
      ((m : ℝ) * 2 ^ (m + 2)) * (u ^ 3)⁻¹ := by
    rw [← hu_sq, pow_succ (2 : ℝ) (m + 1)]
    field_simp [hu_pos.ne']
  rwa [hrhs_eq] at hdiv

private lemma part2_general_r (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → F r q ≤ C := by
  let m : ℕ := Nat.ceil r
  have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have hr_le_m : r ≤ (m : ℝ) := Nat.le_ceil r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let C_small : ℝ := ∏ p ∈ ({2, 3} : Finset ℕ), (1 + localTerm (m : ℝ) p)
  let C : ℝ := C_small * Real.exp ((m : ℝ) * 2 ^ (m + 2))
  refine ⟨C, fun q hq => ?_⟩
  have hF_le := (F_le_euler_prod hr q hq).2
  have hmono_r : (∏ p ∈ q.primeFactors, (1 + localTerm r p)) ≤
      ∏ p ∈ q.primeFactors, (1 + localTerm (m : ℝ) p) := by
    refine prod_le_prod_of_nonneg q.primeFactors (fun p hp => ?_) (fun p hp => ?_)
    · have := localTerm_nonneg hr (Nat.prime_of_mem_primeFactors hp); linarith
    · unfold localTerm
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hbase := inv_one_sub_inv_sqrt_gt_one hp_pr
      have hpow : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase.le hr_le_m
      have hden : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        linarith
      have hdiv := div_le_div_of_nonneg_right (show (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ r - 1 ≤
        (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ^ (m : ℝ) - 1 by linarith) hden.le
      linarith
  set S_lo := q.primeFactors.filter (fun p => p ≤ 4)
  set S_hi := q.primeFactors.filter (fun p => ¬ p ≤ 4)
  have hsplit : (∏ p ∈ q.primeFactors, (1 + localTerm (m : ℝ) p)) =
      (∏ p ∈ S_lo, (1 + localTerm (m : ℝ) p)) * (∏ p ∈ S_hi, (1 + localTerm (m : ℝ) p)) :=
    (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ 4) _).symm
  have hlo : (∏ p ∈ S_lo, (1 + localTerm (m : ℝ) p)) ≤ C_small := by
    have hsub : S_lo ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle4⟩
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hp2 := hp_pr.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by rw [h4] at hp_pr; norm_num at hp_pr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine prod_subset_le_of_one_le hsub fun p hp => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have := localTerm_nonneg hm_pos Nat.prime_two; linarith
    · have := localTerm_nonneg hm_pos Nat.prime_three; linarith
  have hhi : (∏ p ∈ S_hi, (1 + localTerm (m : ℝ) p)) ≤ Real.exp ((m : ℝ) * 2 ^ (m + 2)) := by
    have hexp1 : (∏ p ∈ S_hi, (1 + localTerm (m : ℝ) p)) ≤
        ∏ p ∈ S_hi, Real.exp (localTerm (m : ℝ) p) := by
      refine prod_le_prod_of_nonneg S_hi (fun p hp => ?_) (fun p _ => ?_)
      · have := localTerm_nonneg hm_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        linarith
      · linarith [Real.add_one_le_exp (localTerm (m : ℝ) p)]
    rw [← Real.exp_sum] at hexp1
    refine le_trans hexp1 (Real.exp_le_exp.mpr ?_)
    have h1 : (∑ p ∈ S_hi, localTerm (m : ℝ) p) ≤
        ∑ p ∈ S_hi, ((m : ℝ) * 2 ^ (m + 2)) * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨_, hgt⟩
      exact localTerm_nat_tail_bound m (by omega)
    rw [← Finset.mul_sum] at h1
    have h2 := sum_odd_primes_inv_sqrt_cube (M := 2) (by norm_num) S_hi (fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hgt⟩
      exact ⟨Nat.prime_of_mem_primeFactors hpf, by omega⟩)
    have hsq3 : (1 : ℝ) ≤ Real.sqrt ((2 * 2 - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
    have hinv3 : (Real.sqrt ((2 * 2 - 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq3
    have h3 : ((m : ℝ) * 2 ^ (m + 2)) * (∑ p ∈ S_hi, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) ≤
        ((m : ℝ) * 2 ^ (m + 2)) * 1 :=
      mul_le_mul_of_nonneg_left (le_trans h2 hinv3) (by positivity)
    linarith
  have hC_small_nonneg : 0 ≤ C_small := by
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have := localTerm_nonneg hm_pos Nat.prime_two; linarith
    · have := localTerm_nonneg hm_pos Nat.prime_three; linarith
  have hhi_nonneg : 0 ≤ ∏ p ∈ S_hi, (1 + localTerm (m : ℝ) p) :=
    Finset.prod_nonneg fun p hp => by
      have := localTerm_nonneg hm_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      linarith
  calc F r q
      ≤ ∏ p ∈ q.primeFactors, (1 + localTerm r p) := hF_le
    _ ≤ ∏ p ∈ q.primeFactors, (1 + localTerm (m : ℝ) p) := hmono_r
    _ = (∏ p ∈ S_lo, (1 + localTerm (m : ℝ) p)) * (∏ p ∈ S_hi, (1 + localTerm (m : ℝ) p)) := hsplit
    _ ≤ C_small * Real.exp ((m : ℝ) * 2 ^ (m + 2)) :=
        mul_le_mul hlo hhi hhi_nonneg hC_small_nonneg

end Conjectures.NegMoments.EulerDivisorWeightSqAndR_aux

theorem Conjectures.NegMoments.EulerDivisorWeightSqAndR :
    let primCount (l : ℕ) : ℝ := ∑ d ∈ l.divisors, (ArithmeticFunction.moebius (l / d) : ℝ) * (Nat.totient d : ℝ); let A (q l : ℕ) : ℝ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹; (∀ q : ℕ, 1 ≤ q → (∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (A q l) ^ 2) < 149) ∧ (∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → (∑ l ∈ q.divisors, (primCount l / (Nat.totient q : ℝ)) * (A q l) ^ r) ≤ C) := by
  dsimp only
  refine ⟨fun q hq => Conjectures.NegMoments.EulerDivisorWeightSqAndR_aux.part1_lt_149 q hq,
          fun r hr => Conjectures.NegMoments.EulerDivisorWeightSqAndR_aux.part2_general_r r hr⟩
