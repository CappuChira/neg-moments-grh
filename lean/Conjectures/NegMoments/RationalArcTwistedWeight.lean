import Mathlib

namespace Conjectures.NegMoments.RationalArcTwistedWeight_aux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def primCount (l : ℕ) : ℝ :=
  ∑ d ∈ l.divisors, (ArithmeticFunction.moebius (l / d) : ℝ) * (Nat.totient d : ℝ)

noncomputable def A (q l : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹

open Classical in
noncomputable def v (q d l : ℕ) : ℝ :=
  let h := q / d
  if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
    ((d : ℝ) ^ (-(1 / 2 : ℝ))) * (primCount l / (Nat.totient h : ℝ)) * A q l
  else 0

private noncomputable def W (α : ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * ((l : ℝ) / (q : ℝ)) ^ α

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
  exact_mod_cast primCountAF_isMultiplicative.map_mul_of_coprime hcop

private lemma primCount_prime {p : ℕ} (hp : p.Prime) :
    primCount p = (p : ℝ) - 2 := by
  unfold primCount
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp only [Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_le]
  norm_num
  ring

private lemma primCount_prime_pow_ge_two {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    primCount (p ^ r) = ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (r - 2) := by
  unfold primCount
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have hsum :
      (∑ j ∈ Finset.range (r + 1),
        (ArithmeticFunction.moebius (p ^ r / p ^ j) : ℝ) * (Nat.totient (p ^ j) : ℝ)) =
      (ArithmeticFunction.moebius (p ^ r / p ^ (r - 1)) : ℝ) * (Nat.totient (p ^ (r - 1)) : ℝ) +
      (ArithmeticFunction.moebius (p ^ r / p ^ r) : ℝ) * (Nat.totient (p ^ r) : ℝ) := by
    rw [Finset.sum_range_succ,
        show Finset.range r = Finset.range ((r - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ]
    have hlow : (∑ j ∈ Finset.range (r - 1),
        (ArithmeticFunction.moebius (p ^ r / p ^ j) : ℝ) * (Nat.totient (p ^ j) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < r - 1 := Finset.mem_range.mp hj
      have hdiv : p ^ r / p ^ j = p ^ (r - j) := Nat.pow_div (by omega) hp.pos
      have hμ0 : ArithmeticFunction.moebius (p ^ (r - j)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
        have : r - j ≠ 1 := by omega
        simp [this]
      rw [hdiv, hμ0]
      simp
    rw [hlow, zero_add]
  change (∑ j ∈ Finset.range (r + 1),
    (ArithmeticFunction.moebius (p ^ r / p ^ j) : ℝ) * (Nat.totient (p ^ j) : ℝ)) = _
  rw [hsum]
  have hdiv1 : p ^ r / p ^ (r - 1) = p := by
    rw [Nat.pow_div (by omega) hp.pos, show r - (r - 1) = 1 by omega, pow_one]
  have hdiv2 : p ^ r / p ^ r = 1 := Nat.div_self (pow_pos hp.pos r)
  rw [hdiv1, hdiv2, ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
      Nat.totient_prime_pow hp (by omega : 0 < r - 1), Nat.totient_prime_pow hp (by omega : 0 < r)]
  have hsub1 : r - 1 - 1 = r - 2 := by omega
  have hsub2 : r - 1 = (r - 2) + 1 := by omega
  rw [hsub1, hsub2, pow_succ]
  push_cast [Nat.cast_sub hp.one_le]
  ring

private lemma inv_one_sub_inv_sqrt_gt_one {p : ℕ} (hp : p.Prime) :
    1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsq : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hinv_pos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  have hden_pos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
  exact (one_lt_inv₀ hden_pos).mpr (by linarith)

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
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a (dvd_trans hd hl₂)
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
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hd hl₁) hp_dvd_b
      exact hp_prime.not_dvd_one hp1
    simp [hp_prime.dvd_mul, hp_ndvd_l₁]

private lemma sum_divisors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h₁) (Nat.dvd_of_mem_divisors h₂),
      mul_ne_zero ha hb⟩
  · rintro ⟨d₁, d₂⟩ hxy ⟨d₁', d₂'⟩ hxy' heq
    rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
    rcases Finset.mem_product.mp hxy' with ⟨h₁', h₂'⟩
    have hd1 : d₁ ∣ a := Nat.dvd_of_mem_divisors h₁
    have hd2 : d₂ ∣ b := Nat.dvd_of_mem_divisors h₂
    have hd1' : d₁' ∣ a := Nat.dvd_of_mem_divisors h₁'
    have hd2' : d₂' ∣ b := Nat.dvd_of_mem_divisors h₂'
    have h1 : d₁ ∣ d₁' := ((hcop.coprime_dvd_left hd1).coprime_dvd_right hd2').dvd_of_dvd_mul_right
      (heq ▸ dvd_mul_right d₁ d₂)
    have h2 : d₁' ∣ d₁ := ((hcop.coprime_dvd_left hd1').coprime_dvd_right hd2).dvd_of_dvd_mul_right
      (heq.symm ▸ dvd_mul_right d₁' d₂')
    have heq1 : d₁ = d₁' := Nat.dvd_antisymm h1 h2
    have heq2 : d₂ = d₂' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h₁) (by simpa [heq1] using heq)
    exact Prod.ext heq1 heq2
  · intro d hd
    have hddvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hddvd]
  · intro _ _; rfl

private lemma W_mul (α : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    W α (a * b) = W α a * W α b := by
  unfold W
  rw [sum_divisors_mul_coprime ha hb hcop]
  calc
    (∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, ∑ l ∈ (a * b / (d₁ * d₂)).divisors,
        v (a * b) (d₁ * d₂) l * ((l : ℝ) / ((a * b : ℕ) : ℝ)) ^ α)
        = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors,
            (∑ l₁ ∈ (a / d₁).divisors, v a d₁ l₁ * ((l₁ : ℝ) / (a : ℝ)) ^ α) *
            (∑ l₂ ∈ (b / d₂).divisors, v b d₂ l₂ * ((l₂ : ℝ) / (b : ℝ)) ^ α) := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have hd1a : d₁ ∣ a := Nat.dvd_of_mem_divisors hd₁
          have hd2b : d₂ ∣ b := Nat.dvd_of_mem_divisors hd₂
          have hh_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
            have h1 := Nat.mul_div_cancel' hd1a
            have h2 := Nat.mul_div_cancel' hd2b
            have h3 : a * b = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by
              calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [h1, h2]
                _ = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by ring
            rw [h3, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂))]
          have ha1_ne : a / d₁ ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hd1a; rw [h0, mul_zero] at this; exact ha this.symm
          have hb2_ne : b / d₂ ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hd2b; rw [h0, mul_zero] at this; exact hb this.symm
          have hcop_h : Nat.Coprime (a / d₁) (b / d₂) :=
            (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1a)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2b)
          rw [hh_eq, sum_divisors_mul_coprime ha1_ne hb2_ne hcop_h, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun l₁ hl₁ => Finset.sum_congr rfl fun l₂ hl₂ => ?_
          have hl1_dvd : l₁ ∣ a / d₁ := Nat.dvd_of_mem_divisors hl₁
          have hl2_dvd : l₂ ∣ b / d₂ := Nat.dvd_of_mem_divisors hl₂
          have hl1a : l₁ ∣ a := dvd_trans hl1_dvd (Nat.div_dvd_of_dvd hd1a)
          have hl2b : l₂ ∣ b := dvd_trans hl2_dvd (Nat.div_dvd_of_dvd hd2b)
          have hq1 : (a / d₁) * (b / d₂) / (l₁ * l₂) = ((a / d₁) / l₁) * ((b / d₂) / l₂) := by
            have h1 := Nat.mul_div_cancel' hl1_dvd
            have h2 := Nat.mul_div_cancel' hl2_dvd
            have h3 : (a / d₁) * (b / d₂) = (l₁ * l₂) * (((a / d₁) / l₁) * ((b / d₂) / l₂)) := by
              calc (a / d₁) * (b / d₂) = (l₁ * ((a / d₁) / l₁)) * (l₂ * ((b / d₂) / l₂)) := by rw [h1, h2]
                _ = (l₁ * l₂) * (((a / d₁) / l₁) * ((b / d₂) / l₂)) := by ring
            rw [h3, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_mem_divisors hl₁) (Nat.pos_of_mem_divisors hl₂))]
          have hcop_q : Nat.Coprime ((a / d₁) / l₁) ((b / d₂) / l₂) :=
            (hcop_h.coprime_dvd_left (Nat.div_dvd_of_dvd hl1_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd hl2_dvd)
          have hcop_l : Nat.Coprime l₁ l₂ := (hcop.coprime_dvd_left hl1a).coprime_dvd_right hl2b
          have hcond_iff :
              (Squarefree (((a / d₁) / l₁) * ((b / d₂) / l₂)) ∧
                Nat.Coprime (((a / d₁) / l₁) * ((b / d₂) / l₂)) (l₁ * l₂)) ↔
              (Squarefree ((a / d₁) / l₁) ∧ Nat.Coprime ((a / d₁) / l₁) l₁) ∧
              (Squarefree ((b / d₂) / l₂) ∧ Nat.Coprime ((b / d₂) / l₂) l₂) := by
            rw [Nat.squarefree_mul_iff]
            have h12 : Nat.Coprime ((a / d₁) / l₁) l₂ :=
              (hcop.coprime_dvd_left (dvd_trans (Nat.div_dvd_of_dvd hl1_dvd) (Nat.div_dvd_of_dvd hd1a))).coprime_dvd_right hl2b
            have h21 : Nat.Coprime ((b / d₂) / l₂) l₁ :=
              (hcop.symm.coprime_dvd_left (dvd_trans (Nat.div_dvd_of_dvd hl2_dvd) (Nat.div_dvd_of_dvd hd2b))).coprime_dvd_right hl1a
            constructor
            · rintro ⟨⟨_, hs1, hs2⟩, hc⟩
              exact ⟨⟨hs1, (hc.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_right _ _)⟩,
                     ⟨hs2, (hc.coprime_dvd_left (dvd_mul_left _ _)).coprime_dvd_right (dvd_mul_left _ _)⟩⟩
            · rintro ⟨⟨hs1, hc1⟩, ⟨hs2, hc2⟩⟩
              refine ⟨⟨hcop_q, hs1, hs2⟩, ?_⟩
              exact (hc1.mul_right h12).mul_left (h21.mul_right hc2)
          unfold v
          dsimp only
          rw [hh_eq, hq1]
          by_cases hC1 : Squarefree ((a / d₁) / l₁) ∧ Nat.Coprime ((a / d₁) / l₁) l₁
          · by_cases hC2 : Squarefree ((b / d₂) / l₂) ∧ Nat.Coprime ((b / d₂) / l₂) l₂
            · have hC : Squarefree (((a / d₁) / l₁) * ((b / d₂) / l₂)) ∧
                  Nat.Coprime (((a / d₁) / l₁) * ((b / d₂) / l₂)) (l₁ * l₂) :=
                hcond_iff.mpr ⟨hC1, hC2⟩
              simp only [eq_true hC, eq_true hC1, eq_true hC2, ↓reduceIte]
              rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d₁) (Nat.cast_nonneg d₂),
                  primCount_mul hcop_l, Nat.totient_mul hcop_h, Nat.cast_mul,
                  A_mul ha hb hcop hl1a hl2b, Nat.cast_mul, Nat.cast_mul]
              have hdiv_rpow :
                  (((l₁ : ℝ) * (l₂ : ℝ)) / ((a : ℝ) * (b : ℝ))) ^ α =
                  ((l₁ : ℝ) / (a : ℝ)) ^ α * ((l₂ : ℝ) / (b : ℝ)) ^ α := by
                rw [mul_div_mul_comm, Real.mul_rpow (by positivity) (by positivity)]
              rw [hdiv_rpow]
              ring
            · have hC : ¬ (Squarefree (((a / d₁) / l₁) * ((b / d₂) / l₂)) ∧
                  Nat.Coprime (((a / d₁) / l₁) * ((b / d₂) / l₂)) (l₁ * l₂)) :=
                fun h => hC2 (hcond_iff.mp h).2
              simp only [eq_false hC, eq_true hC1, eq_false hC2, ↓reduceIte, zero_mul, mul_zero]
          · have hC : ¬ (Squarefree (((a / d₁) / l₁) * ((b / d₂) / l₂)) ∧
                Nat.Coprime (((a / d₁) / l₁) * ((b / d₂) / l₂)) (l₁ * l₂)) :=
              fun h => hC1 (hcond_iff.mp h).1
            simp only [eq_false hC, eq_false hC1, ↓reduceIte, zero_mul]
    _ = (∑ d₁ ∈ a.divisors, ∑ l₁ ∈ (a / d₁).divisors, v a d₁ l₁ * ((l₁ : ℝ) / (a : ℝ)) ^ α) *
        (∑ d₂ ∈ b.divisors, ∑ l₂ ∈ (b / d₂).divisors, v b d₂ l₂ * ((l₂ : ℝ) / (b : ℝ)) ^ α) :=
          (Finset.sum_mul_sum _ _ _ _).symm

-- Exact evaluation of W α (p ^ a) for prime p and a ≥ 1

private lemma W_prime_pow (α : ℝ) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    W α (p ^ a) =
      (∑ j ∈ Finset.range a,
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
          ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2)))) +
      ((p : ℝ) ^ (-(a : ℝ) * (α + 1 / 2))) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ +
      ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  unfold W
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  change (∑ j ∈ Finset.range (a + 1),
      ∑ l ∈ (p ^ a / p ^ j).divisors, v (p ^ a) (p ^ j) l * ((l : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) = _
  have hA1 : A (p ^ a) 1 = (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    unfold A
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.filter_singleton]
    have hnd : ¬ p ∣ 1 := hp.not_dvd_one
    simp [hnd]
  have hApow : ∀ k : ℕ, 1 ≤ k → A (p ^ a) (p ^ k) = 1 := by
    intro k hk
    unfold A
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.filter_singleton]
    have hpd : p ∣ p ^ k := dvd_pow_self p (by omega)
    simp [hpd]
  have hinner : ∀ j ∈ Finset.range (a + 1),
      (∑ l ∈ (p ^ a / p ^ j).divisors, v (p ^ a) (p ^ j) l * ((l : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
      if j = a then
        ((p : ℝ) ^ (-(a : ℝ) * (α + 1 / 2))) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹
      else if j = a - 1 then
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
          ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2))) +
        ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹
      else
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
          ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2))) := by
    intro j hj
    have hj_le : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdiv_pa : p ^ a / p ^ j = p ^ (a - j) := Nat.pow_div hj_le hp.pos
    rw [hdiv_pa, Nat.divisors_prime_pow hp, Finset.sum_map]
    change (∑ k ∈ Finset.range (a - j + 1),
        v (p ^ a) (p ^ j) (p ^ k) * (((p ^ k : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) = _
    have hrpow_term : ∀ k : ℕ, k ≤ a →
        (((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((((p ^ k : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
        (p : ℝ) ^ (-(j : ℝ) * (1 / 2 : ℝ) + ((k : ℝ) - (a : ℝ)) * α) := by
      intro k _
      push_cast
      rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_natCast (p : ℝ) a,
          ← Real.rpow_sub hp_pos, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; ring
    by_cases hja : j = a
    · rcases hja with rfl
      simp only [↓reduceIte, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
      unfold v
      dsimp only
      rw [Nat.div_self (pow_pos hp.pos j), Nat.div_one]
      have hcond : Squarefree 1 ∧ Nat.Coprime 1 1 := ⟨squarefree_one, Nat.coprime_one_left 1⟩
      simp only [eq_true hcond, ↓reduceIte, primCount_one, Nat.totient_one, Nat.cast_one, div_one, hA1]
      have hr := hrpow_term 0 (Nat.zero_le j)
      simp only [pow_zero, Nat.cast_one, Nat.cast_zero, zero_sub] at hr
      calc (((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * 1 * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ *
              ((1 : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ α
          = ((((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ α) *
              (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by ring
        _ = ((p : ℝ) ^ (-(j : ℝ) * (1 / 2 : ℝ) + -(j : ℝ) * α)) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by rw [hr]
        _ = ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2))) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by congr 2; ring
    · simp only [hja, ↓reduceIte]
      by_cases hjam1 : j = a - 1
      · simp only [hjam1, ↓reduceIte]
        have hsub1 : a - (a - 1) = 1 := by omega
        rw [hsub1]
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        have ht0 : v (p ^ a) (p ^ (a - 1)) (p ^ 0) * (((p ^ 0 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α =
            ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
          unfold v
          dsimp only
          have hd : p ^ a / p ^ (a - 1) = p := by
            rw [Nat.pow_div (by omega) hp.pos, hsub1, pow_one]
          rw [hd, pow_zero, Nat.div_one]
          have hcond : Squarefree p ∧ Nat.Coprime p 1 := ⟨hp.squarefree, Nat.coprime_one_right p⟩
          simp only [eq_true hcond, ↓reduceIte, primCount_one, Nat.totient_prime hp, hA1]
          rw [Nat.cast_sub hp.one_le, Nat.cast_one]
          have hpow : (((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * (((1 : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
              (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2)) := by
            have hr := hrpow_term 0 (Nat.zero_le a)
            rw [hjam1] at hr
            simp only [pow_zero, Nat.cast_one, Nat.cast_zero, zero_sub] at hr
            rw [hr]
            congr 1
            rw [Nat.cast_sub ha, Nat.cast_one]
            ring
          calc (((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * (1 / ((p : ℝ) - 1)) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ *
                  (((1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α
              = ((((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * (((1 : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α)) /
                  ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by push_cast; ring
            _ = ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
                rw [hpow]
        have ht1 : v (p ^ a) (p ^ (a - 1)) (p ^ 1) * (((p ^ 1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α =
            (primCount (p ^ 1) / (Nat.totient (p ^ 1) : ℝ)) *
              ((p : ℝ) ^ (-((a - 1 : ℕ) : ℝ) * (α + 1 / 2))) := by
          unfold v
          dsimp only
          have hd : p ^ a / p ^ (a - 1) = p ^ 1 := by
            rw [Nat.pow_div (by omega) hp.pos, hsub1]
          rw [hd, Nat.div_self (pow_pos hp.pos 1)]
          have hcond : Squarefree 1 ∧ Nat.Coprime 1 (p ^ 1) := ⟨squarefree_one, Nat.coprime_one_left _⟩
          simp only [eq_true hcond, ↓reduceIte, hApow 1 le_rfl, mul_one]
          have hpow : (((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((((p ^ 1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
              (p : ℝ) ^ (-((a - 1 : ℕ) : ℝ) * (α + 1 / 2)) := by
            have hr := hrpow_term 1 ha
            rw [hjam1] at hr
            rw [hr]
            congr 1
            rw [Nat.cast_sub ha, Nat.cast_one]
            ring
          calc (((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * (primCount (p ^ 1) / (Nat.totient (p ^ 1) : ℝ)) *
                  (((p ^ 1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α
              = (primCount (p ^ 1) / (Nat.totient (p ^ 1) : ℝ)) *
                  ((((p ^ (a - 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((((p ^ 1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α)) := by ring
            _ = _ := by rw [hpow]
        rw [ht0, ht1, add_comm]
      · simp only [hjam1, ↓reduceIte]
        have hge2 : 2 ≤ a - j := by omega
        rw [Finset.sum_eq_single (a - j)]
        · unfold v
          dsimp only
          rw [hdiv_pa, Nat.div_self (pow_pos hp.pos (a - j))]
          have hcond : Squarefree 1 ∧ Nat.Coprime 1 (p ^ (a - j)) := ⟨squarefree_one, Nat.coprime_one_left _⟩
          simp only [eq_true hcond, ↓reduceIte, hApow (a - j) (by omega), mul_one]
          have hr := hrpow_term (a - j) (Nat.sub_le a j)
          have hexp : -(j : ℝ) * (1 / 2 : ℝ) + (((a - j : ℕ) : ℝ) - (a : ℝ)) * α = -(j : ℝ) * (α + 1 / 2) := by
            rw [Nat.cast_sub hj_le]; ring
          rw [hexp] at hr
          calc (((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
                  (((p ^ (a - j) : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α
              = (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
                  ((((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((((p ^ (a - j) : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α)) := by ring
            _ = _ := by rw [hr]
        · intro k hk hkne
          have hk_lt : k < a - j := by
            have := Finset.mem_range.mp hk; omega
          unfold v
          dsimp only
          rw [hdiv_pa, Nat.pow_div hk_lt.le hp.pos]
          have hnot : ¬ (Squarefree (p ^ (a - j - k)) ∧ Nat.Coprime (p ^ (a - j - k)) (p ^ k)) := by
            rintro ⟨hsf, hcop⟩
            by_cases h1 : a - j - k = 1
            · have hk_pos : 1 ≤ k := by omega
              rw [h1, pow_one] at hcop
              have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
              exact hp.not_dvd_one hp1
            · have hge2' : 2 ≤ a - j - k := by omega
              have hpp : p * p ∣ p ^ (a - j - k) := by
                rw [← pow_two]
                exact Nat.pow_dvd_pow p hge2'
              exact hp.not_isUnit (hsf p hpp)
          simp only [eq_false hnot, ↓reduceIte, zero_mul]
        · intro hna
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (a - j))) hna
  rw [Finset.sum_range_succ, hinner a (Finset.mem_range.mpr (Nat.lt_succ_self a))]
  simp only [↓reduceIte]
  have hsum_prev :
      (∑ j ∈ Finset.range a,
        ∑ l ∈ (p ^ a / p ^ j).divisors, v (p ^ a) (p ^ j) l * ((l : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
      (∑ j ∈ Finset.range a,
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
          ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2)))) +
      ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    have h1 :
        (∑ j ∈ Finset.range a,
          ∑ l ∈ (p ^ a / p ^ j).divisors, v (p ^ a) (p ^ j) l * ((l : ℝ) / ((p ^ a : ℕ) : ℝ)) ^ α) =
        ∑ j ∈ Finset.range a,
          ((primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) *
            ((p : ℝ) ^ (-(j : ℝ) * (α + 1 / 2))) +
          if j = a - 1 then
            ((p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * (α + 1 / 2))) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹
          else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < a := Finset.mem_range.mp hj
      rw [hinner j (Finset.mem_range.mpr (by omega))]
      have hne : j ≠ a := by omega
      simp only [hne, ↓reduceIte]
      split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hmem : a - 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
    simp only [hmem, ↓reduceIte]
  rw [hsum_prev]
  ring

-- Part 1: Exact evaluation at α = 1/2 and uniform bound

private lemma W_half_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    W (1 / 2) (p ^ a) =
      1 + ((p : ℝ) ^ (a - 1))⁻¹ * ((2 * Real.sqrt (p : ℝ) - 1) / (Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) - 1) * ((p : ℝ) - 1))) := by
  rw [W_prime_pow (1 / 2) hp ha]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  simp only [h1, mul_one]
  have hsum_j :
      (∑ j ∈ Finset.range a,
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ))) =
      1 - ((p : ℝ) ^ (a - 1))⁻¹ / ((p : ℝ) - 1) := by
    rw [show Finset.range a = Finset.range ((a - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
    have hlast :
        (primCount (p ^ (a - (a - 1))) / (Nat.totient (p ^ (a - (a - 1))) : ℝ)) * (p : ℝ) ^ (-((a - 1 : ℕ) : ℝ)) =
        (1 - 1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (a - 1))⁻¹ := by
      have hs : a - (a - 1) = 1 := by omega
      rw [hs, pow_one, primCount_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
          Real.rpow_neg hp_pos.le, Real.rpow_natCast]
      field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]
      ring
    have hinit :
        (∑ j ∈ Finset.range (a - 1),
          (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ))) =
        1 - ((p : ℝ) ^ (a - 1))⁻¹ := by
      have hterm : ∀ j ∈ Finset.range (a - 1),
          (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ)) =
          ((p : ℝ) ^ j)⁻¹ - ((p : ℝ) ^ (j + 1))⁻¹ := by
        intro j hj
        have hj_lt : j < a - 1 := Finset.mem_range.mp hj
        have hge2 : 2 ≤ a - j := by omega
        rw [primCount_prime_pow_ge_two hp hge2, Nat.totient_prime_pow hp (by omega : 0 < a - j),
            Real.rpow_neg hp_pos.le, Real.rpow_natCast]
        have hsub : a - j - 1 = (a - j - 2) + 1 := by omega
        rw [hsub, pow_succ]
        push_cast [Nat.cast_sub hp.one_le]
        rw [pow_succ]
        have hpj_ne : (p : ℝ) ^ j ≠ 0 := pow_ne_zero j hp_pos.ne'
        have hp2_ne : (p : ℝ) ^ (a - j - 2) ≠ 0 := pow_ne_zero _ hp_pos.ne'
        field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0), hpj_ne, hp2_ne]
        ring
      rw [Finset.sum_congr rfl hterm]
      induction (a - 1) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hinit, hlast]
    ring
  rw [hsum_j]
  set u := Real.sqrt (p : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hp_pos
  have hu_gt1 : 1 < u := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hpow_a : (p : ℝ) ^ (-(a : ℝ)) = ((p : ℝ) ^ (a - 1))⁻¹ * (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, hu_sq]
    have ha1 : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha1, pow_succ]
    rw [mul_inv]
  have hpow_half : (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ)) = ((p : ℝ) ^ (a - 1))⁻¹ * u⁻¹ := by
    have hexp : (1 / 2 : ℝ) - (a : ℝ) = -((a - 1 : ℕ) : ℝ) - (1 / 2 : ℝ) := by
      rw [Nat.cast_sub ha, Nat.cast_one]; ring
    rw [hexp, sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_neg hp_pos.le, Real.rpow_natCast,
        Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
  rw [hpow_a, hpow_half]
  have hp_sub1 : (p : ℝ) - 1 = u ^ 2 - 1 := by rw [hu_sq]
  rw [hp_sub1]
  field_simp [hu_pos.ne', (by linarith : u - 1 ≠ 0), (by nlinarith : u ^ 2 - 1 ≠ 0),
              (pow_ne_zero (a - 1) hp_pos.ne')]
  ring

private lemma inv_sqrt_cube_le_diff (m : ℕ) (hm : 2 ≤ m) :
    ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ ≤ 2 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹) := by
  have ha_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have h1 : 1 ≤ m - 1 := by omega
    exact_mod_cast h1
  have hb_pos : 0 < Real.sqrt (m : ℝ) := by
    apply Real.sqrt_pos.mpr
    have h1 : 0 < m := by omega
    exact_mod_cast h1
  have hab : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
    apply Real.sqrt_le_sqrt
    have h1 : m - 1 ≤ m := by omega
    exact_mod_cast h1
  set a := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b := Real.sqrt (m : ℝ)
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
    dsimp only [a, b]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
  have h2 : (b - a) * (b + a) = 1 := by
    have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    linarith
  have hden : a * b * (b + a) ≤ 2 * b ^ 3 := by
    have hba : b + a ≤ 2 * b := by linarith
    have hab2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb_pos.le
    calc a * b * (b + a) ≤ (b * b) * (2 * b) := mul_le_mul hab2 hba (by linarith) (by positivity)
      _ = 2 * b ^ 3 := by ring
  rw [h1, inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (mul_pos ha_pos hb_pos)]
  have h4 : 1 * (a * b) * (b + a) ≤ 2 * (b - a) * b ^ 3 * (b + a) := by
    calc 1 * (a * b) * (b + a) = a * b * (b + a) := by ring
      _ ≤ 2 * b ^ 3 := hden
      _ = 2 * b ^ 3 * ((b - a) * (b + a)) := by rw [h2]; ring
      _ = 2 * (b - a) * b ^ 3 * (b + a) := by ring
  exact le_of_mul_le_mul_right h4 (by linarith : 0 < b + a)

private lemma sum_Icc_inv_sqrt_cube_le_three (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹) ≤ 3 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm1 : ((Real.sqrt ((1 : ℕ) : ℝ)) ^ 3)⁻¹ = 1 := by norm_num
  rw [hterm1]
  have htel : ∀ N, 1 ≤ N →
      (∑ m ∈ Finset.Icc 2 N, ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹)) =
      1 - (Real.sqrt (N : ℝ))⁻¹ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; ring
  have h1 : (∑ m ∈ Finset.Icc 2 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹) ≤
      ∑ m ∈ Finset.Icc 2 M, 2 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹) :=
    Finset.sum_le_sum fun m hm => inv_sqrt_cube_le_diff m (Finset.mem_Icc.mp hm).1
  rw [← Finset.mul_sum, htel M (Nat.pos_of_ne_zero hM0)] at h1
  have hnonneg : 0 ≤ (Real.sqrt (M : ℝ))⁻¹ := by positivity
  linarith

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

private lemma W_half_prime_pow_le {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    0 ≤ W (1 / 2) (p ^ a) ∧ W (1 / 2) (p ^ a) ≤ 1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹ := by
  rw [W_half_prime_pow hp ha]
  set u := Real.sqrt (p : ℝ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_ge : (4 / 3 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hu_sub1 : (1 / 4 : ℝ) * u ≤ u - 1 := by linarith
  have hp_sub1 : (1 / 2 : ℝ) * u ^ 2 ≤ (p : ℝ) - 1 := by
    rw [Real.sq_sqrt (by linarith)]; linarith
  have hfrac_nonneg : 0 ≤ (2 * u - 1) / (u * (u - 1) * ((p : ℝ) - 1)) := by
    have : 0 < u - 1 := by linarith
    have : 0 < (p : ℝ) - 1 := by linarith
    have : 0 ≤ 2 * u - 1 := by linarith
    positivity
  have hpow_le1 : ((p : ℝ) ^ (a - 1))⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ (a - 1) := one_le_pow₀ (by linarith)
    exact inv_le_one_of_one_le₀ this
  have hpow_nonneg : 0 ≤ ((p : ℝ) ^ (a - 1))⁻¹ := by positivity
  refine ⟨by nlinarith, ?_⟩
  have hfrac_le : (2 * u - 1) / (u * (u - 1) * ((p : ℝ) - 1)) ≤ 16 * (u ^ 3)⁻¹ := by
    have hden_ge : (1 / 8 : ℝ) * u ^ 4 ≤ u * (u - 1) * ((p : ℝ) - 1) := by
      have h1 : (1 / 4 : ℝ) * u * ((1 / 2 : ℝ) * u ^ 2) ≤ (u - 1) * ((p : ℝ) - 1) :=
        mul_le_mul hu_sub1 hp_sub1 (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
      nlinarith
    have hden_pos : 0 < u * (u - 1) * ((p : ℝ) - 1) := by
      have : 0 < u - 1 := by linarith
      have : 0 < (p : ℝ) - 1 := by linarith
      positivity
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  nlinarith

private lemma part1 :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * Real.sqrt ((l : ℝ) / (q : ℝ))) ≤ C := by
  refine ⟨Real.exp 48, fun q hq => ?_⟩
  have heq : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * Real.sqrt ((l : ℝ) / (q : ℝ))) =
      W (1 / 2) q := by
    unfold W
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Real.sqrt_eq_rpow]
  rw [heq]
  have hprod : 0 ≤ W (1 / 2) q ∧ W (1 / 2) q ≤ ∏ p ∈ q.primeFactors, (1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := by
    revert hq
    refine Nat.recOnPosPrimePosCoprime (motive := fun n => 1 ≤ n →
        0 ≤ W (1 / 2) n ∧ W (1 / 2) n ≤ ∏ p ∈ n.primeFactors, (1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹))
        ?_ ?_ ?_ ?_ q
    · intro p k hp hk _
      rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.prod_singleton]
      exact W_half_prime_pow_le hp hk
    · intro h0; omega
    · intro _
      have hW1 : W (1 / 2) 1 = 1 := by
        simp [W, v, primCount_one, A]
      rw [hW1]
      simp
    · intro a b ha hb hcop iha ihb _
      have ⟨ha0, hale⟩ := iha (by omega)
      have ⟨hb0, hble⟩ := ihb (by omega)
      rw [W_mul (1 / 2) (by omega) (by omega) hcop, Nat.primeFactors_mul (by omega) (by omega),
          Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
      refine ⟨mul_nonneg ha0 hb0, mul_le_mul hale hble hb0 ?_⟩
      exact Finset.prod_nonneg fun p _ => by positivity
  have hexp : (∏ p ∈ q.primeFactors, (1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹)) ≤
      Real.exp (16 * ∑ p ∈ q.primeFactors, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := by
    calc (∏ p ∈ q.primeFactors, (1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹))
        ≤ ∏ p ∈ q.primeFactors, Real.exp (16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) :=
          prod_le_prod_of_nonneg q.primeFactors (fun _ _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp (16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹)])
      _ = Real.exp (∑ p ∈ q.primeFactors, 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (16 * ∑ p ∈ q.primeFactors, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := by rw [← Finset.mul_sum]
  have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hsum_le : (∑ p ∈ q.primeFactors, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) ≤ 3 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (sum_Icc_inv_sqrt_cube_le_three q)
  calc W (1 / 2) q
      ≤ ∏ p ∈ q.primeFactors, (1 + 16 * ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := hprod.2
    _ ≤ Real.exp (16 * ∑ p ∈ q.primeFactors, ((Real.sqrt (p : ℝ)) ^ 3)⁻¹) := hexp
    _ ≤ Real.exp 48 := Real.exp_le_exp.mpr (by linarith)

-- Part 2: Local bound W (τ - 1/2) (p ^ a) ≤ 1 + 16 * p ^ (-τ) and Chebyshev dyadic sum

private lemma W_tau_prime_pow_le {τ : ℝ} (hτ1 : 1 / 2 ≤ τ) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    0 ≤ W (τ - 1 / 2) (p ^ a) ∧ W (τ - 1 / 2) (p ^ a) ≤ 1 + 16 * (p : ℝ) ^ (-τ) := by
  rw [W_prime_pow (τ - 1 / 2) hp ha]
  have hτ_eq : τ - 1 / 2 + 1 / 2 = τ := by ring
  simp only [hτ_eq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsq2_ge : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have h1sub_ge : (1 / 4 : ℝ) ≤ 1 - (Real.sqrt (p : ℝ))⁻¹ := by
    have : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsq2_ge
      norm_num at this; exact this
    linarith
  have hinv_le4 : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h1sub_ge
    norm_num at this; exact this
  have h1sub_pos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
  have hinv_pos : 0 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := inv_pos.mpr h1sub_pos
  have hp_sub1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hptau_le : (p : ℝ) ^ (-τ) ≤ 3 / 4 := by
    have h1 : (p : ℝ) ^ (-τ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
    have h3 : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsq2_ge
      norm_num at this; exact this
    linarith
  have hratio_bounds : ∀ r : ℕ, 1 ≤ r →
      0 ≤ primCount (p ^ r) / (Nat.totient (p ^ r) : ℝ) ∧
      primCount (p ^ r) / (Nat.totient (p ^ r) : ℝ) ≤ 1 := by
    intro r hr
    by_cases hr1 : r = 1
    · subst hr1
      rw [pow_one, primCount_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      refine ⟨div_nonneg (by linarith) hp_sub1_pos.le, (div_le_one hp_sub1_pos).mpr (by linarith)⟩
    · have hr2 : 2 ≤ r := by omega
      rw [primCount_prime_pow_ge_two hp hr2, Nat.totient_prime_pow hp (by omega)]
      have hrsub : r - 1 = (r - 2) + 1 := by omega
      rw [hrsub, pow_succ]
      push_cast [Nat.cast_sub hp.one_le]
      have hden_pos : 0 < (p : ℝ) ^ (r - 2) * (p : ℝ) * ((p : ℝ) - 1) := by positivity
      refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      have : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (r - 2) ≤ (p : ℝ) ^ (r - 2) * (p : ℝ) * ((p : ℝ) - 1) := by
        have h1 : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
        have h2 : 0 ≤ (p : ℝ) ^ (r - 2) * ((p : ℝ) - 1) := by positivity
        nlinarith
      exact this
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.range a,
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ) * τ) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hj_lt := Finset.mem_range.mp hj
    exact mul_nonneg (hratio_bounds (a - j) (by omega)).1 (Real.rpow_nonneg hp_pos.le _)
  refine ⟨by positivity, ?_⟩
  -- Bound the sum over j ∈ range a by 1 + 4 * p ^ (-τ)
  have hsum_le :
      (∑ j ∈ Finset.range a,
        (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ) * τ)) ≤
      1 + 4 * (p : ℝ) ^ (-τ) := by
    have h1 :
        (∑ j ∈ Finset.range a,
          (primCount (p ^ (a - j)) / (Nat.totient (p ^ (a - j)) : ℝ)) * (p : ℝ) ^ (-(j : ℝ) * τ)) ≤
        ∑ j ∈ Finset.range a, ((p : ℝ) ^ (-τ)) ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt := Finset.mem_range.mp hj
      have hr1 := (hratio_bounds (a - j) (by omega)).2
      have hpow_eq : (p : ℝ) ^ (-(j : ℝ) * τ) = ((p : ℝ) ^ (-τ)) ^ j := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-τ)) j, ← Real.rpow_mul hp_pos.le]
        congr 1; ring
      rw [hpow_eq]
      have hnn : 0 ≤ ((p : ℝ) ^ (-τ)) ^ j := pow_nonneg (Real.rpow_nonneg hp_pos.le _) j
      nlinarith
    have ha_split : a = (a - 1) + 1 := by omega
    have hgeom : (∑ j ∈ Finset.range a, ((p : ℝ) ^ (-τ)) ^ j) ≤ 1 + 4 * (p : ℝ) ^ (-τ) := by
      rw [ha_split, Finset.sum_range_succ']
      simp only [pow_zero]
      have htail : (∑ j ∈ Finset.range (a - 1), ((p : ℝ) ^ (-τ)) ^ (j + 1)) ≤ 4 * (p : ℝ) ^ (-τ) := by
        have hfac : (∑ j ∈ Finset.range (a - 1), ((p : ℝ) ^ (-τ)) ^ (j + 1)) =
            (p : ℝ) ^ (-τ) * ∑ j ∈ Finset.range (a - 1), ((p : ℝ) ^ (-τ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hfac]
        set z := (p : ℝ) ^ (-τ)
        have hz_lt1 : z < 1 := by linarith
        have hz_pos : 0 < z := Real.rpow_pos_of_pos hp_pos _
        have hgs : (∑ j ∈ Finset.range (a - 1), z ^ j) ≤ 4 := by
          have hmul := geom_sum_mul z (a - 1)
          have h1m : (1 - z) * (∑ j ∈ Finset.range (a - 1), z ^ j) = 1 - z ^ (a - 1) := by linarith
          have hle1 : 1 - z ^ (a - 1) ≤ 1 := by
            have hzn : 0 ≤ z ^ (a - 1) := by positivity
            linarith
          have h1m_ge : 1 / 4 ≤ 1 - z := by linarith
          nlinarith
        nlinarith
      linarith
    linarith
  have hterm2 : (p : ℝ) ^ (-(a : ℝ) * τ) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 4 * (p : ℝ) ^ (-τ) := by
    have hpa_le : (p : ℝ) ^ (-(a : ℝ) * τ) ≤ (p : ℝ) ^ (-τ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hnn : 0 ≤ (p : ℝ) ^ (-(a : ℝ) * τ) := Real.rpow_nonneg hp_pos.le _
    nlinarith
  have hterm3 : (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) / ((p : ℝ) - 1) * (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤
      8 * (p : ℝ) ^ (-τ) := by
    have hexp_le : (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) ≤ (p : ℝ) ^ ((1 / 2 : ℝ) - τ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hsplit : (p : ℝ) ^ ((1 / 2 : ℝ) - τ) = Real.sqrt (p : ℝ) * (p : ℝ) ^ (-τ) := by
      rw [sub_eq_add_neg, Real.rpow_add hp_pos, ← Real.sqrt_eq_rpow]
    have hp_sub1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hdiv_le : (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) / ((p : ℝ) - 1) ≤ 2 * (p : ℝ) ^ (-τ) := by
      have h1 : (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) / ((p : ℝ) - 1) ≤
          (Real.sqrt (p : ℝ) * (p : ℝ) ^ (-τ)) / ((p : ℝ) / 2) := by
        calc (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) / ((p : ℝ) - 1)
            ≤ (Real.sqrt (p : ℝ) * (p : ℝ) ^ (-τ)) / ((p : ℝ) - 1) := by
                rw [← hsplit]; exact div_le_div_of_nonneg_right hexp_le (by linarith)
          _ ≤ (Real.sqrt (p : ℝ) * (p : ℝ) ^ (-τ)) / ((p : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hp_sub1
      have h2 : (Real.sqrt (p : ℝ) * (p : ℝ) ^ (-τ)) / ((p : ℝ) / 2) ≤ 2 * (p : ℝ) ^ (-τ) := by
        have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        rw [div_le_iff₀ (by positivity)]
        have hpt_pos : 0 < (p : ℝ) ^ (-τ) := Real.rpow_pos_of_pos hp_pos _
        nlinarith
      linarith
    have hdiv_nn : 0 ≤ (p : ℝ) ^ ((1 / 2 : ℝ) - (a : ℝ) * τ) / ((p : ℝ) - 1) := by
      have : 0 < (p : ℝ) - 1 := by linarith
      positivity
    nlinarith
  linarith

-- Dyadic Chebyshev bound for ∑_{p ≤ y} p ^ (-τ)

private lemma card_primes_Ioc_dyadic (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      4 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hmul_le :
      (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * Real.log ((2 ^ j : ℕ) : ℝ) ≤
      Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆ Nat.primesBelow (2 ^ (j + 1) + 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hp_pr⟩
      exact Nat.mem_primesBelow.mpr ⟨by have := (Finset.mem_Ioc.mp hIoc).2; omega, hp_pr⟩
    have h1 :
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * Real.log ((2 ^ j : ℕ) : ℝ) =
        ∑ _p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log ((2 ^ j : ℕ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 :
        (∑ _p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log ((2 ^ j : ℕ) : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)
    have h3 :
        (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesBelow (2 ^ (j + 1) + 1), Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le)
    exact le_trans h2 h3
  have htheta : Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hpow_succ : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; ring
  rw [hlog_pow, hpow_succ] at hmul_le
  rw [hlog4, hpow_succ] at htheta
  have hcomb : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      (4 * ((2 ^ j : ℕ) : ℝ)) * Real.log 2 := by linarith
  have hcancel : (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (j : ℝ) ≤
      4 * ((2 ^ j : ℕ) : ℝ) := by
    nlinarith
  exact (le_div_iff₀ hj_pos).mpr hcancel

private lemma sum_r_pow_div_le {r : ℝ} (hr : 1 < r) (K : ℕ) (hK : 1 ≤ K) :
    (∑ j ∈ Finset.Icc 1 K, r ^ j / (j : ℝ)) ≤
      (2 * r / ((r - 1) * Real.log r) + 2 * r / (r - 1)) * (r ^ K / (K : ℝ)) := by
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set M : ℕ := K / 2
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Ioc M K := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M K) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := (Finset.mem_Icc.mp hj1).2
    have := (Finset.mem_Ioc.mp hj2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hgeom_le : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, r ^ j) ≤ r / (r - 1) * r ^ n := by
    intro n
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
      intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    have h1 : (∑ j ∈ Finset.Icc 1 n, r ^ j) ≤ ∑ j ∈ Finset.range (n + 1), r ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hmul := geom_sum_mul r (n + 1)
    have h2 : (∑ j ∈ Finset.range (n + 1), r ^ j) * (r - 1) ≤ r ^ (n + 1) := by linarith
    have h3 : (∑ j ∈ Finset.range (n + 1), r ^ j) ≤ r ^ (n + 1) / (r - 1) :=
      (le_div_iff₀ (by linarith)).mpr h2
    have h4 : r ^ (n + 1) / (r - 1) = r / (r - 1) * r ^ n := by rw [pow_succ]; ring
    linarith
  have hpart1 : (∑ j ∈ Finset.Icc 1 M, r ^ j / (j : ℝ)) ≤
      (2 * r / ((r - 1) * Real.log r)) * (r ^ K / (K : ℝ)) := by
    have h1 : (∑ j ∈ Finset.Icc 1 M, r ^ j / (j : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 M, r ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      exact div_le_self (by positivity) hj1
    have h2 := le_trans h1 (hgeom_le M)
    have hKM : M ≤ K - M := by omega
    have hrKM : (K : ℝ) / 2 * Real.log r ≤ r ^ (K - M) := by
      have hkm_real : (K : ℝ) / 2 ≤ ((K - M : ℕ) : ℝ) := by
        have : K ≤ 2 * (K - M) := by omega
        have : (K : ℝ) ≤ 2 * ((K - M : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hexp := Real.add_one_le_exp (((K - M : ℕ) : ℝ) * Real.log r)
      have hpow_eq : r ^ (K - M) = Real.exp (((K - M : ℕ) : ℝ) * Real.log r) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      rw [hpow_eq]
      nlinarith
    have hrm_le : r ^ M ≤ (2 / Real.log r) * (r ^ K / (K : ℝ)) := by
      have hsplit_pow : r ^ K = r ^ M * r ^ (K - M) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : M ≤ K)]
      rw [hsplit_pow]
      have h1 : r ^ M * ((K : ℝ) / 2 * Real.log r) ≤ r ^ M * r ^ (K - M) :=
        mul_le_mul_of_nonneg_left hrKM (by positivity)
      rw [show (2 / Real.log r) * (r ^ M * r ^ (K - M) / (K : ℝ)) =
          (2 * (r ^ M * r ^ (K - M))) / ((K : ℝ) * Real.log r) by ring]
      rw [le_div_iff₀ (mul_pos hK_pos hlogr_pos)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left hrm_le (show 0 ≤ r / (r - 1) by exact div_nonneg hr_pos.le (by linarith))
    have h4 : r / (r - 1) * ((2 / Real.log r) * (r ^ K / (K : ℝ))) =
        (2 * r / ((r - 1) * Real.log r)) * (r ^ K / (K : ℝ)) := by
      field_simp [(by linarith : r - 1 ≠ 0), hlogr_pos.ne', hK_pos.ne']
    linarith
  have hpart2 : (∑ j ∈ Finset.Ioc M K, r ^ j / (j : ℝ)) ≤ (2 * r / (r - 1)) * (r ^ K / (K : ℝ)) := by
    have h1 : (∑ j ∈ Finset.Ioc M K, r ^ j / (j : ℝ)) ≤
        ∑ j ∈ Finset.Ioc M K, (2 / (K : ℝ)) * r ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_gt := (Finset.mem_Ioc.mp hj).1
      have hK_le_2j : (K : ℝ) ≤ 2 * (j : ℝ) := by
        have : K ≤ 2 * j := by omega
        exact_mod_cast this
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      rw [div_eq_mul_inv, mul_comm (2 / (K : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ hj_pos hK_pos]
      linarith
    rw [← Finset.mul_sum] at h1
    have hsub : Finset.Ioc M K ⊆ Finset.Icc 1 K := by
      intro j hj; rcases Finset.mem_Ioc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h2 : (∑ j ∈ Finset.Ioc M K, r ^ j) ≤ r / (r - 1) * r ^ K :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (hgeom_le K)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / (K : ℝ) by positivity)
    have h4 : 2 / (K : ℝ) * (r / (r - 1) * r ^ K) = (2 * r / (r - 1)) * (r ^ K / (K : ℝ)) := by ring
    linarith
  linarith

private lemma part2 (τ : ℝ) (hτ1 : 1 / 2 ≤ τ) (hτ2 : τ < 1) :
    ∃ C : ℝ, ∀ x : ℝ, Real.exp 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x →
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) ≤
        Real.exp (C * (Real.log x) ^ (1 - τ) / Real.log (Real.log x)) := by
  set r : ℝ := (2 : ℝ) ^ (1 - τ)
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) h1mτ_pos
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B_dyad : ℝ := 1 / Real.log r + 4 * (2 * r / ((r - 1) * Real.log r) + 2 * r / (r - 1))
  set C : ℝ := 16 * (2 * Real.log 2 * B_dyad + 1)
  refine ⟨C, fun x hx q hq hqx => ?_⟩
  have hprod : 0 ≤ W (τ - 1 / 2) q ∧ W (τ - 1 / 2) q ≤ ∏ p ∈ q.primeFactors, (1 + 16 * (p : ℝ) ^ (-τ)) := by
    revert hq
    refine Nat.recOnPosPrimePosCoprime (motive := fun n => 1 ≤ n →
        0 ≤ W (τ - 1 / 2) n ∧ W (τ - 1 / 2) n ≤ ∏ p ∈ n.primeFactors, (1 + 16 * (p : ℝ) ^ (-τ)))
        ?_ ?_ ?_ ?_ q
    · intro p k hp hk _
      rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.prod_singleton]
      exact W_tau_prime_pow_le hτ1 hp hk
    · intro h0; omega
    · intro _
      have hW1 : W (τ - 1 / 2) 1 = 1 := by
        simp [W, v, primCount_one, A]
      rw [hW1]
      simp
    · intro a b ha hb hcop iha ihb _
      have ⟨ha0, hale⟩ := iha (by omega)
      have ⟨hb0, hble⟩ := ihb (by omega)
      rw [W_mul (τ - 1 / 2) (by omega) (by omega) hcop, Nat.primeFactors_mul (by omega) (by omega),
          Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
      refine ⟨mul_nonneg ha0 hb0, mul_le_mul hale hble hb0 ?_⟩
      exact Finset.prod_nonneg fun p _ => by positivity
  change W (τ - 1 / 2) q ≤ _
  have hexp : (∏ p ∈ q.primeFactors, (1 + 16 * (p : ℝ) ^ (-τ))) ≤
      Real.exp (16 * ∑ p ∈ q.primeFactors, (p : ℝ) ^ (-τ)) := by
    calc (∏ p ∈ q.primeFactors, (1 + 16 * (p : ℝ) ^ (-τ)))
        ≤ ∏ p ∈ q.primeFactors, Real.exp (16 * (p : ℝ) ^ (-τ)) :=
          prod_le_prod_of_nonneg q.primeFactors (fun _ _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp (16 * (p : ℝ) ^ (-τ))])
      _ = Real.exp (∑ p ∈ q.primeFactors, 16 * (p : ℝ) ^ (-τ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (16 * ∑ p ∈ q.primeFactors, (p : ℝ) ^ (-τ)) := by rw [← Finset.mul_sum]
  refine le_trans hprod.2 (le_trans hexp (Real.exp_le_exp.mpr ?_))
  set y : ℝ := Real.log x
  have hy_ge2 : 2 ≤ y := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hx
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set P1 : Finset ℕ := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)
  set P2 : Finset ℕ := q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)
  have hsum_split : (∑ p ∈ q.primeFactors, (p : ℝ) ^ (-τ)) =
      (∑ p ∈ P1, (p : ℝ) ^ (-τ)) + (∑ p ∈ P2, (p : ℝ) ^ (-τ)) :=
    (Finset.sum_filter_add_sum_filter_not q.primeFactors (fun p : ℕ => (p : ℝ) ≤ y) (fun p : ℕ => (p : ℝ) ^ (-τ))).symm
  -- Bound P2: p > y
  have hP2_le : (∑ p ∈ P2, (p : ℝ) ^ (-τ)) ≤ y ^ (1 - τ) / Real.log y := by
    have hprod_ge : y ^ P2.card ≤ (q : ℝ) := by
      have h1 : y ^ P2.card = ∏ _p ∈ P2, y := (Finset.prod_const y).symm
      have h2 : (∏ _p ∈ P2, y) ≤ ∏ p ∈ P2, (p : ℝ) :=
        prod_le_prod_of_nonneg P2 (fun _ _ => hy_pos.le)
          (fun p hp => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))
      have h3 : (∏ p ∈ P2, (p : ℝ)) ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
        have hP2_sub : P2 ⊆ q.primeFactors := Finset.filter_subset (fun p : ℕ => ¬ (p : ℝ) ≤ y) q.primeFactors
        rw [← Finset.prod_sdiff hP2_sub]
        have hnn : 0 ≤ ∏ p ∈ P2, (p : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
        have hge1 : 1 ≤ ∏ p ∈ q.primeFactors \ P2, (p : ℝ) := by
          calc (1 : ℝ) = ∏ _p ∈ q.primeFactors \ P2, (1 : ℝ) := (Finset.prod_const_one).symm
            _ ≤ ∏ p ∈ q.primeFactors \ P2, (p : ℝ) :=
              prod_le_prod_of_nonneg _ (fun _ _ => zero_le_one)
                (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_le)
        nlinarith
      have h4 : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      linarith
    have hcard_le : (P2.card : ℝ) ≤ y / Real.log y := by
      have hlog := Real.log_le_log (pow_pos hy_pos _) (le_trans hprod_ge hqx)
      rw [Real.log_pow] at hlog
      exact (le_div_iff₀ hlogy_pos).mpr hlog
    have hterm_le : ∀ p ∈ P2, (p : ℝ) ^ (-τ) ≤ y ^ (-τ) := by
      intro p hp
      have hp_gt : y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos τ)
        (Real.rpow_le_rpow hy_pos.le hp_gt.le (by linarith))
    have hsum1 : (∑ p ∈ P2, (p : ℝ) ^ (-τ)) ≤ (P2.card : ℝ) * y ^ (-τ) := by
      calc (∑ p ∈ P2, (p : ℝ) ^ (-τ)) ≤ ∑ _p ∈ P2, y ^ (-τ) := Finset.sum_le_sum hterm_le
        _ = (P2.card : ℝ) * y ^ (-τ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (P2.card : ℝ) * y ^ (-τ) ≤ (y / Real.log y) * y ^ (-τ) :=
      mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hy_pos.le _)
    have hcomb : (y / Real.log y) * y ^ (-τ) = y ^ (1 - τ) / Real.log y := by
      rw [div_mul_eq_mul_div, sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one]
    linarith
  -- Bound P1: p ≤ y
  have hP1_le : (∑ p ∈ P1, (p : ℝ) ^ (-τ)) ≤ (2 * Real.log 2 * B_dyad) * (y ^ (1 - τ) / Real.log y) := by
    set K : ℕ := ⌊Real.log y / Real.log 2⌋₊
    have hK_ge1 : 1 ≤ K := by
      have h1 : (1 : ℝ) ≤ Real.log y / Real.log 2 := by
        rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) hy_ge2
      exact Nat.le_floor h1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    have h2K_le_y : ((2 ^ K : ℕ) : ℝ) ≤ y := by
      have hfl : (K : ℝ) ≤ Real.log y / Real.log 2 := Nat.floor_le (by positivity)
      have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log y := (le_div_iff₀ hlog2_pos).mp hfl
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hy_pos] at hexp
      have h2K_eq : ((2 ^ K : ℕ) : ℝ) = Real.exp ((K : ℝ) * Real.log 2) := by
        push_cast; rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      linarith
    have hy_lt_2K1 : y < ((2 ^ (K + 1) : ℕ) : ℝ) := by
      have hfl : Real.log y / Real.log 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_lt : Real.log y < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp hfl
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log hy_pos] at hexp
      have h2K1_eq : ((2 ^ (K + 1) : ℕ) : ℝ) = Real.exp (((K + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (K + 1),
            Real.rpow_def_of_pos (by norm_num), mul_comm]
      linarith
    have hP1_sub : P1 ⊆ insert 2 ((Finset.Icc 1 K).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hple⟩
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      by_cases hp2 : p = 2
      · subst hp2; exact Finset.mem_insert_self 2 _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        have hp_ge3 : 3 ≤ p := by have := hp_pr.two_le; omega
        have hp_lt_2K1 : p < 2 ^ (K + 1) := by
          have : (p : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := lt_of_le_of_lt hple hy_lt_2K1
          exact_mod_cast this
        set j : ℕ := Nat.log 2 (p - 1)
        have hj_ge1 : 1 ≤ j := by
          dsimp only [j]
          exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p - 1)
        have h2j_lt : 2 ^ j < p := by
          have : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
          omega
        have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
          have : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
          omega
        have hj_le_K : j ≤ K := by
          by_contra hgt
          have hge : K + 1 ≤ j := by omega
          have : 2 ^ (K + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
          omega
        exact ⟨j, Finset.mem_Icc.mpr ⟨hj_ge1, hj_le_K⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hp_pr⟩⟩
    have hsum_P1 :
        (∑ p ∈ P1, (p : ℝ) ^ (-τ)) ≤
        (2 : ℝ) ^ (-τ) + ∑ j ∈ Finset.Icc 1 K,
          ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-τ) := by
      have h1 : (∑ p ∈ P1, (p : ℝ) ^ (-τ)) ≤
          ∑ p ∈ insert 2 ((Finset.Icc 1 K).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)),
            (p : ℝ) ^ (-τ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hP1_sub (fun _ _ _ => by positivity)
      have h2_nmem : 2 ∉ (Finset.Icc 1 K).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, h2mem⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2mem).1).1
        have : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
        omega
      rw [Finset.sum_insert h2_nmem] at h1
      have hdisj_dyad : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
          (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
        have h2' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [Finset.sum_biUnion hdisj_dyad] at h1
      norm_num at h1
      exact h1
    have h2tau_le1 : (2 : ℝ) ^ (-τ) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by linarith))
    have hblock : ∀ j ∈ Finset.Icc 1 K,
        (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-τ)) ≤
        4 * (r ^ j / (j : ℝ)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have h1 : (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-τ)) ≤
          (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-τ) := by
        calc _ ≤ ∑ _p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((2 ^ j : ℕ) : ℝ) ^ (-τ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              rw [Real.rpow_neg (by positivity), Real.rpow_neg h2j_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos h2j_pos τ)
                (Real.rpow_le_rpow h2j_pos.le (by exact_mod_cast hgt.le) (by linarith))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_right (card_primes_Ioc_dyadic j hj1) (Real.rpow_nonneg h2j_pos.le (-τ))
      have h3 : (4 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-τ) = 4 * (r ^ j / (j : ℝ)) := by
        have hpow_eq : ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-τ) = r ^ j := by
          dsimp only [r]
          calc ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-τ)
              = ((2 ^ j : ℕ) : ℝ) ^ (1 : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-τ) := by rw [Real.rpow_one]
            _ = ((2 ^ j : ℕ) : ℝ) ^ (1 + (-τ)) := (Real.rpow_add h2j_pos _ _).symm
            _ = ((2 : ℝ) ^ (j : ℝ)) ^ (1 - τ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j, ← sub_eq_add_neg]
            _ = (2 : ℝ) ^ ((j : ℝ) * (1 - τ)) := (Real.rpow_mul (by norm_num) _ _).symm
            _ = ((2 : ℝ) ^ (1 - τ)) ^ (j : ℝ) := by
                rw [mul_comm, Real.rpow_mul (by norm_num)]
            _ = ((2 : ℝ) ^ (1 - τ)) ^ j := Real.rpow_natCast _ j
        calc (4 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-τ)
            = 4 * ((((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-τ)) / (j : ℝ)) := by ring
          _ = 4 * (r ^ j / (j : ℝ)) := by rw [hpow_eq]
      linarith
    have hsum_dyad :
        (∑ p ∈ P1, (p : ℝ) ^ (-τ)) ≤ B_dyad * (r ^ K / (K : ℝ)) := by
      have h1 : (∑ j ∈ Finset.Icc 1 K,
          ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-τ)) ≤
          4 * ∑ j ∈ Finset.Icc 1 K, r ^ j / (j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hblock
      have h2 := sum_r_pow_div_le hr_gt1 K hK_ge1
      have h1_le : (1 : ℝ) ≤ (1 / Real.log r) * (r ^ K / (K : ℝ)) := by
        have hexp := Real.add_one_le_exp ((K : ℝ) * Real.log r)
        have hpow_eq : r ^ K = Real.exp ((K : ℝ) * Real.log r) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        rw [← hpow_eq] at hexp
        rw [show (1 / Real.log r) * (r ^ K / (K : ℝ)) = r ^ K / ((K : ℝ) * Real.log r) by ring]
        rw [one_le_div (mul_pos hK_pos hlogr_pos)]
        linarith
      dsimp only [B_dyad]
      linarith
    have hrK_le : r ^ K ≤ y ^ (1 - τ) := by
      have hrK_eq : r ^ K = ((2 ^ K : ℕ) : ℝ) ^ (1 - τ) := by
        dsimp only [r]
        push_cast
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - τ)) K, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hrK_eq]
      exact Real.rpow_le_rpow (by positivity) h2K_le_y h1mτ_pos.le
    have hinvK_le : (K : ℝ)⁻¹ ≤ 2 * Real.log 2 / Real.log y := by
      have hfl : Real.log y / Real.log 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      have hlogy_le : Real.log y ≤ 2 * (K : ℝ) * Real.log 2 := by
        have h1 : Real.log y < ((K : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hfl
        nlinarith
      rw [inv_eq_one_div, div_le_div_iff₀ hK_pos hlogy_pos]
      linarith
    have hfrac_le : r ^ K / (K : ℝ) ≤ (2 * Real.log 2) * (y ^ (1 - τ) / Real.log y) := by
      rw [div_eq_mul_inv]
      have h1 : r ^ K * (K : ℝ)⁻¹ ≤ y ^ (1 - τ) * (2 * Real.log 2 / Real.log y) :=
        mul_le_mul hrK_le hinvK_le (by positivity) (by positivity)
      have h2 : y ^ (1 - τ) * (2 * Real.log 2 / Real.log y) = (2 * Real.log 2) * (y ^ (1 - τ) / Real.log y) := by
        ring
      linarith
    have hB_pos : 0 ≤ B_dyad := by
      dsimp only [B_dyad]
      have : 0 < r - 1 := by linarith
      positivity
    have hfinal := mul_le_mul_of_nonneg_left hfrac_le hB_pos
    linarith
  have htotal : 16 * (∑ p ∈ q.primeFactors, (p : ℝ) ^ (-τ)) ≤ C * y ^ (1 - τ) / Real.log y := by
    rw [hsum_split]
    dsimp only [C]
    have : 16 * ((2 * Real.log 2 * B_dyad) * (y ^ (1 - τ) / Real.log y) + y ^ (1 - τ) / Real.log y) =
        16 * (2 * Real.log 2 * B_dyad + 1) * y ^ (1 - τ) / Real.log y := by ring
    linarith
  exact htotal

end Conjectures.NegMoments.RationalArcTwistedWeight_aux

theorem Conjectures.NegMoments.RationalArcTwistedWeight :
    letI := Classical.propDecidable; let primCount (l : ℕ) : ℝ := ∑ d ∈ l.divisors, (ArithmeticFunction.moebius (l / d) : ℝ) * (Nat.totient d : ℝ); let A (q l : ℕ) : ℝ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹; let v (q d l : ℕ) : ℝ := let h := q / d; if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then ((d : ℝ) ^ (-(1 / 2 : ℝ))) * (primCount l / (Nat.totient h : ℝ)) * A q l else 0; (∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * Real.sqrt ((l : ℝ) / (q : ℝ))) ≤ C) ∧ (∀ τ : ℝ, 1 / 2 ≤ τ → τ < 1 → ∃ C : ℝ, ∀ x : ℝ, Real.exp 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x → (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, v q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) ≤ Real.exp (C * (Real.log x) ^ (1 - τ) / Real.log (Real.log x))) := by
  classical
  refine ⟨?_, fun τ hτ1 hτ2 => ?_⟩
  · convert Conjectures.NegMoments.RationalArcTwistedWeight_aux.part1
    simp only [Conjectures.NegMoments.RationalArcTwistedWeight_aux.v,
      Conjectures.NegMoments.RationalArcTwistedWeight_aux.primCount,
      Conjectures.NegMoments.RationalArcTwistedWeight_aux.A]
    split_ifs
    · congr 1; refine Finset.prod_congr ?_ (fun _ _ => rfl); ext; simp
    · rfl
  · convert Conjectures.NegMoments.RationalArcTwistedWeight_aux.part2 τ hτ1 hτ2
    simp only [Conjectures.NegMoments.RationalArcTwistedWeight_aux.v,
      Conjectures.NegMoments.RationalArcTwistedWeight_aux.primCount,
      Conjectures.NegMoments.RationalArcTwistedWeight_aux.A]
    split_ifs
    · congr 1; refine Finset.prod_congr ?_ (fun _ _ => rfl); ext; simp
    · rfl
