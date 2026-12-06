import MertensRH.EulerConductorAlgebra
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Arithmetic density bounds for nonempty primitive families. -/
namespace MertensRH
open Finset

private lemma primitive_prime_step {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    primitiveCount (p ^ (k + 1)) =
      (Nat.totient (p ^ (k + 1)) : ℝ) - Nat.totient (p ^ k) := by
  have hs := primitiveCount_sum (p ^ (k + 1))
  have ht := primitiveCount_sum (p ^ k)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ] at hs
  rw [Nat.sum_divisors_prime_pow hp] at ht
  rw [ht] at hs
  linarith only [hs]

theorem primitiveCount_prime {p : ℕ} (hp : Nat.Prime p) :
    primitiveCount p = (p : ℝ) - 2 := by
  have h := primitive_prime_step hp 0
  simp only [Nat.zero_add, pow_one, pow_zero, Nat.totient_one, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one] at h
  linarith only [h]

theorem primitiveCount_prime_pow {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    primitiveCount (p ^ (m + 2)) = (p : ℝ) ^ m * ((p : ℝ) - 1) ^ 2 := by
  have h := primitive_prime_step hp (m + 1)
  rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp] at h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one] at h
  rw [h, pow_succ]
  ring

theorem primitiveCount_factorization {q : ℕ} (hq : q ≠ 0) :
    primitiveCount q = ∏ p ∈ q.primeFactors, primitiveCount (p ^ q.factorization p) := by
  have ht : totientAF.IsMultiplicative := by
    refine ⟨by simp [totientAF], ?_⟩
    intro a b hab
    change (Nat.totient (a * b) : ℝ) = _
    rw [Nat.totient_mul hab, Nat.cast_mul]
    rfl
  have hm : primitiveAF.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.intCast.mul ht
  simp only [← primitiveAF_eq]
  rw [hm.multiplicative_factorization primitiveAF hq,
    Nat.prod_factorization_eq_prod_primeFactors]

private lemma primitive_prime_pow_nonneg {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    0 ≤ primitiveCount (p ^ m) := by
  rcases m with _ | (_ | m)
  · simp only [pow_zero, primitiveCount_one]; norm_num
  · rw [pow_one, primitiveCount_prime hp]
    have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith only [hh]
  · rw [primitiveCount_prime_pow hp m]
    positivity

theorem primitiveCount_nonneg (q : ℕ) : 0 ≤ primitiveCount q := by
  by_cases hq : q = 0
  · simp [hq, primitiveCount]
  rw [primitiveCount_factorization hq]
  exact prod_nonneg (fun p hp => primitive_prime_pow_nonneg
    (Nat.prime_of_mem_primeFactors hp) _)

private lemma factorial_card_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    s.card.factorial ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => (hmax a h).false
    have hs' : ∀ p ∈ s, 0 < p := fun p hp => hs p (mem_insert_of_mem hp)
    have hsub : s ⊆ Ico 1 a := fun p hp => mem_Ico.mpr ⟨hs' p hp, hmax p hp⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have ha0 := hs a (mem_insert_self a s)
    have hc' : s.card + 1 ≤ a := by omega
    rw [card_insert_of_notMem ha, Nat.factorial_succ, prod_insert ha]
    exact Nat.mul_le_mul hc' (ih hs')

theorem omega_factorial_le {q : ℕ} (hq : q ≠ 0) :
    q.primeFactors.card.factorial ≤ q :=
  (factorial_card_le_prod q.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q))

private lemma odd_ratio_product_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) :
    (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 2)) ≤ 2 * s.card + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => (hmax a h).false
    have hs' : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1 :=
      fun p hp => hs p (mem_insert_of_mem hp)
    have ha' := hs a (mem_insert_self a s)
    have hinj : Set.InjOn (fun p : ℕ => p / 2) s := by
      intro p hp q hq heq
      have hp' := (hs' p hp).2
      have hq' := (hs' q hq).2
      change p / 2 = q / 2 at heq
      omega
    have hsub : s.image (fun p => p / 2) ⊆ Ico 1 (a / 2) := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      have hp' := hs' p hp
      have hpa := hmax p hp
      apply mem_Ico.mpr
      omega
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Ico] at hc
    have hac : 2 * s.card + 3 ≤ a := by omega
    have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha'.1
    have hcR : 2 * (s.card : ℝ) + 3 ≤ a := by exact_mod_cast hac
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((a : ℝ) / ((a : ℝ) - 2)) * (2 * (s.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hs') (div_nonneg (by positivity) (by linarith only [haR]))
      _ ≤ 2 * ((s.card : ℝ) + 1) + 1 := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith only [haR] : (0 : ℝ) < a - 2)).mpr
        nlinarith only [hcR]

private noncomputable def primeRatio (p : ℕ) : ℝ := if p = 2 then 4 else p / ((p : ℝ) - 2)

private lemma primeRatio_product_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, primeRatio p) ≤ 4 * (2 * s.card + 1) := by
  let t := s.erase 2
  have ht : ∀ p ∈ t, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hp2, hps⟩ := mem_erase.mp hp
    have hprime := hs p hps
    exact ⟨by have hh := hprime.two_le; omega,
      hprime.eq_two_or_odd.resolve_left hp2⟩
  have heq : (∏ p ∈ t, primeRatio p) =
      ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 2) := by
    apply prod_congr rfl
    intro p hp
    exact ite_eq_right (mem_erase.mp hp).1
  have hbound : (∏ p ∈ t, primeRatio p) ≤ 2 * s.card + 1 := by
    rw [heq]
    have hcard : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_erase_le
    exact (odd_ratio_product_le t ht).trans (by linarith only [hcard])
  by_cases h2 : 2 ∈ s
  · have hsEq : s = insert 2 t := (insert_erase h2).symm
    conv_lhs => rw [hsEq, prod_insert (notMem_erase 2 s)]
    change 4 * (∏ p ∈ t, primeRatio p) ≤ _
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  · have htEq : t = s := erase_eq_of_notMem h2
    rw [htEq] at hbound
    nlinarith only [hbound, (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]

private lemma prime_power_ratio_le {p m : ℕ} (hp : Nat.Prime p)
    (hm : 0 < m) (hP : 0 < primitiveCount (p ^ m)) :
    ((p : ℝ) ^ m) / primitiveCount (p ^ m) ≤ primeRatio p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hp2 : p = 2
  · subst p
    rcases m with _ | (_ | m)
    · omega
    · simp [primitiveCount_prime Nat.prime_two] at hP
    · rw [primitiveCount_prime_pow Nat.prime_two m]
      simp only [Nat.cast_ofNat, primeRatio, ite_true]
      norm_num
      rw [pow_add (2 : ℝ) m 2]
      field_simp
      norm_num
  · have hp3 : (3 : ℝ) ≤ p := by
      have hh : 3 ≤ p := by have hh := hp.two_le; omega
      exact_mod_cast hh
    rw [primeRatio, ite_eq_right hp2]
    rcases m with _ | (_ | m)
    · omega
    · simp only [Nat.zero_add, pow_one, primitiveCount_prime hp]
      exact le_rfl
    · rw [primitiveCount_prime_pow hp m] at hP ⊢
      rw [pow_add (p : ℝ) m 2]
      apply (div_le_iff₀ hP).mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by linarith only [hp3] : (0 : ℝ) < p - 2)).mpr
      nlinarith only [mul_nonneg (pow_nonneg hp0.le m) hp0.le]

/-- Uniform arithmetic density bound, including arbitrarily large prime powers. -/
theorem primitive_density_le {q : ℕ} (hq : q ≠ 0) (hP : 0 < primitiveCount q) :
    (q : ℝ) / primitiveCount q ≤ 4 * (2 * q.primeFactors.card + 1) := by
  have hfact := primitiveCount_factorization hq
  have hlocal : ∀ p ∈ q.primeFactors, 0 < primitiveCount (p ^ q.factorization p) := by
    intro p hp
    have hn : (∏ p ∈ q.primeFactors, primitiveCount (p ^ q.factorization p)) ≠ 0 := by
      rw [← hfact]
      exact hP.ne'
    have hne := (prod_ne_zero_iff.mp hn) p hp
    exact lt_of_le_of_ne (primitiveCount_nonneg _) hne.symm
  calc
    _ = ∏ p ∈ q.primeFactors,
        ((p : ℝ) ^ q.factorization p) / primitiveCount (p ^ q.factorization p) := by
      rw [prod_div_distrib, ← hfact]
      congr 1
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hq
    _ ≤ ∏ p ∈ q.primeFactors, primeRatio p := by
      apply prod_le_prod₀
      · intro p hp
        exact div_nonneg (by positivity) (hlocal p hp).le
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        exact prime_power_ratio_le hprime
          (hprime.factorization_pos_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)) (hlocal p hp)
    _ ≤ _ := primeRatio_product_le q.primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem squarefreeMass_eq_primeFactors (q : ℕ) :
    squarefreeMass q = (2 : ℝ) ^ q.primeFactors.card := by
  unfold squarefreeMass
  rw [Nat.factors_eq]
  rfl

end MertensRH
