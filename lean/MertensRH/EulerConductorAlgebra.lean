import MertensRH.GramRows
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Multiplicative conductor algebra, without analytic inputs. -/
namespace MertensRH
open Finset ArithmeticFunction

noncomputable def totientAF : ArithmeticFunction ℝ :=
  ⟨fun n => (Nat.totient n : ℝ), by simp⟩
noncomputable def primitiveAF : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * totientAF
noncomputable def eulerBase : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => 1 - (Real.sqrt p)⁻¹)

noncomputable def A_ql (q l : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt p)⁻¹)⁻¹

private theorem totient_mult : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF], ?_⟩
  intro m n h
  change (Nat.totient (m * n) : ℝ) = _
  rw [Nat.totient_mul h, Nat.cast_mul]
  rfl

private theorem primitive_mult : primitiveAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.mul totient_mult

private theorem base_mult : eulerBase.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem primitiveAF_eq (q : ℕ) : primitiveAF q = primitiveCount q := by
  rw [primitiveAF, ArithmeticFunction.mul_apply]
  change (∑ x ∈ q.divisorsAntidiagonal,
    (ArithmeticFunction.moebius x.1 : ℝ) * (Nat.totient x.2 : ℝ)) = _
  rw [Nat.sum_divisorsAntidiagonal' (fun x y =>
    (ArithmeticFunction.moebius x : ℝ) * (Nat.totient y : ℝ))]
  rfl

theorem primitiveCount_one : primitiveCount 1 = 1 := by
  rw [← primitiveAF_eq]
  exact primitive_mult.map_one

theorem primitiveCount_mul {m n : ℕ} (h : Nat.Coprime m n) :
    primitiveCount (m * n) = primitiveCount m * primitiveCount n := by
  simp only [← primitiveAF_eq]
  exact primitive_mult.map_mul_of_coprime h

theorem primitiveCount_sum (q : ℕ) : ∑ d ∈ q.divisors, primitiveCount d = Nat.totient q := by
  simp only [← primitiveAF_eq]
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have he : primitiveAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = totientAF := by
    rw [primitiveAF, mul_right_comm, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [he]
  rfl

private theorem euler_factor_pos {p : ℕ} (hp : Nat.Prime p) :
    0 < 1 - (Real.sqrt p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hp1)
  have hi : (Real.sqrt p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  linarith only [hi]

theorem eulerBase_pos {q : ℕ} (hq : q ≠ 0) : 0 < eulerBase q := by
  rw [eulerBase, ArithmeticFunction.prodPrimeFactors_apply hq]
  exact prod_pos (fun p hp => euler_factor_pos (Nat.prime_of_mem_primeFactors hp))

theorem A_ql_eq_div {q l : ℕ} (hq : q ≠ 0) (hl : l ∣ q) :
    A_ql q l = eulerBase l / eulerBase q := by
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hq hl
  have hsub := Nat.primeFactors_mono hl hq
  have hf : q.primeFactors.filter (fun p => ¬p ∣ l) = q.primeFactors \ l.primeFactors := by
    ext p
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hp, hpl⟩
      exact ⟨hp, fun h => hpl (Nat.dvd_of_mem_primeFactors h)⟩
    · rintro ⟨hp, hpl⟩
      exact ⟨hp, fun h => hpl (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, h, hl0⟩)⟩
  have hs : (∏ p ∈ q.primeFactors \ l.primeFactors, (1 - (Real.sqrt p)⁻¹)) *
      eulerBase l = eulerBase q := by
    simpa only [eulerBase, ArithmeticFunction.prodPrimeFactors_apply hl0,
      ArithmeticFunction.prodPrimeFactors_apply hq] using
      Finset.prod_sdiff (s₁ := l.primeFactors) (s₂ := q.primeFactors)
        (f := fun p : ℕ => 1 - (Real.sqrt (p : ℝ))⁻¹) hsub
  unfold A_ql
  rw [hf, Finset.prod_inv_distrib]
  apply (eq_div_iff (eulerBase_pos hq).ne').mpr
  rw [← hs]
  have hp : (∏ p ∈ q.primeFactors \ l.primeFactors, (1 - (Real.sqrt p)⁻¹)) ≠ 0 :=
    (prod_pos fun p hp => euler_factor_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

private theorem weighted_local {p m : ℕ} (hp : Nat.Prime p) :
    ((primitiveAF.pmul eulerBase) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
      (p ^ m) = 1 + (1 - (Real.sqrt p)⁻¹) * ((Nat.totient (p ^ m) : ℝ) - 1) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [ArithmeticFunction.pmul_apply]
  rw [sum_range_succ']
  have hb (i : ℕ) : eulerBase (p ^ (i + 1)) = 1 - (Real.sqrt p)⁻¹ := by
    rw [eulerBase, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
  simp_rw [hb]
  rw [← sum_mul]
  have hs := primitiveCount_sum (p ^ m)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ'] at hs
  simp only [← primitiveAF_eq] at hs
  have h0 : primitiveAF (p ^ 0) = 1 := by simpa using primitive_mult.map_one
  have h1 : eulerBase (p ^ 0) = 1 := by simpa using base_mult.map_one
  rw [h0] at hs
  rw [h0, h1]
  rw [show (∑ x ∈ range m, primitiveAF (p ^ (x + 1))) =
    (Nat.totient (p ^ m) : ℝ) - 1 by linarith only [hs]]
  ring

/-- Exact conductor-grouped Euler identity, including q = 1 and empty top families. -/
theorem euler_divisor_weight_identity {q : ℕ} (hq : 1 ≤ q) :
    (∑ l ∈ q.divisors, (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) =
      ∏ p ∈ q.primeFactors,
        (1 + 1 / ((Nat.totient (p ^ (q.factorization p)) : ℝ) * (Real.sqrt p - 1))) := by
  have hq0 : q ≠ 0 := by omega
  let W := (primitiveAF.pmul eulerBase) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hW : W.IsMultiplicative :=
    (primitive_mult.pmul base_mult).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hsum : (∑ l ∈ q.divisors, (primitiveCount l / (Nat.totient q : ℝ)) * A_ql q l) =
      W q / (eulerBase q * (Nat.totient q : ℝ)) := by
    change _ = ((primitiveAF.pmul eulerBase) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) q / _
    rw [ArithmeticFunction.coe_mul_zeta_apply, sum_div]
    apply sum_congr rfl
    intro l hl
    rw [A_ql_eq_div hq0 (Nat.dvd_of_mem_divisors hl),
      ArithmeticFunction.pmul_apply, primitiveAF_eq]
    ring
  rw [hsum, hW.multiplicative_factorization W hq0,
    Nat.prod_factorization_eq_prod_primeFactors,
    eulerBase, ArithmeticFunction.prodPrimeFactors_apply hq0]
  have hphi : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors,
      (Nat.totient (p ^ q.factorization p) : ℝ) := by
    change totientAF q = _
    rw [totient_mult.multiplicative_factorization totientAF hq0,
      Nat.prod_factorization_eq_prod_primeFactors]
    rfl
  rw [hphi, ← prod_mul_distrib, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsq : 1 < Real.sqrt p :=
    (Real.lt_sqrt (by norm_num)).mpr (by exact_mod_cast hprime.one_lt)
  have htot : (Nat.totient (p ^ q.factorization p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hprime.pos _)).ne'
  change ((primitiveAF.pmul eulerBase) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (p ^ q.factorization p) / _ = _
  rw [weighted_local hprime]
  field_simp
  nlinarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]

end MertensRH
