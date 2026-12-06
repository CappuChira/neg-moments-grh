import MertensRH.ContourBalance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Finite Euler coefficients and the explicitly signed Hankel main term. -/
namespace MertensRH
open Finset MeasureTheory Set

noncomputable def generalizedMobius (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (-1 : ℝ) ^ (n.factorization p) * Ring.choose r (n.factorization p)

noncomputable def summatory (coeff : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), coeff n
noncomputable def mertens (x : ℝ) : ℝ :=
  summatory (fun n => (ArithmeticFunction.moebius n : ℝ)) x
noncomputable def liouvilleSum (x : ℝ) : ℝ :=
  summatory (fun n => (ArithmeticFunction.liouville n : ℝ)) x

noncomputable def hankelMain (r : ℝ) (Z : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-Real.sin (Real.pi * r) / Real.pi) * x *
    (∫ u : ℝ in Set.Icc 0 (1 / 2 : ℝ),
      Real.exp (-Real.log x * u) * u ^ r * Z (1 - u))

theorem hankelMain_one (Z : ℝ → ℝ) (x : ℝ) : hankelMain 1 Z x = 0 := by
  simp [hankelMain]

theorem hankelMain_nat (n : ℕ) (Z : ℝ → ℝ) (x : ℝ) : hankelMain n Z x = 0 := by
  unfold hankelMain
  rw [mul_comm Real.pi (n : ℝ), Real.sin_nat_mul_pi]
  simp

theorem generalizedMobius_one (r : ℝ) : generalizedMobius r 1 = 1 := by
  simp [generalizedMobius]

theorem generalizedMobius_at_one (n : ℕ) :
    generalizedMobius 1 n = (ArithmeticFunction.moebius n : ℝ) := by
  by_cases hn : n = 0
  · subst n; simp [generalizedMobius]
  rw [generalizedMobius, ite_eq_right hn]
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    have hprod : (∏ p ∈ n.primeFactors,
        (-1 : ℝ) ^ (n.factorization p) * Ring.choose (1 : ℝ) (n.factorization p)) =
        (-1 : ℝ) ^ n.primeFactors.card := by
      calc
        _ = ∏ _p ∈ n.primeFactors, (-1 : ℝ) := by
          apply prod_congr rfl
          intro p hp
          rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)]
          norm_num [Ring.choose_natCast]
        _ = _ := by simp
    rw [hprod]
    have hcard : n.primeFactors.card = ArithmeticFunction.cardFactors n :=
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors.symm.trans
        ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsf)
    rw [hcard]
    push_cast
    rfl
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
    have hnot : ¬∀ p, n.factorization p ≤ 1 := by
      intro h; exact hsf ((Nat.squarefree_iff_factorization_le_one hn).mpr h)
    push Not at hnot
    obtain ⟨p, hp⟩ := hnot
    have hpmem : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    apply prod_eq_zero_iff.mpr
    refine ⟨p, hpmem, ?_⟩
    have hchoose : Ring.choose (1 : ℝ) (n.factorization p) = 0 := by
      have ht := Ring.choose_natCast (R := ℝ) 1 (n.factorization p)
      simpa only [Nat.cast_one, Nat.choose_eq_zero_of_lt hp, Nat.cast_zero] using ht
    rw [hchoose, mul_zero]

theorem liouville_pole_margin (a : ℝ) :
    (1 / 2 : ℝ) < 1 / 2 + Real.exp (-a) ∧
      1 < 2 * (1 / 2 + Real.exp (-a)) := by
  have h := Real.exp_pos (-a)
  constructor <;> linarith only [h]

end MertensRH
