import MertensRH.StartingPoint
import MertensRH.SchurGramDensityFree
import MertensRH.BlockEnvelopeOptimality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Conditional conclusions; supplying the actual zeta inputs is a separate task. -/
namespace MertensRH

lemma perronExponent_pos {r : ℝ} (p : PerronMertensInputs r) : 0 < perronExponent p := by
  have hr := p.moment.constants.r_pos
  have hK := p.K_nonneg
  have hM := momentConstant_nonneg p.moment.constants
  have hN := p.numeratorCost_nonneg
  unfold perronExponent
  have hp : 0 ≤ (r + 1) ^ (r + 1) := Real.rpow_nonneg (by linarith only [hr]) _
  positivity

theorem z11_generalized_mobius_rh {r : ℝ} (p : PerronMertensInputs r)
    (hcoeff : p.coeff = generalizedMobius r) :
    ∃ C0 > 0, ∃ Cr > 0, ∃ x0 > 1, ∀ x ≥ x0,
      |summatory (generalizedMobius r) x - hankelMain r p.hankelKernel x| ≤
        C0 * Real.sqrt x * Real.exp (Cr * (Real.log x) ^ (r / (r + 1)) /
          Real.log (Real.log x)) := by
  obtain ⟨x0, hx0, hstart⟩ := exists_perron_start p
  refine ⟨4 * p.C0, by have ht := p.C0_pos; positivity,
    perronExponent p, perronExponent_pos p, x0, hx0, ?_⟩
  intro x hx
  obtain ⟨hx1, hX, hlogX, ha⟩ := hstart x hx
  have hb := perron_balanced_bound p hx1 hX hlogX ha
  rw [hcoeff] at hb
  convert hb using 1
  unfold contourScale
  congr 2
  ring

lemma contourScale_one (X : ℝ) : contourScale 1 X = Real.sqrt X / Real.log X := by
  unfold contourScale
  norm_num only [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
  rw [Real.sqrt_eq_rpow]

theorem z11_classical_mertens_rh (p : PerronMertensInputs 1)
    (hcoeff : p.coeff = fun n => (ArithmeticFunction.moebius n : ℝ)) :
    ∃ C0 > 0, ∃ C > 0, ∃ x0 > 1, ∀ x ≥ x0,
      |mertens x| ≤ C0 * Real.sqrt x *
        Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
  obtain ⟨x0, hx0, hstart⟩ := exists_perron_start p
  refine ⟨4 * p.C0, by have ht := p.C0_pos; positivity,
    perronExponent p, perronExponent_pos p, x0, hx0, ?_⟩
  intro x hx
  obtain ⟨hx1, hX, hlogX, ha⟩ := hstart x hx
  have hb := perron_balanced_bound p hx1 hX hlogX ha
  rw [hcoeff, hankelMain_one, sub_zero, contourScale_one] at hb
  change |mertens x| ≤ _ at hb
  convert hb using 1
  congr 2
  ring

/-- The numerator is explicitly identified with zeta(2s); its pole margin is positive. -/
structure LiouvillePoleMarginInputs where
  perron : PerronMertensInputs 1
  coefficients_eq : perron.coeff = fun n => (ArithmeticFunction.liouville n : ℝ)
  numerator_eq : ∀ a t : ℝ, perron.numerator a t =
    perron.moment.zeta ((1 + 2 * Real.exp (-a) : ℝ) + (2 * t : ℝ) * Complex.I)

theorem z11_liouville_rh (p : LiouvillePoleMarginInputs) :
    ∃ C0 > 0, ∃ C > 0, ∃ x0 > 1, ∀ x ≥ x0,
      |liouvilleSum x| ≤ C0 * Real.sqrt x *
        Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
  obtain ⟨x0, hx0, hstart⟩ := exists_perron_start p.perron
  refine ⟨4 * p.perron.C0, by have ht := p.perron.C0_pos; positivity,
    perronExponent p.perron, perronExponent_pos p.perron, x0, hx0, ?_⟩
  intro x hx
  obtain ⟨hx1, hX, hlogX, ha⟩ := hstart x hx
  have hb := perron_balanced_bound p.perron hx1 hX hlogX ha
  rw [p.coefficients_eq, hankelMain_one, sub_zero, contourScale_one] at hb
  change |liouvilleSum x| ≤ _ at hb
  convert hb using 1
  congr 2
  ring

end MertensRH
