import MertensRH.SingleLine
import MertensRH.ArithmeticCoefficients
import MertensRH.HankelTruncation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

/-! Author: Anon. Explicit Perron/contour hypotheses, then a proved balance reduction. -/
namespace MertensRH

/-- The four contour contributions remain honest analytic hypotheses.
The vertical estimate consumes the *whole* family of single-line moment bounds.
The numerator estimate also covers the zeta(2s) factor for Liouville. -/
structure PerronMertensInputs (r : ℝ) where
  moment : SingleLineMomentInputs r
  coeff : ℕ → ℝ
  hankelKernel : ℝ → ℝ
  C0 : ℝ
  K : ℝ
  numeratorCost : ℝ
  C0_pos : 0 < C0
  K_nonneg : 0 ≤ K
  numeratorCost_nonneg : 0 ≤ numeratorCost
  numerator : ℝ → ℝ → ℂ
  numerator_bound : ∀ a ≥ goodThreshold moment.constants, ∀ t : ℝ,
    ‖numerator a t‖ ≤ Real.exp (numeratorCost * E r a)
  truncation : ℝ → ℝ → ℝ
  vertical : ℝ → ℝ → ℝ
  top : ℝ → ℝ → ℝ
  hankelError : ℝ → ℝ → ℝ
  assembly : ∀ x > 1, ∀ a ≥ goodThreshold moment.constants,
    |summatory coeff x - hankelMain r hankelKernel x| ≤
      C0 * (truncation a x + vertical a x + top a x + hankelError a x)
  truncation_bound : ∀ x > 1, ∀ a ≥ goodThreshold moment.constants,
    truncation a x ≤ Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) + K * E r a)
  top_bound : ∀ x > 1, ∀ a ≥ goodThreshold moment.constants,
    top a x ≤ Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) + K * E r a)
  hankel_bound : ∀ x > 1, ∀ a ≥ goodThreshold moment.constants,
    hankelError a x ≤ Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) + K * E r a)
  vertical_bound : ∀ x > 1, ∀ a ≥ goodThreshold moment.constants, ∀ M : ℝ, 0 ≤ M →
    (∀ T ≥ 10, E r a ≤ Real.log T → negativeMoment moment.zeta r a T ≤ Real.exp (M * E r a)) →
    (∀ t : ℝ, ‖numerator a t‖ ≤ Real.exp (numeratorCost * E r a)) →
    vertical a x ≤ Real.sqrt x *
      Real.exp (Real.log x * Real.exp (-a) + (K + M + numeratorCost) * E r a)

noncomputable def perronExponent {r : ℝ} (p : PerronMertensInputs r) : ℝ :=
  1 + (p.K + momentConstant p.moment.constants + p.numeratorCost) * (r + 1) ^ (r + 1)

theorem perron_reduction {r x a : ℝ} (p : PerronMertensInputs r) (hx : 1 < x)
    (ha : goodThreshold p.moment.constants ≤ a) :
    |summatory p.coeff x - hankelMain r p.hankelKernel x| ≤
      (4 * p.C0) * Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) +
        (p.K + momentConstant p.moment.constants + p.numeratorCost) * E r a) := by
  have hM : 0 ≤ momentConstant p.moment.constants := momentConstant_nonneg p.moment.constants
  have hlarge (T : ℝ) (hT : 10 ≤ T) (hy : E r a ≤ Real.log T) :
      negativeMoment p.moment.zeta r a T ≤ Real.exp (momentConstant p.moment.constants * E r a) :=
    z11_single_line_negative_moment p.moment ha hT hy
  have hv : p.vertical a x ≤ Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) +
      (p.K + momentConstant p.moment.constants + p.numeratorCost) * E r a) :=
    p.vertical_bound x hx a ha (momentConstant p.moment.constants) hM hlarge (p.numerator_bound a ha)
  have hc : p.K * E r a ≤
      (p.K + momentConstant p.moment.constants + p.numeratorCost) * E r a := by
    have hm := mul_nonneg (add_nonneg hM p.numeratorCost_nonneg) (E_pos r a).le
    nlinarith only [hm]
  have hb : Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) + p.K * E r a) ≤
      Real.sqrt x * Real.exp (Real.log x * Real.exp (-a) +
        (p.K + momentConstant p.moment.constants + p.numeratorCost) * E r a) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hc])) (Real.sqrt_nonneg x)
  have ht := (p.truncation_bound x hx a ha).trans hb
  have htop := (p.top_bound x hx a ha).trans hb
  have hh := (p.hankel_bound x hx a ha).trans hb
  have hs := p.assembly x hx a ha
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ht hv) htop) hh) p.C0_pos.le
  linear_combination hs + hsum

theorem perron_balanced_bound {r x : ℝ} (p : PerronMertensInputs r)
    (hx : 1 < x) (hX : 1 < Real.log x) (hlogX : 1 ≤ Real.log (Real.log x))
    (ha : goodThreshold p.moment.constants ≤ optimalA r (Real.log x)) :
    |summatory p.coeff x - hankelMain r p.hankelKernel x| ≤
      (4 * p.C0) * Real.sqrt x * Real.exp (perronExponent p * contourScale r (Real.log x)) := by
  have hr := p.moment.constants.r_pos
  have hb := perron_reduction p hx ha
  have hfirst := contour_balance_first hr hX
  have hsecond := contour_balance_upper hr hX hlogX
  have hcoef : 0 ≤ p.K + momentConstant p.moment.constants + p.numeratorCost :=
    add_nonneg (add_nonneg p.K_nonneg (momentConstant_nonneg _)) p.numeratorCost_nonneg
  have hm := mul_le_mul_of_nonneg_left hsecond hcoef
  have hex : Real.log x * Real.exp (-optimalA r (Real.log x)) +
      (p.K + momentConstant p.moment.constants + p.numeratorCost) * E r (optimalA r (Real.log x)) ≤
        perronExponent p * contourScale r (Real.log x) := by
    rw [hfirst]
    unfold perronExponent
    nlinarith only [hm]
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) p.C0_pos.le) (Real.sqrt_nonneg x)))

end MertensRH
