import MertensRH.EndToEndClosures
import Conjectures.NegMoments.SupercriticalSingleModulusMoment
import Conjectures.NegMoments.ShortIntervalMellinKernel
import Conjectures.NegMoments.ExpsumRationalAndArcClosure
import Conjectures.NegMoments.ExpsumShortIntervalGrhClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: nap.
End-to-end interface-free closures for all remaining clauses of Theorem 1.7
under `DirichletGRH`:
- Reduced rational frequencies `|T_g(x, a/q)|` (both the sharpened
  `X (log(2q))^{1/4}` factor and the `X^{5/4}` manuscript corollary).
- Major-arc exponential sums `|T_g(x, a/q + β)|` for `q ≤ J = ⌊√x / log x⌋`
  and `|β| ≤ 1 / (q J)` (both the sharpened secondary exponent `1/2 + 3/100 + ε`
  and the `1/2 + 7/200 + ε` manuscript corollary).
- Short-interval all-frequency exponential sums `|T_g(x + y, α) - T_g(x, α)|`
  for fixed `1/2 < φ < 1` (`y = x^φ`), uniformly for `√x ≤ y ≤ x`, and uniform
  `o(y)` cancellation down to `y ≥ √x exp(A √(log x) / log log x)` for `A > 2C`.
-/

namespace MertensRH
open Finset

/-- Theorem 1.7 (Dirichlet GRH, sharpened): reduced rational exponential sum bound
`|T_g(x, a/q)| ≪ √(qx) min(exp(C √X / log X), X (log(2q))^{1/4} exp(C X / log(2q)))`
for all `q ≥ 1` and coprime `a : ℤ`. -/
theorem thm1_7_expsum_rational_grh (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).1

/-- Theorem 1.7 (Dirichlet GRH, manuscript `X^{5/4}` form): reduced rational exponential
sum bound `|T_g(x, a/q)| ≪ √(qx) min(exp(C √X / log X), X^{5/4} exp(C X / log(2q)))`. -/
theorem thm1_7_expsum_rational_grh_five_fourths (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.1

/-- Theorem 1.7 (Dirichlet GRH, sharpened secondary exponent `1/2 + 3/100 + ε`):
major-arc exponential sum bound for `q ≤ J = ⌊√x / log x⌋` and `|β| ≤ 1 / (q J)`. -/
theorem thm1_7_expsum_major_arc_grh (hGRH : DirichletGRH) (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 3 / 100 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.2.1 ε hε

/-- Theorem 1.7 (Dirichlet GRH, manuscript secondary exponent `1/2 + 7/200 + ε`):
major-arc exponential sum bound for `q ≤ J = ⌊√x / log x⌋` and `|β| ≤ 1 / (q J)`. -/
theorem thm1_7_expsum_major_arc_grh_seven_200 (hGRH : DirichletGRH) (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 7 / 200 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.2.2 ε hε

/-- Theorem 1.7 (Dirichlet GRH): fixed-`φ` short-interval all-frequency exponential sum bound
for `1/2 < φ < 1` and `y = x^φ`. -/
theorem thm1_7_expsum_short_interval_fixed_phi_grh (hGRH : DirichletGRH)
    (φ : ℝ) (hφ0 : (1 / 2 : ℝ) < φ) (hφ1 : φ < 1) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x α : ℝ, x0 ≤ x →
        let y : ℝ := x ^ φ
        let X : ℝ := Real.log x
        let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
          Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X)
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs :=
  (Conjectures.NegMoments.ExpsumShortIntervalGrhClosure hGRH).1 φ hφ0 hφ1

/-- Theorem 1.7 (Dirichlet GRH): uniform short-interval all-frequency exponential sum bound
for all `√x ≤ y ≤ x` and all `α ∈ ℝ`. -/
theorem thm1_7_expsum_short_interval_uniform_grh (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x y α : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
          Real.exp (C * Real.sqrt X / Real.log X)
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs :=
  (Conjectures.NegMoments.ExpsumShortIntervalGrhClosure hGRH).2.1

/-- Theorem 1.7 (Dirichlet GRH): uniform `o(y)` short-interval exponential sum cancellation
down to `y ≥ √x exp(A √(log x) / log log x)` for every fixed `A > 2C`. -/
theorem thm1_7_expsum_short_interval_littleO_grh (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 * C < A → ∀ ε : ℝ, 0 < ε →
      ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
        ∀ x y α : ℝ, x0 ≤ x →
          Real.sqrt x * Real.exp (A * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤ y →
          y ≤ x →
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y ∧
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y :=
  (Conjectures.NegMoments.ExpsumShortIntervalGrhClosure hGRH).2.2

end MertensRH
