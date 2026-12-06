import MertensRH.GramRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Z8 (25), with the exact finite-length budget. -/
namespace MertensRH
open Finset

/-- Only character orthogonality / the Gram identity is an external input here. -/
structure PrimitiveGramInputs (q : ℕ) (S : Finset ℕ) (meanSquare : (ℕ → ℂ) → ℝ) : Prop where
  units : ∀ n ∈ S, Nat.Coprime n q
  nonnegative : ∀ a, 0 ≤ meanSquare a
  identity : ∀ a, meanSquare a = (∑ m ∈ S, ∑ n ∈ S,
    gramEntry q m n * (a m * star (a n)).re) / primitiveCount q

lemma gram_full_row {q N n : ℕ} {S : Finset ℕ} (hq : q ≠ 0)
    (hS : S ⊆ Icc 1 N) (hn : n ∈ S) (hphi : 0 < primitiveCount q) :
    ∑ m ∈ S, |gramEntry q m n| ≤ primitiveCount q + (N : ℝ) * squarefreeMass q := by
  have he := sum_erase_add S (fun m => |gramEntry q m n|) hn
  rw [gram_diagonal, abs_of_pos hphi] at he
  have hr := gram_row_budget hq hS hn
  linarith only [he, hr]

theorem schur_gram_bound {q N : ℕ} {S : Finset ℕ} {meanSquare : (ℕ → ℂ) → ℝ}
    (h : PrimitiveGramInputs q S meanSquare) (hq : q ≠ 0)
    (hS : S ⊆ Icc 1 N) (hphi : 0 < primitiveCount q) (a : ℕ → ℂ) :
    meanSquare a ≤ (1 + (N : ℝ) * squarefreeMass q / primitiveCount q) *
      ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hpoint (m n : ℕ) : gramEntry q m n * (a m * star (a n)).re ≤
      |gramEntry q m n| * ‖a m‖ * ‖a n‖ := by
    calc
      _ ≤ |gramEntry q m n * (a m * star (a n)).re| := le_abs_self _
      _ = |gramEntry q m n| * |(a m * star (a n)).re| := abs_mul _ _
      _ ≤ |gramEntry q m n| * ‖a m * star (a n)‖ := by
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ = _ := by rw [norm_mul, norm_star]; ring
  have hp := sum_le_sum (s := S) fun m _ => sum_le_sum (s := S) fun n _ => hpoint m n
  have hschur := schur_quadratic_on S (fun m n => |gramEntry q m n|) (fun m => ‖a m‖)
    (primitiveCount q + (N : ℝ) * squarefreeMass q) (fun _ _ => abs_nonneg _)
    (fun m n => by rw [gram_symmetric q m n])
    (fun n hn => by
      simpa only [gram_symmetric q n] using gram_full_row hq hS hn hphi)
  rw [h.identity]
  apply (div_le_iff₀ hphi).mpr
  have hsum := hp.trans hschur
  convert hsum using 1; field_simp

/-- Exact sufficient budget; valid for every nonempty conductor, including composites. -/
theorem single_conductor_density_free {q N : ℕ} {S : Finset ℕ}
    {meanSquare : (ℕ → ℂ) → ℝ} (h : PrimitiveGramInputs q S meanSquare)
    (hq : 3 ≤ q) (hS : S ⊆ Icc 1 N) (hphi : 0 < primitiveCount q)
    (hshort : (N : ℝ) * squarefreeMass q ≤ primitiveCount q) (a : ℕ → ℂ) :
    meanSquare a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hbudget : (N : ℝ) * squarefreeMass q / primitiveCount q ≤ 1 :=
    (div_le_one hphi).mpr hshort
  have hb := schur_gram_bound h (by omega : q ≠ 0) hS hphi a
  have he : 0 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith only [hb, mul_nonneg (by linarith only [hbudget] :
    0 ≤ 1 - (N : ℝ) * squarefreeMass q / primitiveCount q) he]

/-- The arithmetic estimate needed to turn the logarithmic length into the exact budget.
The audit proves this eventually, not uniformly for all q ≥ 3. -/
structure ConductorLengthInput (q : ℕ) (ell : ℝ) : Prop where
  overhead : squarefreeMass q / primitiveCount q ≤
    Real.exp ((4 / 5 : ℝ) * Real.log q / ell) / q

theorem logarithmic_length_budget {q N : ℕ} {ell : ℝ}
    (hq : 0 < q) (hphi : 0 < primitiveCount q) (h : ConductorLengthInput q ell)
    (hN : (N : ℝ) ≤ (q : ℝ) * Real.exp (-((4 / 5 : ℝ) * Real.log q / ell))) :
    (N : ℝ) * squarefreeMass q ≤ primitiveCount q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmul := mul_le_mul hN h.overhead (div_nonneg (by unfold squarefreeMass; positivity) hphi.le)
    (by positivity : (0 : ℝ) ≤ (q : ℝ) * Real.exp (-((4 / 5 : ℝ) * Real.log q / ell)))
  have he : ((q : ℝ) * Real.exp (-((4 / 5 : ℝ) * Real.log q / ell))) *
      (Real.exp ((4 / 5 : ℝ) * Real.log q / ell) / q) = 1 := by
    rw [Real.exp_neg]; field_simp
  rw [he] at hmul
  apply (div_le_one hphi).mp
  convert hmul using 1; ring

noncomputable def shorteningMargin : ℝ := ((4 / 5 : ℝ) - Real.log 2) / 3
lemma shorteningMargin_pos : 0 < shorteningMargin := by
  unfold shorteningMargin
  linarith only [log_two_lt_four_fifths]

/-- The exact algebraic use of the two eventual arithmetic estimates in Z8 §5.
The hypotheses are respectively the distinct-prime-factor estimate and the
primitive-density estimate; neither is silently asserted for small conductors. -/
theorem conductor_overhead_from_log_estimates {q : ℕ} {ell : ℝ}
    (hq : 3 ≤ q) (hell : 0 < ell) (hphi : 0 < primitiveCount q)
    (hprimes : Real.log (squarefreeMass q) ≤
      (Real.log 2 + shorteningMargin) * Real.log q / ell)
    (hdensity : Real.log ((q : ℝ) / primitiveCount q) ≤
      shorteningMargin * Real.log q / ell) : ConductorLengthInput q ell := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hm : 0 < squarefreeMass q := by unfold squarefreeMass; positivity
  have hp := (Real.log_le_iff_le_exp hm).mp hprimes
  have hd := (Real.log_le_iff_le_exp (div_pos hqr hphi)).mp hdensity
  have hmul := mul_le_mul hp hd (div_nonneg hqr.le hphi.le) (Real.exp_nonneg _)
  have hcoef : Real.log 2 + 2 * shorteningMargin ≤ (4 / 5 : ℝ) := by
    unfold shorteningMargin
    linarith only [log_two_lt_four_fifths]
  have he : Real.exp ((Real.log 2 + shorteningMargin) * Real.log q / ell) *
      Real.exp (shorteningMargin * Real.log q / ell) ≤
        Real.exp ((4 / 5 : ℝ) * Real.log q / ell) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hcoef (div_nonneg (Real.log_pos hq1).le hell.le)
    linear_combination ht
  constructor
  have hb := hmul.trans he
  apply (le_div_iff₀ hqr).mpr
  convert hb using 1; field_simp

end MertensRH
