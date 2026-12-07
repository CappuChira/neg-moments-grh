import Mathlib
import Conjectures.NegMoments.FejerFourierHybridIdentity
import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import Conjectures.NegMoments.ShortWindowStoppingAlgebra
import Conjectures.NegMoments.SingleModulusHybridMoment

/-!
Sharp critical-endpoint negative moment `I_{-1/2}(η, T) ≍_c η^{-1/4}` under RH
(Theorem 1.1(i)).

Attribution: Proof architecture adapted from Visio-Vanitas/neg-moments-grh
(SPDX-License-Identifier: Apache-2.0, paper/sections/moments.tex), reusing
verified halving-tree polynomial machinery from
Conjectures.NegMoments.SingleModulusHybridMoment and q = 1 Fejer window
identity from Conjectures.NegMoments.FejerFourierHybridIdentity.
-/

namespace CriticalEndpointZeta

open MeasureTheory Set Filter Real Complex Finset
open scoped BigOperators Topology

open private SingleModulusHybrid.sum_inv_sq_Icc_le
  SingleModulusHybrid.sum_higher_primePow_le
  SingleModulusHybrid.gwWeight_eq_bs
  SingleModulusHybrid.primeAmp_eq_exp_div_sqrt
  SingleModulusHybrid.primeAmp_sq_eq_exp_div
  SingleModulusHybrid.gw_sum_split
  SingleModulusHybrid.gwTerm_prime
  SingleModulusHybrid.gwTerm_prime_sq
  SingleModulusHybrid.SVal_eq_sum_PLayer
  SingleModulusHybrid.residual_short_sq_le
  SingleModulusHybrid.residual_long_sq_le
  SingleModulusHybrid.PLong0_disjoint_PLayer
  SingleModulusHybrid.PLongJ_disjoint_PLayer
  SingleModulusHybrid.dirSuppBound_UOv
  SingleModulusHybrid.dirSuppBound_ULong0
  SingleModulusHybrid.dirSuppBound_ULongJ
  SingleModulusHybrid.dirSmooth_linear_sum
  SingleModulusHybrid.weighted_tail_thresholds
  SingleModulusHybrid.weighted_tail_m0_prep
  SingleModulusHybrid.section4_thresholds
  SingleModulusHybrid.compact_layer_cake_single
  SingleModulusHybrid.integrableOn_ite_continuous
  SingleModulusHybrid.BPoly_support_ge_one
  SingleModulusHybrid.BPolyLin_suppBound
  SingleModulusHybrid.PLayer_pred_disjoint_QLayer
  SingleModulusHybrid.measurableSet_GoodBlocks
  from Conjectures.NegMoments.SingleModulusHybridMoment

open SingleModulusHybrid

/-! ### Part A: Halving-tree upper bound for q = 1 (riemannZeta) -/

lemma charOne_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

noncomputable def zetaAvg (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in Icc T (2 * T), f t

noncomputable def zEval (t : ℝ) (F : ℕ →₀ ℂ) : ℂ :=
  dirEval 1 (1 : DirichletCharacter ℂ 1) t F

private lemma zeta_log_spacing {T : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnT : (n : ℝ) ≤ T) (hmT : (m : ℝ) ≤ T) (hne : n ≠ m) :
    (1 : ℝ) ≤ 2 * T * |Real.log ((n : ℝ) / m)| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hT0 : 0 < T := lt_of_lt_of_le hn0 hnT
  have haux : ∀ {a b : ℕ}, 0 < a → a < b → (b : ℝ) ≤ T →
      (1 : ℝ) ≤ 2 * T * Real.log ((b : ℝ) / a) := by
    intro a b ha hab hbT
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
    have hba1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : a + 1 ≤ b := hab
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    have hlog : ((b : ℝ) - a) / b ≤ Real.log ((b : ℝ) / a) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      rw [Real.log_div ha0.ne' hb0.ne'] at h1
      rw [Real.log_div hb0.ne' ha0.ne']
      have hsub : 1 - (a : ℝ) / b = ((b : ℝ) - a) / b := by field_simp [hb0.ne']
      linarith
    have h1 : (1 : ℝ) / T ≤ Real.log ((b : ℝ) / a) := by
      calc (1 : ℝ) / T ≤ ((b : ℝ) - a) / b := by
            rw [div_le_div_iff₀ hT0 hb0]; nlinarith
        _ ≤ Real.log ((b : ℝ) / a) := hlog
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * T)
    rw [show 2 * T * (1 / T) = 2 by field_simp [hT0.ne']] at hm1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : Real.log ((n : ℝ) / m) = -Real.log ((m : ℝ) / n) := by
      rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
    rw [hneg, abs_neg, abs_of_pos (Real.log_pos (by rw [one_lt_div hn0]; exact_mod_cast hlt))]
    exact haux hn hlt hmT
  · rw [abs_of_pos (Real.log_pos (by rw [one_lt_div hm0]; exact_mod_cast hgt))]
    exact haux hm hgt hnT

private lemma zeta_hard_window (T : ℝ) (hT : 1 ≤ T) (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ T) :
    (∫ t in Icc T (2 * T), ‖∑ n ∈ S, c n * dirWave n t‖ ^ 2) ≤
      (16 * Real.pi * T) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  have hT0 : 0 < T := by linarith
  have hf := Conjectures.NegMoments.FejerFourierHybridIdentity 1 T T S c le_rfl hT
    (fun n hn => ⟨(hS n hn).1, Nat.coprime_one_right _⟩)
  dsimp only at hf
  have hu : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
    ext χ
    have he : χ = 1 := Subsingleton.elim _ _
    rw [Finset.mem_filter, Finset.mem_singleton, he]
    simp only [Finset.mem_univ, DirichletCharacter.isPrimitive_one_level_one, and_self]
  let W (u : ℝ) : ℝ := Real.sinc (u / 4) ^ 2
  have hw (u : ℝ) : (if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2) = W u := by
    by_cases h : u = 0 <;> simp [h, W, Real.sinc]
  simp only [hu, Finset.sum_singleton, charOne_apply, mul_one, hw] at hf
  have hdiag : (1 / (4 * Real.pi * T)) *
      (∫ t : ℝ, W ((t - T) / T) * ‖∑ n ∈ S, c n * dirWave n t‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
    refine hf.trans ?_
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show 0 < m by linarith [(hS m hm).1]).ne'
      simp only [Nat.divisors_one, Finset.sum_singleton, one_dvd, ite_true, Nat.div_one,
        ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.cast_one, Int.cast_one, one_mul,
        div_self hm0, Real.log_one, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one]
      change ((c m * dirWave m T) * (starRingEnd ℂ) (c m * dirWave m T)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul,
        norm_dirWave (hS m hm).1, mul_one]
    · intro n hn hne
      have hsp := zeta_log_spacing (hS n hn).1 (hS m hm).1 (hS n hn).2 (hS m hm).2 hne
      rw [max_eq_left (by linarith : 1 - 2 * T * |Real.log ((n : ℝ) / m)| ≤ 0)]
      simp
    · simp [hm]
  let g (t : ℝ) : ℝ := W ((t - T) / T) * ‖∑ n ∈ S, c n * dirWave n t‖ ^ 2
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by dsimp [g, W]; positivity
  have hcont_p : Continuous (fun t => ∑ n ∈ S, c n * dirWave n t) :=
    continuous_finsetSum S fun n hn => continuous_const.mul (continuous_dirWave (hS n hn).1)
  by_cases hz : ∑ n ∈ S, ‖c n‖ ^ 2 = 0
  · have hc0 : ∀ n ∈ S, c n = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun n (_ : n ∈ S) => sq_nonneg ‖c n‖)).mp hz
      exact fun n hn => norm_eq_zero.mp (sq_eq_zero_iff.mp (h n hn))
    have hp0 : ∀ t, (∑ n ∈ S, c n * dirWave n t) = 0 := fun t => Finset.sum_eq_zero fun n hn => by simp [hc0 n hn]
    simp [hp0, hz]
  have hi : Integrable g := by
    by_contra h
    apply hz
    change _ * (∫ t, g t) = _ at hdiag
    simpa [integral_undef h] using hdiag.symm
  have hw_lo : ∀ u : ℝ, |u| ≤ 1 → (1 / 4 : ℝ) ≤ W u := fun u hu => by
    have hb : |u / 4| < Real.pi / 2 := by rw [abs_div]; norm_num; linarith [Real.pi_gt_three]
    have hc := Real.cos_le_sinc hb
    have hh := Real.one_sub_sq_div_two_le_cos (x := u / 4)
    have hsq : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u, mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
    unfold W
    nlinarith [sq_nonneg (Real.sinc (u / 4) - 1 / 2)]
  have hbound : (∫ t in Icc T (2 * T), (1 / 4 : ℝ) * ‖∑ n ∈ S, c n * dirWave n t‖ ^ 2) ≤ ∫ t, g t := by
    refine le_trans ?_ (setIntegral_le_integral (s := Icc T (2 * T)) hi (Eventually.of_forall hg_nn))
    refine setIntegral_mono_on
      ((continuous_const.mul (hcont_p.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
      hi.integrableOn measurableSet_Icc fun t ht => ?_
    refine mul_le_mul_of_nonneg_right (hw_lo _ ?_) (sq_nonneg _)
    exact abs_le.mpr ⟨(le_div_iff₀ hT0).mpr (by linarith [ht.1]), (div_le_iff₀ hT0).mpr (by linarith [ht.2])⟩
  rw [integral_const_mul] at hbound
  change _ * (∫ t, g t) = _ at hdiag
  field_simp [hT0.ne', Real.pi_ne_zero] at hdiag
  nlinarith only [hdiag, hbound]

lemma zEval_eq_sum (t : ℝ) (F : ℕ →₀ ℂ) :
    zEval t F = ∑ n ∈ F.support, F n * dirWave n t := by
  unfold zEval dirEval
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [charOne_apply, mul_one]

lemma zetaAvg_dirEval_le {T : ℝ} (hT : 1 ≤ T) (F : ℕ →₀ ℂ) (hF : DirSuppBound F T) :
    zetaAvg T (fun t => ‖zEval t F‖ ^ 2) ≤ 16 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hw := zeta_hard_window T hT F.support F (fun n hn => hF n hn)
  unfold zetaAvg
  simp_rw [zEval_eq_sum]
  calc (1 / T) * ∫ t in Icc T (2 * T), ‖∑ n ∈ F.support, F n * dirWave n t‖ ^ 2
      ≤ (1 / T) * ((16 * Real.pi * T) * ∑ n ∈ F.support, ‖F n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 16 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
        field_simp [hT0.ne']

lemma zeta_ne_zero_of_rh (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero
  · intro hz
    have hre := rh s hz (by
      rintro ⟨n, rfl⟩
      simp at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]) h1
    linarith

lemma lineS_ne_one {η t : ℝ} (ht : t ≠ 0) : lineS η t ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [lineS] at him
  exact ht him

noncomputable def zY (η t : ℝ) : ℝ :=
  -Real.log ‖riemannZeta (lineS η t)‖

noncomputable def zS (D η : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  SVal D η (-1) i (1 : DirichletCharacter ℂ 1) t

noncomputable def zR (D η : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  zY η t - (zS D η i t).re

lemma continuousOn_zY (rh : RiemannHypothesis) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ContinuousOn (zY η) (Icc T (2 * T)) := by
  unfold zY
  refine ContinuousOn.neg ?_
  refine ContinuousOn.log ?_ (fun t ht => ?_)
  · refine ContinuousOn.norm ?_
    have hcont : Continuous (fun t : ℝ => lineS η t) := by unfold lineS; fun_prop
    exact differentiableOn_riemannZeta.continuousOn.comp hcont.continuousOn
      (fun t ht => lineS_ne_one (by linarith [ht.1]))
  · exact norm_ne_zero_iff.mpr (zeta_ne_zero_of_rh rh (by simp [lineS]; linarith))

lemma continuousOn_zR (rh : RiemannHypothesis) {T D η : ℝ} (hT : 0 < T) (hD : 10 ≤ D)
    (hη : 0 < η) (i : ℕ) :
    ContinuousOn (zR D η i) (Icc T (2 * T)) := by
  unfold zR zS
  exact (continuousOn_zY rh hT hη).sub
    (Complex.continuous_re.comp (continuous_SVal hD η (-1) i 1)).continuousOn

lemma zetaAvg_mono {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc T (2 * T))) (hg : IntegrableOn g (Icc T (2 * T)))
    (hfg : ∀ t ∈ Icc T (2 * T), f t ≤ g t) :
    zetaAvg T f ≤ zetaAvg T g := by
  unfold zetaAvg
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_Icc hfg) (by positivity)

lemma zetaAvg_add {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc T (2 * T))) (hg : IntegrableOn g (Icc T (2 * T))) :
    zetaAvg T (fun t => f t + g t) = zetaAvg T f + zetaAvg T g := by
  unfold zetaAvg
  rw [integral_add hf hg, mul_add]

lemma zetaAvg_finset_sum {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Icc T (2 * T))) :
    zetaAvg T (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, zetaAvg T (f i) := by
  unfold zetaAvg
  rw [integral_finsetSum s hf, Finset.mul_sum]

lemma zetaAvg_const_mul {T : ℝ} (c : ℝ) (f : ℝ → ℝ) :
    zetaAvg T (fun t => c * f t) = c * zetaAvg T f := by
  unfold zetaAvg
  rw [integral_const_mul]; ring

lemma zetaAvg_markov {T τ : ℝ} (hT : 1 ≤ T) (hτ : 0 < τ)
    (P U : ℕ →₀ ℂ) (m : ℕ)
    (hP : ∀ n ∈ P.support, 1 ≤ n) (hU : ∀ n ∈ U.support, 1 ≤ n)
    (hsupp : DirSuppBound (dirMul P (dirPow U m)) T) :
    zetaAvg T (fun t => if τ < ‖zEval t U‖ then ‖zEval t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * (16 * Real.pi * ∑ n ∈ (dirMul P (dirPow U m)).support,
        ‖dirMul P (dirPow U m) n‖ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hcontP : Continuous (fun t => ‖zEval t P‖ ^ 2) :=
    (continuous_dirEval (1 : DirichletCharacter ℂ 1) hP).norm.pow 2
  have hcontU : Continuous (fun t => ‖zEval t U‖) :=
    (continuous_dirEval (1 : DirichletCharacter ℂ 1) hU).norm
  have hsupp_1 : ∀ n ∈ (dirMul P (dirPow U m)).support, 1 ≤ n := fun n hn => (hsupp n hn).1
  have hcontM : Continuous (fun t => ‖zEval t (dirMul P (dirPow U m))‖ ^ 2) :=
    (continuous_dirEval (1 : DirichletCharacter ℂ 1) hsupp_1).norm.pow 2
  have hint_lhs : IntegrableOn (fun t => if τ < ‖zEval t U‖ then ‖zEval t P‖ ^ 2 else 0)
      (Icc T (2 * T)) := by
    have heq : (fun t => if τ < ‖zEval t U‖ then ‖zEval t P‖ ^ 2 else 0) =
        Set.indicator {t : ℝ | τ < ‖zEval t U‖} (fun t => ‖zEval t P‖ ^ 2) := by
      ext t; simp [Set.indicator]
    rw [heq]
    exact (hcontP.continuousOn.integrableOn_compact isCompact_Icc).indicator
      (isOpen_lt continuous_const hcontU).measurableSet
  have hint_rhs : IntegrableOn (fun t => (1 / τ ^ 2) ^ m * ‖zEval t (dirMul P (dirPow U m))‖ ^ 2)
      (Icc T (2 * T)) :=
    (continuous_const.mul hcontM).continuousOn.integrableOn_compact isCompact_Icc
  have hpt : ∀ t ∈ Icc T (2 * T),
      (if τ < ‖zEval t U‖ then ‖zEval t P‖ ^ 2 else 0) ≤
        (1 / τ ^ 2) ^ m * ‖zEval t (dirMul P (dirPow U m))‖ ^ 2 := by
    intro t _
    by_cases hlt : τ < ‖zEval t U‖
    · rw [ite_eq_left hlt]
      have heval : zEval t (dirMul P (dirPow U m)) = zEval t P * (zEval t U) ^ m := by
        unfold zEval
        let Mnat : ℕ := max 1 (Finset.sup U.support id)
        have hUm : ∀ n ∈ (dirPow U m).support, 1 ≤ n := fun n hn =>
          (dirSuppBound_pow (M := (Mnat : ℝ)) (by exact_mod_cast le_max_left 1 _)
            (fun k hk => ⟨hU k hk, by exact_mod_cast (Finset.le_sup (f := id) hk).trans (le_max_right 1 _)⟩) m n hn).1
        rw [dirEval_mul (1 : DirichletCharacter ℂ 1) t hP hUm, dirEval_pow (1 : DirichletCharacter ℂ 1) t hU]
      rw [heval, norm_mul, norm_pow, mul_pow]
      have h1 : (1 : ℝ) ≤ (1 / τ ^ 2) ^ m * (‖zEval t U‖ ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
        refine one_le_pow₀ ?_
        rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hτ)]
        exact sq_le_sq' (by linarith) hlt.le
      calc ‖zEval t P‖ ^ 2 = ‖zEval t P‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖zEval t P‖ ^ 2 * ((1 / τ ^ 2) ^ m * (‖zEval t U‖ ^ m) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 / τ ^ 2) ^ m * (‖zEval t P‖ ^ 2 * (‖zEval t U‖ ^ m) ^ 2) := by ring
    · rw [ite_eq_right hlt]; positivity
  have hm1 := zetaAvg_mono hT0 hint_lhs hint_rhs hpt
  rw [zetaAvg_const_mul] at hm1
  exact hm1.trans (mul_le_mul_of_nonneg_left (zetaAvg_dirEval_le hT _ hsupp) (by positivity))

/-! ### Unified pointwise cap: `-log ‖ζ(1/2 + u + it)‖ ≤ 2 log T` for `c / log T ≤ u ≤ 1` -/

private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
        have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk1p : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hsp : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1p
        have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
        have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          have hsq1 := Real.sq_sqrt hk1p.le
          have hsq2 := Real.sq_sqrt hk0'
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          nlinarith
        have hle2 : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          linarith
        rw [div_le_iff₀ hsp]
        nlinarith [hdiff, hle2, hsp]
      linarith

lemma zeta_pointwise_log_inv_le (rh : RiemannHypothesis) {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ T u t : ℝ, 10 ≤ T → Dcap ≤ Real.log T →
        c / Real.log T ≤ u → u ≤ 1 → t ∈ Icc T (2 * T) →
        -Real.log ‖riemannZeta (lineS u t)‖ ≤ 2 * Real.log T := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality rh
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let K : ℝ := Real.log (1 + 1 / c)
  have hK_nn : 0 ≤ K := Real.log_nonneg (by
    have h1c : (0 : ℝ) < 1 / c := div_pos zero_lt_one hc
    linarith)
  -- Eventual threshold on D
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [eventually_ge_atTop ((max B 0) ^ 2)] with x hx
    exact (le_max_left B 0).trans (by rw [← Real.sqrt_sq (le_max_right B 0)]; exact Real.sqrt_le_sqrt hx)
  have hlog_div_sqrt : Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have h2 := (h1.comp hsqrt_atTop).const_mul 2
    simp only [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    dsimp only [Function.comp_apply]
    rw [pow_one, one_mul, add_zero, Real.sqrt_eq_rpow, Real.log_rpow hD0, ← Real.sqrt_eq_rpow]
    ring
  have ht1 : Tendsto (fun D : ℝ => (D + 2) * (K + Real.log D) / (D * Real.log D)) atTop (𝓝 1) := by
    have ha : Tendsto (fun D : ℝ => 1 + 2 / D) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hb : Tendsto (fun D : ℝ => K / Real.log D + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hab := ha.mul hb
    simp only [add_zero, zero_add, mul_one] at hab
    refine hab.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : D ≠ 0 := by linarith
    have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
    field_simp [hD0, hl0]
  have ht2 : Tendsto (fun D : ℝ => 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D) atTop (𝓝 0) := by
    have hsum : Tendsto (fun D : ℝ => 2 * C2BS * ((1 + K) / Real.sqrt D + Real.log D / Real.sqrt D))
        atTop (𝓝 (2 * C2BS * (0 + 0))) :=
      ((tendsto_const_nhds.div_atTop hsqrt_atTop).add hlog_div_sqrt).const_mul (2 * C2BS)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    have hs0 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
    field_simp [hs0, hD0.ne']
    rw [Real.sq_sqrt hD0.le]; ring
  have hev : ∀ᶠ D : ℝ in atTop,
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / (D * Real.log D) < 3 / 2 ∧
      2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
      16 * (5 + 2 * K) ≤ D ^ 2 ∧
      CGW * (4 + 2 * K) ≤ (1 / 10 : ℝ) * D := by
    filter_upwards [eventually_ge_atTop (Real.exp 100),
      ht1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      eventually_ge_atTop (max (16 * (5 + 2 * K)) (10 * CGW * (4 + 2 * K) + 1))] with D h1 h2 h3 h4
    have hD1 : 1 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) h1
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · have hle : 16 * (5 + 2 * K) ≤ D := (le_max_left ..).trans h4
      nlinarith only [hle, hD1, hK_nn]
    · have hle : 10 * CGW * (4 + 2 * K) + 1 ≤ D := (le_max_right ..).trans h4
      linarith only [hle]
  obtain ⟨Dcap, hDcap⟩ := eventually_atTop.mp hev
  refine ⟨max (Real.exp 100) Dcap, le_max_left _ _, ?_⟩
  intro T u t hT hD hu_lo hu_hi ht
  set D : ℝ := Real.log T
  obtain ⟨hD_e100, hb1, hb2, hb3, hb4⟩ := hDcap D ((le_max_right _ _).trans hD)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hD1 : 1 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hlogD_ge : 100 ≤ Real.log D := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_e100
  have hlogD_pos : 0 < Real.log D := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hc hD_pos) hu_lo
  have ht_abs : 10 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  have hGW_inst := hGW u (Real.log D) t hu_pos hu_hi hlogD_pos ht_abs
  dsimp only at hGW_inst
  set H1 : ℝ := HLoss (u * Real.log D)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hu_pos hlogD_pos)
  have hH1_le : H1 ≤ K + Real.log D := by
    refine (HLoss_le_log_one_add_inv (mul_pos hu_pos hlogD_pos)).trans ?_
    have hinv : (u * Real.log D)⁻¹ ≤ D / c := by
      have h1 : c / D ≤ u * Real.log D := by nlinarith [hu_lo, hu_pos]
      calc (u * Real.log D)⁻¹ ≤ (c / D)⁻¹ := inv_anti₀ (div_pos hc hD_pos) h1
        _ = D / c := inv_div c D
    have h2 : 1 + (u * Real.log D)⁻¹ ≤ (1 + 1 / c) * D := by
      have : D / c = (1 / c) * D := by ring
      nlinarith [hinv, hD1, show (0 : ℝ) < 1 / c by positivity]
    calc Real.log (1 + (u * Real.log D)⁻¹)
        ≤ Real.log ((1 + 1 / c) * D) := Real.log_le_log (by positivity) h2
      _ = K + Real.log D := Real.log_mul (by positivity) hD_pos.ne'
  have hDt_le : Real.log (2 + |t|) ≤ D + 2 := by
    have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc Real.log (2 + |t|)
        ≤ Real.log (3 * T) := Real.log_le_log (by positivity) h2t
      _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log (2 + |t|) * H1 / Real.log D ≤ (3 / 2 : ℝ) * D := by
    have hDt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h1 : Real.log (2 + |t|) * H1 / Real.log D ≤ (D + 2) * (K + Real.log D) / Real.log D := by
      apply div_le_div_of_nonneg_right _ hlogD_pos.le
      exact mul_le_mul hDt_le hH1_le hH1_pos.le (by linarith)
    have h2 : (D + 2) * (K + Real.log D) / Real.log D ≤ (3 / 2 : ℝ) * D := by
      rw [div_lt_iff₀ (mul_pos hD_pos hlogD_pos)] at hb1
      rw [div_le_iff₀ hlogD_pos]
      linarith
    exact h1.trans h2
  have hBS_inst := (hBS u (Real.log D) hu_pos hu_hi hlogD_pos).2.2.2.2
  dsimp only at hBS_inst
  have hprime_term : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
      ((gwWeight u (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤ (1 / 10 : ℝ) * D := by
    rw [Real.exp_log hD_pos]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm_le : ∀ n ∈ Finset.Icc 2 ⌊D⌋₊,
        ‖((gwWeight u (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnD : (n : ℝ) ≤ D := (Nat.le_floor_iff hD_pos.le).mp (Finset.mem_Icc.mp hn).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hl_le : Real.log (n : ℝ) ≤ Real.log D := Real.log_le_log hnp hnD
      have hgw := hBS_inst (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_eq := SingleModulusHybrid.gwWeight_eq_bs u (Real.log D) (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_nn : 0 ≤ gwWeight u (Real.log D) (Real.log (n : ℝ)) := hgw_eq ▸ hgw.1
      have hgw_ub : gwWeight u (Real.log D) (Real.log (n : ℝ)) ≤ C2BS * (1 + H1) := by
        refine (hgw_eq ▸ hgw.2.1).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hfrac_nn : 0 ≤ Real.log (n : ℝ) / Real.log D := div_nonneg hl_pos.le hlogD_pos.le
        have hfrac_le : Real.log (n : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD_pos).mpr hl_le
        have hprod_le : (Real.log (n : ℝ) / Real.log D) * (1 - Real.log (n : ℝ) / Real.log D) ≤ 1 := by
          nlinarith only [hfrac_nn, hfrac_le]
        have hH1_rfl : -Real.log (1 - Real.exp (-(u * Real.log D))) = H1 := rfl
        rw [hH1_rfl]; nlinarith only [hH1_pos, hprod_le]
      have hwave : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := norm_dirWave (by omega) t
      rw [norm_mul, hwave, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hgw_nn ArithmeticFunction.vonMangoldt_nonneg)
          (mul_nonneg hl_pos.le (Real.sqrt_nonneg _)))]
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl_pos.le
      have hsplit : gwWeight u (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) =
          gwWeight u (Real.log D) (Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (1 / Real.sqrt (n : ℝ)) := by ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hgw_nn hvm).trans hgw_ub) (by positivity)
    calc ∑ n ∈ Finset.Icc 2 ⌊D⌋₊,
          ‖((gwWeight u (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = C2BS * (1 + H1) * ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, (1 / Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ C2BS * (1 + H1) * (2 * Real.sqrt (⌊D⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le ⌊D⌋₊) (by positivity)
      _ ≤ C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by linarith) hC2BS.le
          · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hD_pos.le)) (by norm_num)
          · positivity
          · positivity
      _ ≤ (1 / 10 : ℝ) * D := by
          rw [div_lt_iff₀ hD_pos] at hb2
          linarith
  have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2) ≤ 1 := by
    have hT_ge_D2 : D ^ 2 / 4 ≤ T := by
      have h1 : D / 2 + 1 ≤ Real.exp (D / 2) := Real.add_one_le_exp (D / 2)
      have h2 : (D / 2) ^ 2 ≤ (Real.exp (D / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : (Real.exp (D / 2)) ^ 2 = T := by
        rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.exp_log (by linarith)
      linarith
    have ht_ge : D ^ 2 / 4 ≤ |t| := hT_ge_D2.trans (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
    have ht2_ge : D ^ 4 / 16 ≤ |t| ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) ht_ge 2
      linarith [show (D ^ 2 / 4) ^ 2 = D ^ 4 / 16 by ring]
    have hexp_h2 : Real.exp (Real.log D / 2) ≤ D := by
      have h1 : Real.log D / 2 ≤ Real.log D := by linarith
      calc Real.exp (Real.log D / 2) ≤ Real.exp (Real.log D) := Real.exp_le_exp.mpr h1
        _ = D := Real.exp_log hD_pos
    have hlogD_le_D : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD_pos).trans (by linarith)
    have hH1_D : 1 + H1 ≤ (2 + K) * D := by nlinarith [hH1_le, hlogD_le_D, hD1, hK_nn]
    have hnum_le : 1 + (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2 ≤ (5 + 2 * K) * D ^ 2 := by
      have hdiv_le : (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2 ≤
          (1 + Real.exp (Real.log D / 2)) * (1 + H1) :=
        div_le_self (by positivity) (by nlinarith only [hlogD_ge])
      have h1e : 1 + Real.exp (Real.log D / 2) ≤ 2 * D := by linarith only [hexp_h2, hD1]
      have hprod : (1 + Real.exp (Real.log D / 2)) * (1 + H1) ≤ (2 * D) * ((2 + K) * D) :=
        mul_le_mul h1e hH1_D (by positivity) (by positivity)
      have h1D2 : 1 ≤ D ^ 2 := by nlinarith only [hD1]
      have hexp_eq : (2 * D) * ((2 + K) * D) = (4 + 2 * K) * D ^ 2 := by ring
      linarith only [hdiv_le, hprod, h1D2, hexp_eq]
    have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht_ge
    rw [zpow_neg, zpow_ofNat, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos ht_pos)]
    have h1 : (5 + 2 * K) * D ^ 2 ≤ D ^ 4 / 16 := by
      have hD2_nn : 0 ≤ D ^ 2 := sq_nonneg D
      have hm := mul_le_mul_of_nonneg_right hb3 hD2_nn
      linarith only [hm, show 16 * (5 + 2 * K) * D ^ 2 = 16 * ((5 + 2 * K) * D ^ 2) by ring,
        show D ^ 2 * D ^ 2 = D ^ 4 by ring]
    exact hnum_le.trans (h1.trans ht2_ge)
  have hCGW_term : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2)) ≤
      (1 / 10 : ℝ) * D := by
    have h1 : H1 / Real.log D ≤ K + 1 := by
      rw [div_le_iff₀ hlogD_pos]
      calc H1 ≤ K + Real.log D := hH1_le
        _ ≤ K * Real.log D + Real.log D := by nlinarith only [hK_nn, hlogD_ge]
        _ = (K + 1) * Real.log D := by ring
    have h2 : (1 + H1) / (Real.log D) ^ 2 ≤ 1 + K := by
      rw [div_le_iff₀ (sq_pos_of_pos hlogD_pos)]
      have hsq : 100 ≤ (Real.log D) ^ 2 := by nlinarith only [hlogD_ge]
      have hle : 1 + Real.log D ≤ (Real.log D) ^ 2 := by nlinarith only [hlogD_ge]
      nlinarith only [hH1_le, hK_nn, hsq, hle]
    have hbr : 1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2) ≤
        4 + 2 * K := by linarith only [h1, h2, hPt_le]
    exact (mul_le_mul_of_nonneg_left hbr hCGW.le).trans hb4
  have hGW_rw : -Real.log ‖riemannZeta (lineS u t)‖ ≤
      Real.log (2 + |t|) * H1 / Real.log D -
        (∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
          ((gwWeight u (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
      CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (Real.log D / 2)) * (1 + H1) / (Real.log D) ^ 2)) := hGW_inst
  linarith

/-! ### Residual cover, weighted tail bound, and halving-tree upper bound for q = 1 -/

private lemma zeta_residual_deterministic_le
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (η h t : ℝ), 0 < η → η ≤ 1 → 0 < h → 10 ≤ |t| →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log (2 + |t|);
      let Pt : ℝ := |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2);
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖riemannZeta (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2 + Pt))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    {T η c V : ℝ} {i J : ℕ}
    (hT : 10 ≤ T) (hc : 0 < c) (hD : 10 ≤ Real.log T)
    (hη_lo : c / Real.log T ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log T) i)
    (hV_lo : LLayer (Real.log T) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log T) i)
    (hJ4 : 4 ≤ J) (hJ_le_V : (J : ℝ) ≤ V)
    (hJH : HLoss (η * Real.log T * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    {t : ℝ} (ht : t ∈ Icc T (2 * T)) :
    let D : ℝ := Real.log T
    let L : ℝ := LLayer D i
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let C_det : ℝ := 25 + 9 * (2 * CGW) + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    zR D η i t ≤
      V - 2 * V / (J : ℝ) + C_det * (1 + (J : ℝ) + Real.log L) +
      (zEval t (UOv D η h i)).re +
      (zEval t (ULong0 D η w h i)).re +
      ∑ j ∈ Finset.Ico 1 J, (zEval t (ULongJ η w h j)).re := by
  intro D L w h C_det
  let χ1 : DirichletCharacter ℂ 1 := 1
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_le_2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
  have hV_le_4D : V ≤ 4 * D := by linarith
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hV0]; linarith
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hh_ge1 : 1 ≤ h := by dsimp [h]; nlinarith
  have hh_le_D : h ≤ D := by
    dsimp [h, w]
    rw [mul_div_assoc', div_le_iff₀ hV0]
    nlinarith [hJ_le_V, hD0]
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]
    rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    have hL4 : V < L ^ 4 := by nlinarith [hLi, hV_hi, hL2, hL4eq]
    exact mul_lt_mul_of_pos_left hL4 hD0
  have hH1_eq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, hH1_eq] using hJH
  have h1pH1_h : (1 + H1) / h ≤ 1 / w := by
    dsimp [h]; rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hw0]; nlinarith
  have hH1_h_le_VD : H1 / h ≤ V / D := by
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) hD0]
    have h1 : V * ((J : ℝ) * (D / V)) = (J : ℝ) * D := by field_simp [hV0.ne']
    rw [h1]; nlinarith [hD0, hH1_le]
  have hDt_le : Real.log (2 + |t|) ≤ D + 2 := by
    have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc Real.log (2 + |t|)
        ≤ Real.log (3 * T) := Real.log_le_log (by positivity) h2t
      _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log (2 + |t|) * H1 / h ≤ V - 2 * V / (J : ℝ) + 8 := by
    have hD_H1 : D * H1 / h ≤ V - 2 * V / (J : ℝ) := by
      have hl : D * H1 / h = H1 * (V / (J : ℝ)) := by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hJ0.ne']
      rw [hl]
      exact (mul_le_mul_of_nonneg_right hH1_le (div_nonneg hV0.le hJ0.le)).trans_eq (by field_simp [hJ0.ne'])
    have h2_H1 : 2 * H1 / h ≤ 8 := by
      have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
      linarith [show 2 * H1 / h = 2 * (H1 / h) by ring]
    have hDt_split : Real.log (2 + |t|) * H1 / h ≤ D * H1 / h + 2 * H1 / h := by
      have h1 := mul_le_mul_of_nonneg_right hDt_le (div_nonneg hH1_pos.le hh0.le)
      linarith [show Real.log (2 + |t|) * H1 / h = Real.log (2 + |t|) * (H1 / h) by ring,
        show (D + 2) * (H1 / h) = D * H1 / h + 2 * H1 / h by ring]
    linarith
  have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 2 + (J : ℝ) := by
    have hT0 : 0 < T := by linarith only [hT]
    have ht_ge : T ≤ |t| := by rw [abs_of_nonneg (by linarith only [ht.1, hT])]; exact ht.1
    have ht_pos : 0 < |t| := lt_of_lt_of_le hT0 ht_ge
    have ht2_ge : T ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hT0.le ht_ge 2
    have hexp_h2 : Real.exp (h / 2) ≤ T := by
      calc Real.exp (h / 2) ≤ Real.exp D := Real.exp_le_exp.mpr (by linarith only [hh_le_D, hh0])
        _ = T := Real.exp_log hT0
    have hdiv_le : (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 ≤ (1 + T) * (1 + (J : ℝ)) := by
      have h1 : (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 ≤ (1 + Real.exp (h / 2)) * (1 + H1) :=
        div_le_self (by positivity) (by nlinarith only [hh_ge1])
      exact h1.trans (mul_le_mul (by linarith only [hexp_h2]) (by linarith only [hH1_le]) (by positivity) (by positivity))
    rw [zpow_neg, zpow_ofNat, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos ht_pos)]
    have hT2 : 10 * T ≤ T ^ 2 := by nlinarith only [hT]
    have hT2J : T * (J : ℝ) ≤ T ^ 2 * (J : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hT, hT2]) hJ0.le
    have h1T : 1 + (1 + T) * (1 + (J : ℝ)) ≤ (2 + (J : ℝ)) * T ^ 2 := by nlinarith only [hT, hJ0, hT2, hT2J]
    exact (by linarith only [hdiv_le] : 1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 ≤ 1 + (1 + T) * (1 + (J : ℝ))).trans
      (h1T.trans (mul_le_mul_of_nonneg_left ht2_ge (by linarith only [hJ0])))
  have hCGW_term : CGW * (1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤
      11 * CGW * (1 + (J : ℝ)) := by
    have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
    have h2 : (1 + H1) / h ^ 2 ≤ 4 := by
      calc (1 + H1) / h ^ 2 = ((1 + H1) / h) / h := by ring
        _ ≤ (1 / w) / 1 := div_le_div₀ (by positivity) h1pH1_h zero_lt_one hh_ge1
        _ = 1 / w := div_one _
        _ ≤ 4 := by rw [div_le_iff₀ hw0]; linarith
    have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 11 * (1 + (J : ℝ)) := by
      linarith
    exact (mul_le_mul_of_nonneg_left hbr hCGW.le).trans_eq (by ring)
  have ht_abs : 10 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  have hGW_inst := hGW η h t hη0 (by linarith) hh0 ht_abs
  dsimp only at hGW_inst
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      ((gwWeight η h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ1 η h t n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gwTerm dirWave
    rw [charOne_apply, mul_one]
  change zY η t ≤ Real.log (2 + |t|) * H1 / h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
        ((gwWeight η h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
      CGW * (1 + H1 / h + (1 + H1) / h ^ 2 +
        |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) at hGW_inst
  rw [hsum_eq] at hGW_inst
  have hsplit := SingleModulusHybrid.gw_sum_split χ1 (η := η) hD hw0 hz_w hJ4 t
  dsimp only at hsplit
  have hBS_h := hBS η h hη0 (by linarith) hh0
  dsimp only at hBS_h
  have hS_decomp : zS D η i t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ1 (p : ZMod 1) * dirWave p t) +
      (∑ p ∈ PLayer D i, ((((-1 : ℝ) * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t) :=
    SingleModulusHybrid.SVal_eq_sum_PLayer hD i χ1 t
  have hlong0_eq : -(∑ p ∈ PLong0 D w i, gwTerm χ1 η h t p) = zEval t (ULong0 D η w h i) := by
    unfold ULong0 zEval
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, SingleModulusHybrid.gwTerm_prime χ1 hpr]
    unfold dLong; push_cast; ring
  have hlongJ_eq : ∀ j ∈ Finset.Ico 1 J,
      -(∑ p ∈ PLongJ w j, gwTerm χ1 η h t p) = zEval t (ULongJ η w h j) := by
    intro j _
    unfold ULongJ zEval
    rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_primeBlock.mp hp).1
    rw [dirEval_single, SingleModulusHybrid.gwTerm_prime χ1 hpr]
    unfold dLong; push_cast; ring
  have hlin_short_eq : -(∑ p ∈ PLayer D i, gwTerm χ1 η h t p) -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ1 (p : ZMod 1) * dirWave p t) =
      zEval t (UOv D η h i) +
      ∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ1 (p : ZMod 1) * dirWave p t := by
    unfold UOv zEval
    rw [dirEval_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, SingleModulusHybrid.gwTerm_prime χ1 hpr, SingleModulusHybrid.primeAmp_eq_exp_div_sqrt hpr.pos]
    unfold dOv; push_cast; ring
  have hlin_err_le : (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ1 (p : ZMod 1) * dirWave p t).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ p ∈ PLayer D i, ‖((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ1 (p : ZMod 1) * dirWave p t‖ ≤ ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      rw [norm_mul, norm_mul, norm_dirWave hpr.one_le, mul_one, charOne_apply, norm_one, mul_one]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-(2 * Real.log (p : ℝ))) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]
      rw [hexp]
      exact div_le_self (by positivity) (by simpa using Real.sqrt_le_sqrt hp1)
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (SingleModulusHybrid.sum_inv_sq_Icc_le ⌊zLayer D i⌋₊))
  have hshort_sq_le : (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS :=
    SingleModulusHybrid.residual_short_sq_le hC3BS hD hLi hV_hi hJ4 hη0 hJH hV0
      (fun y hy hyh => (hBS_h y hy hyh).2.2) χ1 t
  have hlong_sq_le : -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime,
      gwTerm χ1 η h t (p ^ 2)).re ≤ C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) :=
    SingleModulusHybrid.residual_long_sq_le hC2BS hD hLi hV_lo hV_hi hJ4 hη0 hJH
      (fun y hy hyh => let h' := hBS_h y hy hyh; ⟨h'.1, h'.2.1⟩) χ1 t
  have hhi_le : -(∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      gwTerm χ1 η h t n).re ≤ 8 * C2BS * (J : ℝ) := by
    set S_hi := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm : ∀ n ∈ S_hi,
        ‖gwTerm χ1 η h t n‖ ≤ (C2BS * (J : ℝ)) *
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) := by
      intro n hn
      have hIcc := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_eh : (n : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln_h : Real.log (n : ℝ) ≤ h := by
        have := Real.log_le_log hnp hn_eh; rwa [Real.log_exp] at this
      have hbs := hBS_h (Real.log (n : ℝ)) hl0 hln_h
      have hgw_ub : gwWeight η h (Real.log (n : ℝ)) ≤ C2BS * (J : ℝ) := by
        refine hbs.2.1.trans ?_
        apply mul_le_mul_of_nonneg_left _ hC2BS.le
        have hH1_rfl : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
        rw [hH1_rfl]
        have hf0 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hl0.le hh0.le
        have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_h
        have hpr_le : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith only [hf0, hf1]
        nlinarith only [hH1_pos, hH1_le, hpr_le]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega : 1 ≤ n), mul_one, charOne_apply, norm_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hbs.1 ArithmeticFunction.vonMangoldt_nonneg)
          (mul_nonneg hl0.le (Real.sqrt_nonneg _))), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hgw_ub (by positivity)
    calc ∑ n ∈ S_hi, ‖gwTerm χ1 η h t n‖
        ≤ ∑ n ∈ S_hi, (C2BS * (J : ℝ)) *
            (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (C2BS * (J : ℝ)) * ∑ n ∈ S_hi,
            ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ (C2BS * (J : ℝ)) * 8 := mul_le_mul_of_nonneg_left (SingleModulusHybrid.sum_higher_primePow_le _) (by positivity)
      _ = 8 * C2BS * (J : ℝ) := by ring
  unfold zR
  have hre_split : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ1 η h t n).re =
      -(∑ p ∈ PLayer D i, gwTerm χ1 η h t p).re -
      (∑ p ∈ PLong0 D w i, gwTerm χ1 η h t p).re -
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ1 η h t p).re -
      (∑ p ∈ PLayer D i, gwTerm χ1 η h t (p ^ 2)).re -
      (∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime, gwTerm χ1 η h t (p ^ 2)).re -
      (∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
        (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2), gwTerm χ1 η h t n).re := by
    rw [hsplit]; simp only [Complex.add_re]; ring
  have hre_long0 : -(∑ p ∈ PLong0 D w i, gwTerm χ1 η h t p).re = (zEval t (ULong0 D η w h i)).re := by
    rw [← Complex.neg_re, hlong0_eq]
  have hre_longJ : -(∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ1 η h t p).re =
      ∑ j ∈ Finset.Ico 1 J, (zEval t (ULongJ η w h j)).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [← Complex.neg_re, hlongJ_eq j hj]
  have hre_lin : -(∑ p ∈ PLayer D i, gwTerm χ1 η h t p).re -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ1 (p : ZMod 1) * dirWave p t).re =
      (zEval t (UOv D η h i)).re +
      (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ1 (p : ZMod 1) * dirWave p t).re := by
    simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using congrArg Complex.re hlin_short_eq
  have hS_re : (zS D η i t).re =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ1 (p : ZMod 1) * dirWave p t).re +
      (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re := by
    rw [hS_decomp, Complex.add_re]
  have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ1 η h t (p ^ 2)).re -
      (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re =
      (∑ p ∈ PLayer D i,
        (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
          χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re := by
    have hce : -(∑ p ∈ PLayer D i, gwTerm χ1 η h t (p ^ 2)) -
        (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t) =
        ∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ1 ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      rw [SingleModulusHybrid.gwTerm_prime_sq χ1 hpr, SingleModulusHybrid.primeAmp_sq_eq_exp_div hpr.pos]
      push_cast; ring
    simpa only [Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
  dsimp only [C_det]
  have hC_ge : 8 + 11 * CGW * (1 + (J : ℝ)) + 1 + (1 + 10 * C3BS) +
      C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) ≤
      (25 + 9 * (2 * CGW) + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
    nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
  linarith only [hGW_inst, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
    hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]

private lemma zeta_residual_cover
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (η h t : ℝ), 0 < η → η ≤ 1 → 0 < h → 10 ≤ |t| →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log (2 + |t|);
      let Pt : ℝ := |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2);
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖riemannZeta (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2 + Pt))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    {T η c V : ℝ} {i J : ℕ}
    (hT : 10 ≤ T) (hc : 0 < c) (hD : 10 ≤ Real.log T)
    (hη_lo : c / Real.log T ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log T) i)
    (hV_lo : LLayer (Real.log T) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log T) i)
    (hJ4 : 4 ≤ J) (hJ_le_V : (J : ℝ) ≤ V)
    (hJH : HLoss (η * Real.log T * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * (2 * CGW) + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log T) i)) ≤ V / (J : ℝ))
    {t : ℝ} (ht : t ∈ Icc T (2 * T))
    (hR : V < zR (Real.log T) η i t) :
    let D : ℝ := Real.log T
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ := by
  intro D w h
  have hdet := zeta_residual_deterministic_le hCGW hC2BS hC3BS hGW hBS hT hc hD hη_lo hη_hi
    hLi hV_lo hV_hi hJ4 hJ_le_V hJH ht
  dsimp only at hdet
  have hsum_gt : V / (J : ℝ) <
      ‖zEval t (UOv D η h i)‖ + ‖zEval t (ULong0 D η w h i)‖ +
        ∑ j ∈ Finset.Ico 1 J, ‖zEval t (ULongJ η w h j)‖ := by
    have h1 := Complex.re_le_norm (zEval t (UOv D η h i))
    have h2 := Complex.re_le_norm (zEval t (ULong0 D η w h i))
    have h3 : ∑ j ∈ Finset.Ico 1 J, (zEval t (ULongJ η w h j)).re ≤
        ∑ j ∈ Finset.Ico 1 J, ‖zEval t (ULongJ η w h j)‖ :=
      Finset.sum_le_sum fun j _ => Complex.re_le_norm _
    have h2V : 2 * V / (J : ℝ) = 2 * (V / (J : ℝ)) := by ring
    linarith only [hR, hdet, hdet_small, h1, h2, h3, h2V]
  by_contra hnone
  have h1 : ‖zEval t (UOv D η h i)‖ ≤ V / (16 * (J : ℝ)) := le_of_not_gt fun h' => hnone (Or.inl h')
  have h2 : ‖zEval t (ULong0 D η w h i)‖ ≤ V / (16 * (J : ℝ)) := le_of_not_gt fun h' => hnone (Or.inr (Or.inl h'))
  have h3 : ∀ j ∈ Finset.Ico 1 J, ‖zEval t (ULongJ η w h j)‖ ≤ V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) :=
    fun j hj => le_of_not_gt fun h' => hnone (Or.inr (Or.inr ⟨j, hj, h'⟩))
  have hinv_d : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((d : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun j => J - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2; dsimp only at heq; omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨J - d, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    rw [hbij]
    have hsplit_1 : Finset.Icc 1 (J - 1) = insert 1 (Finset.Icc 2 (J - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_1, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one]
    linarith [SingleModulusHybrid.sum_inv_sq_Icc_le (J - 1)]
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have h3sum : ∑ j ∈ Finset.Ico 1 J, ‖zEval t (ULongJ η w h j)‖ ≤ 2 * (V / (16 * (J : ℝ))) := by
    calc ∑ j ∈ Finset.Ico 1 J, ‖zEval t (ULongJ η w h j)‖
        ≤ ∑ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum h3
      _ = (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (V / (16 * (J : ℝ))) * 2 := mul_le_mul_of_nonneg_left hinv_d (by positivity)
      _ = 2 * (V / (16 * (J : ℝ))) := by ring
  have hVJ_pos : 0 < V / (J : ℝ) := div_pos hV0 hJ0
  have h16 : V / (16 * (J : ℝ)) = (1 / 16 : ℝ) * (V / (J : ℝ)) := by ring
  linarith

set_option maxHeartbeats 800000 in
private lemma zeta_weighted_tail_bound
    (rh : RiemannHypothesis) {c : ℝ} (hc : 0 < c)
    {C1H C2H : ℝ} (hC1H : 0 < C1H) (hC2H : 0 < C2H)
    (hHTH : ∀ (η z : ℝ), 0 < η → η ≤ 1 / 4 → 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θp : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        ((((1 / 2 : ℝ) * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ)) +
          (((1 / 2 : ℝ) * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θp p : ℂ)))
      let Mz : ℝ := ∫ θp in torusBox P, ‖E θp‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ ((1 / 2 : ℝ) ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θp : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ))
        (∫ θp in torusBox P, ‖E θp * (U θp) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ (T η V : ℝ) (i : ℕ),
        10 ≤ T → Real.exp 100 ≤ Real.log T →
        c / Real.log T ≤ η → η ≤ 1 / 4 →
        Ltail ≤ LLayer (Real.log T) i →
        LLayer (Real.log T) i / 2 ≤ V →
        V ≤ 2 * LLayer (Real.log T) i →
        let D : ℝ := Real.log T
        let L : ℝ := LLayer D i
        let Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
        zetaAvg T (fun t => if V < zR D η i t then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
          96 * Real.pi * Mbound * Real.exp (-1 * V - (3 / 2 : ℝ) * L / Real.log (2 * L)) := by
  obtain ⟨CGW, hCGW, hGW_raw⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality rh
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) ((1 : ℝ) / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  let C1 : ℝ := C' + 12 / (1 : ℝ)
  obtain ⟨hSWA1, hSWA2⟩ := Conjectures.NegMoments.ShortWindowStoppingAlgebra
  obtain ⟨V0, hV0_ge1, hSWA_V0⟩ := (hSWA2 1 1 c C1 zero_lt_one zero_lt_one le_rfl hc).1 (by norm_num)
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ :=
    SingleModulusHybrid.weighted_tail_thresholds (r := 1) (θ := 1) (c := c) (CGW := 2 * CGW) (C2BS := C2BS) (C3BS := C3BS)
      (C2H := C2H) (V0 := V0) zero_lt_one le_rfl zero_lt_one le_rfl hc hC2BS hC3BS hC2H
  refine ⟨Ltail, hLtail_ge, ?_⟩
  intro T η V i hT hD_e100 hη_lo hη_hi hL_ge hV_lo hV_hi
  dsimp only
  set D : ℝ := Real.log T
  set L : ℝ := LLayer D i
  set Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hD_ge10 : 10 ≤ D := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_ge100 : 100 ≤ L := hLtail_ge.trans hL_ge
  have hL_ge10 : 10 ≤ L := by linarith only [hL_ge100]
  have hL0 : 0 < L := by linarith only [hL_ge100]
  have hV0 : 0 < V := by linarith only [hL_ge100, hV_lo]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hA : 0 < η * D := mul_pos hη0 hD0
  set J : ℕ := leastJ_of hA hV0
  have hJ4 : 4 ≤ J := leastJ_ge_four hA hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2 := leastJ_H_le hA hV0
  obtain ⟨hV0_le, hdet_max, hlen_26, hlen_28, h1s_le, hθ4V, _, hsJ_le1, hJ_exp, hU0_base, hUov_base⟩ :=
    hLtail_spec L hL_ge
  have hSWA_gap : C1 ≤ Real.log V - (1 / 1 : ℝ) * (J : ℝ) :=
    hSWA_V0 D η V J hD_ge10 hη_lo hη_hi (hV0_le.trans hV_lo) hV_le_4D
      (leastJ_spec hA hV0) (leastJ_min hA hV0)
  have hC1_pos : 0 < C1 := by
    have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
    have hκ0 : 0 < κ := lt_min (by norm_num) (by norm_num)
    have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
    have h1 : 1 ≤ Real.log C_block := by
      have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C1, C']; linarith only [h1, h2]
  have hs_le_log2L : Real.log V ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hJ_le_Jmax : (J : ℝ) ≤ (1 / (1 / 1 : ℝ)) * Real.log (2 * L) := by
    have h1 : (J : ℝ) ≤ Real.log V := by linarith only [hSWA_gap, hC1_pos]
    simpa using h1.trans hs_le_log2L
  have hJ_le_V : (J : ℝ) ≤ V := by
    have h1 : (J : ℝ) ≤ Real.log V := by linarith only [hSWA_gap, hC1_pos]
    exact h1.trans ((Real.log_le_sub_one_of_pos hV0).trans (by linarith))
  have hdet_small : (25 + 9 * (2 * CGW) + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log L) ≤ V / (J : ℝ) := by
    have hCdet_nn : 0 ≤ 25 + 9 * (2 * CGW) + 10 * C3BS + 12 * C2BS + 2 * |Real.log c| := by
      have := abs_nonneg (Real.log c); linarith only [hCGW, hC3BS, hC2BS, this]
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 + (J : ℝ) + Real.log L ≤ 1 + (1 / (1 / 1 : ℝ)) * Real.log (2 * L) + Real.log L by linarith only [hJ_le_Jmax]) hCdet_nn
    have h2 : (L / 2) / ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    exact (h1.trans hdet_max).trans h2
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  have hw0 : 0 < w := div_pos hD0 hV0
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' →
      ∀ y : ℝ, 0 < y → y ≤ h' →
        0 ≤ gwWeight η' h' y ∧
        gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * (-Real.log (1 - Real.exp (-(η' * h'))))) ∧
        |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h') * (1 + (-Real.log (1 - Real.exp (-(η' * h'))))) := by
    intro η' h' hη'0 hη'1 hh'0 y hy hyh
    have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
    rw [SingleModulusHybrid.gwWeight_eq_bs η' h' y hy hyh]
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  have hP_l2 := PPoly_l2_le (ε := -1) hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) hη0 hη_hi
    (by norm_num) hC1H hC2H i (hHTH η · hη0 hη_hi)
  dsimp only at hP_l2
  have hM_nn : 0 ≤ Mbound := mul_nonneg (le_trans zero_le_one (le_max_left 1 C1H)) (Real.rpow_nonneg hη0.le _)
  have hP_supp := PPoly_suppBound (η := η) (ε := -1) (k := 1 / 2) hD_ge10 hL_ge10
  have hP_1 : ∀ n ∈ (PPoly D η (-1) (1 / 2) i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPoly_smooth (η := η) (ε := -1) (k := 1 / 2) hD_ge10 i
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov_bound, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    SingleModulusHybrid.weighted_tail_m0_prep (D := D) (Db := D) (L := L) (V := V) (r := 1) (θ := 1) (J := J)
      zero_lt_one le_rfl zero_lt_one hD_e100 le_rfl (by linarith) hL_ge100 hV_lo hV_hi hV_le_4D hJ4
      (hSWA1 D D hD_e100 le_rfl) hlen_26 hlen_28 h1s_le hθ4V
  set s : ℝ := Real.log V
  set m0 : ℕ := ⌊(1 - 1 / s) * V⌋₊
  have hD_save_le : D - (8 / 10 : ℝ) * D / Real.log D ≤ D := by
    have hlogD0 : 0 < Real.log D := Real.log_pos (by linarith)
    linarith [show (0 : ℝ) ≤ (8 / 10 : ℝ) * D / Real.log D by positivity]
  have hexp_le_T : ∀ x : ℝ, x ≤ D - (8 / 10 : ℝ) * D / Real.log D → Real.exp x ≤ T := fun x hx => by
    calc Real.exp x ≤ Real.exp D := Real.exp_le_exp.mpr (hx.trans hD_save_le)
      _ = T := Real.exp_log hT0
  -- Union bound
  have hcontP2 : Continuous (fun t => ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2) :=
    (continuous_dirEval (1 : DirichletCharacter ℂ 1) hP_1).norm.pow 2
  have hcontR := continuousOn_zR rh hT0 hD_ge10 hη0 i
  have hint_ite : ∀ (U : ℕ →₀ ℂ) (τ : ℝ), (∀ n ∈ U.support, 1 ≤ n) →
      IntegrableOn (fun t => if τ < ‖zEval t U‖ then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0)
        (Icc T (2 * T)) := fun U τ hU1 => by
    have heq : (fun t => if τ < ‖zEval t U‖ then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) =
        Set.indicator {t : ℝ | τ < ‖zEval t U‖} (fun t => ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2) := by
      ext t; simp [Set.indicator]
    rw [heq]
    exact (hcontP2.continuousOn.integrableOn_compact isCompact_Icc).indicator
      (isOpen_lt continuous_const (continuous_dirEval (1 : DirichletCharacter ℂ 1) hU1).norm).measurableSet
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (SingleModulusHybrid.dirSuppBound_UOv D η h i n hn).1
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (SingleModulusHybrid.dirSuppBound_ULong0 D η w h i n hn).1
  have hULongJ_1 : ∀ j : ℕ, ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n :=
    fun j n hn => (SingleModulusHybrid.dirSuppBound_ULongJ η w h j n hn).1
  have hint_R : IntegrableOn (fun t => if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0)
      (Icc T (2 * T)) := by
    have hmeas : MeasurableSet ({t : ℝ | V < zR D η i t} ∩ Icc T (2 * T)) := by
      have hopen : IsOpen (Subtype.val ⁻¹' {t : ℝ | V < zR D η i t} : Set (Icc T (2 * T))) :=
        isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hcontR)
      obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp hopen
      have heqS : {t : ℝ | V < zR D η i t} ∩ Icc T (2 * T) = U ∩ Icc T (2 * T) := by
        ext t
        constructor
        · rintro ⟨ht1, ht2⟩
          have : (⟨t, ht2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ ht1
          exact ⟨this, ht2⟩
        · rintro ⟨ht1, ht2⟩
          have : (⟨t, ht2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' {t : ℝ | V < zR D η i t} := hUeq ▸ ht1
          exact ⟨this, ht2⟩
      rw [heqS]
      exact hUopen.measurableSet.inter measurableSet_Icc
    have hcongr : EqOn (fun t => if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0)
        (Set.indicator ({t : ℝ | V < zR D η i t} ∩ Icc T (2 * T)) (fun t => ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2))
        (Icc T (2 * T)) := by
      intro t ht; simp [Set.indicator, ht]
    exact ((hcontP2.continuousOn.integrableOn_compact isCompact_Icc).indicator hmeas).congr_fun hcongr.symm measurableSet_Icc
  have hunion : zetaAvg T (fun t => if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
      zetaAvg T (fun t => if V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ then
        ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) +
      zetaAvg T (fun t => if V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ then
        ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) +
      ∑ j ∈ Finset.Ico 1 J, zetaAvg T (fun t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by
    have h1 := hint_ite (UOv D η h i) (V / (16 * (J : ℝ))) hUOv_1
    have h2 := hint_ite (ULong0 D η w h i) (V / (16 * (J : ℝ))) hULong0_1
    have h3 : ∀ j ∈ Finset.Ico 1 J, IntegrableOn (fun t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) (Icc T (2 * T)) :=
      fun j _ => hint_ite (ULongJ η w h j) _ (hULongJ_1 j)
    have h3sum := integrable_finsetSum (Finset.Ico 1 J) h3
    have h12 : IntegrableOn (fun t =>
        (if V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) +
        (if V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0))
        (Icc T (2 * T)) := h1.add h2
    rw [← zetaAvg_finset_sum (Finset.Ico 1 J) h3, ← zetaAvg_add h1 h2, ← zetaAvg_add h12 h3sum]
    refine zetaAvg_mono hT0 hint_R (h12.add h3sum) fun t ht => ?_
    by_cases hR : V < zR D η i t
    · rw [ite_eq_left hR]
      have hcov := zeta_residual_cover hCGW hC2BS hC3BS hGW_raw hBS_conv hT hc hD_ge10 hη_lo hη_hi
        hL_ge10 hV_lo hV_hi hJ4 hJ_le_V hJH hdet_small ht hR
      dsimp only at hcov
      have hnn1 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by split_ifs <;> positivity
      have hnn2 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by split_ifs <;> positivity
      have hnn3 : 0 ≤ ∑ j ∈ Finset.Ico 1 J, (if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      rcases hcov with hc1 | hc2 | ⟨j, hj, hc3⟩
      · rw [ite_eq_left hc1]; linarith
      · rw [ite_eq_left hc2]; linarith
      · have hle := Finset.single_le_sum (f := fun j => if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
            ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) (fun _ _ => by split_ifs <;> positivity) hj
        rw [ite_eq_left hc3] at hle; linarith
    · rw [ite_eq_right hR]
      have hnn1 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by split_ifs <;> positivity
      have hnn2 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by split_ifs <;> positivity
      have hnn3 : 0 ≤ ∑ j ∈ Finset.Ico 1 J, (if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
          ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      linarith
  have hη_le1 : η ≤ 1 := by linarith only [hη_hi]
  -- Term 1: UOv
  have hB_ov : zetaAvg T (fun t => if V / (16 * (J : ℝ)) < ‖zEval t (UOv D η h i)‖ then
      ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) := by
    have hsupp : DirSuppBound (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (UOv D η h i) m0)) T := by
      have h1 := dirSuppBound_mul hP_supp
        (dirSuppBound_pow (Real.one_le_exp (by positivity)) (SingleModulusHybrid.dirSuppBound_UOv D η h i) m0)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans (hexp_le_T _ hlen_ov_bound)
      have hm2L : (m0 : ℝ) ≤ 2 * L := hm0_le_V.trans hV_hi
      have hterm : (m0 : ℝ) * (D / L ^ 4) ≤ 2 * D / L ^ 3 := by
        exact (mul_le_mul_of_nonneg_right hm2L (by positivity : 0 ≤ D / L ^ 4)).trans_eq (by field_simp [hL0.ne'])
      change 26 * D / L ^ 3 + (m0 : ℝ) * (D / L ^ 4) ≤ 28 * D / L ^ 3
      linarith [show 26 * D / L ^ 3 + 2 * D / L ^ 3 = 28 * D / L ^ 3 by ring]
    have hmk := zetaAvg_markov hT1 (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hUOv_1 hsupp
    have hov_b := UOv_l2_bounds hC3BS hD_ge10 hη0 hη_hi hL_ge10 hV_lo hV_hi hJ4 hJH
      (fun y hy hyh => (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.2)
    change (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ≤ 10 * C3BS / L ^ 3 ∧
        (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2) ≤ 20 * C3BS ^ 2 / L ^ 6 at hov_b
    have hinner : C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
        (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) ≤ C2H * (140 * C3BS ^ 2 / L ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ hC2H.le
      have ha : (m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 40 * C3BS ^ 2 / L ^ 5 :=
        (mul_le_mul (hm0_le_V.trans hV_hi) hov_b.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
          (by field_simp [hL0.ne']; ring)
      have hb' : (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 100 * C3BS ^ 2 / L ^ 5 := by
        refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hov_b.1 2).trans ?_
        rw [show (10 * C3BS / L ^ 3) ^ 2 = 100 * C3BS ^ 2 / L ^ 6 by ring]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hL6 : L ^ 6 = L ^ 5 * L := by ring
        have hL5 : (0 : ℝ) < L ^ 5 := by positivity
        nlinarith only [hL_ge10, hL5, hL6]
      linarith only [ha, hb', show 40 * C3BS ^ 2 / L ^ 5 + 100 * C3BS ^ 2 / L ^ 5 = 140 * C3BS ^ 2 / L ^ 5 by ring]
    have htau : 1 / (V / (16 * (J : ℝ))) ^ 2 ≤ 1024 * ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ^ 2 / L ^ 2 := by
      rw [show 1 / (V / (16 * (J : ℝ))) ^ 2 = 256 * (J : ℝ) ^ 2 / V ^ 2 by field_simp [hV0.ne', hJ0.ne']; ring]
      have hnum : (J : ℝ) ^ 2 ≤ ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ^ 2 := pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2
      have hden : (L / 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV_lo 2
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 256))
        (by positivity) hden).trans_eq (by ring)
    have hinner_nn : 0 ≤ C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
        (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) :=
      mul_nonneg hC2H.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
        (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ≤ Real.exp (-(2 / (1 : ℝ)) * (1 + 3)) :=
      (mul_le_mul htau hinner hinner_nn (by positivity)).trans hUov_base
    have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hinner_nn) hbase m0
    rw [mul_pow] at hpow
    have hl2_ov := hP_l2.2 (dOv η h) m0 hm0_pos
    refine hmk.trans ?_
    calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (16 * Real.pi * ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (UOv D η h i) m0)).support,
            ‖dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (UOv D η h i) m0) n‖ ^ 2)
        ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
            (32 * Real.pi * (Mbound * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
              (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith [Real.pi_pos]) hl2_ov (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
            (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
              (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) := by ring
      _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / (1 : ℝ)) * (1 + 3))) ^ m0 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_m0 (by positivity)
  -- Term 2: ULong0
  have hB_0 : zetaAvg T (fun t => if V / (16 * (J : ℝ)) < ‖zEval t (ULong0 D η w h i)‖ then
      ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) := by
    have hsupp : DirSuppBound (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULong0 D η w h i) m0)) T := by
      have h1 := dirSuppBound_mul hP_supp
        (dirSuppBound_pow (Real.one_le_exp hw0.le) (SingleModulusHybrid.dirSuppBound_ULong0 D η w h i) m0)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans (hexp_le_T _ hlen_main)
      have hm := mul_le_mul_of_nonneg_right hm0_le hw0.le
      have heq : (1 - 1 / s) * V * w = (1 - 1 / s) * D := by dsimp [w]; field_simp [hV0.ne']
      linarith
    have hmk := zetaAvg_markov hT1 (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hULong0_1 hsupp
    have hdisj := dirMul_l2_disjoint hP_smooth
      (dirSmooth_pow (SingleModulusHybrid.dirSmooth_linear_sum (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h)) m0)
      (SingleModulusHybrid.PLong0_disjoint_PLayer D w i)
    have hlin := linear_pow_l2_le (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h) m0
    have hl2_0 := ULong0_l2_bound hC2BS hD_ge10 hL_ge10 hV_lo hV_hi hJ4 hJH
      (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
    dsimp only at hl2_0
    have hfac_le : (m0.factorial : ℝ) ≤ V ^ m0 :=
      (by exact_mod_cast Nat.factorial_le_pow m0 : (m0.factorial : ℝ) ≤ (m0 : ℝ) ^ m0).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_V m0)
    have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
        ‖dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2 ≤
        Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0 := by
      unfold ULong0; rw [hdisj, mul_pow]
      exact mul_le_mul hP_l2.1 (hlin.trans (mul_le_mul hfac_le
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_0 m0)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m0) (pow_nonneg hV0.le m0)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have h86_nn : 0 ≤ 8 + 6 * Real.log L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)]
    have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ≤
        Real.exp (-(2 / (1 : ℝ)) * (1 + 3)) := by
      rw [show (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) =
          1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) / V by field_simp [hV0.ne', hJ0.ne']; ring]
      have hnum : 1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) ≤
          1024 * C2BS ^ 2 * ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ^ 2 * (8 + 6 * Real.log L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2) (by positivity)) h86_nn
      exact (div_le_div₀ (by positivity) hnum (by positivity) hV_lo).trans hU0_base
    have hpow := pow_le_pow_left₀ (by positivity) hbase m0
    rw [mul_pow] at hpow
    refine hmk.trans ?_
    calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (16 * Real.pi * ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
            ‖dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2)
        ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
            (32 * Real.pi * (Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith [Real.pi_pos]) hprod_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
            (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0) := by ring
      _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / (1 : ℝ)) * (1 + 3))) ^ m0 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_m0 (by positivity)
  -- Term 3: ULongJ sum
  have hB_J : ∑ j ∈ Finset.Ico 1 J, zetaAvg T (fun t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
        ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) := by
    have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
    have hCblock_pos : 0 < C_block := lt_of_lt_of_le (Real.exp_pos 1) hCblock_ge
    have hκ0 : 0 < κ := lt_min (by norm_num) (by norm_num)
    have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
    have hκ_leρ : κ ≤ (1 : ℝ) / 2 := min_le_right _ _
    have hC'_pos : 0 < C' := by
      have h1 : 1 ≤ Real.log C_block := by
        have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
      have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
      dsimp [C']; linarith only [h1, h2]
    have hθms_le1 : 1 - 1 / s ≤ 1 := by linarith only [div_nonneg zero_le_one hs_pos.le]
    have hz_w : D / L ^ 4 < w := by
      dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
      have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hL_ge10]
      have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      have hL4 : V < L ^ 4 := by nlinarith only [hL_ge10, hV_hi, hL2, hL4eq]
      exact mul_lt_mul_of_pos_left hL4 hD0
    have hterm_J : ∀ j ∈ Finset.Ico 1 J,
        zetaAvg T (fun t =>
          if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖zEval t (ULongJ η w h j)‖ then
            ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
          32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ)) := by
      intro j hj
      obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
      set d : ℝ := ((J - j : ℕ) : ℝ)
      have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
      have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      let mj : ℕ := ⌊(1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ)⌋₊
      have hmj_le : (mj : ℝ) ≤ (1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have hmj_le_Vj : (mj : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) :=
        hmj_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hθms_le1, hV0]) hj1_pos.le)
      have hsupp : DirSuppBound (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULongJ η w h j) mj)) T := by
        have h1 := dirSuppBound_mul hP_supp
          (dirSuppBound_pow (Real.one_le_exp (by positivity)) (SingleModulusHybrid.dirSuppBound_ULongJ η w h j) mj)
        refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine (Real.exp_le_exp.mpr ?_).trans (hexp_le_T _ hlen_main)
        have hm := mul_le_mul_of_nonneg_right hmj_le (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * w)
        have heq : (1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = (1 - 1 / s) * D := by
          dsimp [w]; field_simp [hj1_pos.ne', hV0.ne']
        change 26 * D / L ^ 3 + (mj : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 26 * D / L ^ 3 + (1 - 1 / s) * D
        linarith only [hm, heq]
      have hmk := zetaAvg_markov hT1 (by positivity : 0 < V / (16 * (J : ℝ) * d ^ 2)) _ _ mj hP_1 (hULongJ_1 j) hsupp
      have hdisj := dirMul_l2_disjoint hP_smooth
        (dirSmooth_pow (SingleModulusHybrid.dirSmooth_linear_sum (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h)) mj)
        (SingleModulusHybrid.PLongJ_disjoint_PLayer hz_w hj1)
      have hlin := linear_pow_l2_le (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h) mj
      have hl2_j := ULongJ_l2_bound hC2BS hD_ge10 hη0 hV0 hV_le_4D hJ4 hj1 hjJ hJH
        (fun y hy hyh => let h' := hBS_conv η h hη0 hη_le1 hh0 y hy hyh; ⟨h'.1, h'.2.1⟩)
      dsimp only at hl2_j
      have hfac_le : (mj.factorial : ℝ) ≤ (V / ((j + 1 : ℕ) : ℝ)) ^ mj :=
        (by exact_mod_cast Nat.factorial_le_pow mj : (mj.factorial : ℝ) ≤ (mj : ℝ) ^ mj).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hmj_le_Vj mj)
      have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULongJ η w h j) mj)).support,
          ‖dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2 ≤
          Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj := by
        unfold ULongJ; rw [hdisj, mul_pow]
        exact mul_le_mul hP_l2.1 (hlin.trans (mul_le_mul hfac_le
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_j mj)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) mj) (by positivity)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
      have hbase_le : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
          ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ≤
          C_block * d ^ 6 / V := by
        have hd_ne : d ≠ 0 := by linarith only [hd1]
        rw [show (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
            ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) =
            (256 * 60 * C2BS ^ 2) * d ^ 6 / V by field_simp [hV0.ne', hJ0.ne', hd_ne, hj1_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV0.le
      have h6logd : 6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) := by
        have h1 : Real.log d = Real.log ((κ / 6) * d) + Real.log (6 / κ) := by
          rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hκ0.ne']
        have h2 : Real.log ((κ / 6) * d) ≤ (κ / 6) * d - 1 := Real.log_le_sub_one_of_pos (by positivity)
        linarith only [h1, h2, hκ_le1]
      have hslope : κ ≤ (s - C') / (J : ℝ) := by
        rw [le_div_iff₀ hJ0]
        have hgap' : C' + 12 ≤ s - (J : ℝ) := by simpa [C1] using hSWA_gap
        nlinarith only [hgap', hκ_leρ, hJ0]
      have hgap_j : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) ≤ s - 6 * Real.log d - Real.log C_block := by
        have hrel : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - (d - 1) := by rw [hd_eq]; push_cast; ring
        have hrew : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) = (s - C') - (d - 1) * ((s - C') / (J : ℝ)) := by
          rw [hrel]; field_simp [hJ0.ne']
        rw [hrew]
        have hm := mul_le_mul_of_nonneg_left hslope (show 0 ≤ d - 1 by linarith only [hd1])
        dsimp [C'] at h6logd ⊢; linarith only [hm, h6logd]
      have hgap_pos : 0 < s - 6 * Real.log d - Real.log C_block := by
        have hsc' : 0 < s - C' := by rw [le_div_iff₀ hJ0] at hslope; nlinarith only [hslope, hJ0, hκ0]
        exact lt_of_lt_of_le (div_pos (mul_pos hj1_pos hsc') hJ0) hgap_j
      have hgap_le_s : s - 6 * Real.log d - Real.log C_block ≤ s := by
        have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
        have h2 : 0 ≤ Real.log C_block := Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hCblock_ge)
        linarith only [h1, h2]
      have hexp_base : (C_block * d ^ 6 / V) ^ mj ≤ Real.exp (-1 * V - 10 * V / (J : ℝ)) := by
        have heq_base : C_block * d ^ 6 / V = Real.exp (-(s - 6 * Real.log d - Real.log C_block)) := by
          have h1 : Real.exp (-(s - 6 * Real.log d - Real.log C_block)) =
              Real.exp (Real.log C_block) * Real.exp (6 * Real.log d) / Real.exp s := by
            rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
          rw [h1, Real.exp_log hCblock_pos, Real.exp_log hV0,
            show (6 : ℝ) * Real.log d = ((6 : ℕ) : ℝ) * Real.log d by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity : 0 < d ^ 6)]
        rw [heq_base, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hmj_sub : (1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ) - 1 < (mj : ℝ) := Nat.sub_one_lt_floor _
        have hprod_lb : ((1 - 1 / s) * V / (J : ℝ)) * (s - C') - s ≤
            (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) := by
          have h1 := mul_le_mul_of_nonneg_right hmj_sub.le hgap_pos.le
          have h2 := mul_le_mul_of_nonneg_left hgap_j (by positivity : 0 ≤ (1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ))
          rw [show (1 - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) =
              ((1 - 1 / s) * V / (J : ℝ)) * (s - C') by field_simp [hj1_pos.ne', hJ0.ne']] at h2
          linarith only [h1, h2, hgap_le_s]
        have hθ_part : 1 * V + 12 * V / (J : ℝ) ≤ (1 * V / (J : ℝ)) * (s - C') := by
          have h1 : (J : ℝ) + 12 ≤ s - C' := by
            have hgap' : C' + 12 ≤ s - (J : ℝ) := by simpa [C1] using hSWA_gap
            linarith only [hgap']
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 * V / (J : ℝ))
          have heq : 1 * V / (J : ℝ) * ((J : ℝ) + 12) = 1 * V + 12 * V / (J : ℝ) := by field_simp [hJ0.ne']
          linarith only [hm, heq]
        have h1s_part : (1 / s * V / (J : ℝ)) * (s - C') ≤ V / (J : ℝ) := by
          have h1 : (s - C') / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith only [hC'_pos])
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ V / (J : ℝ))
          linarith only [hm, show 1 / s * V / (J : ℝ) * (s - C') = V / (J : ℝ) * ((s - C') / s) by ring]
        have hs_part : s ≤ V / (J : ℝ) := by
          have h1 : s * (J : ℝ) / V ≤ 1 := by
            have hlog2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hL_ge10])
            have ha := mul_le_mul hs_le_log2L hJ_le_Jmax hJ0.le hlog2L_nn
            exact (div_le_div₀ (by positivity) ha (by linarith only [hL_ge10]) hV_lo).trans hsJ_le1
          rw [div_le_iff₀ hV0] at h1; rw [le_div_iff₀ hJ0]; linarith only [h1]
        have hsplit : ((1 - 1 / s) * V / (J : ℝ)) * (s - C') =
            (1 * V / (J : ℝ)) * (s - C') - (1 / s * V / (J : ℝ)) * (s - C') := by ring
        have hneg_mj : (mj : ℝ) * -(s - 6 * Real.log d - Real.log C_block) =
            -((mj : ℝ) * (s - 6 * Real.log d - Real.log C_block)) := by ring
        have h10 : 12 * V / (J : ℝ) - V / (J : ℝ) - V / (J : ℝ) = 10 * V / (J : ℝ) := by ring
        linarith only [hprod_lb, hθ_part, h1s_part, hs_part, hsplit, hneg_mj, h10]
      have hpow := (pow_le_pow_left₀ (by positivity) hbase_le mj).trans hexp_base
      rw [mul_pow] at hpow
      refine hmk.trans ?_
      calc (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
            (16 * Real.pi * ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULongJ η w h j) mj)).support,
              ‖dirMul (PPoly D η (-1) (1 / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2)
          ≤ (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
              (32 * Real.pi * (Mbound * ((V / ((j + 1 : ℕ) : ℝ)) *
                (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (by linarith [Real.pi_pos]) hprod_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
              ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj) := by ring
        _ ≤ 32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    refine (Finset.sum_le_sum hterm_J).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
    have hJ_le_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) := by
      have h1 : (L / 2) / ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
        div_le_div₀ (by positivity) hV_lo hJ0 hJ_le_Jmax
      exact (hJ_le_Jmax.trans hJ_exp).trans (Real.exp_le_exp.mpr h1)
    calc ((J - 1 : ℕ) : ℝ) * (32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ)))
        ≤ (J : ℝ) * (32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ))) :=
          mul_le_mul_of_nonneg_right hJ_le_exp (by positivity)
      _ = 32 * Real.pi * Mbound * Real.exp (-1 * V - 9 * V / (J : ℝ)) := by
          rw [show Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-1 * V - 10 * V / (J : ℝ))) =
              32 * Real.pi * Mbound * (Real.exp (V / (J : ℝ)) * Real.exp (-1 * V - 10 * V / (J : ℝ))) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ 32 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ V / (J : ℝ) := by positivity
          linarith [show 9 * V / (J : ℝ) = 9 * (V / (J : ℝ)) by ring,
            show 3 * V / (J : ℝ) = 3 * (V / (J : ℝ)) by ring]
  have htot : zetaAvg T (fun t => if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-1 * V - 3 * V / (J : ℝ)) := by
    linarith only [hunion, hB_ov, hB_0, hB_J]
  refine htot.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith only [hL_ge100])
  have hstep : (3 / 2 : ℝ) * L / Real.log (2 * L) ≤ 3 * V / (J : ℝ) := by
    have h1 : (L / 2) / ((1 / (1 / 1 : ℝ)) * Real.log (2 * L)) ≤ V / (J : ℝ) :=
      div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    have e1 : 3 * ((L / 2) / ((1 / (1 / 1 : ℝ)) * Real.log (2 * L))) = (3 / 2 : ℝ) * L / Real.log (2 * L) := by
      field_simp [hlog2L_pos.ne']
    have e2 : 3 * (V / (J : ℝ)) = 3 * V / (J : ℝ) := by ring
    linarith only [h2, e1, e2]
  linarith only [hstep]

/-! ### Stopping-tree partition and upper bound theorem for `riemannZeta` -/

private def zGoodBlocks (D η : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  ∀ j < i, ‖zEval t (BPoly D η (-1) j)‖ ≤ LLayer D j

private def zBlockExit (D η : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  zGoodBlocks D η i t ∧ (i = 0 ∨ zR D η (i - 1) t ≤ LLayer D i) ∧ LLayer D i < ‖zEval t (BPoly D η (-1) i)‖

private def zResidExit (D η : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  zGoodBlocks D η (i + 1) t ∧ LLayer D i / 2 < zR D η i t ∧ zR D η i t ≤ 2 * LLayer D i

private def zSurv (D η : ℝ) : ℕ → ℝ → Prop
  | 0, _ => True
  | i + 1, t => zSurv D η i t ∧ ‖zEval t (BPoly D η (-1) i)‖ ≤ LLayer D i ∧ zR D η i t ≤ LLayer D i / 2

private lemma zSurv_goodBlocks (D η : ℝ) : ∀ i t, zSurv D η i t → zGoodBlocks D η i t
  | 0, _, _ => fun _ hj => (Nat.not_lt_zero _ hj).elim
  | i + 1, t, ⟨hs, hB, _⟩ => fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact zSurv_goodBlocks D η i t hs j hlt
      · exact hB

private lemma zSurv_prev_R (D η : ℝ) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) (hs : zSurv D η i t) :
    zR D η (i - 1) t ≤ LLayer D i := by
  cases i with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 := hs.2.2
    rwa [LLayer_succ]

private lemma z_halving_partition {D η : ℝ} (hD : 10 ≤ D) (t : ℝ) (hY_cap : zY η t ≤ 2 * D)
    (I : ℕ) (f : ℝ) (hf_nn : 0 ≤ f) :
    letI := Classical.propDecidable
    f ≤ (if zSurv D η I t then f else 0) +
      ∑ i ∈ Finset.range I,
        ((if zBlockExit D η i t then f else 0) + (if zResidExit D η i t then f else 0)) := by
  classical
  have hstep : ∀ i : ℕ,
      (if zSurv D η i t then f else 0) ≤
        (if zSurv D η (i + 1) t then f else 0) +
        ((if zBlockExit D η i t then f else 0) + (if zResidExit D η i t then f else 0)) := by
    intro i
    by_cases hs : zSurv D η i t
    · rw [ite_eq_left hs]
      by_cases hs1 : zSurv D η (i + 1) t
      · rw [ite_eq_left hs1]
        have h1 : 0 ≤ (if zBlockExit D η i t then f else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if zResidExit D η i t then f else 0) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_right hs1, zero_add]
        have hgood := zSurv_goodBlocks D η i t hs
        by_cases hB : LLayer D i < ‖zEval t (BPoly D η (-1) i)‖
        · have hbe : zBlockExit D η i t := ⟨hgood,
            if hi0 : i = 0 then Or.inl hi0 else Or.inr (zSurv_prev_R D η (by omega) t hs), hB⟩
          rw [ite_eq_left hbe]
          have h2 : 0 ≤ (if zResidExit D η i t then f else 0) := by split_ifs <;> linarith
          linarith
        · have hBle : ‖zEval t (BPoly D η (-1) i)‖ ≤ LLayer D i := le_of_not_gt hB
          have hRgt : LLayer D i / 2 < zR D η i t := by
            by_contra hRle; exact hs1 ⟨hs, hBle, le_of_not_gt hRle⟩
          have hgood1 : zGoodBlocks D η (i + 1) t := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hgood j hlt
            · exact hBle
          have hRhi : zR D η i t ≤ 2 * LLayer D i := by
            by_cases hi0 : i = 0
            · subst hi0
              have hS0 : zS D η 0 t = 0 := by
                unfold zS SVal; simp [BPoly, layerBPoly, QLayer_zero_empty hD, dirEval]
              have hL0 : LLayer D 0 = 2 * D := by simp [LLayer]
              unfold zR; rw [hS0, Complex.zero_re, sub_zero, hL0]; linarith
            · have hprev := zSurv_prev_R D η (by omega) t hs
              have hSstep : zS D η i t = zS D η (i - 1) t + zEval t (BPoly D η (-1) i) := by
                unfold zS SVal zEval
                have heq : i + 1 = (i - 1 + 1) + 1 := by omega
                rw [heq, Finset.sum_range_succ, show i - 1 + 1 = i by omega]
              have hRstep : zR D η i t = zR D η (i - 1) t - (zEval t (BPoly D η (-1) i)).re := by
                unfold zR; rw [hSstep, Complex.add_re]; ring
              have hneg_re : -(zEval t (BPoly D η (-1) i)).re ≤ ‖zEval t (BPoly D η (-1) i)‖ :=
                (neg_le_abs _).trans (Complex.abs_re_le_norm _)
              linarith
          have hre : zResidExit D η i t := ⟨hgood1, hRgt, hRhi⟩
          rw [ite_eq_left hre]
          have h1 : 0 ≤ (if zBlockExit D η i t then f else 0) := by split_ifs <;> linarith
          linarith
    · rw [ite_eq_right hs]
      have h0 : 0 ≤ (if zSurv D η (i + 1) t then f else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if zBlockExit D η i t then f else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if zResidExit D η i t then f else 0) := by split_ifs <;> linarith
      linarith
  induction I with
  | zero => simp [zSurv]
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hstep k]

private lemma integrableOn_ite_continuousOn {T : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop} [DecidablePred P]
    (hf : ContinuousOn f (Icc T (2 * T))) (hP : MeasurableSet ({t : ℝ | P t} ∩ Icc T (2 * T))) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc T (2 * T)) := by
  have hcongr : EqOn (fun t => if P t then f t else 0)
      (Set.indicator ({t : ℝ | P t} ∩ Icc T (2 * T)) f) (Icc T (2 * T)) := by
    intro t ht; simp [Set.indicator, ht]
  exact ((hf.integrableOn_compact isCompact_Icc).indicator hP).congr_fun hcongr.symm measurableSet_Icc

private lemma measurableSet_inter_Icc_of_continuousOn_lt {T a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc T (2 * T))) :
    MeasurableSet ({t : ℝ | a < f t} ∩ Icc T (2 * T)) := by
  have hopen : IsOpen (Subtype.val ⁻¹' {t : ℝ | a < f t} : Set (Icc T (2 * T))) :=
    isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp hf)
  obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp hopen
  have heq : {t : ℝ | a < f t} ∩ Icc T (2 * T) = U ∩ Icc T (2 * T) := by
    ext t; constructor
    · rintro ⟨h1, h2⟩; exact ⟨show (⟨t, h2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' U from hUeq.symm ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨show (⟨t, h2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' {t | a < f t} from hUeq ▸ h1, h2⟩
  rw [heq]; exact hUopen.measurableSet.inter measurableSet_Icc

private lemma measurableSet_inter_Icc_of_continuousOn_le {T a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc T (2 * T))) :
    MeasurableSet ({t : ℝ | f t ≤ a} ∩ Icc T (2 * T)) := by
  have hclosed : IsClosed (Subtype.val ⁻¹' {t : ℝ | f t ≤ a} : Set (Icc T (2 * T))) :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hf) continuous_const
  obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.mp hclosed
  have heq : {t : ℝ | f t ≤ a} ∩ Icc T (2 * T) = F ∩ Icc T (2 * T) := by
    ext t; constructor
    · rintro ⟨h1, h2⟩; exact ⟨show (⟨t, h2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' F from hFeq.symm ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨show (⟨t, h2⟩ : Icc T (2 * T)) ∈ Subtype.val ⁻¹' {t | f t ≤ a} from hFeq ▸ h1, h2⟩
  rw [heq]; exact hFclosed.measurableSet.inter measurableSet_Icc

private lemma z_compact_layer_cake {T a b' : ℝ} (hT : 0 < T) (hab : a ≤ b')
    {f w : ℝ → ℝ} (hf : ContinuousOn f (Icc T (2 * T))) (hw : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    IntegrableOn (fun V => Real.exp V * zetaAvg T (fun t => if V < f t then w t else 0)) (Icc a b') ∧
    zetaAvg T (fun t => if a < f t ∧ f t ≤ b' then Real.exp (f t) * w t else 0) ≤
      Real.exp a * zetaAvg T (fun t => if a < f t then w t else 0) +
      ∫ V in Icc a b', Real.exp V * zetaAvg T (fun t => if V < f t then w t else 0) := by
  -- Extend f continuously to ℝ by clamping to [T, 2T] so SingleModulusHybrid.compact_layer_cake_single applies directly!
  let cl (t : ℝ) : ℝ := max T (min (2 * T) t)
  have hcl_mem : ∀ t, cl t ∈ Icc T (2 * T) := fun t =>
    ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have hcl_eq : ∀ t ∈ Icc T (2 * T), cl t = t := fun t ht => by
    dsimp [cl]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let fext (t : ℝ) : ℝ := f (cl t)
  have hfext : Continuous fext := by
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    exact hf.comp_continuous hcl_cont hcl_mem
  have hlc := SingleModulusHybrid.compact_layer_cake_single (T := T) (b := T) (a := a) (b' := b') (r := 1)
    zero_lt_one hab hfext hw hw_nn
  have h2T : T + T = 2 * T := by ring
  rw [h2T] at hlc
  have hfeq : ∀ V : ℝ, (∫ t in Icc T (2 * T), if V < f t then w t else 0) =
      ∫ t in Icc T (2 * T), if V < fext t then w t else 0 := fun V =>
    setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [fext, hcl_eq t ht]
  have hfeq2 : (∫ t in Icc T (2 * T), if a < f t ∧ f t ≤ b' then Real.exp (f t) * w t else 0) =
      ∫ t in Icc T (2 * T), if a < fext t ∧ fext t ≤ b' then Real.exp (fext t) * w t else 0 :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [fext, hcl_eq t ht]
  constructor
  · have h1 : IntegrableOn (fun V => (1 / T) * (Real.exp (1 * V) * ∫ t in Icc T (2 * T), if V < fext t then w t else 0))
        (Icc a b') := hlc.1.const_mul (1 / T)
    refine h1.congr_fun (fun V _ => ?_) measurableSet_Icc
    unfold zetaAvg; rw [hfeq V]; simp only [one_mul]; ring
  · unfold zetaAvg
    rw [hfeq2, hfeq a]
    have hpull : (∫ V in Icc a b', Real.exp V * ((1 / T) * ∫ t in Icc T (2 * T), if V < f t then w t else 0)) =
        (1 / T) * ∫ V in Icc a b', Real.exp (1 * V) * ∫ t in Icc T (2 * T), if V < fext t then w t else 0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun V _ => ?_
      rw [hfeq V]; simp only [one_mul]; ring
    rw [hpull]
    have hmul := mul_le_mul_of_nonneg_left hlc.2 (by positivity : 0 ≤ 1 / T)
    simp only [one_mul] at hmul ⊢
    linarith

lemma zeta_upper_bound (rh : RiemannHypothesis) {c : ℝ} (hc : 0 < c) :
    ∃ c2 T0 : ℝ, 0 < c2 ∧ 10 ≤ T0 ∧
      ∀ T η : ℝ, T0 ≤ T → c / Real.log T ≤ η → η ≤ 1 / 4 →
        (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T ≤ c2 * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (1 / 2) (by norm_num)
  obtain ⟨Dcap, hDcap_e100, hYcap⟩ := zeta_pointwise_log_inv_le rh hc
  obtain ⟨Ltail, hLtail_ge, htail_bound⟩ := zeta_weighted_tail_bound rh hc hC1H hC2H hHTH_raw
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := SingleModulusHybrid.section4_thresholds (r := 1) (θ := 1) zero_lt_one zero_lt_one le_rfl hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (1 * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max Dcap (max (Real.exp 100) L_star)
  let T0 : ℝ := max 10 (Real.exp D0)
  refine ⟨C, T0, by positivity, le_max_left .., ?_⟩
  intro T η hT_T0 hη_lo hη_hi
  classical
  have hT10 : 10 ≤ T := (le_max_left ..).trans hT_T0
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set D : ℝ := Real.log T
  have hD_D0 : D0 ≤ D := by
    have h1 := Real.log_le_log (Real.exp_pos D0) ((le_max_right ..).trans hT_T0)
    rwa [Real.log_exp] at h1
  have hD_e100 : Real.exp 100 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD_D0
  have hD_Dcap : Dcap ≤ D := (le_max_left _ _).trans hD_D0
  have hD_Lstar : L_star ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD_D0
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0_pos) hη_lo
  have hLstar_1000 : 1000 ≤ L_star := (le_max_left _ _).trans hLstar_ge
  have hLstar_tail : Ltail ≤ L_star := (le_max_right _ _).trans hLstar_ge
  set Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly D η (-1) (1 / 2) j).support, ‖PPoly D η (-1) (1 / 2) j n‖ ^ 2 ≤ Mbound := fun j =>
    (PPoly_l2_le (ε := -1) hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) hη0 hη_hi (by norm_num) hC1H hC2H j
      (hHTH_raw η · hη0 hη_hi)).1
  have hex_I : ∃ i : ℕ, LLayer D i < L_star := by
    let k : ℕ := ⌈2 * D / L_star⌉₊ + 1
    refine ⟨k, ?_⟩
    unfold LLayer; rw [div_lt_iff₀ (by positivity)]
    have hk_gt : 2 * D / L_star < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [k]; push_cast; linarith)
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hmul := mul_lt_mul_of_pos_left (hk_gt.trans h2k) (show 0 < L_star by linarith)
    rwa [mul_div_cancel₀ _ (show L_star ≠ 0 by linarith)] at hmul
  let I : ℕ := Nat.find hex_I
  have hI_lt : LLayer D I < L_star := Nat.find_spec hex_I
  have hI_min : ∀ i < I, L_star ≤ LLayer D i := fun i hi => le_of_not_gt (Nat.find_min hex_I hi)
  have hI_pos : 1 ≤ I := by
    by_contra h0
    have hI0 : I = 0 := by omega
    rw [hI0, LLayer, pow_zero, div_one] at hI_lt; linarith
  have hL_Iprev : L_star ≤ LLayer D (I - 1) := hI_min (I - 1) (by omega)
  have hcontY : ContinuousOn (fun t => Real.exp (zY η t)) (Icc T (2 * T)) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_zY rh hT0 hη0)
  have hmeas_GB : ∀ k : ℕ, MeasurableSet ({t : ℝ | zGoodBlocks D η k t} ∩ Icc T (2 * T)) := fun k =>
    (SingleModulusHybrid.measurableSet_GoodBlocks hD_ge10 η (-1) k 1).inter measurableSet_Icc
  have hmeas_Surv : ∀ k : ℕ, MeasurableSet ({t : ℝ | zSurv D η k t} ∩ Icc T (2 * T)) := by
    intro k; induction k with
    | zero => simp [zSurv]
    | succ k ih =>
      have hB : MeasurableSet ({t : ℝ | ‖zEval t (BPoly D η (-1) k)‖ ≤ LLayer D k} ∩ Icc T (2 * T)) :=
        (isClosed_le (continuous_dirEval (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.BPoly_support_ge_one hD_ge10 k)).norm
          continuous_const).measurableSet.inter measurableSet_Icc
      have hR := measurableSet_inter_Icc_of_continuousOn_le (a := LLayer D k / 2)
        (continuousOn_zR rh hT0 hD_ge10 hη0 k)
      have heq : {t : ℝ | zSurv D η (k + 1) t} ∩ Icc T (2 * T) =
          ({t : ℝ | zSurv D η k t} ∩ Icc T (2 * T)) ∩
          (({t : ℝ | ‖zEval t (BPoly D η (-1) k)‖ ≤ LLayer D k} ∩ Icc T (2 * T)) ∩
           ({t : ℝ | zR D η k t ≤ LLayer D k / 2} ∩ Icc T (2 * T))) := by
        ext t; simp only [zSurv, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq]; exact ih.inter (hB.inter hR)
  have hmeas_BE : ∀ i : ℕ, MeasurableSet ({t : ℝ | zBlockExit D η i t} ∩ Icc T (2 * T)) := fun i => by
    have h1 := hmeas_GB i
    have h2 : MeasurableSet ({t : ℝ | i = 0 ∨ zR D η (i - 1) t ≤ LLayer D i} ∩ Icc T (2 * T)) := by
      by_cases hi0 : i = 0
      · simp [hi0, measurableSet_Icc]
      · have heq : {t : ℝ | i = 0 ∨ zR D η (i - 1) t ≤ LLayer D i} = {t : ℝ | zR D η (i - 1) t ≤ LLayer D i} := by
          ext t; simp [hi0]
        rw [heq]; exact measurableSet_inter_Icc_of_continuousOn_le (continuousOn_zR rh hT0 hD_ge10 hη0 (i - 1))
    have h3 : MeasurableSet ({t : ℝ | LLayer D i < ‖zEval t (BPoly D η (-1) i)‖} ∩ Icc T (2 * T)) :=
      (isOpen_lt continuous_const (continuous_dirEval (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.BPoly_support_ge_one hD_ge10 i)).norm).measurableSet.inter measurableSet_Icc
    have heq : {t : ℝ | zBlockExit D η i t} ∩ Icc T (2 * T) =
        ({t : ℝ | zGoodBlocks D η i t} ∩ Icc T (2 * T)) ∩
        (({t : ℝ | i = 0 ∨ zR D η (i - 1) t ≤ LLayer D i} ∩ Icc T (2 * T)) ∩
         ({t : ℝ | LLayer D i < ‖zEval t (BPoly D η (-1) i)‖} ∩ Icc T (2 * T))) := by
      ext t; simp only [zBlockExit, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]; exact h1.inter (h2.inter h3)
  have hmeas_RE : ∀ i : ℕ, MeasurableSet ({t : ℝ | zResidExit D η i t} ∩ Icc T (2 * T)) := fun i => by
    have h1 := hmeas_GB (i + 1)
    have h2 := measurableSet_inter_Icc_of_continuousOn_lt (a := LLayer D i / 2) (continuousOn_zR rh hT0 hD_ge10 hη0 i)
    have h3 := measurableSet_inter_Icc_of_continuousOn_le (a := 2 * LLayer D i) (continuousOn_zR rh hT0 hD_ge10 hη0 i)
    have heq : {t : ℝ | zResidExit D η i t} ∩ Icc T (2 * T) =
        ({t : ℝ | zGoodBlocks D η (i + 1) t} ∩ Icc T (2 * T)) ∩
        (({t : ℝ | LLayer D i / 2 < zR D η i t} ∩ Icc T (2 * T)) ∩
         ({t : ℝ | zR D η i t ≤ 2 * LLayer D i} ∩ Icc T (2 * T))) := by
      ext t; simp only [zResidExit, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]; exact h1.inter (h2.inter h3)
  have hpart : zetaAvg T (fun t => Real.exp (zY η t)) ≤
      zetaAvg T (fun t => if zSurv D η I t then Real.exp (zY η t) else 0) +
      ∑ i ∈ Finset.range I,
        (zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) +
         zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0)) := by
    have hintY : IntegrableOn (fun t => Real.exp (zY η t)) (Icc T (2 * T)) :=
      hcontY.integrableOn_compact isCompact_Icc
    have hintS := integrableOn_ite_continuousOn hcontY (hmeas_Surv I)
    have hintB : ∀ i ∈ Finset.range I, IntegrableOn (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) (Icc T (2 * T)) :=
      fun i _ => integrableOn_ite_continuousOn hcontY (hmeas_BE i)
    have hintR : ∀ i ∈ Finset.range I, IntegrableOn (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0) (Icc T (2 * T)) :=
      fun i _ => integrableOn_ite_continuousOn hcontY (hmeas_RE i)
    have hintBR : ∀ i ∈ Finset.range I, IntegrableOn (fun t =>
        (if zBlockExit D η i t then Real.exp (zY η t) else 0) +
        (if zResidExit D η i t then Real.exp (zY η t) else 0)) (Icc T (2 * T)) :=
      fun i hi => (hintB i hi).add (hintR i hi)
    have hintSum := integrable_finsetSum (Finset.range I) hintBR
    have hrew : ∑ i ∈ Finset.range I,
        (zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) +
         zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0)) =
        zetaAvg T (fun t => ∑ i ∈ Finset.range I,
          ((if zBlockExit D η i t then Real.exp (zY η t) else 0) +
           (if zResidExit D η i t then Real.exp (zY η t) else 0))) := by
      rw [zetaAvg_finset_sum (Finset.range I) hintBR]
      exact Finset.sum_congr rfl fun i hi => (zetaAvg_add (hintB i hi) (hintR i hi)).symm
    rw [hrew, ← zetaAvg_add hintS hintSum]
    exact zetaAvg_mono hT0 hintY (hintS.add hintSum) fun t ht =>
      z_halving_partition hD_ge10 t (hYcap T η t hT10 hD_Dcap hη_lo (by linarith) ht) I _ (Real.exp_pos _).le
  -- Term 1: Terminal survival at I
  have hterm_le : zetaAvg T (fun t => if zSurv D η I t then Real.exp (zY η t) else 0) ≤
      32 * Real.pi * Real.exp (1 * L_star + 1) * Mbound := by
    have hLprev10 : 10 ≤ LLayer D (I - 1) := by linarith
    have hP_supp := PPoly_suppBound (η := η) (ε := -1) (k := 1 / 2) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPoly D η (-1) (1 / 2) (I - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hpt : zetaAvg T (fun t => if zSurv D η I t then Real.exp (zY η t) else 0) ≤
        Real.exp (1 * L_star + 1) * zetaAvg T (fun t => ‖zEval t (PPoly D η (-1) (1 / 2) (I - 1))‖ ^ 2) := by
      rw [← zetaAvg_const_mul]
      refine zetaAvg_mono hT0 (integrableOn_ite_continuousOn hcontY (hmeas_Surv I))
        ((continuous_const.mul ((continuous_dirEval (1 : DirichletCharacter ℂ 1) hP_1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
        fun t _ => ?_
      by_cases hs : zSurv D η I t
      · rw [ite_eq_left hs]
        have hR_le : zR D η (I - 1) t ≤ L_star := (zSurv_prev_R D η hI_pos t hs).trans hI_lt.le
        have hgood := zSurv_goodBlocks D η I t hs
        have hPlb := PPoly_lower (q := 1) hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) (le_rfl)
          hLprev10 1 t (fun j hj => hgood j (by omega))
        have hY_eq : zY η t = zR D η (I - 1) t + (zS D η (I - 1) t).re := by unfold zR; ring
        rw [hY_eq, Real.exp_add]
        have h1 : Real.exp (zR D η (I - 1) t) ≤ Real.exp (1 * L_star) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp ((zS D η (I - 1) t).re) ≤ Real.exp 1 * ‖zEval t (PPoly D η (-1) (1 / 2) (I - 1))‖ ^ 2 := by
          simpa only [zS, zEval, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using hPlb
        exact (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add])
      · rw [ite_eq_right hs]; positivity
    have hsupp_T : DirSuppBound (PPoly D η (-1) (1 / 2) (I - 1)) T := by
      have h26 := (hLstar_spec (LLayer D (I - 1)) hL_Iprev).1
      have hlen : 26 * D / (LLayer D (I - 1)) ^ 3 ≤ D := by
        have hm := mul_le_mul_of_nonneg_right h26 hD0_pos.le
        linarith [show 26 / (LLayer D (I - 1)) ^ 3 * D = 26 * D / (LLayer D (I - 1)) ^ 3 by ring]
      exact fun n hn => ⟨(hP_supp n hn).1, (hP_supp n hn).2.trans ((Real.exp_le_exp.mpr hlen).trans_eq (Real.exp_log hT0))⟩
    have hmv := zetaAvg_dirEval_le hT1 _ hsupp_T
    calc zetaAvg T (fun t => if zSurv D η I t then Real.exp (zY η t) else 0)
        ≤ Real.exp (1 * L_star + 1) * (16 * Real.pi * Mbound) :=
          hpt.trans (mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left (hP_l2 (I - 1)) (by positivity))) (Real.exp_pos _).le)
      _ ≤ 32 * Real.pi * Real.exp (1 * L_star + 1) * Mbound := by
          have : 0 ≤ Real.exp (1 * L_star + 1) * Mbound := by positivity
          nlinarith [Real.pi_pos]
  -- Term 2: Block and residual exits over i < I
  have hexits_le : ∑ i ∈ Finset.range I,
      (zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) +
       zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0)) ≤ Mbound := by
    have hlayer : ∀ i ∈ Finset.range I,
        zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) +
        zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0) ≤
        2 * Mbound / LLayer D i := by
      intro i hi
      have hLi_star : L_star ≤ LLayer D i := hI_min i (Finset.mem_range.mp hi)
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hLstar_spec (LLayer D i) hLi_star
      set L : ℝ := LLayer D i
      have hL0 : 0 < L := by linarith
      have hL10 : 10 ≤ L := by linarith
      -- Block exit bound
      have hB : zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) ≤ Mbound / L := by
        by_cases hi0 : i = 0
        · subst hi0
          have hzero : ∀ t, (if zBlockExit D η 0 t then Real.exp (zY η t) else 0) = 0 := fun t => by
            have hf : ¬ zBlockExit D η 0 t := fun hbe => by
              have hB0 : BPoly D η (-1) 0 = 0 := by simp [BPoly, layerBPoly, QLayer_zero_empty hD_ge10]
              have hlt := hbe.2.2
              rw [hB0, show zEval t 0 = 0 by simp [zEval, dirEval], norm_zero] at hlt; linarith
            rw [ite_eq_right hf]
          simp_rw [hzero]; unfold zetaAvg; simp only [integral_zero, mul_zero]; exact div_nonneg hM_nn hL0.le
        · have hi1 : 1 ≤ i := by omega
          have hLprev : LLayer D (i - 1) = 2 * L := by
            have h1 := LLayer_succ D (i - 1); rw [show (i - 1) + 1 = i by omega] at h1; linarith
          have hLprev10 : 10 ≤ LLayer D (i - 1) := by linarith
          let m : ℕ := ⌊L⌋₊
          have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL0.le
          have hm_gt : L - 1 < (m : ℝ) := Nat.sub_one_lt_floor L
          have hP_supp := PPoly_suppBound (η := η) (ε := -1) (k := 1 / 2) hD_ge10 hLprev10
          have hP_1 : ∀ n ∈ (PPoly D η (-1) (1 / 2) (i - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
          have hBL_supp := SingleModulusHybrid.BPolyLin_suppBound (η := η) hD_ge10 i
          have hBL_1 : ∀ n ∈ (BPolyLin D η i).support, 1 ≤ n := fun n hn => (hBL_supp n hn).1
          have hpt_le : zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) ≤
              Real.exp (L + 1) * zetaAvg T (fun t =>
                if L / 2 < ‖zEval t (BPolyLin D η i)‖ then
                  ‖zEval t (PPoly D η (-1) (1 / 2) (i - 1))‖ ^ 2 else 0) := by
            rw [← zetaAvg_const_mul]
            refine zetaAvg_mono hT0 (integrableOn_ite_continuousOn hcontY (hmeas_BE i))
              ((integrableOn_ite_continuousOn ((continuous_dirEval (1 : DirichletCharacter ℂ 1) hP_1).norm.pow 2).continuousOn
                ((isOpen_lt continuous_const (continuous_dirEval (1 : DirichletCharacter ℂ 1) hBL_1).norm).measurableSet.inter measurableSet_Icc)).const_mul _)
              fun t _ => ?_
            by_cases hbe : zBlockExit D η i t
            · rw [ite_eq_left hbe]
              obtain ⟨hgood, hRor, hBgt⟩ := hbe
              have hR_le : zR D η (i - 1) t ≤ L := hRor.resolve_left hi0
              have hquad := (BPoly_quad_bound (q := 1) hD_ge10 hη0 (by norm_num : |(-1 : ℝ)| ≤ 1) i 1 t).1
              change ‖zEval t (BPoly D η (-1) i) - zEval t (BPolyLin D η i)‖ ≤ 5 at hquad
              have hBL_gt : L / 2 < ‖zEval t (BPolyLin D η i)‖ := by
                have htri := norm_sub_norm_le (zEval t (BPoly D η (-1) i)) (zEval t (BPolyLin D η i))
                linarith only [hBgt, hquad, htri, hL10]
              rw [ite_eq_left hBL_gt]
              have hPlb := PPoly_lower (q := 1) hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
                hLprev10 1 t (fun j hj => hgood j (by omega))
              have hY_eq : zY η t = zR D η (i - 1) t + (zS D η (i - 1) t).re := by unfold zR; ring
              rw [hY_eq, Real.exp_add]
              have h1 : Real.exp (zR D η (i - 1) t) ≤ Real.exp L := Real.exp_le_exp.mpr hR_le
              have h2 : Real.exp ((zS D η (i - 1) t).re) ≤ Real.exp 1 * ‖zEval t (PPoly D η (-1) (1 / 2) (i - 1))‖ ^ 2 := by
                simpa only [zS, zEval, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using hPlb
              exact (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add])
            · rw [ite_eq_right hbe]; split_ifs <;> positivity
          have hsupp : DirSuppBound (dirMul (PPoly D η (-1) (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m)) T := by
            have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) hBL_supp m)
            refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
            rw [hLprev, ← Real.exp_nat_mul, ← Real.exp_add]
            refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hT0)
            have hm1 : (m : ℝ) * (D / L ^ 4) ≤ D / L ^ 3 :=
              (mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ D / L ^ 4)).trans_eq (by field_simp [hL0.ne'])
            have h5 : 5 * D / L ^ 3 ≤ D := by
              have h5_26 : 5 / L ^ 3 ≤ (1 : ℝ) / 2 := (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hs1
              have hm' := mul_le_mul_of_nonneg_right h5_26 hD0_pos.le
              linarith [show 5 / L ^ 3 * D = 5 * D / L ^ 3 by ring]
            have h26 : 26 * D / (2 * L) ^ 3 = (26 / 8 : ℝ) * (D / L ^ 3) := by ring
            have hnn : 0 ≤ D / L ^ 3 := by positivity
            linarith [show 5 * D / L ^ 3 = 5 * (D / L ^ 3) by ring]
          have hmk := zetaAvg_markov hT1 (by positivity : 0 < L / 2) _ _ m hP_1 hBL_1 hsupp
          have hdisj := dirMul_l2_disjoint (PPoly_smooth (η := η) (ε := -1) (k := 1 / 2) hD_ge10 (i - 1))
            (dirSmooth_pow (SingleModulusHybrid.dirSmooth_linear_sum (Q := QLayer D i)
              (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
              (fun p => (-(primeAmp η p : ℝ) : ℂ))) m)
            (SingleModulusHybrid.PLayer_pred_disjoint_QLayer hi1)
          have hlin := linear_pow_l2_le (Q := QLayer D i)
            (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
            (fun p => (-(primeAmp η p : ℝ) : ℂ)) m
          have hquad2 : ∑ p ∈ QLayer D i, ‖(-(primeAmp η p : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
            simpa only [Complex.ofReal_neg] using (BPoly_quad_bound (q := 1) hD_ge10 hη0 (by norm_num : |(-1 : ℝ)| ≤ 1) i 1 0).2
          have hfac_le : (m.factorial : ℝ) ≤ L ^ m :=
            (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial : ℝ) ≤ (m : ℝ) ^ m).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le m)
          have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η (-1) (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m)).support,
              ‖dirMul (PPoly D η (-1) (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m) n‖ ^ 2 ≤ Mbound * (10 * L) ^ m := by
            unfold BPolyLin; rw [hdisj, mul_pow]
            refine mul_le_mul (hP_l2 (i - 1)) (hlin.trans ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
            rw [mul_comm (10 ^ m)]
            exact mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hquad2 m)
              (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m) (pow_nonneg hL0.le m)
          have hbase : (1 / (L / 2) ^ 2) * (10 * L) ≤ Real.exp (-3) := by
            rw [show (1 / (L / 2) ^ 2) * (10 * L) = 40 / L by field_simp [hL0.ne']; ring]; exact hs2
          have hpow : (1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m ≤ Real.exp (3 - 3 * L) := by
            rw [← mul_pow]
            refine (pow_le_pow_left₀ (by positivity) hbase m).trans ?_
            rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; linarith
          have hfinal : Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤ Mbound / L := by
            have h1 : Real.exp (L + 1) * Real.exp (3 - 3 * L) = Real.exp 4 * Real.exp (-2 * L) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) =
                Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)) := by
              rw [show Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) =
                  32 * Real.pi * Mbound * (Real.exp (L + 1) * Real.exp (3 - 3 * L)) by ring, h1]; ring
            rw [h2]; exact (mul_le_mul_of_nonneg_left hs3 hM_nn).trans_eq (by ring)
          refine hpt_le.trans ?_
          calc Real.exp (L + 1) * zetaAvg T (fun t =>
                if L / 2 < ‖zEval t (BPolyLin D η i)‖ then
                  ‖zEval t (PPoly D η (-1) (1 / 2) (i - 1))‖ ^ 2 else 0)
              ≤ Real.exp (L + 1) * ((1 / (L / 2) ^ 2) ^ m * (32 * Real.pi * (Mbound * (10 * L) ^ m))) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                refine hmk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                exact mul_le_mul (by linarith [Real.pi_pos]) hprod_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = Real.exp (L + 1) * (32 * Real.pi * Mbound * ((1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m)) := by ring
            _ ≤ Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
            _ ≤ Mbound / L := hfinal
      -- Residual exit bound
      have hR : zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0) ≤ Mbound / L := by
        have hP_1 : ∀ n ∈ (PPoly D η (-1) (1 / 2) i).support, 1 ≤ n :=
          fun n hn => (PPoly_suppBound (η := η) (ε := -1) (k := 1 / 2) hD_ge10 hL10 n hn).1
        have hcontP2 : Continuous (fun t => ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2) :=
          (continuous_dirEval (1 : DirichletCharacter ℂ 1) hP_1).norm.pow 2
        have hcontR := continuousOn_zR rh hT0 hD_ge10 hη0 i
        have hpt : zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0) ≤
            Real.exp 1 * zetaAvg T (fun t =>
              if L / 2 < zR D η i t ∧ zR D η i t ≤ 2 * L then
                Real.exp (zR D η i t) * ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) := by
          rw [← zetaAvg_const_mul]
          have hmeas2 : MeasurableSet ({t : ℝ | L / 2 < zR D η i t ∧ zR D η i t ≤ 2 * L} ∩ Icc T (2 * T)) := by
            have heq : {t : ℝ | L / 2 < zR D η i t ∧ zR D η i t ≤ 2 * L} ∩ Icc T (2 * T) =
                ({t : ℝ | L / 2 < zR D η i t} ∩ Icc T (2 * T)) ∩ ({t : ℝ | zR D η i t ≤ 2 * L} ∩ Icc T (2 * T)) := by
              ext t; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
            rw [heq]
            exact (measurableSet_inter_Icc_of_continuousOn_lt hcontR).inter (measurableSet_inter_Icc_of_continuousOn_le hcontR)
          refine zetaAvg_mono hT0 (integrableOn_ite_continuousOn hcontY (hmeas_RE i))
            ((integrableOn_ite_continuousOn ((Real.continuous_exp.comp_continuousOn hcontR).mul hcontP2.continuousOn) hmeas2).const_mul _)
            fun t _ => ?_
          by_cases hre : zResidExit D η i t
          · rw [ite_eq_left hre]; obtain ⟨hgood, hRlo, hRhi⟩ := hre; rw [ite_eq_left ⟨hRlo, hRhi⟩]
            have hPlb := PPoly_lower (q := 1) hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
              hL10 1 t (fun j hj => hgood j (Nat.lt_succ_of_le hj))
            have hY_eq : zY η t = zR D η i t + (zS D η i t).re := by unfold zR; ring
            rw [hY_eq, Real.exp_add]
            have h2 : Real.exp ((zS D η i t).re) ≤ Real.exp 1 * ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 := by
              simpa only [zS, zEval, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using hPlb
            have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (zR D η i t)).le
            linarith
          · rw [ite_eq_right hre]; split_ifs <;> positivity
        refine hpt.trans ?_
        have hlc := z_compact_layer_cake hT0 (a := L / 2) (b' := 2 * L) (by linarith) hcontR hcontP2 (fun _ => sq_nonneg _)
        set E_decay : ℝ := Real.exp (-(3 / 2 : ℝ) * L / Real.log (2 * L))
        have htail := fun V (hVlo : L / 2 ≤ V) (hVhi : V ≤ 2 * L) =>
          htail_bound T η V i hT10 hD_e100 hη_lo hη_hi (hLstar_tail.trans hLi_star) hVlo hVhi
        have hbdry : Real.exp (L / 2) * zetaAvg T (fun t => if L / 2 < zR D η i t then
            ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤ 96 * Real.pi * Mbound * E_decay := by
          have ht0 := htail (L / 2) le_rfl (by linarith)
          dsimp only at ht0
          refine (mul_le_mul_of_nonneg_left ht0 (Real.exp_pos _).le).trans_eq ?_
          have hex : Real.exp (L / 2) * Real.exp (-1 * (L / 2) - (3 / 2 : ℝ) * L / Real.log (2 * L)) = E_decay := by
            rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
          rw [show LLayer (Real.log T) i = L from rfl, ← hex]; ring
        have hint_le : ∫ V in Icc (L / 2) (2 * L), Real.exp V * zetaAvg T (fun t =>
            if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) ≤
            (3 / 2 : ℝ) * L * (96 * Real.pi * Mbound * E_decay) := by
          have hconst_int : IntegrableOn (fun _ : ℝ => 96 * Real.pi * Mbound * E_decay) (Icc (L / 2) (2 * L)) :=
            integrableOn_const isCompact_Icc.measure_ne_top
          have hmono := setIntegral_mono_on hlc.1 hconst_int measurableSet_Icc fun V hV => by
              have htV := htail V hV.1 hV.2; dsimp only at htV
              refine (mul_le_mul_of_nonneg_left htV (Real.exp_pos V).le).trans_eq ?_
              have hex : Real.exp V * Real.exp (-1 * V - (3 / 2 : ℝ) * L / Real.log (2 * L)) = E_decay := by
                rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
              rw [show LLayer (Real.log T) i = L from rfl, ← hex]; ring
          refine hmono.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L - L / 2)]; ring
        refine (mul_le_mul_of_nonneg_left hlc.2 (Real.exp_pos 1).le).trans ?_
        have h1 : Real.exp 1 * (Real.exp (L / 2) * zetaAvg T (fun t => if L / 2 < zR D η i t then
              ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0) +
            ∫ V in Icc (L / 2) (2 * L), Real.exp V * zetaAvg T (fun t =>
              if V < zR D η i t then ‖zEval t (PPoly D η (-1) (1 / 2) i)‖ ^ 2 else 0)) ≤
            Mbound * (Real.exp 1 * 96 * Real.pi * (1 + (3 / 2 : ℝ) * 1 * L) * E_decay) := by
          have ha := add_le_add hbdry hint_le
          exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le).trans_eq (by ring)
        refine h1.trans ?_
        have hs4' : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2 : ℝ) * 1 * L) * E_decay ≤ 1 / L := by
          simpa [E_decay] using hs4
        exact (mul_le_mul_of_nonneg_left hs4' hM_nn).trans_eq (by ring)
      linarith [show Mbound / L + Mbound / L = 2 * Mbound / L by ring]
    have hgeo : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i ≤ 2 / L_star := by
      have hsum_pow : ∑ i ∈ Finset.range I, (2 : ℝ) ^ i = (2 : ℝ) ^ I - 1 := by
        linarith [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) I]
      have hrew : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i = ((2 : ℝ) ^ I - 1) / (2 * D) := by
        have h1 : ∀ i : ℕ, (1 : ℝ) / LLayer D i = (2 : ℝ) ^ i / (2 * D) := fun i => by
          unfold LLayer; field_simp [hD0_pos.ne']
        simp_rw [h1, ← Finset.sum_div, hsum_pow]
      rw [hrew]
      have h2I : (2 : ℝ) ^ I / (2 * D) ≤ 2 / L_star := by
        have h1 : L_star ≤ 2 * D / (2 : ℝ) ^ (I - 1) := hL_Iprev
        rw [le_div_iff₀ (by positivity)] at h1
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have hpow : (2 : ℝ) ^ I = 2 * (2 : ℝ) ^ (I - 1) := by
          conv_lhs => rw [show I = (I - 1) + 1 by omega, pow_succ]
          ring
        nlinarith [hpow]
      have hsub : ((2 : ℝ) ^ I - 1) / (2 * D) ≤ (2 : ℝ) ^ I / (2 * D) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact hsub.trans h2I
    calc ∑ i ∈ Finset.range I,
          (zetaAvg T (fun t => if zBlockExit D η i t then Real.exp (zY η t) else 0) +
           zetaAvg T (fun t => if zResidExit D η i t then Real.exp (zY η t) else 0))
        ≤ ∑ i ∈ Finset.range I, (2 * Mbound / LLayer D i) := Finset.sum_le_sum hlayer
      _ = (2 * Mbound) * ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (2 * Mbound) * (2 / L_star) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ Mbound := by
          have h4 : 4 / L_star ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith [show (2 * Mbound) * (2 / L_star) = Mbound * (4 / L_star) by ring]
  -- Combine and convert `Real.exp (zY η t) = ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))`
  have hmain : zetaAvg T (fun t => Real.exp (zY η t)) ≤ C * η ^ (-(1 / 4 : ℝ)) := by
    have hsum : zetaAvg T (fun t => Real.exp (zY η t)) ≤ (32 * Real.pi * Real.exp (1 * L_star + 1) + 1) * Mbound := by
      linarith only [hpart, hterm_le, hexits_le]
    refine hsum.trans_eq ?_
    dsimp only [C, Mbound]
    norm_num; ring
  have heq : (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T =
      zetaAvg T (fun t => Real.exp (zY η t)) := by
    unfold zetaAvg
    rw [one_div_mul_eq_div]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hpos : 0 < ‖riemannZeta (lineS η t)‖ :=
      norm_pos_iff.mpr (zeta_ne_zero_of_rh rh (by simp [lineS]; linarith))
    unfold zY
    rw [Real.rpow_neg_one, Real.exp_neg, Real.exp_log hpos]
  rw [heq]; exact hmain

/-! ### Part B: Short Dirichlet-polynomial pairing lower bound for `riemannZeta` -/

/-! #### B1. Arithmetic coefficients `bCoeff = μ_{1/2}` and `(LSeries bCoeff s)^2 = ζ(s)⁻¹` -/

private noncomputable def bCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p) * Ring.choose (1 / 2 : ℝ) (n.factorization p)

private lemma bCoeff_zero : bCoeff 0 = 0 := by simp [bCoeff]

private lemma bCoeff_one : bCoeff 1 = 1 := by simp [bCoeff]

private lemma bCoeff_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bCoeff (p ^ k) = (-1 : ℝ) ^ k * Ring.choose (1 / 2 : ℝ) k := by
  cases k with
  | zero => simp [bCoeff]
  | succ k =>
    unfold bCoeff
    rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma bCoeff_prime {p : ℕ} (hp : p.Prime) : bCoeff p = -(1 / 2 : ℝ) := by
  have h := bCoeff_prime_pow hp 1
  rw [pow_one] at h
  rw [h]; norm_num [Ring.choose_one_right]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hga := hfg a (Finset.mem_insert_self a t)
    have hft := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (hfa.trans hga)

private lemma descPochhammer_smeval_eq_prod (r : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ j ∈ Finset.range k, (r - (j : ℝ)) := by
  induction k with
  | zero => simp [descPochhammer]
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    congr 1
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma descPochhammer_real_eval_eq_prod (r : ℝ) (k : ℕ) :
    (descPochhammer ℝ k).eval r = ∏ j ∈ Finset.range k, (r - (j : ℝ)) := by
  induction k with
  | zero => simp [descPochhammer]
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
    congr 1
    simp

private lemma abs_ring_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  have hfac_prod : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]; ring
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) k
  rw [descPochhammer_smeval_eq_prod, nsmul_eq_mul] at h1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have habs := congrArg abs h1
  rw [abs_mul, abs_of_pos hfac_pos, Finset.abs_prod] at habs
  rw [hfac_prod] at habs
  have hprod_le : (∏ j ∈ Finset.range k, |(1 / 2 : ℝ) - (j : ℝ)|) ≤ ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) := by
    refine prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) fun j _ => ?_
    rw [abs_le]; constructor <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hle : (∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)) * |Ring.choose (1 / 2 : ℝ) k| ≤
      (∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ)) * 1 := by
    rw [mul_one, ← habs]; exact hprod_le
  exact le_of_mul_le_mul_left hle (hfac_prod ▸ hfac_pos)

private lemma abs_bCoeff_le_one (n : ℕ) : |bCoeff n| ≤ 1 := by
  unfold bCoeff
  split_ifs with hn
  · norm_num
  · rw [Finset.abs_prod]
    calc ∏ p ∈ n.primeFactors, |(-1 : ℝ) ^ (n.factorization p) * Ring.choose (1 / 2 : ℝ) (n.factorization p)|
        ≤ ∏ _p ∈ n.primeFactors, (1 : ℝ) := by
          refine prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) fun p _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact abs_ring_choose_half_le_one _
      _ = 1 := by simp

private noncomputable def bAF : ArithmeticFunction ℂ :=
  ⟨fun n => (bCoeff n : ℂ), by simp [bCoeff]⟩

private lemma bAF_isMultiplicative : bAF.IsMultiplicative := by
  refine ⟨by simp [bAF, bCoeff_one], ?_⟩
  intro m n hcop
  by_cases hm : m = 0
  · subst hm; simp [bAF, bCoeff_zero]
  by_cases hn : n = 0
  · subst hn; simp [bAF, bCoeff_zero]
  simp only [bAF, ArithmeticFunction.coe_mk, ← Complex.ofReal_mul]
  congr 1
  unfold bCoeff
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.primeFactors_mul hm hn,
    Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ndvd : ¬ p ∣ n := fun h =>
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ndvd : ¬ p ∣ m := fun h =>
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_ndvd, zero_add]

private lemma choose_eq_eval_poly (k : ℕ) (x : ℝ) :
    Ring.choose x k = (Polynomial.C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k).eval x := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [descPochhammer_smeval_eq_prod, ← descPochhammer_real_eval_eq_prod, nsmul_eq_mul] at h1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, h1]
  have hpos : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp [hpos]

private lemma vandermonde_choose (x y : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Ring.choose x j * Ring.choose y (k - j) = Ring.choose (x + y) k := by
  let P (k : ℕ) : Polynomial ℝ := Polynomial.C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k
  have hP : ∀ (k : ℕ) (z : ℝ), (P k).eval z = Ring.choose z k := fun k z => (choose_eq_eval_poly k z).symm
  have hnat : ∀ (m n : ℕ), ∑ j ∈ Finset.range (k + 1), Ring.choose (m : ℝ) j * Ring.choose (n : ℝ) (k - j) =
      Ring.choose ((m : ℝ) + (n : ℝ)) k := by
    intro m n
    rw [← Nat.cast_add, Ring.choose_natCast]
    have hsum : ∀ j ∈ Finset.range (k + 1),
        Ring.choose (m : ℝ) j * Ring.choose (n : ℝ) (k - j) = ((m.choose j * n.choose (k - j) : ℕ) : ℝ) := by
      intro j _; rw [Ring.choose_natCast, Ring.choose_natCast, Nat.cast_mul]
    rw [Finset.sum_congr rfl hsum, ← Nat.cast_sum]
    congr 1
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.choose a * n.choose b)]
  -- Step 1: hold y = n : ℕ fixed, vary x
  have hstep1 : ∀ (n : ℕ) (x : ℝ),
      ∑ j ∈ Finset.range (k + 1), Ring.choose x j * Ring.choose (n : ℝ) (k - j) =
        Ring.choose (x + (n : ℝ)) k := by
    intro n x
    let Q : Polynomial ℝ :=
      (∑ j ∈ Finset.range (k + 1), P j * Polynomial.C (Ring.choose (n : ℝ) (k - j))) -
      (P k).comp (Polynomial.X + Polynomial.C (n : ℝ))
    have hQ_eval : ∀ z : ℝ, Q.eval z =
        (∑ j ∈ Finset.range (k + 1), Ring.choose z j * Ring.choose (n : ℝ) (k - j)) -
        Ring.choose (z + (n : ℝ)) k := fun z => by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hP]
    have hQ_zero : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_ (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨m, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ_eval, hnat m n, sub_self]
    have hx0 := congrArg (Polynomial.eval x) hQ_zero
    rw [hQ_eval, Polynomial.eval_zero, sub_eq_zero] at hx0
    exact hx0
  -- Step 2: hold x fixed, vary y
  let R : Polynomial ℝ :=
    (∑ j ∈ Finset.range (k + 1), Polynomial.C (Ring.choose x j) * P (k - j)) -
    (P k).comp (Polynomial.C x + Polynomial.X)
  have hR_eval : ∀ z : ℝ, R.eval z =
      (∑ j ∈ Finset.range (k + 1), Ring.choose x j * Ring.choose z (k - j)) -
      Ring.choose (x + z) k := fun z => by
    simp only [R, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hP]
  have hR_zero : R = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hR_eval, hstep1 n x, sub_self]
  have hy0 := congrArg (Polynomial.eval y) hR_zero
  rw [hR_eval, Polynomial.eval_zero, sub_eq_zero] at hy0
  exact hy0

private lemma bAF_mul_self_eq_moebius :
    bAF * bAF = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  have hm1 : (bAF * bAF).IsMultiplicative := bAF_isMultiplicative.mul bAF_isMultiplicative
  have hm2 : (ArithmeticFunction.moebius : ArithmeticFunction ℂ).IsMultiplicative := by
    have h := ArithmeticFunction.isMultiplicative_moebius
    exact ⟨by simp, fun {m n} hcop => by
      change ((ArithmeticFunction.moebius (m * n) : ℤ) : ℂ) = _
      rw [h.map_mul_of_coprime hcop, Int.cast_mul]; rfl⟩
  have hpp : ∀ (p : ℕ) (hpr : p.Prime) (k : ℕ),
      (bAF * bAF) (p ^ k) = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (p ^ k) := by
    intro p hpr k
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => bAF a * bAF b),
      Nat.sum_divisors_prime_pow hpr]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        bAF (p ^ k / p ^ j) * bAF (p ^ j) =
          (((-1 : ℝ) ^ k * (Ring.choose (1 / 2 : ℝ) j * Ring.choose (1 / 2 : ℝ) (k - j)) : ℝ) : ℂ) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_comm, Nat.pow_div hjk hpr.pos]
      simp only [bAF, ArithmeticFunction.coe_mk, bCoeff_prime_pow hpr, ← Complex.ofReal_mul]
      congr 1
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hjk]
      linear_combination (Ring.choose (1 / 2 : ℝ) j * Ring.choose (1 / 2 : ℝ) (k - j)) * hpow
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, vandermonde_choose]
    norm_num only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        simp [ArithmeticFunction.moebius_apply_prime hpr]
      | succ m =>
        have hch : Ring.choose (1 : ℝ) (m + 2) = 0 := by
          have ht := Ring.choose_natCast (R := ℝ) 1 (m + 2)
          simpa [Nat.choose_eq_zero_of_lt (show 1 < m + 2 by omega)] using ht
        have hnsq : ¬ Squarefree (p ^ (m + 2)) := by
          intro hsf
          have := (Nat.squarefree_iff_factorization_le_one (pow_ne_zero _ hpr.ne_zero)).mp hsf p
          rw [hpr.factorization_pow, Finsupp.single_eq_same] at this
          omega
        rw [hch, mul_zero, Complex.ofReal_zero]
        change 0 = ((ArithmeticFunction.moebius (p ^ (m + 2)) : ℤ) : ℂ)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero]
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [hm1.map_one, hm2.map_one]
    set p := n.minFac
    have hpr : p.Prime := Nat.minFac_prime hn1
    set k := n.factorization p
    have hk_pos : 0 < k := hpr.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    set m := n / p ^ k
    have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hpr.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hpk_gt1
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_)
      have hdiv : p ^ (k + 1) ∣ n := by rw [← hm_mul, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpd
      have hle := (hpr.pow_dvd_iff_le_factorization hn0).mp hdiv
      omega
    rw [← hm_mul, hm1.map_mul_of_coprime hcop, hm2.map_mul_of_coprime hcop, hpp p hpr k, ih m hm_lt]

private noncomputable def Fser (s : ℂ) : ℂ := LSeries (fun n => (bCoeff n : ℂ)) s

private lemma Fser_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => (bCoeff n : ℂ)) s := by
  unfold LSeriesSummable
  refine Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hs) fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp only [LSeries.term_zero, norm_zero, Nat.cast_zero, inv_nonneg]
    exact Real.rpow_nonneg le_rfl _
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ← one_div]
    exact div_le_div_of_nonneg_right (abs_bCoeff_le_one n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma Fser_sq_eq_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    Fser s * Fser s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_mul' (f := bAF) (g := bAF) (s := s) (Fser_summable hs) (Fser_summable hs)
  rw [bAF_mul_self_eq_moebius] at h1
  have h2 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h2
  have hinv : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right h2
  exact h1.symm.trans hinv

private lemma norm_Fser_le_three {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖Fser s‖ ≤ 3 := by
  unfold Fser LSeries
  have hs1 : 1 < s.re := by linarith
  refine (norm_tsum_le_tsum_norm (Fser_summable hs1).norm).trans ?_
  have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h1
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn]
  have hle : ∀ n : ℕ, ‖LSeries.term (fun k => (bCoeff k : ℂ)) s n‖ ≤
      if n = 0 then 0 else (n : ℝ) ^ (-(3 / 2 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]
    · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have h1 : |bCoeff n| / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right (abs_bCoeff_le_one n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs
      calc |bCoeff n| / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := h1
        _ ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _) h2
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have htsum_le := Summable.tsum_le_tsum hle (Fser_summable hs1).norm hdom
  refine htsum_le.trans ?_
  have hpar : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ k _ih =>
      have htel : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 (m + 1), (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ r ihr =>
          have hsp : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hstep : ((r + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
              2 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((r + 2 : ℕ) : ℝ) := by
            have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
            have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
            have hs1 : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr1
            have hs2 : 0 < Real.sqrt ((r + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr2
            have hpow : ((r + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)) := by
              rw [Real.rpow_neg hr2.le, one_div]; congr 1
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr2, Real.rpow_one, Real.sqrt_eq_rpow]
            rw [hpow]
            have hdiff : (Real.sqrt ((r + 2 : ℕ) : ℝ) - Real.sqrt ((r + 1 : ℕ) : ℝ)) *
                (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ)) = 1 := by
              have hq1 := Real.sq_sqrt hr1.le; have hq2 := Real.sq_sqrt hr2.le
              have hc : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              nlinarith
            have hs1_le_s2 : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ Real.sqrt ((r + 2 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by push_cast; linarith)
            have hinv_diff : 2 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((r + 2 : ℕ) : ℝ) =
                2 * (Real.sqrt ((r + 2 : ℕ) : ℝ) - Real.sqrt ((r + 1 : ℕ) : ℝ)) /
                  (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)) := by
              field_simp [hs1.ne', hs2.ne']
            rw [hinv_diff, div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq2 : Real.sqrt ((r + 2 : ℕ) : ℝ) ^ 2 = ((r + 2 : ℕ) : ℝ) := Real.sq_sqrt hr2.le
            have hkey : 1 ≤ 2 * (Real.sqrt ((r + 2 : ℕ) : ℝ) - Real.sqrt ((r + 1 : ℕ) : ℝ)) * Real.sqrt ((r + 2 : ℕ) : ℝ) := by
              nlinarith [hdiff, hs1_le_s2, hs1, hs2]
            have hmul := mul_le_mul_of_nonneg_right hkey (show 0 ≤ ((r + 2 : ℕ) : ℝ) by positivity)
            nlinarith [hmul, hsq2, hs1_le_s2, hs1, hs2]
          linarith
      have hsplit : ∑ n ∈ Finset.range (k + 2), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) =
          1 + ∑ n ∈ Finset.Icc 2 (k + 1), (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, Finset.sum_range_succ']
        simp only [Nat.succ_ne_zero, ite_false, zero_add, Nat.cast_one, Real.one_rpow]
        rw [add_comm]
        congr 1
        refine Finset.sum_nbij (fun i => i + 2) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro a _ b _ h; dsimp only at h; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨y - 2, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro i _; push_cast; ring_nf
      rw [hsplit]
      have ht := htel k
      have hpos : 0 ≤ 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  exact hdom.tsum_le_of_sum_range_le fun n => by
    cases n with
    | zero => simp
    | succ m => exact hpar m

/-! #### B2. Holomorphic branch `Fbranch T s = ζ(s)^{-1/2}` on `{1/2 < Re s ∧ 0 < Im s}` -/

private def halfQuad : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}

private lemma isOpen_halfQuad : IsOpen halfQuad := by
  change IsOpen ({s : ℂ | (1 / 2 : ℝ) < s.re} ∩ {s : ℂ | (0 : ℝ) < s.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)

private lemma convex_halfQuad : Convex ℝ halfQuad := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      rw [hb1]; linarith [hy.1]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx.1, hy.1, hap, hb, hab]
  · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      rw [hb1]; linarith [hy.2]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx.2, hy.2, hap, hb, hab]

private noncomputable def logDerivZeta (s : ℂ) : ℂ :=
  deriv riemannZeta s / riemannZeta s

private lemma differentiableOn_logDerivZeta (rh : RiemannHypothesis) :
    DifferentiableOn ℂ logDerivZeta halfQuad := by
  have hsub : halfQuad ⊆ {s : ℂ | s ≠ 1} := fun s hs h1 => by subst h1; simp [halfQuad] at hs
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta halfQuad :=
    (differentiableOn_riemannZeta.mono hsub).analyticOnNhd isOpen_halfQuad
  have hd_an : AnalyticOnNhd ℂ (deriv riemannZeta) halfQuad := hzeta_an.deriv
  exact hd_an.differentiableOn.div (differentiableOn_riemannZeta.mono hsub)
    fun s hs => zeta_ne_zero_of_rh rh hs.1

private noncomputable def Lpath (T : ℝ) (s : ℂ) : ℂ :=
  (∫ y in T..s.im, Complex.I * logDerivZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) +
  (∫ v in (2 : ℝ)..s.re, logDerivZeta ((v : ℂ) + (s.im : ℂ) * Complex.I))

private lemma hasDerivAt_Lpath (rh : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {s₀ : ℂ} (hs₀ : s₀ ∈ halfQuad) :
    HasDerivAt (Lpath T) (logDerivZeta s₀) s₀ := by
  have hdiff := differentiableOn_logDerivZeta rh
  have hcont_g : ContinuousAt logDerivZeta s₀ :=
    (hdiff.differentiableAt (isOpen_halfQuad.mem_nhds hs₀)).continuousAt
  let r : ℝ := min (s₀.re - 1 / 2) s₀.im / 2
  have hr : 0 < r := div_pos (lt_min (by linarith [hs₀.1]) hs₀.2) (by norm_num)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hcont_g (ε / 2) (by linarith)
  let δ : ℝ := min r δ₁
  have hδ : 0 < δ := lt_min hr hδ₁
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun w hw => ?_⟩
  have hwr : dist w s₀ < r := hw.trans_le (min_le_left ..)
  have hwδ₁ : dist w s₀ < δ₁ := hw.trans_le (min_le_right ..)
  have hnorm_lt_r : ‖w - s₀‖ < r := by simpa [Complex.dist_eq] using hwr
  have hdist_re : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
  have hdist_im : |w.im - s₀.im| ≤ ‖w - s₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - s₀)
  have hw_im_pos : 0 < w.im := by
    have : |w.im - s₀.im| < s₀.im / 2 :=
      hdist_im.trans_lt (hnorm_lt_r.trans_le (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)))
    linarith [(abs_lt.mp this).1, hs₀.2]
  have hw_re_gt : 1 / 2 < w.re := by
    have : |w.re - s₀.re| < (s₀.re - 1 / 2) / 2 :=
      hdist_re.trans_lt (hnorm_lt_r.trans_le (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)))
    linarith [(abs_lt.mp this).1, hs₀.1]
  -- Rectangle Cauchy theorem on corners (2, s₀.im) and (s₀.re, w.im)
  have hrect_mem : ∀ z ∈ uIcc (2 : ℝ) s₀.re ×ℂ uIcc s₀.im w.im, z ∈ halfQuad := fun z hz => by
    have hre : 1 / 2 < z.re := by
      have h1 : z.re ∈ Set.uIcc (2 : ℝ) s₀.re := hz.1
      rw [Set.mem_uIcc] at h1
      rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith [hs₀.1]
    have him : 0 < z.im := by
      have h2 : z.im ∈ Set.uIcc s₀.im w.im := hz.2
      rw [Set.mem_uIcc] at h2
      rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith [hs₀.2, hw_im_pos]
    exact ⟨hre, him⟩
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn logDerivZeta
    ((2 : ℂ) + (s₀.im : ℂ) * Complex.I) ((s₀.re : ℂ) + (w.im : ℂ) * Complex.I)
    (hdiff.mono fun z hz => by
      refine hrect_mem z ⟨?_, ?_⟩
      · simpa using hz.1
      · simpa using hz.2)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, Complex.add_im, mul_im, zero_add, ofReal_ofNat, re_ofNat, im_ofNat] at hrect
  -- Interval integrability along vertical and horizontal lines in halfQuad
  have hint_v : ∀ x : ℝ, 1 / 2 < x → ∀ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
      IntervalIntegrable (fun y : ℝ => Complex.I * logDerivZeta ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂ := by
    intro x hx y₁ y₂ hy₁ hy₂
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    have hy0 : 0 < y := by rcases Set.mem_uIcc.mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact ((continuousAt_const.mul ((hdiff.differentiableAt (isOpen_halfQuad.mem_nhds ⟨by simpa using hx, by simpa using hy0⟩)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) y))).continuousWithinAt)
  have hint_h : ∀ y : ℝ, 0 < y → ∀ x₁ x₂ : ℝ, 1 / 2 < x₁ → 1 / 2 < x₂ →
      IntervalIntegrable (fun v : ℝ => logDerivZeta ((v : ℂ) + (y : ℂ) * Complex.I)) volume x₁ x₂ := by
    intro y hy x₁ x₂ hx₁ hx₂
    refine ContinuousOn.intervalIntegrable fun v hv => ?_
    have hv0 : 1 / 2 < v := by rcases Set.mem_uIcc.mp hv with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact ((hdiff.differentiableAt (isOpen_halfQuad.mem_nhds ⟨by simpa using hv0, by simpa using hy⟩)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) v)).continuousWithinAt
  have hv_split : (∫ y in T..w.im, Complex.I * logDerivZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in T..s₀.im, Complex.I * logDerivZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in s₀.im..w.im, Complex.I * logDerivZeta ((2 : ℂ) + (y : ℂ) * Complex.I) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_v 2 (by norm_num) T s₀.im hT hs₀.2) (hint_v 2 (by norm_num) s₀.im w.im hs₀.2 hw_im_pos)
    simp only [Complex.ofReal_ofNat] at hadd
    linear_combination -hadd
  have hh_split : (∫ v in (2 : ℝ)..w.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) =
      (∫ v in (2 : ℝ)..s₀.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) +
      (∫ v in s₀.re..w.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_h w.im hw_im_pos 2 s₀.re (by norm_num) hs₀.1)
      (hint_h w.im hw_im_pos s₀.re w.re hs₀.1 hw_re_gt)).symm
  have hrect_smul : (∫ v in (2 : ℝ)..s₀.re, logDerivZeta ((v : ℂ) + (s₀.im : ℂ) * Complex.I)) -
      (∫ v in (2 : ℝ)..s₀.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) +
      (∫ y in s₀.im..w.im, Complex.I * logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in s₀.im..w.im, Complex.I * logDerivZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa only [smul_eq_mul, intervalIntegral.integral_const_mul] using hrect
  have hdiff_eq : Lpath T w - Lpath T s₀ =
      (∫ y in s₀.im..w.im, Complex.I * logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ v in s₀.re..w.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) := by
    unfold Lpath
    linear_combination hv_split + hh_split - hrect_smul
  have hlin_eq : logDerivZeta s₀ * (w - s₀) =
      (∫ _y in s₀.im..w.im, Complex.I * logDerivZeta s₀) +
      (∫ _v in s₀.re..w.re, logDerivZeta s₀) := by
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    have hws : w - s₀ = ((w.re - s₀.re : ℝ) : ℂ) + ((w.im - s₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hws]; push_cast; ring
  have hsub_eq : Lpath T w - Lpath T s₀ - logDerivZeta s₀ * (w - s₀) =
      (∫ y in s₀.im..w.im, Complex.I * (logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - logDerivZeta s₀)) +
      (∫ v in s₀.re..w.re, (logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I) - logDerivZeta s₀)) := by
    rw [hdiff_eq, hlin_eq]
    have h1 : (∫ y in s₀.im..w.im, Complex.I * logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ _y in s₀.im..w.im, Complex.I * logDerivZeta s₀) =
        ∫ y in s₀.im..w.im, Complex.I * (logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - logDerivZeta s₀) := by
      rw [← intervalIntegral.integral_sub (hint_v s₀.re hs₀.1 s₀.im w.im hs₀.2 hw_im_pos) intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun y _ => by ring
    have h2 : (∫ v in s₀.re..w.re, logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I)) -
        (∫ _v in s₀.re..w.re, logDerivZeta s₀) =
        ∫ v in s₀.re..w.re, (logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I) - logDerivZeta s₀) :=
      (intervalIntegral.integral_sub (hint_h w.im hw_im_pos s₀.re w.re hs₀.1 hw_re_gt) intervalIntegrable_const).symm
    linear_combination h1 + h2
  rw [smul_eq_mul, mul_comm (w - s₀), hsub_eq]
  have hbound1 : ‖∫ y in s₀.im..w.im, Complex.I * (logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - logDerivZeta s₀)‖ ≤
      (ε / 2) * |w.im - s₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have hdist_y : dist ((s₀.re : ℂ) + (y : ℂ) * Complex.I) s₀ < δ₁ := by
      have hy_le : |y - s₀.im| ≤ |w.im - s₀.im| := by
        rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have heq : ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - s₀ = ((y - s₀.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [Complex.dist_eq, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hy_le.trans_lt (hdist_im.trans_lt (by simpa [Complex.dist_eq] using hwδ₁))
    exact (show ‖logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - logDerivZeta s₀‖ < ε / 2 by
      simpa [Complex.dist_eq] using hδ₁_spec hdist_y).le
  have hbound2 : ‖∫ v in s₀.re..w.re, (logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I) - logDerivZeta s₀)‖ ≤
      (ε / 2) * |w.re - s₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have hdist_v : dist ((v : ℂ) + (w.im : ℂ) * Complex.I) s₀ < δ₁ := by
      have hv_le : |v - s₀.re| ≤ |w.re - s₀.re| := by
        rcases Set.mem_uIoc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [Complex.dist_eq]
      have hsq : ‖((v : ℂ) + (w.im : ℂ) * Complex.I) - s₀‖ ^ 2 ≤ ‖w - s₀‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
          sub_im, add_im, mul_im, zero_add]
        have h1 : (v - s₀.re) * (v - s₀.re) ≤ (w.re - s₀.re) * (w.re - s₀.re) := by
          rw [← sq, ← sq, ← sq_abs (v - s₀.re), ← sq_abs (w.re - s₀.re)]
          exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
        linarith
      have hle : ‖((v : ℂ) + (w.im : ℂ) * Complex.I) - s₀‖ ≤ ‖w - s₀‖ := by
        nlinarith [norm_nonneg (((v : ℂ) + (w.im : ℂ) * Complex.I) - s₀), norm_nonneg (w - s₀)]
      exact hle.trans_lt (by simpa [Complex.dist_eq] using hwδ₁)
    exact (show ‖logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I) - logDerivZeta s₀‖ < ε / 2 by
      simpa [Complex.dist_eq] using hδ₁_spec hdist_v).le
  calc ‖(∫ y in s₀.im..w.im, Complex.I * (logDerivZeta ((s₀.re : ℂ) + (y : ℂ) * Complex.I) - logDerivZeta s₀)) +
        (∫ v in s₀.re..w.re, (logDerivZeta ((v : ℂ) + (w.im : ℂ) * Complex.I) - logDerivZeta s₀))‖
      ≤ (ε / 2) * |w.im - s₀.im| + (ε / 2) * |w.re - s₀.re| :=
        (norm_add_le ..).trans (add_le_add hbound1 hbound2)
    _ ≤ (ε / 2) * ‖w - s₀‖ + (ε / 2) * ‖w - s₀‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hdist_im (by linarith)) (mul_le_mul_of_nonneg_left hdist_re (by linarith))
    _ = ε * ‖w - s₀‖ := by ring

private noncomputable def Fbranch (T : ℝ) (s : ℂ) : ℂ :=
  Fser ((2 : ℂ) + (T : ℂ) * Complex.I) * Complex.exp (-(1 / 2 : ℂ) * Lpath T s)

private lemma hasDerivAt_Fbranch (rh : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {s : ℂ} (hs : s ∈ halfQuad) :
    HasDerivAt (Fbranch T) (-(1 / 2 : ℂ) * logDerivZeta s * Fbranch T s) s := by
  unfold Fbranch
  have h1 := ((hasDerivAt_Lpath rh hT hs).const_mul (-(1 / 2 : ℂ))).cexp.const_mul (Fser ((2 : ℂ) + (T : ℂ) * Complex.I))
  refine h1.congr_deriv ?_; ring

private lemma Fbranch_sq_mul_zeta (rh : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {s : ℂ} (hs : s ∈ halfQuad) :
    (Fbranch T s) ^ 2 * riemannZeta s = 1 := by
  let H (z : ℂ) : ℂ := (Fbranch T z) ^ 2 * riemannZeta z
  have hbase : (2 : ℂ) + (T : ℂ) * Complex.I ∈ halfQuad := ⟨by simp; norm_num, by simp [hT]⟩
  have hderiv : ∀ z ∈ halfQuad, HasDerivAt H 0 z := fun z hz => by
    have hz_ne1 : z ≠ 1 := fun h => by subst h; simp [halfQuad] at hz
    have hz_ne0 : riemannZeta z ≠ 0 := zeta_ne_zero_of_rh rh hz.1
    have hF := hasDerivAt_Fbranch rh hT hz
    have hZ := (differentiableAt_riemannZeta hz_ne1).hasDerivAt
    have hprod := (hF.pow 2).mul hZ
    refine hprod.congr_deriv ?_
    simp only [Pi.pow_apply, logDerivZeta]
    field_simp [hz_ne0]; ring
  have hconst : H s = H ((2 : ℂ) + (T : ℂ) * Complex.I) := by
    apply convex_halfQuad.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hderiv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_halfQuad.uniqueDiffOn z hz)]
        ext; simp) hs hbase
  rw [show (Fbranch T s) ^ 2 * riemannZeta s = H s from rfl, hconst]
  have hL0 : Lpath T ((2 : ℂ) + (T : ℂ) * Complex.I) = 0 := by simp [Lpath]
  have hF0 : Fbranch T ((2 : ℂ) + (T : ℂ) * Complex.I) = Fser ((2 : ℂ) + (T : ℂ) * Complex.I) := by
    simp [Fbranch, hL0]
  have hsq := Fser_sq_eq_inv_zeta (s := (2 : ℂ) + (T : ℂ) * Complex.I) (by simp)
  have hzne : riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := zeta_ne_zero_of_rh rh (by simp; norm_num)
  dsimp only [H]
  rw [hF0, sq, hsq, inv_mul_cancel₀ hzne]

private lemma Fbranch_eq_Fser (rh : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {s : ℂ} (hs_re : 1 < s.re) (hs_im : 0 < s.im) :
    Fbranch T s = Fser s := by
  let U1 : Set ℂ := {z : ℂ | 1 < z.re ∧ 0 < z.im}
  have hU1_open : IsOpen U1 := by
    change IsOpen ({z : ℂ | (1 : ℝ) < z.re} ∩ {z : ℂ | (0 : ℝ) < z.im})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU1_conv : Convex ℝ U1 := fun x hx y hy a b ha hb hab => by
    refine ⟨?_, ?_⟩
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hy.1]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1, hy.1, hap, hb, hab]
    · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hy.2]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.2, hy.2, hap, hb, hab]
  have hU1_sub : U1 ⊆ halfQuad := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hFser_ne : ∀ z ∈ U1, Fser z ≠ 0 := fun z hz h0 => by
    have hsq := Fser_sq_eq_inv_zeta hz.1
    rw [h0, zero_mul] at hsq
    exact inv_ne_zero (zeta_ne_zero_of_rh rh (by linarith [hz.1])) hsq.symm
  have hFser_cont : ContinuousOn Fser U1 := by
    refine (LSeries_differentiableOn (fun n => (bCoeff n : ℂ))).continuousOn.mono fun z hz => ?_
    change LSeries.abscissaOfAbsConv (fun n => (bCoeff n : ℂ)) < (z.re : EReal)
    have hlt : LSeries.abscissaOfAbsConv (fun n => (bCoeff n : ℂ)) ≤ (1 : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
        Fser_summable (s := (x : ℂ)) (by simpa using hx)
    exact lt_of_le_of_lt hlt (by exact_mod_cast hz.1)
  have hFbr_cont : ContinuousOn (Fbranch T) U1 :=
    fun z hz => (hasDerivAt_Fbranch rh hT (hU1_sub hz)).continuousAt.continuousWithinAt
  let q (z : ℂ) : ℂ := Fbranch T z / Fser z
  have hq_cont : ContinuousOn q U1 := hFbr_cont.div hFser_cont hFser_ne
  have hq_pm : ∀ z ∈ U1, q z = 1 ∨ q z = -1 := fun z hz => by
    have hsq : (q z) ^ 2 = 1 := by
      dsimp [q]; rw [div_pow, sq (Fser z), Fser_sq_eq_inv_zeta hz.1]
      have h1 := Fbranch_sq_mul_zeta rh hT (hU1_sub hz)
      rw [div_inv_eq_mul]; exact h1
    exact sq_eq_one_iff.mp hsq
  have hq_base : q ((2 : ℂ) + (T : ℂ) * Complex.I) = 1 := by
    have hL0 : Lpath T ((2 : ℂ) + (T : ℂ) * Complex.I) = 0 := by simp [Lpath]
    have hF0 : Fbranch T ((2 : ℂ) + (T : ℂ) * Complex.I) = Fser ((2 : ℂ) + (T : ℂ) * Complex.I) := by
      simp [Fbranch, hL0]
    dsimp [q]; rw [hF0, div_self (hFser_ne _ ⟨by simp, by simp [hT]⟩)]
  -- Connectedness: U1 covered by two disjoint open subsets U1 ∩ q⁻¹'(ball 1 1) and U1 ∩ q⁻¹'(ball (-1) 1)
  have hpre := hU1_conv.isPreconnected
  let u1 : Set ℂ := U1 ∩ q ⁻¹' Metric.ball (1 : ℂ) 1
  let u2 : Set ℂ := U1 ∩ q ⁻¹' Metric.ball (-1 : ℂ) 1
  have hu1 : IsOpen u1 := hq_cont.isOpen_inter_preimage hU1_open Metric.isOpen_ball
  have hu2 : IsOpen u2 := hq_cont.isOpen_inter_preimage hU1_open Metric.isOpen_ball
  have hdisj : Disjoint u1 u2 := Set.disjoint_left.mpr fun z hz1 hz2 => by
    have hd1 : ‖q z - 1‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz1.2
    have hd2 : ‖q z - (-1 : ℂ)‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz2.2
    have h2 : (2 : ℝ) = ‖(1 : ℂ) - (-1 : ℂ)‖ := by norm_num
    have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖(1 : ℂ) - q z‖ + ‖q z - (-1 : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    rw [norm_sub_rev (1 : ℂ) (q z)] at htri
    linarith
  have hcov : U1 ⊆ u1 ∪ u2 := fun z hz => by
    rcases hq_pm z hz with h1 | h2
    · exact Or.inl ⟨hz, by simp [Metric.mem_ball, h1]⟩
    · exact Or.inr ⟨hz, by simp [Metric.mem_ball, h2]⟩
  have hne_u1 : (U1 ∩ u1).Nonempty :=
    ⟨(2 : ℂ) + (T : ℂ) * Complex.I, ⟨⟨by simp, by simp [hT]⟩, ⟨⟨by simp, by simp [hT]⟩, by simp [Metric.mem_ball, hq_base]⟩⟩⟩
  have hsub : U1 ⊆ u1 := hpre.subset_left_of_subset_union hu1 hu2 hdisj hcov hne_u1
  have hs_u1 : s ∈ u1 := hsub ⟨hs_re, hs_im⟩
  have hq_eq : q s = 1 := by
    rcases hq_pm s ⟨hs_re, hs_im⟩ with h1 | h2
    · exact h1
    · exfalso
      have hd : ‖q s - 1‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hs_u1.2
      rw [h2] at hd
      have : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
      linarith
  have hne := hFser_ne s ⟨hs_re, hs_im⟩
  exact (div_eq_one_iff_eq hne).mp hq_eq

/-! #### B3. Elementary Mertens lower bound and squarefree Euler product lower bound for `A_N` -/

private lemma log_succ_le_harmonic (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div (by positivity) hk1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      push_cast; field_simp [hk1.ne']; ring
    linarith

private lemma sum_smooth_inv_le_euler (M : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ P), (n : ℝ)⁻¹ ≤
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, imp_false] at hn
      rw [Finset.mem_singleton]
      by_contra hne1
      have hgt1 : 1 < n := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact hn.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
    calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ (∅ : Finset ℕ)), (n : ℝ)⁻¹
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let A := (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ insert p S)
    let B := (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ S)
    let f (n : ℕ) : ℕ × ℕ := (n.factorization p, n / p ^ (n.factorization p))
    have hf_maps : Set.MapsTo f (A : Set ℕ) ((Finset.range (M + 1) ×ˢ B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro n hn
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
      have hk_lt : k < M + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      set m := n / p ^ k
      have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm_mul; exact hn0 hm_mul.symm)
      have hmM : m ≤ M := (Nat.div_le_self n _).trans hn.1.2
      have hm_ndvd : ¬ p ∣ m := by
        intro hpd
        have : p ^ (k + 1) ∣ n := by
          rw [← hm_mul, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hpd
        have hle := (hp.pow_dvd_iff_le_factorization hn0).mp this
        omega
      have hm_pf : ∀ q ∈ m.primeFactors, q ∈ S := fun q hq => by
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd (hm_mul ▸ dvd_mul_left m _), hn0⟩
        rcases Finset.mem_insert.mp (hn.2 q hqn) with rfl | hqS
        · exact absurd hqd hm_ndvd
        · exact hqS
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc, f]
      exact ⟨hk_lt, ⟨hm1, hmM⟩, hm_pf⟩
    have hf_inj : Set.InjOn f (A : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      have h1 : n₁ ≠ 0 := by simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁; omega
      have h2 : n₂ ≠ 0 := by simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₂; omega
      have hk := congrArg Prod.fst hfeq
      have hm := congrArg Prod.snd hfeq
      dsimp only [f] at hk hm
      calc n₁ = p ^ (n₁.factorization p) * (n₁ / p ^ (n₁.factorization p)) := (Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)).symm
        _ = p ^ (n₂.factorization p) * (n₂ / p ^ (n₂.factorization p)) := by rw [hm, hk]
        _ = n₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
    have hval : ∀ n ∈ A, (n : ℝ)⁻¹ = ((p : ℝ)⁻¹) ^ (f n).1 * ((f n).2 : ℝ)⁻¹ := fun n hn => by
      have hpk_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hmul : (n : ℝ) = ((p : ℝ) ^ (n.factorization p)) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hpk_dvd).symm
      dsimp only [f]
      rw [hmul, mul_inv, inv_pow]
    calc ∑ n ∈ A, (n : ℝ)⁻¹
        = ∑ n ∈ A, ((p : ℝ)⁻¹) ^ (f n).1 * ((f n).2 : ℝ)⁻¹ := Finset.sum_congr rfl hval
      _ = ∑ x ∈ A.image f, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹)
            fun a ha b hb hab => hf_inj ha hb hab).symm
      _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ B, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun n hn => hf_maps hn) fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k) * (∑ m ∈ B, (m : ℝ)⁻¹) := by
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hgeom : ∑ k ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
            rw [geom_sum_eq hpinv_lt.ne]
            have hnum : (p : ℝ)⁻¹ ^ (M + 1) - 1 ≥ -1 := by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) (M + 1)]
            rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) (M + 1)])
          exact mul_le_mul hgeom (ih hS) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma sum_inv_prime_ge_log_sub_two {u : ℝ} (hu : 2 ≤ u) :
    Real.log u - 2 ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp u⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set M : ℕ := ⌊Real.exp u⌋₊
  set S : Finset ℕ := (Finset.Icc 2 M).filter Nat.Prime
  have hM_ge : Real.exp u < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
  have hu_le_log : u ≤ Real.log ((M : ℝ) + 1) := by
    rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hM_ge.le
  have hharm : u ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := hu_le_log.trans (log_succ_le_harmonic M)
  have hall_smooth : (Finset.Icc 1 M).filter (fun n => ∀ q ∈ n.primeFactors, q ∈ S) = Finset.Icc 1 M := by
    refine Finset.filter_true_of_mem fun n hn q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hle : q ≤ M := (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hqd).trans (Finset.mem_Icc.mp hn).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, hle⟩, hqp⟩
  have heul := sum_smooth_inv_le_euler M S (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hall_smooth] at heul
  have hprod_ge : u ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := hharm.trans heul
  have hlog_ge : Real.log u ≤ ∑ p ∈ S, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) := by
    have hpos : ∀ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ≠ 0 := fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact inv_ne_zero (by linarith)
    rw [← Real.log_prod hpos]
    exact Real.log_le_log (by linarith) hprod_ge
  have hterm : ∀ p ∈ S, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤ (1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hx0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hx_le : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h1x : 1 / 2 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - (p : ℝ)⁻¹))
    have h2 : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = (p : ℝ)⁻¹ + ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have h1x_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_ne, h1x_ne, hp1_ne]
      ring
    have h3 : ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) ≤ 2 * ((p : ℝ)⁻¹) ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - (p : ℝ)⁻¹)]; nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
    rw [one_div, one_div, ← inv_pow]
    linarith
  have hsq_sum : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (SingleModulusHybrid.sum_inv_sq_Icc_le M)
  have hsum_le : ∑ p ∈ S, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) + 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  linarith

private lemma primeFactors_prod_primes (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) :
    (∏ p ∈ E, p).primeFactors = E := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hE p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hE q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 := (Finset.prod_pos fun q hq => (hS q hq).pos).ne'
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hS, Finset.insert_eq]

private lemma not_dvd_prod_primes_of_notMem {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (hpS : p ∉ S) : ¬ p ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert q T hqT ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT : ∀ r ∈ T, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hp_ne_q : p ≠ q := fun h => hpS (h ▸ Finset.mem_insert_self q T)
    have hpT : p ∉ T := fun h => hpS (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hqT]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
    · exact ih hT hpT h2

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

private noncomputable def primeSetU (u : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp u⌋₊).filter Nat.Prime

private noncomputable def wpVal (η : ℝ) (p : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (p : ℝ) ^ (-(1 + 2 * η))

private lemma A_N_mean_log_le {N : ℕ} {η u : ℝ} (hη0 : 0 < η)
    (hu2 : 2 ≤ u) (hu_N : u ≤ (1 / 4 : ℝ) * Real.log (N : ℝ)) :
    ∑ E ∈ (primeSetU u).powerset, (∏ p ∈ E, wpVal η p) * Real.log ((∏ p ∈ E, p : ℕ) : ℝ) ≤
      (∑ E ∈ (primeSetU u).powerset, ∏ p ∈ E, wpVal η p) * (Real.log (N : ℝ) / 2) := by
  classical
  set S : Finset ℕ := primeSetU u
  let wp := wpVal η
  let wE (E : Finset ℕ) : ℝ := ∏ p ∈ E, wp p
  let nE (E : Finset ℕ) : ℕ := ∏ p ∈ E, p
  have hwp_pos : ∀ p ∈ S, 0 < wp p := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    dsimp [wp, wpVal]; positivity
  set Wtot : ℝ := ∑ E ∈ S.powerset, wE E
  have hW_pos : 0 < Wtot := by
    have hW_eq : Wtot = ∏ p ∈ S, (1 + wp p) := by dsimp [Wtot, wE]; rw [Finset.prod_one_add]
    rw [hW_eq]; exact Finset.prod_pos fun p hp => by linarith only [hwp_pos p hp]
  have hlog_nE : ∀ E ∈ S.powerset, Real.log (nE E : ℝ) = ∑ p ∈ E, Real.log (p : ℝ) := fun E hE => by
    dsimp only [nE]
    rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hE hp)).2.ne_zero]
  have hrew : ∑ E ∈ S.powerset, wE E * Real.log (nE E : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) * ∑ E ∈ S.powerset.filter (fun E => p ∈ E), wE E := by
    calc ∑ E ∈ S.powerset, wE E * Real.log (nE E : ℝ)
        = ∑ E ∈ S.powerset, ∑ p ∈ E, wE E * Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun E hE => by rw [hlog_nE E hE, Finset.mul_sum]
      _ = ∑ E ∈ S.powerset, ∑ p ∈ S, if p ∈ E then wE E * Real.log (p : ℝ) else 0 :=
          Finset.sum_congr rfl fun E hE => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hE)]
      _ = ∑ p ∈ S, ∑ E ∈ S.powerset, if p ∈ E then wE E * Real.log (p : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ S, Real.log (p : ℝ) * ∑ E ∈ S.powerset.filter (fun E => p ∈ E), wE E :=
          Finset.sum_congr rfl fun p _ => by
            rw [← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun E _ => mul_comm ..
  have hfiber : ∀ p ∈ S, ∑ E ∈ S.powerset.filter (fun E => p ∈ E), wE E ≤ wp p * Wtot := fun p hp => by
    have hbij : ∑ E ∈ S.powerset.filter (fun E => p ∈ E), wE E = wp p * ∑ F ∈ (S.erase p).powerset, wE F := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun E => E.erase p) ?_ ?_ ?_ ?_
      · intro E hE
        simp only [Finset.mem_filter, Finset.mem_powerset] at hE ⊢
        exact Finset.erase_subset_erase p hE.1
      · intro E₁ hE₁ E₂ hE₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hE₁ hE₂
        dsimp only at heq
        rw [← Finset.insert_erase hE₁.2, ← Finset.insert_erase hE₂.2, heq]
      · intro F hF
        simp only [Finset.mem_coe, Finset.mem_powerset] at hF
        refine ⟨insert p F, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hp (hF.trans (Finset.erase_subset p S)), Finset.mem_insert_self p F⟩
        · dsimp only
          exact Finset.erase_insert fun h => (Finset.notMem_erase p S) (hF h)
      · intro E hE
        simp only [Finset.mem_filter] at hE
        dsimp only [wE]
        exact (Finset.mul_prod_erase E wp hE.2).symm
    rw [hbij]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr (Finset.erase_subset p S)) fun F hF _ => ?_) (hwp_pos p hp).le
    exact Finset.prod_nonneg fun q hq => (hwp_pos q (Finset.mem_powerset.mp hF hq)).le
  have hwp_le : ∀ p ∈ S, wp p ≤ (1 / 4 : ℝ) / (p : ℝ) := fun p hp => by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    dsimp [wp, wpVal]
    rw [div_eq_mul_inv (1 / 4 : ℝ) (p : ℝ), ← Real.rpow_neg_one (p : ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hη0])) (by norm_num)
  have hS_eq : S = primeBlock 0 u := by
    ext p; simp only [S, primeSetU, primeBlock, Real.exp_zero, Nat.floor_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
  have hlogp : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * (1 + u) := by
    rw [hS_eq]
    have h1 := sum_log_div_prime_le (a := 0) (b := u) (by linarith only [hu2])
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : ((1 : ℝ) + 1) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 : ℝ)) 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith only [hsq]
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    exact h1.trans (by nlinarith only [hlog4, hu2])
  rw [hrew]
  calc ∑ p ∈ S, Real.log (p : ℝ) * ∑ E ∈ S.powerset.filter (fun E => p ∈ E), wE E
      ≤ ∑ p ∈ S, Real.log (p : ℝ) * (((1 / 4 : ℝ) / (p : ℝ)) * Wtot) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
        exact mul_le_mul_of_nonneg_left ((hfiber p hp).trans (mul_le_mul_of_nonneg_right (hwp_le p hp) hW_pos.le)) hlp
    _ = (Wtot / 4) * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (Wtot / 4) * (2 * (1 + u)) := mul_le_mul_of_nonneg_left hlogp (by positivity)
    _ ≤ Wtot * (Real.log (N : ℝ) / 2) := by nlinarith only [hW_pos, hu2, hu_N]

private lemma A_N_sum_small_le {N : ℕ} {η u : ℝ} :
    ∑ E ∈ (primeSetU u).powerset.filter (fun E => (∏ p ∈ E, p) ≤ N), (∏ p ∈ E, wpVal η p) ≤
      ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) := by
  classical
  set S : Finset ℕ := primeSetU u
  let wp := wpVal η
  let wE (E : Finset ℕ) : ℝ := ∏ p ∈ E, wp p
  let nE (E : Finset ℕ) : ℕ := ∏ p ∈ E, p
  have hinj : Set.InjOn nE ((S.powerset.filter (fun E => nE E ≤ N) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro E₁ hE₁ E₂ hE₂ heq
    have hP1 : ∀ p ∈ E₁, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE₁).1 hp)).2
    have hP2 : ∀ p ∈ E₂, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE₂).1 hp)).2
    have hpf1 : (nE E₁).primeFactors = E₁ := primeFactors_prod_primes E₁ hP1
    have hpf2 : (nE E₂).primeFactors = E₂ := primeFactors_prod_primes E₂ hP2
    rw [← hpf1, ← hpf2, heq]
  have hmaps : (S.powerset.filter (fun E => nE E ≤ N)).image nE ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hn
    have hE' := Finset.mem_filter.mp hE
    have hn1 : 1 ≤ nE E := Finset.one_le_prod fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hE'.1 hp)).2.one_le
    exact Finset.mem_Icc.mpr ⟨hn1, hE'.2⟩
  have hval : ∀ E ∈ S.powerset.filter (fun E => nE E ≤ N),
      wE E = (bCoeff (nE E)) ^ 2 * ((nE E : ℕ) : ℝ) ^ (-(1 + 2 * η)) := fun E hE => by
    have hP : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 hp)).2
    have hn0 : nE E ≠ 0 := (Finset.prod_pos fun p hp => (hP p hp).pos).ne'
    have hpf : (nE E).primeFactors = E := primeFactors_prod_primes E hP
    have hb_sq : (bCoeff (nE E)) ^ 2 = ∏ p ∈ E, (1 / 4 : ℝ) := by
      unfold bCoeff
      rw [ite_eq_right hn0, hpf, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfac1 : (nE E).factorization p = 1 := by
        have hnodiv : ¬ p ∣ ∏ q ∈ E.erase p, q :=
          not_dvd_prod_primes_of_notMem (hP p hp) (E.erase p) (fun q hq => hP q (Finset.mem_of_mem_erase hq)) (Finset.notMem_erase p E)
        have hmul : nE E = p * ∏ q ∈ E.erase p, q := (Finset.mul_prod_erase E id hp).symm
        rw [hmul, Nat.factorization_mul (hP p hp).ne_zero (Finset.prod_pos fun q hq => (hP q (Finset.mem_of_mem_erase hq)).pos).ne',
          Finsupp.add_apply, (hP p hp).factorization_self, Nat.factorization_eq_zero_of_not_dvd hnodiv, add_zero]
      rw [hfac1]; norm_num [Ring.choose_one_right]
    have hpow : ((nE E : ℕ) : ℝ) ^ (-(1 + 2 * η)) = ∏ p ∈ E, (p : ℝ) ^ (-(1 + 2 * η)) := by
      dsimp only [nE]
      rw [Nat.cast_prod, finset_prod_rpow_nonneg _ _ _ fun p _ => Nat.cast_nonneg p]
    rw [hb_sq, hpow, ← Finset.prod_mul_distrib]; rfl
  calc ∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), wE E
      = ∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), (bCoeff (nE E)) ^ 2 * ((nE E : ℕ) : ℝ) ^ (-(1 + 2 * η)) :=
        Finset.sum_congr rfl hval
    _ = ∑ n ∈ (S.powerset.filter (fun E => nE E ≤ N)).image nE, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) :=
        (Finset.sum_image (f := fun n : ℕ => (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)))
          fun a ha b hb hab => hinj ha hb hab).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity

private lemma A_N_wtot_lb {η u : ℝ} (hη0 : 0 < η) (hu2 : 2 ≤ u) (hu_η : u ≤ 1 / η) :
    Real.exp (-3) * u ^ (1 / 4 : ℝ) ≤ ∏ p ∈ primeSetU u, (1 + wpVal η p) := by
  set S : Finset ℕ := primeSetU u
  let wp := wpVal η
  set Wtot : ℝ := ∏ p ∈ S, (1 + wp p)
  have hwp_pos : ∀ p ∈ S, 0 < wp p := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    dsimp [wp, wpVal]; positivity
  have hW_pos : 0 < Wtot := Finset.prod_pos fun p hp => by linarith only [hwp_pos p hp]
  have hlog_W : Real.log Wtot = ∑ p ∈ S, Real.log (1 + wp p) :=
    Real.log_prod fun p hp => (by linarith only [hwp_pos p hp] : 1 + wp p ≠ 0)
  have hlog1p : ∀ p ∈ S, wp p - (wp p) ^ 2 ≤ Real.log (1 + wp p) := fun p hp => by
    have hx0 := hwp_pos p hp
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hx0] : 0 < 1 + wp p))
    rw [Real.log_inv] at h1
    have h2 : (1 + wp p)⁻¹ - 1 = -(wp p / (1 + wp p)) := by field_simp [(by linarith only [hx0] : 1 + wp p ≠ 0)]; ring
    rw [h2] at h1
    have h3 : wp p - (wp p) ^ 2 ≤ wp p / (1 + wp p) := by
      rw [le_div_iff₀ (by linarith only [hx0] : 0 < 1 + wp p)]; nlinarith only [sq_nonneg (wp p), hx0]
    linarith only [h1, h3]
  have hdiff : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) - 2 * η * (Real.log (p : ℝ) / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 + 2 * η)) := fun p hp => by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    have hp0 : (0 : ℝ) < p := by linarith only [hp1]
    have hpow : (p : ℝ) ^ (-(1 + 2 * η)) = (1 / (p : ℝ)) * Real.exp (-(2 * η * Real.log (p : ℝ))) := by
      rw [Real.rpow_def_of_pos hp0, show Real.log (p : ℝ) * -(1 + 2 * η) = -Real.log (p : ℝ) + -(2 * η * Real.log (p : ℝ)) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hp0, one_div]
    rw [hpow]
    have hexp : 1 - 2 * η * Real.log (p : ℝ) ≤ Real.exp (-(2 * η * Real.log (p : ℝ))) := by
      linarith only [Real.add_one_le_exp (-(2 * η * Real.log (p : ℝ)))]
    have hm := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / (p : ℝ))
    linarith only [hm, show (1 / (p : ℝ)) * (1 - 2 * η * Real.log (p : ℝ)) = 1 / (p : ℝ) - 2 * η * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  have hwp_sq : ∑ p ∈ S, (wp p) ^ 2 ≤ 1 / 16 := by
    have h1 : ∀ p ∈ S, (wp p) ^ 2 ≤ (1 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
      have hle : wp p ≤ (1 / 4 : ℝ) / (p : ℝ) := by
        dsimp [wp, wpVal]; rw [div_eq_mul_inv (1 / 4 : ℝ) (p : ℝ), ← Real.rpow_neg_one (p : ℝ)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hη0])) (by norm_num)
      exact (pow_le_pow_left₀ (hwp_pos p hp).le hle 2).trans_eq (by ring)
    calc ∑ p ∈ S, (wp p) ^ 2 ≤ ∑ p ∈ S, (1 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum h1
      _ = (1 / 16 : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
            (SingleModulusHybrid.sum_inv_sq_Icc_le _)) (by norm_num)
      _ = 1 / 16 := mul_one _
  have hS_eq : S = primeBlock 0 u := by
    ext p; simp only [S, primeSetU, primeBlock, Real.exp_zero, Nat.floor_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
  have hlogp : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 3 * u := by
    rw [hS_eq]
    have h1 := sum_log_div_prime_le (a := 0) (b := u) (by linarith only [hu2])
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : ((1 : ℝ) + 1) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith only [hsq]
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    exact h1.trans (by nlinarith only [hlog4, hu2])
  have hη_logp : 2 * η * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 6 := by
    have h1 := mul_le_mul_of_nonneg_left hlogp (by positivity : 0 ≤ 2 * η)
    have h2 : η * u ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu_η hη0.le
      rwa [mul_one_div_cancel hη0.ne'] at this
    nlinarith only [h1, h2]
  have hmert : Real.log u - 2 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := sum_inv_prime_ge_log_sub_two hu2
  have hsum_wp : (1 / 4 : ℝ) * (Real.log u - 8) ≤ ∑ p ∈ S, wp p := by
    have h1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - 2 * η * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ S, (p : ℝ) ^ (-(1 + 2 * η)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hdiff
    have h2 : ∑ p ∈ S, wp p = (1 / 4 : ℝ) * ∑ p ∈ S, (p : ℝ) ^ (-(1 + 2 * η)) := (Finset.mul_sum ..).symm
    linarith only [h1, h2, hmert, hη_logp]
  have hlog_lb : -3 + (1 / 4 : ℝ) * Real.log u ≤ Real.log Wtot := by
    have h1 : (∑ p ∈ S, wp p) - (∑ p ∈ S, (wp p) ^ 2) ≤ ∑ p ∈ S, Real.log (1 + wp p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hlog1p
    linarith only [h1, hlog_W, hsum_wp, hwp_sq]
  have hexp := Real.exp_le_exp.mpr hlog_lb
  rw [Real.exp_log hW_pos, Real.exp_add] at hexp
  have hu_pow : Real.exp ((1 / 4 : ℝ) * Real.log u) = u ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith only [hu2]), mul_comm]
  rwa [hu_pow] at hexp

private lemma A_N_lower_bound {N : ℕ} {η u : ℝ} (hN : 1 ≤ N) (hη0 : 0 < η)
    (hu2 : 2 ≤ u) (hu_N : u ≤ (1 / 4 : ℝ) * Real.log (N : ℝ)) (hu_η : u ≤ 1 / η) :
    (1 / 2 : ℝ) * Real.exp (-3) * u ^ (1 / 4 : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) := by
  classical
  set S : Finset ℕ := primeSetU u
  let wp := wpVal η
  let wE (E : Finset ℕ) : ℝ := ∏ p ∈ E, wp p
  let nE (E : Finset ℕ) : ℕ := ∏ p ∈ E, p
  have hwp_pos : ∀ p ∈ S, 0 < wp p := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    dsimp [wp, wpVal]; positivity
  have hW_eq : ∑ E ∈ S.powerset, wE E = ∏ p ∈ S, (1 + wp p) := by rw [Finset.prod_one_add]
  set Wtot : ℝ := ∑ E ∈ S.powerset, wE E
  have hmean : ∑ E ∈ S.powerset, wE E * Real.log (nE E : ℝ) ≤ Wtot * (Real.log (N : ℝ) / 2) :=
    A_N_mean_log_le hη0 hu2 hu_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hu2, hu_N]
  have hbig_le : ∑ E ∈ S.powerset.filter (fun E => N < nE E), wE E ≤ Wtot / 2 := by
    have h1 : (∑ E ∈ S.powerset.filter (fun E => N < nE E), wE E) * Real.log (N : ℝ) ≤
        ∑ E ∈ S.powerset, wE E * Real.log (nE E : ℝ) := by
      rw [Finset.sum_mul]
      calc ∑ E ∈ S.powerset.filter (fun E => N < nE E), wE E * Real.log (N : ℝ)
          ≤ ∑ E ∈ S.powerset.filter (fun E => N < nE E), wE E * Real.log (nE E : ℝ) := by
            refine Finset.sum_le_sum fun E hE => ?_
            have hE' := Finset.mem_filter.mp hE
            have hlt : (N : ℝ) < (nE E : ℝ) := by exact_mod_cast hE'.2
            have hw_nn : 0 ≤ wE E := Finset.prod_nonneg fun p hp => (hwp_pos p (Finset.mem_powerset.mp hE'.1 hp)).le
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hN) hlt.le) hw_nn
        _ ≤ ∑ E ∈ S.powerset, wE E * Real.log (nE E : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun E hE _ => ?_
            have hw_nn : 0 ≤ wE E := Finset.prod_nonneg fun p hp => (hwp_pos p (Finset.mem_powerset.mp hE hp)).le
            have hn1 : (1 : ℝ) ≤ nE E := by
              exact_mod_cast Finset.one_le_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hE hp)).2.one_le
            exact mul_nonneg hw_nn (Real.log_nonneg hn1)
    exact le_of_mul_le_mul_right ((h1.trans hmean).trans_eq (by ring)) hlogN_pos
  have hsmall_ge : Wtot / 2 ≤ ∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), wE E := by
    have hpart : (∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), wE E) +
        (∑ E ∈ S.powerset.filter (fun E => N < nE E), wE E) = Wtot := by
      have hnot : S.powerset.filter (fun E => N < nE E) = S.powerset.filter (fun E => ¬ nE E ≤ N) := by
        ext E; simp only [Finset.mem_filter, not_le]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    linarith only [hpart, hbig_le]
  have hAN_ge : ∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), wE E ≤
      ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) := A_N_sum_small_le
  have hW_lb : Real.exp (-3) * u ^ (1 / 4 : ℝ) ≤ Wtot := by
    rw [show Wtot = ∏ p ∈ S, (1 + wp p) from hW_eq]
    exact A_N_wtot_lb hη0 hu2 hu_η
  calc (1 / 2 : ℝ) * Real.exp (-3) * u ^ (1 / 4 : ℝ)
      ≤ Wtot / 2 := by linarith only [hW_lb]
    _ ≤ ∑ E ∈ S.powerset.filter (fun E => nE E ≤ N), wE E := hsmall_ge
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) := hAN_ge

/-! #### B4. Contour shift, Cauchy-Schwarz, and lower bound theorem -/

private noncomputable def winQ (σ T : ℝ) (s : ℂ) : ℂ :=
  ((s - (σ : ℂ) - (T : ℂ) * Complex.I) * (s - (σ : ℂ) - (2 * T : ℂ) * Complex.I)) / ((T : ℂ) ^ 2)

private noncomputable def winW (σ T : ℝ) (s : ℂ) : ℂ := (winQ σ T s) ^ 4

private lemma integral_winW_left (σ T : ℝ) (hT : 0 < T) :
    (∫ t in Icc T (2 * T), winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)) = ((T / 630 : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  have hval : ∀ t : ℝ, winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((((t - T) / T) * (1 - (t - T) / T)) ^ 4 : ℝ) := fun t => by
    unfold winW winQ
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have h1 : ((σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I) *
        ((σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I) =
        (((t - T) * (2 * T - t) : ℝ) : ℂ) := by
      push_cast; linear_combination -(((t - T : ℂ) * (2 * T - t : ℂ)) * Complex.I_sq)
    rw [h1]
    push_cast
    field_simp [hT0]; ring
  simp_rw [hval, intervalIntegral.integral_ofReal]
  congr 1
  -- Substitute u = (t - T) / T, i.e., explicit antiderivative of (u * (1 - u))^4
  let G (u : ℝ) : ℝ := u ^ 5 / 5 - 2 * u ^ 6 / 3 + 6 * u ^ 7 / 7 - u ^ 8 / 2 + u ^ 9 / 9
  have hG : ∀ t ∈ uIcc T (2 * T), HasDerivAt (fun t => T * G ((t - T) / T)) ((((t - T) / T) * (1 - (t - T) / T)) ^ 4) t := by
    intro t _
    have hu : HasDerivAt (fun t => (t - T) / T) (1 / T) t := by
      simpa using ((hasDerivAt_id t).sub_const T).div_const T
    have hGu : ∀ x : ℝ, HasDerivAt G ((x * (1 - x)) ^ 4) x := fun x => by
      dsimp [G]
      have h1 := (((((hasDerivAt_pow 5 x).div_const 5).sub (((hasDerivAt_pow 6 x).const_mul 2).div_const 3)).add
        (((hasDerivAt_pow 7 x).const_mul 6).div_const 7)).sub ((hasDerivAt_pow 8 x).div_const 2)).add
        ((hasDerivAt_pow 9 x).div_const 9)
      refine h1.congr_deriv ?_; ring
    have hc := ((hGu ((t - T) / T)).comp t hu).const_mul T
    refine hc.congr_deriv ?_; field_simp [hT.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous (fun t => (((t - T) / T) * (1 - (t - T) / T)) ^ 4)).intervalIntegrable _ _)]
  have h2 : (2 * T - T) / T = 1 := by field_simp [hT.ne']; ring
  have h1 : (T - T) / T = 0 := by simp
  rw [h2, h1]; dsimp [G]; ring

private lemma norm_winW_sub_le {σ T t : ℝ} (hT : 10 ≤ T) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : t ∈ Icc T (2 * T)) :
    ‖winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) - winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 320 / T := by
  have hT0 : 0 < T := by linarith
  set a : ℂ := winQ σ T ((2 : ℂ) + (t : ℂ) * Complex.I)
  set b : ℂ := winQ σ T ((σ : ℂ) + (t : ℂ) * Complex.I)
  have h2σ : 0 ≤ 2 - σ ∧ 2 - σ ≤ 2 := ⟨by linarith, by linarith⟩
  have ha : ‖a‖ ≤ 2 := by
    dsimp [a, winQ]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
    have h1 : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ 2 * T := by
      have heq : (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I =
          ((2 - σ : ℝ) : ℂ) + ((t - T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2σ.1, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have h2 : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ 2 * T := by
      have heq : (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I =
          ((2 - σ : ℝ) : ℂ) + ((t - 2 * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2σ.1, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
    rw [div_le_iff₀ (sq_pos_of_pos hT0)]
    have hm := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    -- Tighten: actually ≤ 1.2 * T each, since 2 - σ ≤ 2 ≤ T / 5!
    have h1' : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ (6 / 5 : ℝ) * T := by
      have heq : (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I =
          ((2 - σ : ℝ) : ℂ) + ((t - T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; refine (norm_add_le ..).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2σ.1, Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have h2' : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ (6 / 5 : ℝ) * T := by
      have heq : (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I =
          ((2 - σ : ℝ) : ℂ) + ((t - 2 * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; refine (norm_add_le ..).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2σ.1, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
    have hm' := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg T]
  have hb : ‖b‖ ≤ 2 := by
    dsimp [b, winQ]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_le_iff₀ (sq_pos_of_pos hT0)]
    have h1 : ‖(σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ T := by
      rw [show (σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I = ((t - T : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have h2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ T := by
      rw [show (σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I = ((t - 2 * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
    have hm := mul_le_mul h1 h2 (norm_nonneg _) hT0.le
    nlinarith [sq_nonneg T]
  have hab : ‖a - b‖ ≤ 10 / T := by
    have hT0c : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    have hrew : a - b = (((2 - σ : ℝ) : ℂ) ^ 2 + ((2 - σ : ℝ) : ℂ) * ((2 * t - 3 * T : ℝ) : ℂ) * Complex.I) / (T : ℂ) ^ 2 := by
      dsimp [a, b, winQ]; field_simp [hT0c]; push_cast; ring
    rw [hrew, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
    have hnum : ‖((2 - σ : ℝ) : ℂ) ^ 2 + ((2 - σ : ℝ) : ℂ) * ((2 * t - 3 * T : ℝ) : ℂ) * Complex.I‖ ≤ 10 * T := by
      refine (norm_add_le ..).trans ?_
      rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2σ.1, Real.norm_eq_abs]
      have h2t : |2 * t - 3 * T| ≤ T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith [h2σ.1, h2σ.2, hT]
    rw [div_le_div_iff₀ (sq_pos_of_pos hT0) hT0]
    nlinarith
  have hfac : winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) - winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by dsimp [winW, a, b]; ring
  rw [hfac, norm_mul]
  have hsum : ‖a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3‖ ≤ 32 := by
    have h3 : ‖a ^ 3‖ ≤ 8 := by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) ha 3).trans_eq (by norm_num)
    have h21 : ‖a ^ 2 * b‖ ≤ 8 := by rw [norm_mul, norm_pow]; exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hb (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have h12 : ‖a * b ^ 2‖ ≤ 8 := by rw [norm_mul, norm_pow]; exact (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity) (by norm_num)).trans_eq (by norm_num)
    have h03 : ‖b ^ 3‖ ≤ 8 := by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hb 3).trans_eq (by norm_num)
    calc ‖a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3‖
        ≤ ‖a ^ 3 + a ^ 2 * b + a * b ^ 2‖ + ‖b ^ 3‖ := norm_add_le ..
      _ ≤ ‖a ^ 3 + a ^ 2 * b‖ + ‖a * b ^ 2‖ + ‖b ^ 3‖ := by linarith [norm_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2)]
      _ ≤ ‖a ^ 3‖ + ‖a ^ 2 * b‖ + ‖a * b ^ 2‖ + ‖b ^ 3‖ := by linarith [norm_add_le (a ^ 3) (a ^ 2 * b)]
      _ ≤ 32 := by linarith
  exact (mul_le_mul hab hsum (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_winW_horiz_le {σ T v t : ℝ} (hT : 10 ≤ T) (hσ0 : 1 / 2 ≤ σ) (hv : v ∈ Icc σ 2)
    (ht : t = T ∨ t = 2 * T) :
    ‖winW σ T ((v : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (4 / T) ^ 4 := by
  have hT0 : 0 < T := by linarith
  unfold winW; rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
  unfold winQ
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  have hvσ : 0 ≤ v - σ ∧ v - σ ≤ 2 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h1 : ‖(v : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ *
      ‖(v : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ 4 * T := by
    rcases ht with ht_eq | ht_eq
    · rw [ht_eq]
      have ha : ‖(v : ℂ) + (T : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ 2 := by
        rw [show (v : ℂ) + (T : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I = ((v - σ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hvσ.1]; exact hvσ.2
      have hb : ‖(v : ℂ) + (T : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ 2 * T := by
        rw [show (v : ℂ) + (T : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I = ((v - σ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hvσ.1, Real.norm_eq_abs, abs_neg, abs_of_pos hT0]; linarith
      calc _ ≤ 2 * (2 * T) := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
        _ = 4 * T := by ring
    · rw [ht_eq, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have ha : ‖(v : ℂ) + (2 * T : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ 2 * T := by
        rw [show (v : ℂ) + (2 * T : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I = ((v - σ : ℝ) : ℂ) + (T : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hvσ.1, Real.norm_of_nonneg hT0.le]; linarith
      have hb : ‖(v : ℂ) + (2 * T : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ 2 := by
        rw [show (v : ℂ) + (2 * T : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I = ((v - σ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hvσ.1]; exact hvσ.2
      calc _ ≤ (2 * T) * 2 := mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = 4 * T := by ring
  rw [div_le_div_iff₀ (sq_pos_of_pos hT0) hT0]
  nlinarith

private lemma norm_offdiag_winW_integral {σ T : ℝ} {n j : ℕ} (hT : 10 ≤ T)
    (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hn : 1 ≤ n) (hj : 1 ≤ j) (hne : j ≠ n) {N : ℕ} (hnN : n ≤ N) :
    ‖∫ t in Icc T (2 * T), Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) *
        winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 200 * (N : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hn.trans hnN)
  set ω : ℝ := Real.log ((n : ℝ) / j)
  have hω_lb : (1 : ℝ) / (2 * (N : ℝ)) ≤ |ω| := by
    by_cases hj2N : j ≤ 2 * N
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hj0 hn0)
        rw [Real.log_div hj0.ne' hn0.ne'] at h1
        have hpos : 0 < ω := Real.log_pos (by rw [one_lt_div hj0]; exact_mod_cast hlt)
        rw [abs_of_pos hpos]; dsimp [ω]; rw [Real.log_div hn0.ne' hj0.ne']
        have hba : (1 : ℝ) ≤ (n : ℝ) - j := by
          have hj1 : j + 1 ≤ n := hlt
          have hj1r : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj1
          linarith
        have h2 : ((n : ℝ) - j) / n = 1 - (j : ℝ) / n := by field_simp [hn0.ne']
        have h3 : (1 : ℝ) / (2 * (N : ℝ)) ≤ ((n : ℝ) - j) / n := by
          rw [div_le_div_iff₀ (by positivity) hn0]
          have hn2N : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hnN.trans (by omega)
          nlinarith
        linarith
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hn0 hj0)
        rw [Real.log_div hn0.ne' hj0.ne'] at h1
        have hneg : ω < 0 := Real.log_neg (div_pos hn0 hj0) (by rw [div_lt_one hj0]; exact_mod_cast hgt)
        rw [abs_of_neg hneg]; dsimp [ω]; rw [Real.log_div hn0.ne' hj0.ne']
        have hba : (1 : ℝ) ≤ (j : ℝ) - n := by
          have hn1 : n + 1 ≤ j := hgt
          have hn1r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hn1
          linarith
        have h2 : ((j : ℝ) - n) / j = 1 - (n : ℝ) / j := by field_simp [hj0.ne']
        have h3 : (1 : ℝ) / (2 * (N : ℝ)) ≤ ((j : ℝ) - n) / j := by
          rw [div_le_div_iff₀ (by positivity) hj0]
          have hj2Nr : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj2N
          nlinarith
        linarith
    · have hj_gt : 2 * (n : ℝ) ≤ j := by exact_mod_cast (show 2 * n ≤ j by omega)
      have hdiv : (n : ℝ) / j ≤ 1 / 2 := (div_le_div_iff₀ hj0 (by norm_num)).mpr (by linarith)
      have hneg : ω ≤ -Real.log 2 := by
        dsimp [ω]; rw [← Real.log_inv]; exact Real.log_le_log (div_pos hn0 hj0) (by simpa [one_div] using hdiv)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1; linarith
      have h1N : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ N := by exact_mod_cast (hn.trans hnN)
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hω_ne : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω_lb; linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  have hωc_ne : (ω : ℂ) ≠ 0 := by exact_mod_cast hω_ne
  -- Integration by parts on [T, 2T]
  let g (t : ℝ) : ℂ := winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)
  let q (t : ℝ) : ℂ := winQ σ T ((2 : ℂ) + (t : ℂ) * Complex.I)
  let q' (t : ℝ) : ℂ := Complex.I * (2 * ((2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) - (3 * T : ℂ) * Complex.I) / (T : ℂ) ^ 2
  let g' (t : ℝ) : ℂ := 4 * (q t) ^ 3 * q' t
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hq : HasDerivAt q (q' t) t := by
      dsimp [q, winQ]
      have hd1 : HasDerivAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I) Complex.I t := by
        simpa using ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (2 : ℂ)).sub_const (σ : ℂ)).sub_const ((T : ℂ) * Complex.I)
      have hd2 : HasDerivAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I) Complex.I t := by
        simpa using ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (2 : ℂ)).sub_const (σ : ℂ)).sub_const ((2 * T : ℂ) * Complex.I)
      have hmul := (hd1.mul hd2).div_const ((T : ℂ) ^ 2)
      refine hmul.congr_deriv ?_; dsimp [q']; ring
    exact hq.pow 4
  let E (t : ℝ) : ℂ := Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
  have hdE : ∀ t : ℝ, HasDerivAt E (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := fun t => by
    dsimp [E]
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((ω * t : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have ht := ((hasDerivAt_id t).const_mul ω).ofReal_comp.const_mul Complex.I
      simpa using ht
    have h2 := (h1.cexp).div_const (Complex.I * (ω : ℂ))
    refine h2.congr_deriv ?_; field_simp [Complex.I_ne_zero, hωc_ne]
  have hibp : (∫ t in T..(2 * T), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g t) =
      E (2 * T) * g (2 * T) - E T * g T - ∫ t in T..(2 * T), E t * g' t := by
    have hprod : ∀ t ∈ uIcc T (2 * T), HasDerivAt (fun t => E t * g t)
        (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g t + E t * g' t) t := fun t _ => (hdE t).mul (hdg t)
    have hc1 : Continuous (fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g t) := by
      dsimp [g, winW, winQ]; fun_prop
    have hc2 : Continuous (fun t => E t * g' t) := by
      dsimp [E, g', q, q', winQ]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod ((hc1.add hc2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
    linear_combination hftc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  change ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * g t‖ ≤ _
  rw [hibp]
  have hnormE : ∀ t : ℝ, ‖E t‖ = 1 / |ω| := fun t => by
    dsimp [E]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * ((ω * t : ℝ) : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hgT : ‖g T‖ ≤ 1 := by
    refine (norm_winW_horiz_le hT hσ0 ⟨by linarith, le_rfl⟩ (Or.inl rfl)).trans ?_
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hT0]; linarith)
  have hg2T : ‖g (2 * T)‖ ≤ 1 := by
    refine (norm_winW_horiz_le hT hσ0 ⟨by linarith, le_rfl⟩ (Or.inr rfl)).trans ?_
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hT0]; linarith)
  have hg'_bound : ∀ t ∈ uIoc T (2 * T), ‖E t * g' t‖ ≤ (1 / |ω|) * (96 / T) := fun t ht => by
    rw [uIoc_of_le (by linarith : T ≤ 2 * T)] at ht
    have htIcc : t ∈ Icc T (2 * T) := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, hnormE]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq_le : ‖q t‖ ≤ 2 := by
      dsimp [q, winQ]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_le_iff₀ (sq_pos_of_pos hT0)]
      have h2σ : 0 ≤ 2 - σ ∧ 2 - σ ≤ 2 := ⟨by linarith, by linarith⟩
      have h1' : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ (6 / 5 : ℝ) * T := by
        rw [show (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I = ((2 - σ : ℝ) : ℂ) + ((t - T : ℝ) : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg h2σ.1, Real.norm_of_nonneg (by linarith [htIcc.1])]; linarith [htIcc.2]
      have h2' : ‖(2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ (6 / 5 : ℝ) * T := by
        rw [show (2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I = ((2 - σ : ℝ) : ℂ) + ((t - 2 * T : ℝ) : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg h2σ.1, Real.norm_eq_abs, abs_of_nonpos (by linarith [htIcc.2])]; linarith [htIcc.1]
      have hm := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg T]
    have hq'_le : ‖q' t‖ ≤ 3 / T := by
      dsimp [q']
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      have hrew : 2 * ((2 : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) - (3 * T : ℂ) * Complex.I =
          ((2 * (2 - σ) : ℝ) : ℂ) + ((2 * t - 3 * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]
      have hnum : ‖((2 * (2 - σ) : ℝ) : ℂ) + ((2 * t - 3 * T : ℝ) : ℂ) * Complex.I‖ ≤ 3 * T := by
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
        have h2t : |2 * t - 3 * T| ≤ T := abs_le.mpr ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩
        linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hT0) hT0]; nlinarith
    dsimp [g']
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h3 : ‖q t‖ ^ 3 ≤ 8 := (pow_le_pow_left₀ (norm_nonneg _) hq_le 3).trans_eq (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hq'_le (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hint_le : ‖∫ t in T..(2 * T), E t * g' t‖ ≤ (1 / |ω|) * 96 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hg'_bound
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * T - T)] at h1
    refine h1.trans_eq ?_; field_simp [hT0.ne']; ring
  have hinv_ω : 1 / |ω| ≤ 2 * (N : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < 1 / (2 * (N : ℝ))) hω_lb
    simpa [one_div_one_div] using h1
  calc ‖E (2 * T) * g (2 * T) - E T * g T - ∫ t in T..(2 * T), E t * g' t‖
      ≤ ‖E (2 * T) * g (2 * T) - E T * g T‖ + ‖∫ t in T..(2 * T), E t * g' t‖ := norm_sub_le ..
    _ ≤ ‖E (2 * T)‖ * ‖g (2 * T)‖ + ‖E T‖ * ‖g T‖ + ‖∫ t in T..(2 * T), E t * g' t‖ := by
        linarith [norm_sub_le (E (2 * T) * g (2 * T)) (E T * g T), norm_mul (E (2 * T)) (g (2 * T)), norm_mul (E T) (g T)]
    _ ≤ (1 / |ω|) * 1 + (1 / |ω|) * 1 + (1 / |ω|) * 96 := by
        rw [hnormE, hnormE]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg2T (by positivity))
          (mul_le_mul_of_nonneg_left hgT (by positivity))) hint_le
    _ = (1 / |ω|) * 98 := by ring
    _ ≤ (2 * (N : ℝ)) * 98 := mul_le_mul_of_nonneg_right hinv_ω (by norm_num)
    _ ≤ 200 * (N : ℝ) := by linarith

private noncomputable def dirP (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (bCoeff n : ℂ) * (n : ℂ) ^ (-s)

private noncomputable def dirPstar (N : ℕ) (σ : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (bCoeff n : ℂ) * (n : ℂ) ^ (s - (2 * σ : ℂ))

private noncomputable def dirAN (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(2 * σ))

private lemma norm_dirPstar_le {N : ℕ} {σ v : ℝ} (hσ_gt : 1 / 2 < σ) (hv : v ∈ Icc σ 2) (t : ℝ) :
    ‖dirPstar N σ ((v : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (N : ℝ) ^ 2 := by
  refine (norm_sum_le ..).trans ?_
  calc ∑ n ∈ Finset.Icc 1 N, ‖(bCoeff n : ℂ) * (n : ℂ) ^ ((v : ℂ) + (t : ℂ) * Complex.I - (2 * σ : ℂ))‖
      ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn1]
        have hre : ((v : ℂ) + (t : ℂ) * Complex.I - (2 * σ : ℂ)).re = v - 2 * σ := by simp
        rw [hre]
        have hpow : (n : ℝ) ^ (v - 2 * σ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [hv.2, hσ_gt])
        rw [Real.rpow_one] at hpow
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) (abs_bCoeff_le_one n)).trans (hpow.trans hnN)
    _ = (N : ℝ) ^ 2 := by simp [sq]

private lemma norm_winW_left_le_one {σ T t : ℝ} (hT0 : 0 < T) (ht : t ∈ Icc T (2 * T)) :
    ‖winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
  unfold winW; rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
  unfold winQ; rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le,
    div_le_one (sq_pos_of_pos hT0)]
  have h1 : ‖(σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I‖ ≤ T := by
    rw [show (σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (T : ℂ) * Complex.I = ((t - T : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have h2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I‖ ≤ T := by
    rw [show (σ : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ) - (2 * T : ℂ) * Complex.I = ((t - 2 * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
  exact (mul_le_mul h1 h2 (norm_nonneg _) hT0.le).trans_eq (sq T).symm

private lemma zeta_lower_contour_shift (rh : RiemannHypothesis) {T σ : ℝ} {N : ℕ}
    (hT10 : 10 ≤ T) (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 3 / 4)
    (hF_bound : ∀ v ∈ Icc σ 2, ∀ t ∈ Icc T (2 * T), ‖Fbranch T ((v : ℂ) + (t : ℂ) * Complex.I)‖ ≤ T) :
    let Φ (s : ℂ) : ℂ := Fbranch T s * dirPstar N σ s * winW σ T s
    ‖(∫ t in Icc T (2 * T), Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in Icc T (2 * T), Φ ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      4 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 := by
  intro Φ
  have hT0 : 0 < T := by linarith
  have hΦ_diff : DifferentiableOn ℂ Φ halfQuad := by
    have hF : DifferentiableOn ℂ (Fbranch T) halfQuad :=
      fun s hs => (hasDerivAt_Fbranch rh hT0 hs).differentiableAt.differentiableWithinAt
    have hP : DifferentiableOn ℂ (dirPstar N σ) halfQuad := by
      refine DifferentiableOn.fun_sum fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show 0 < n by exact (Finset.mem_Icc.mp hn).1).ne'
      exact (differentiableOn_const _).mul ((differentiableOn_id.sub (differentiableOn_const _)).const_cpow (Or.inl hn0))
    have hW : DifferentiableOn ℂ (winW σ T) halfQuad := by
      unfold winW winQ
      exact ((((differentiableOn_id.sub (differentiableOn_const _)).sub (differentiableOn_const _)).mul
        ((differentiableOn_id.sub (differentiableOn_const _)).sub (differentiableOn_const _))).div_const _).pow 4
    exact (hF.mul hP).mul hW
  let z1 : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  let z2 : ℂ := ((2 : ℝ) : ℂ) + ((2 * T : ℝ) : ℂ) * Complex.I
  have hz1_re : z1.re = σ := by simp [z1]
  have hz1_im : z1.im = T := by simp [z1]
  have hz2_re : z2.re = 2 := by simp [z2]
  have hz2_im : z2.im = 2 * T := by simp [z2]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ z1 z2
    (hΦ_diff.mono fun z hz => by
      have h1 : z.re ∈ Set.uIcc z1.re z2.re := hz.1
      have h2 : z.im ∈ Set.uIcc z1.im z2.im := hz.2
      rw [hz1_re, hz2_re, uIcc_of_le (by linarith : σ ≤ 2)] at h1
      rw [hz1_im, hz2_im, uIcc_of_le (by linarith : T ≤ 2 * T)] at h2
      exact ⟨by linarith [h1.1], by linarith [h2.1]⟩)
  rw [hz1_re, hz1_im, hz2_re, hz2_im] at hrect
  simp only [smul_eq_mul, Complex.ofReal_ofNat] at hrect
  let Ileft : ℂ := ∫ t in Icc T (2 * T), Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
  let Iright : ℂ := ∫ t in Icc T (2 * T), Φ ((2 : ℂ) + (t : ℂ) * Complex.I)
  let Hbot : ℂ := ∫ v in σ..2, Φ ((v : ℂ) + (T : ℂ) * Complex.I)
  let Htop : ℂ := ∫ v in σ..2, Φ ((v : ℂ) + ((2 * T : ℝ) : ℂ) * Complex.I)
  have hL : (∫ t in T..(2 * T), Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) = Ileft := by
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), ← integral_Icc_eq_integral_Ioc]
  have hR : (∫ t in T..(2 * T), Φ ((2 : ℂ) + (t : ℂ) * Complex.I)) = Iright := by
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), ← integral_Icc_eq_integral_Ioc]
  rw [hL, hR] at hrect
  have hrel : Ileft - Iright = -Complex.I * (Hbot - Htop) := by
    change Hbot - Htop + Complex.I * Iright - Complex.I * Ileft = 0 at hrect
    linear_combination Complex.I * hrect - (Iright - Ileft) * Complex.I_sq
  have hbound_h : ∀ t : ℝ, (t = T ∨ t = 2 * T) →
      ‖∫ v in σ..2, Φ ((v : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 := fun t ht => by
    have htIcc : t ∈ Icc T (2 * T) := by rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := T * (N : ℝ) ^ 2 * (4 / T) ^ 4) fun v hv => ?_).trans ?_
    · rw [uIoc_of_le (by linarith : σ ≤ 2)] at hv
      have hvIcc : v ∈ Icc σ 2 := ⟨hv.1.le, hv.2⟩
      dsimp [Φ]; rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hF_bound v hvIcc t htIcc) (norm_dirPstar_le hσ_gt hvIcc t) (norm_nonneg _) hT0.le)
        (norm_winW_horiz_le hT10 hσ_gt.le hvIcc ht) (norm_nonneg _) (by positivity)
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2 - σ)]
      have h2σ : 2 - σ ≤ 2 := by linarith
      have hnn : 0 ≤ T * (N : ℝ) ^ 2 * (4 / T) ^ 4 := by positivity
      nlinarith
  change ‖Ileft - Iright‖ ≤ _
  rw [hrel, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc ‖Hbot - Htop‖ ≤ ‖Hbot‖ + ‖Htop‖ := norm_sub_le ..
    _ ≤ 2 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 + 2 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 := by
        exact add_le_add (hbound_h T (Or.inl rfl)) (hbound_h (2 * T) (Or.inr rfl))
    _ = 4 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 := by ring

set_option maxHeartbeats 400000 in
private lemma zeta_lower_Iright_re (rh : RiemannHypothesis) {T σ : ℝ} {N : ℕ}
    (hT_10 : (10 ^ 10 : ℝ) ≤ T) (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 3 / 4) (hN1 : 1 ≤ N) :
    (1 / 1000 : ℝ) * dirAN N σ - 400 * (N : ℝ) ^ 3 / T ≤
      ((∫ t in Icc T (2 * T),
          Fbranch T ((2 : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) *
            winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)).re := by
  have hT10 : 10 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hAN_ge1 : 1 ≤ dirAN N σ := by
    have h1 : (1 : ℝ) = (bCoeff 1) ^ 2 * ((1 : ℕ) : ℝ) ^ (-(2 * σ)) := by simp [bCoeff_one]
    rw [h1]
    exact Finset.single_le_sum (f := fun n => (bCoeff n) ^ 2 * (n : ℝ) ^ (-(2 * σ)))
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)
  have hIright_eq : (∫ t in Icc T (2 * T),
        Fbranch T ((2 : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' j : ℕ, ∫ t in Icc T (2 * T),
        LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
          dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hpt : ∀ t ∈ Icc T (2 * T),
        Fbranch T ((2 : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) =
        ∑' j : ℕ, LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
          dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t ht => by
      rw [Fbranch_eq_Fser rh hT0 (by simp) (by simp; linarith [ht.1]), Fser, LSeries,
        mul_assoc, ← tsum_mul_right]
      exact tsum_congr fun j => by ring
    rw [setIntegral_congr_fun measurableSet_Icc hpt]
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro j
      by_cases hj : j = 0
      · subst hj; simp only [LSeries.term_zero, zero_mul]; exact aestronglyMeasurable_zero
      · have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj
        have h1 : Continuous (fun t : ℝ => LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j) := by
          simp only [LSeries.term_of_ne_zero hj]
          refine continuous_const.div ?_ fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hj0)
          exact Continuous.const_cpow (by fun_prop) (Or.inl hj0)
        have h2 : Continuous (fun t : ℝ => dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
          dsimp [dirPstar]
          refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
          have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show 0 < n by exact (Finset.mem_Icc.mp hn).1).ne'
          exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
        have h3 : Continuous (fun t : ℝ => winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
          dsimp [winW, winQ]; fun_prop
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
    · have hW_le16 : ∀ t ∈ Icc T (2 * T), ‖winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 16 := fun t ht => by
        have hsub := norm_winW_sub_le hT10 hσ_gt.le (by linarith) ht
        have hleft := norm_winW_left_le_one (σ := σ) hT0 ht
        have htri := norm_sub_norm_le (winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) (winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I))
        have : 320 / T ≤ 15 := by rw [div_le_iff₀ hT0]; linarith
        linarith
      have hdom_e : ∀ j : ℕ, (∫⁻ t in Icc T (2 * T),
          ‖LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
            dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)‖ₑ) ≤
          ENNReal.ofReal ((if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ 2 * 16 * T) := fun j => by
        set Cj : ℝ := (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ 2 * 16
        have hCj_nn : 0 ≤ Cj := by dsimp [Cj]; split_ifs <;> positivity
        have hle_pt : ∀ t ∈ Icc T (2 * T),
            ‖LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
              dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)‖ₑ ≤ ENNReal.ofReal Cj := fun t ht => by
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_mul]
          by_cases hj : j = 0
          · simp [hj, LSeries.term_zero, Cj]
          · have hterm_j : ‖LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j‖ ≤ (j : ℝ) ^ (-2 : ℝ) := by
              rw [LSeries.term_of_ne_zero hj, norm_div, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hj)]
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, re_ofNat]
              rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
              exact div_le_div_of_nonneg_right (abs_bCoeff_le_one j) (by positivity)
            dsimp [Cj]; rw [ite_eq_right hj]
            exact mul_le_mul (mul_le_mul hterm_j (norm_dirPstar_le hσ_gt ⟨by linarith, le_rfl⟩ t) (norm_nonneg _) (by positivity))
              (hW_le16 t ht) (norm_nonneg _) (by positivity)
        calc (∫⁻ t in Icc T (2 * T), _)
            ≤ ∫⁻ _t in Icc T (2 * T), ENNReal.ofReal Cj := setLIntegral_mono' measurableSet_Icc hle_pt
          _ = ENNReal.ofReal Cj * volume (Icc T (2 * T)) := setLIntegral_const ..
          _ = ENNReal.ofReal (Cj * T) := by
              rw [Real.volume_Icc, show 2 * T - T = T by ring, ← ENNReal.ofReal_mul hCj_nn]
      have hsum_real : Summable (fun j : ℕ => (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ 2 * 16 * T) := by
        have h2 := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
        have h2' : Summable (fun j : ℕ => if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) :=
          Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by by_cases hj : j = 0 <;> simp [hj]) h2
        exact ((h2'.mul_right ((N : ℝ) ^ 2)).mul_right 16).mul_right T
      refine (ne_of_lt ((tsum_le_tsum hdom_e).trans_lt ?_))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs <;> positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
  let termJN (j n : ℕ) : ℂ :=
    if j = 0 then 0 else
      ((bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) *
        ∫ t in Icc T (2 * T), Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) *
          winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)
  have hterm_eq : ∀ j : ℕ,
      (∫ t in Icc T (2 * T), LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
        dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 N, termJN j n := fun j => by
    by_cases hj : j = 0
    · subst hj; simp [LSeries.term_zero, termJN]
    · have hj0 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      have hrew : ∀ t : ℝ, LSeries.term (fun k => (bCoeff k : ℂ)) ((2 : ℂ) + (t : ℂ) * Complex.I) j *
          dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) =
          ∑ n ∈ Finset.Icc 1 N,
            ((bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) *
                winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
        dsimp [dirPstar]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [LSeries.term_of_ne_zero hj]
        have hcp1 : ((j : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
            (((j : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.log (j : ℝ) * t : ℝ) : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj0.ne'), ← Complex.exp_neg,
            Real.rpow_def_of_pos hj0, Complex.ofReal_exp, ← Complex.exp_add,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hj0.le]
          congr 1; push_cast; ring
        have hcp2 : (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I - (2 * σ : ℂ)) =
            (((n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
            Real.rpow_def_of_pos hn0, Complex.ofReal_exp, ← Complex.exp_add,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le]
          congr 1; push_cast; ring
        rw [div_eq_mul_inv, hcp1, hcp2]
        have hexp : Complex.exp (Complex.I * ((-Real.log (j : ℝ) * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, Real.log_div hn0.ne' hj0.ne']; congr 1; push_cast; ring
        calc _ = ((bCoeff j : ℂ) * (bCoeff n : ℂ) * (((j : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * (((n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ)) *
              ((Complex.exp (Complex.I * ((-Real.log (j : ℝ) * t : ℝ) : ℂ)) * Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) *
                winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) := by ring
          _ = ((bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) * winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
              rw [hexp]; simp only [Complex.ofReal_mul]
      simp_rw [hrew]
      have hint : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (fun t : ℝ =>
          ((bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) *
              winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I))) (Icc T (2 * T)) := fun n _ =>
        (by dsimp [winW, winQ]; fun_prop : Continuous fun t : ℝ =>
          ((bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.log ((n : ℝ) / j) * t : ℝ) : ℂ)) *
              winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I))).continuousOn.integrableOn_compact isCompact_Icc
      rw [integral_finsetSum (Finset.Icc 1 N) hint]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [termJN]; rw [ite_eq_right hj, integral_const_mul]
  rw [hIright_eq]
  simp_rw [hterm_eq]
  let diag (j : ℕ) : ℂ := if j ∈ Finset.Icc 1 N then termJN j j else 0
  let off (j : ℕ) : ℂ := ∑ n ∈ (Finset.Icc 1 N).filter (fun n => j ≠ n), termJN j n
  have hsplit_j : ∀ j : ℕ, (∑ n ∈ Finset.Icc 1 N, termJN j n) = diag j + off j := fun j => by
    dsimp [diag, off]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => j = n)]
    have h1 : (Finset.Icc 1 N).filter (fun n => j = n) = if j ∈ Finset.Icc 1 N then {j} else ∅ := by
      ext n
      by_cases hj : j ∈ Finset.Icc 1 N
      · rw [ite_eq_left hj]; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hj, h.symm⟩⟩
      · rw [ite_eq_right hj]; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hn heq; exact hj (heq ▸ hn)
    rw [h1]; split_ifs <;> simp [add_comm]
  have hoff_norm : ∀ j : ℕ, ‖off j‖ ≤
      (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (200 * (N : ℝ) ^ 3) := fun j => by
    by_cases hj : j = 0
    · subst hj; simp [off, termJN]
    · rw [ite_eq_right hj]
      refine (norm_sum_le ..).trans ?_
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => j ≠ n), ‖termJN j n‖
          ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => j ≠ n), ((j : ℝ) ^ (-2 : ℝ) * (N : ℝ) * (200 * (N : ℝ))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := Finset.mem_filter.mp hn
            have hnIcc := Finset.mem_Icc.mp hn'.1
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hnIcc.1
            dsimp [termJN]; rw [ite_eq_right hj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hc : |bCoeff j * bCoeff n * (j : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - 2 * σ)| ≤ (j : ℝ) ^ (-2 : ℝ) * (N : ℝ) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
                abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
              have h1 : |bCoeff j| * |bCoeff n| ≤ 1 :=
                (mul_le_mul (abs_bCoeff_le_one j) (abs_bCoeff_le_one n) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
              have h2 : (n : ℝ) ^ (2 - 2 * σ) ≤ (N : ℝ) := by
                have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnIcc.1 : (1 : ℝ) ≤ n) (by linarith : 2 - 2 * σ ≤ 1)
                rw [Real.rpow_one] at this; exact this.trans (by exact_mod_cast hnIcc.2)
              nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) (-2 : ℝ)) (Real.rpow_nonneg hn0.le (2 - 2 * σ)),
                Real.rpow_nonneg (Nat.cast_nonneg j) (-2 : ℝ)]
            exact mul_le_mul hc (norm_offdiag_winW_integral hT10 hσ_gt.le (by linarith) hnIcc.1 (Nat.pos_of_ne_zero hj) hn'.2 hnIcc.2)
              (norm_nonneg _) (by positivity)
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, ((j : ℝ) ^ (-2 : ℝ) * (N : ℝ) * (200 * (N : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (j : ℝ) ^ (-2 : ℝ) * (200 * (N : ℝ) ^ 3) := by simp; ring
  have hinv2_sum : Summable (fun j : ℕ => if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by by_cases hj : j = 0 <;> simp [hj])
      (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
  have hinv2_le2 : (∑' j : ℕ, if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
    refine hinv2_sum.tsum_le_of_sum_range_le fun k => ?_
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        have hsp : ∑ j ∈ Finset.range (r + 2), (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) =
            1 + ∑ j ∈ Finset.Icc 2 (r + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, Finset.sum_range_succ']
          simp only [Nat.succ_ne_zero, ite_false, zero_add, Nat.cast_one, Real.one_rpow]
          rw [add_comm]; congr 1
          refine Finset.sum_nbij (fun i => i + 2) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
            exact ⟨y - 2, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
          · intro i _
            simp only [one_div, Real.rpow_neg (Nat.cast_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hsp]; linarith [SingleModulusHybrid.sum_inv_sq_Icc_le (r + 1)]
  have hdiag_sum : Summable diag := summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun j hj => by dsimp [diag]; rw [ite_eq_right hj]
  have hoff_sum : Summable off := Summable.of_norm_bounded (hinv2_sum.mul_right (200 * (N : ℝ) ^ 3)) hoff_norm
  simp_rw [hsplit_j]
  rw [hdiag_sum.tsum_add hoff_sum, add_div, Complex.add_re]
  have hdiag_eq : (∑' j : ℕ, diag j) = (dirAN N σ : ℂ) * ∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) fun j hj => by dsimp [diag]; rw [ite_eq_right hj]]
    have hterm_d : ∀ j ∈ Finset.Icc 1 N, diag j =
        (((bCoeff j) ^ 2 * (j : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) *
          ∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I) := fun j hj => by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      dsimp [diag, termJN]
      rw [ite_eq_left hj, ite_eq_right (show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega),
        div_self hj0.ne', Real.log_one]
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hreal : bCoeff j * bCoeff j * (j : ℝ) ^ (-2 : ℝ) * (j : ℝ) ^ (2 - 2 * σ) =
          (bCoeff j) ^ 2 * (j : ℝ) ^ (-(2 * σ)) := by
        have hpow : (j : ℝ) ^ (-2 : ℝ) * (j : ℝ) ^ (2 - 2 * σ) = (j : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_add hj0]; congr 1; ring
        rw [mul_assoc (bCoeff j * bCoeff j), hpow, sq]
      rw [hreal]
    rw [Finset.sum_congr rfl hterm_d, ← Finset.sum_mul, ← Complex.ofReal_sum]; rfl
  have hW2_re : (1 / 1000 : ℝ) ≤ ((∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)).re := by
    have hleft := integral_winW_left σ T hT0
    have hdiff_int : ‖(∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in Icc T (2 * T), winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 320 := by
      have hcont2 : Continuous (fun t : ℝ => winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) := by dsimp [winW, winQ]; fun_prop
      have hcontσ : Continuous (fun t : ℝ => winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)) := by dsimp [winW, winQ]; fun_prop
      rw [← integral_sub (hcont2.continuousOn.integrableOn_compact isCompact_Icc)
        (hcontσ.continuousOn.integrableOn_compact isCompact_Icc)]
      refine (norm_setIntegral_le_of_norm_le_const (C := 320 / T) isCompact_Icc.measure_lt_top fun t ht =>
        norm_winW_sub_le hT10 hσ_gt.le (by linarith) ht).trans ?_
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * T - T)]
      field_simp [hT0.ne']; linarith
    have hdiv_diff : ‖((∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)) - ((1 / 630 : ℝ) : ℂ)‖ ≤ 320 / T := by
      have heq : (∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ) - ((1 / 630 : ℝ) : ℂ) =
          ((∫ t in Icc T (2 * T), winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)) -
            (∫ t in Icc T (2 * T), winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I))) / (T : ℂ) := by
        rw [hleft, sub_div]; congr 1; push_cast; field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hT0.ne']
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      exact div_le_div_of_nonneg_right hdiff_int hT0.le
    have habs := (Complex.abs_re_le_norm _).trans hdiv_diff
    simp only [Complex.sub_re, Complex.ofReal_re] at habs
    have h320 : 320 / T ≤ 1 / 630 - 1 / 1000 := by
      rw [div_le_iff₀ hT0]; linarith
    linarith [(abs_le.mp habs).1]
  have hdiag_re : (1 / 1000 : ℝ) * dirAN N σ ≤ ((∑' j : ℕ, diag j) / (T : ℂ)).re := by
    rw [hdiag_eq, mul_div_assoc, Complex.re_ofReal_mul, mul_comm (1 / 1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hW2_re (by linarith)
  have hoff_re : -(400 * (N : ℝ) ^ 3 / T) ≤ ((∑' j : ℕ, off j) / (T : ℂ)).re := by
    have hnorm : ‖(∑' j : ℕ, off j) / (T : ℂ)‖ ≤ 400 * (N : ℝ) ^ 3 / T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc ‖∑' j : ℕ, off j‖ ≤ ∑' j : ℕ, ‖off j‖ := norm_tsum_le_tsum_norm hoff_sum.norm
        _ ≤ ∑' j : ℕ, (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (200 * (N : ℝ) ^ 3) :=
            Summable.tsum_le_tsum hoff_norm hoff_sum.norm (hinv2_sum.mul_right _)
        _ = (∑' j : ℕ, if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-2 : ℝ)) * (200 * (N : ℝ) ^ 3) := tsum_mul_right
        _ ≤ 2 * (200 * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hinv2_le2 (by positivity)
        _ = 400 * (N : ℝ) ^ 3 := by ring
    have habs := (Complex.abs_re_le_norm _).trans hnorm
    linarith [(abs_le.mp habs).1]
  linarith

private lemma zeta_lower_cauchy_schwarz (rh : RiemannHypothesis) {T η : ℝ} {N : ℕ}
    (hT1 : 1 ≤ T) (hη0 : 0 < η) (hN1 : 1 ≤ N) (hN_le_T : (N : ℝ) ≤ T)
    (hIleft_lb : (1 / 2000 : ℝ) * dirAN N (1 / 2 + η) ≤
      ‖(∫ t in Icc T (2 * T),
          Fbranch T (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            dirPstar N (1 / 2 + η) (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            winW (1 / 2 + η) T (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)‖) :
    (1 / (64000000 * Real.pi)) * dirAN N (1 / 2 + η) ≤
      (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T := by
  set σ : ℝ := 1 / 2 + η
  have hT0 : 0 < T := by linarith
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hAN_ge1 : 1 ≤ dirAN N σ := by
    have h1 : (1 : ℝ) = (bCoeff 1) ^ 2 * ((1 : ℕ) : ℝ) ^ (-(2 * σ)) := by simp [bCoeff_one]
    rw [h1]
    exact Finset.single_le_sum (f := fun n => (bCoeff n) ^ 2 * (n : ℝ) ^ (-(2 * σ)))
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)
  let fA (t : ℝ) : ℝ := ‖Fbranch T ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let fB (t : ℝ) : ℝ := ‖dirP N ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  have hcontA : ContinuousOn fA (Icc T (2 * T)) :=
    fun t ht => (hasDerivAt_Fbranch rh hT0 ⟨by simp; linarith, by simp; linarith [ht.1]⟩).continuousAt.comp
      (by fun_prop : ContinuousAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) t) |>.norm.continuousWithinAt
  have hcontB : ContinuousOn fB (Icc T (2 * T)) := by
    refine Continuous.continuousOn (Continuous.norm ?_)
    dsimp [dirP]; refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show 0 < n by exact (Finset.mem_Icc.mp hn).1).ne'
    exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
  have hIA : IntegrableOn (fun t => (fA t) ^ 2) (Icc T (2 * T)) := (hcontA.pow 2).integrableOn_compact isCompact_Icc
  have hIB : IntegrableOn (fun t => (fB t) ^ 2) (Icc T (2 * T)) := (hcontB.pow 2).integrableOn_compact isCompact_Icc
  have hIAB : IntegrableOn (fun t => fA t * fB t) (Icc T (2 * T)) := (hcontA.mul hcontB).integrableOn_compact isCompact_Icc
  have hIleft_le : ‖(∫ t in Icc T (2 * T),
        Fbranch T ((σ : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)‖ ≤
      (∫ t in Icc T (2 * T), fA t * fB t) / T := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
    refine div_le_div_of_nonneg_right ?_ hT0.le
    refine norm_integral_le_of_norm_le hIAB ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [fA, fB]
    rw [norm_mul, norm_mul]
    have hPconj : ‖dirPstar N σ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = ‖dirP N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have hconj : dirPstar N σ ((σ : ℂ) + (t : ℂ) * Complex.I) = starRingEnd ℂ (dirP N ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        dsimp [dirP, dirPstar]; rw [map_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [map_mul, Complex.conj_ofReal]
        congr 1
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le,
          Complex.conj_ofReal]
        congr 1; congr 1
        simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj, Complex.norm_conj]
    rw [hPconj]
    exact mul_le_of_le_one_right (by positivity) (norm_winW_left_le_one (σ := σ) hT0 ht)
  have hCS_int : (∫ t in Icc T (2 * T), fA t * fB t) ^ 2 ≤
      (∫ t in Icc T (2 * T), (fA t) ^ 2) * (∫ t in Icc T (2 * T), (fB t) ^ 2) := by
    set a := ∫ t in Icc T (2 * T), (fA t) ^ 2
    set b := ∫ t in Icc T (2 * T), fA t * fB t
    set d := ∫ t in Icc T (2 * T), (fB t) ^ 2
    have ha0 : 0 ≤ a := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hq : ∀ lam : ℝ, 0 ≤ a * lam ^ 2 - 2 * b * lam + d := fun lam => by
      have hnn : 0 ≤ ∫ t in Icc T (2 * T), (lam * fA t - fB t) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hexp : (fun t => (lam * fA t - fB t) ^ 2) =
          fun t => lam ^ 2 * (fA t) ^ 2 - 2 * lam * (fA t * fB t) + (fB t) ^ 2 := by ext t; ring
      have h1 : IntegrableOn (fun t => lam ^ 2 * (fA t) ^ 2) (Icc T (2 * T)) := hIA.const_mul _
      have h2 : IntegrableOn (fun t => 2 * lam * (fA t * fB t)) (Icc T (2 * T)) := hIAB.const_mul _
      have h12 : IntegrableOn (fun t => lam ^ 2 * (fA t) ^ 2 - 2 * lam * (fA t * fB t)) (Icc T (2 * T)) := h1.sub h2
      rw [hexp, integral_add h12 hIB, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnn
      linarith
    by_cases ha_eq : a = 0
    · by_contra hgt
      push Not at hgt
      rw [ha_eq, zero_mul] at hgt
      have hb_ne : b ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hgt; linarith
      have hbad := hq ((d + 1) / (2 * b))
      rw [ha_eq, zero_mul, zero_sub] at hbad
      have : 2 * b * ((d + 1) / (2 * b)) = d + 1 := by field_simp [hb_ne]
      linarith
    · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      have hbad := hq (b / a)
      have h1 : a * (b / a) ^ 2 - 2 * b * (b / a) + d = (a * d - b ^ 2) / a := by field_simp [hap.ne']; ring
      rw [h1, div_nonneg_iff] at hbad
      rcases hbad with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hfA_eq : (∫ t in Icc T (2 * T), (fA t) ^ 2) =
      ∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    dsimp only [fA]
    have hline : (σ : ℂ) + (t : ℂ) * Complex.I = lineS η t := rfl
    rw [hline]
    have hsq := congrArg norm (Fbranch_sq_mul_zeta rh hT0 (s := lineS η t) ⟨by simp [lineS]; linarith, by simp [lineS]; linarith [ht.1]⟩)
    rw [norm_mul, norm_pow, norm_one] at hsq
    rw [Real.rpow_neg_one]
    exact eq_inv_of_mul_eq_one_left hsq
  have hCS : ((1 / 2000 : ℝ) * dirAN N σ) ^ 2 ≤
      ((∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T) *
      ((∫ t in Icc T (2 * T), (fB t) ^ 2) / T) := by
    rw [← hfA_eq]
    have hsq1 : ((1 / 2000 : ℝ) * dirAN N σ) ^ 2 ≤ ((∫ t in Icc T (2 * T), fA t * fB t) / T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hIleft_lb.trans hIleft_le) 2
    refine hsq1.trans ?_
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hCS_int (sq_nonneg T)
  have hP_l2 : (∫ t in Icc T (2 * T), (fB t) ^ 2) / T ≤ 16 * Real.pi * dirAN N σ := by
    let cP (n : ℕ) : ℂ := ((bCoeff n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)
    have hP_eq : ∀ t : ℝ, dirP N ((σ : ℂ) + (t : ℂ) * Complex.I) = ∑ n ∈ Finset.Icc 1 N, cP n * dirWave n t := fun t => by
      dsimp [dirP, cP, dirWave]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [show -((σ : ℂ) + (t : ℂ) * Complex.I) = (-(σ : ℂ)) + (-(t : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ (by exact_mod_cast hn0.ne'), ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn0.le]
      push_cast; ring
    dsimp only [fB]
    simp_rw [hP_eq]
    have hw := zeta_hard_window T hT1 (Finset.Icc 1 N) cP
      (fun n hn => ⟨(Finset.mem_Icc.mp hn).1, (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ N).trans hN_le_T⟩)
    have hsum_c : ∑ n ∈ Finset.Icc 1 N, ‖cP n‖ ^ 2 = dirAN N σ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      dsimp [cP]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn0.le]
      congr 2; push_cast; ring
    rw [hsum_c] at hw
    rw [div_le_iff₀ hT0]
    exact hw.trans_eq (by ring)
  have hmom_nn : 0 ≤ (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T :=
    div_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hT0.le
  have h1 := hCS.trans (mul_le_mul_of_nonneg_left hP_l2 hmom_nn)
  have hAN_pos : 0 < dirAN N σ := by linarith
  have h2 : ((1 / 2000 : ℝ) * dirAN N σ) ^ 2 = (1 / (64000000 * Real.pi)) * dirAN N σ * (16 * Real.pi * dirAN N σ) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

lemma zeta_lower_bound (rh : RiemannHypothesis) {c : ℝ} (hc : 0 < c) :
    ∃ c1 T0 : ℝ, 0 < c1 ∧ 10 ≤ T0 ∧
      ∀ T η : ℝ, T0 ≤ T → c / Real.log T ≤ η → η ≤ 1 / 4 →
        c1 * η ^ (-(1 / 4 : ℝ)) ≤
          (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T := by
  obtain ⟨Dcap, hDcap_e100, hYcap⟩ := zeta_pointwise_log_inv_le rh hc
  let δc : ℝ := min 1 (c / 80)
  have hδc_pos : 0 < δc := lt_min zero_lt_one (by positivity)
  have hδc_le1 : δc ≤ 1 := min_le_left ..
  let T0 : ℝ := max (Real.exp Dcap) (max (Real.exp (80 / c + 200)) (10 ^ 10 : ℝ))
  let c1 : ℝ := (1 / (64000000 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-3) * δc ^ (1 / 4 : ℝ))
  refine ⟨c1, T0, by positivity, le_trans (by norm_num) ((le_max_right ..).trans (le_max_right ..)), ?_⟩
  intro T η hT_T0 hη_lo hη_hi
  have hT_expD : Real.exp Dcap ≤ T := (le_max_left ..).trans hT_T0
  have hT_expC : Real.exp (80 / c + 200) ≤ T := (le_max_left ..).trans ((le_max_right ..).trans hT_T0)
  have hT_10 : (10 ^ 10 : ℝ) ≤ T := (le_max_right ..).trans ((le_max_right ..).trans hT_T0)
  have hT10 : 10 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hD_Dcap : Dcap ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos Dcap) hT_expD; rwa [Real.log_exp] at this
  have hD_pos : 0 < Real.log T := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 100) hDcap_e100) hD_Dcap
  have hD_C : 80 / c + 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT_expC; rwa [Real.log_exp] at this
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  set σ : ℝ := 1 / 2 + η
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_le : σ ≤ 3 / 4 := by dsimp [σ]; linarith
  set N : ℕ := ⌊T ^ (1 / 10 : ℝ)⌋₊
  have hT10_ge : (10 : ℝ) ≤ T ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10 ^ 10) hT_10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hN_ge10 : 10 ≤ N := Nat.le_floor hT10_ge
  have hN1 : 1 ≤ N := by omega
  have hN_le_T10 : (N : ℝ) ≤ T ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hN_le_T : (N : ℝ) ≤ T := by
    refine hN_le_T10.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have hAN_ge1 : 1 ≤ dirAN N σ := by
    have h1 : (1 : ℝ) = (bCoeff 1) ^ 2 * ((1 : ℕ) : ℝ) ^ (-(2 * σ)) := by simp [bCoeff_one]
    rw [h1]
    exact Finset.single_le_sum (f := fun n => (bCoeff n) ^ 2 * (n : ℝ) ^ (-(2 * σ)))
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)
  have hF_bound : ∀ v ∈ Icc σ 2, ∀ t ∈ Icc T (2 * T), ‖Fbranch T ((v : ℂ) + (t : ℂ) * Complex.I)‖ ≤ T := by
    intro v hv t ht
    by_cases hv32 : v ≤ 3 / 2
    · have hv_lo : 1 / 2 + η ≤ v := hv.1
      have hu_lo : c / Real.log T ≤ v - 1 / 2 := hη_lo.trans (by linarith)
      have hu_hi : v - 1 / 2 ≤ 1 := by linarith
      have hcap := hYcap T (v - 1 / 2) t hT10 hD_Dcap hu_lo hu_hi ht
      have hline : lineS (v - 1 / 2) t = (v : ℂ) + (t : ℂ) * Complex.I := by
        unfold lineS; push_cast; ring
      rw [hline] at hcap
      have hsq := congrArg norm (Fbranch_sq_mul_zeta rh hT0 (s := (v : ℂ) + (t : ℂ) * Complex.I) ⟨by simp; linarith [hv.1], by simp; linarith [ht.1]⟩)
      rw [norm_mul, norm_pow, norm_one] at hsq
      have hzp : 0 < ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (zeta_ne_zero_of_rh rh (by simp; linarith [hv.1]))
      have hinv : ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ T ^ 2 := by
        have hexp := Real.exp_le_exp.mpr hcap
        rw [Real.exp_neg, Real.exp_log hzp, show 2 * Real.log T = ((2 : ℕ) : ℝ) * Real.log T by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)] at hexp
        exact hexp
      have hFsq : ‖Fbranch T ((v : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ T ^ 2 := by
        have heq : ‖Fbranch T ((v : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = ‖riemannZeta ((v : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
          eq_inv_of_mul_eq_one_left hsq
        rwa [heq]
      nlinarith [norm_nonneg (Fbranch T ((v : ℂ) + (t : ℂ) * Complex.I)), hT0]
    · have hvgt : 3 / 2 ≤ v := by linarith
      rw [Fbranch_eq_Fser rh hT0 (by simp; linarith) (by simp; linarith [ht.1])]
      exact (norm_Fser_le_three (by simp; exact hvgt)).trans (by linarith)
  have hshift := zeta_lower_contour_shift (N := N) rh hT10 hσ_gt hσ_le hF_bound
  have hIright_re := zeta_lower_Iright_re (N := N) rh hT_10 hσ_gt hσ_le hN1
  have hIleft_lb : (1 / 2000 : ℝ) * dirAN N σ ≤
      ‖(∫ t in Icc T (2 * T),
          Fbranch T ((σ : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((σ : ℂ) + (t : ℂ) * Complex.I) *
            winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)) / (T : ℂ)‖ := by
    have hN3_le : (N : ℝ) ^ 3 ≤ T ^ (3 / 10 : ℝ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_T10 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    have hT710 : (10 ^ 7 : ℝ) ≤ T ^ (7 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10 ^ 10) hT_10 (by norm_num : (0 : ℝ) ≤ 7 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; linarith
    have herr_off : 400 * (N : ℝ) ^ 3 / T ≤ 1 / 4000 := by
      have hdiv : (N : ℝ) ^ 3 / T ≤ T ^ (-(7 / 10 : ℝ)) := by
        calc (N : ℝ) ^ 3 / T ≤ T ^ (3 / 10 : ℝ) / T ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hN3_le hT0.le
          _ = T ^ (3 / 10 - 1 : ℝ) := (Real.rpow_sub hT0 _ _).symm
          _ = T ^ (-(7 / 10 : ℝ)) := by norm_num
      have hinv : T ^ (-(7 / 10 : ℝ)) ≤ (10 ^ 7 : ℝ)⁻¹ := by
        rw [Real.rpow_neg hT0.le]; exact inv_anti₀ (by norm_num) hT710
      have : 400 * (N : ℝ) ^ 3 / T = 400 * ((N : ℝ) ^ 3 / T) := by ring
      rw [this]; nlinarith [hdiv, hinv]
    have herr_hor : 4 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 / T ≤ 1 / 4000 := by
      have hN2 : (N : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_T 2
      have h2 : 4 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 / T ≤ 1024 / T ^ 2 := by
        have hrew : 4 * T * (N : ℝ) ^ 2 * (4 / T) ^ 4 / T = 1024 * (N : ℝ) ^ 2 / T ^ 4 := by
          field_simp [hT0.ne']; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        have : T ^ 4 = T ^ 2 * T ^ 2 := by ring
        nlinarith [hN2, sq_pos_of_pos hT0]
      have h3 : 1024 / T ^ 2 ≤ 1 / 4000 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hT0) (by norm_num)]
        nlinarith [hT_10]
      exact h2.trans h3
    set Ileft : ℂ := ∫ t in Icc T (2 * T),
      Fbranch T ((σ : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        winW σ T ((σ : ℂ) + (t : ℂ) * Complex.I)
    set Iright : ℂ := ∫ t in Icc T (2 * T),
      Fbranch T ((2 : ℂ) + (t : ℂ) * Complex.I) * dirPstar N σ ((2 : ℂ) + (t : ℂ) * Complex.I) *
        winW σ T ((2 : ℂ) + (t : ℂ) * Complex.I)
    have hdiff_div : ‖Ileft / (T : ℂ) - Iright / (T : ℂ)‖ ≤ 1 / 4000 := by
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      exact (div_le_div_of_nonneg_right hshift hT0.le).trans herr_hor
    have habs := (Complex.abs_re_le_norm _).trans hdiff_div
    rw [Complex.sub_re] at habs
    have hre_left : (1 / 2000 : ℝ) * dirAN N σ ≤ (Ileft / (T : ℂ)).re := by
      linarith [(abs_le.mp habs).1, hIright_re, herr_off, hAN_ge1]
    exact hre_left.trans (Complex.re_le_norm _)
  have hmom_AN := zeta_lower_cauchy_schwarz rh hT1 hη0 hN1 hN_le_T hIleft_lb
  set u : ℝ := min ((1 / 4 : ℝ) * Real.log (N : ℝ)) (1 / η)
  have hlogN_ge : (1 / 20 : ℝ) * Real.log T ≤ Real.log (N : ℝ) := by
    have hN_gt : T ^ (1 / 10 : ℝ) / 2 ≤ (N : ℝ) := by
      have := Nat.sub_one_lt_floor (T ^ (1 / 10 : ℝ)); linarith [hT10_ge]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (1 / 20 : ℝ) * Real.log T ≤ (1 / 10 : ℝ) * Real.log T - 1 := by linarith [hD_C, show (0 : ℝ) < 80 / c by positivity]
      _ ≤ Real.log (T ^ (1 / 10 : ℝ)) - Real.log 2 := by rw [Real.log_rpow hT0]; linarith
      _ = Real.log (T ^ (1 / 10 : ℝ) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_gt
  have hu_ge_δη : δc / η ≤ u := by
    refine le_min ?_ (div_le_div_of_nonneg_right hδc_le1 hη0.le)
    have h1 : (c / 80) / η ≤ (1 / 4 : ℝ) * ((1 / 20 : ℝ) * Real.log T) := by
      rw [div_le_iff₀ hη0]
      have h2 := mul_le_mul_of_nonneg_left hη_lo hD_pos.le
      rw [mul_div_cancel₀ _ hD_pos.ne'] at h2
      linarith
    exact (div_le_div_of_nonneg_right (min_le_right ..) hη0.le).trans (h1.trans (by linarith))
  have hu2 : 2 ≤ u := by
    refine le_min ?_ ?_
    · have : (1 / 4 : ℝ) * ((1 / 20 : ℝ) * Real.log T) ≥ 2 := by linarith [hD_C, show (0 : ℝ) < 80 / c by positivity]
      linarith
    · rw [le_div_iff₀ hη0]; linarith
  have hAN_lb := A_N_lower_bound hN1 hη0 hu2 (min_le_left ..) (min_le_right ..)
  have hAN_eq : ∑ n ∈ Finset.Icc 1 N, (bCoeff n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) = dirAN N σ := by
    dsimp [dirAN, σ]; refine Finset.sum_congr rfl fun n _ => by ring_nf
  rw [hAN_eq] at hAN_lb
  have hu_rpow : δc ^ (1 / 4 : ℝ) * η ^ (-(1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hu_ge_δη (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine le_trans ?_ h1
    rw [Real.div_rpow hδc_pos.le hη0.le, Real.rpow_neg hη0.le, ← div_eq_mul_inv]
  calc c1 * η ^ (-(1 / 4 : ℝ))
      = (1 / (64000000 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-3) * (δc ^ (1 / 4 : ℝ) * η ^ (-(1 / 4 : ℝ)))) := by
        dsimp [c1]; ring
    _ ≤ (1 / (64000000 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-3) * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_rpow (by positivity)) (by positivity)
    _ ≤ (1 / (64000000 * Real.pi)) * dirAN N σ := mul_le_mul_of_nonneg_left hAN_lb (by positivity)
    _ ≤ (∫ t in Icc T (2 * T), ‖riemannZeta (lineS η t)‖ ^ (-(1 : ℝ))) / T := hmom_AN

end CriticalEndpointZeta

theorem Conjectures.NegMoments.CriticalEndpointZetaMoment : (open MeasureTheory in RiemannHypothesis → ∀ c : ℝ, 0 < c → ∃ c1 c2 T0 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 10 ≤ T0 ∧ ∀ T η : ℝ, T0 ≤ T → c / Real.log T ≤ η → η ≤ 1 / 4 → c1 * η ^ (-(1 / 4 : ℝ)) ≤ (∫ t in Set.Icc T (2 * T), ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ∧ (∫ t in Set.Icc T (2 * T), ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ≤ c2 * η ^ (-(1 / 4 : ℝ))) := by
  intro rh c hc
  obtain ⟨c1, T0_lo, hc1, hT0_lo, hlo⟩ := CriticalEndpointZeta.zeta_lower_bound rh hc
  obtain ⟨c2, T0_hi, hc2, hT0_hi, hhi⟩ := CriticalEndpointZeta.zeta_upper_bound rh hc
  refine ⟨c1, c2, max T0_lo T0_hi, hc1, hc2, hT0_lo.trans (le_max_left ..), fun T η hT hη_lo hη_hi => ?_⟩
  exact ⟨hlo T η ((le_max_left ..).trans hT) hη_lo hη_hi, hhi T η ((le_max_right ..).trans hT) hη_lo hη_hi⟩
