import Mathlib
import Conjectures.NegMoments.BeurlingSelbergMajorant
import Conjectures.NegMoments.PrimitiveCharGramIdentity
import Conjectures.NegMoments.FejerFourierHybridIdentity
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import Conjectures.NegMoments.ShortWindowStoppingAlgebra
import Conjectures.NegMoments.SingleModulusHybridMoment
import Conjectures.NegMoments.ZetaSingleLineMoment
import Conjectures.NegMoments.ApAllModuliGrhClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: nap.
# Supercritical, Conductor-1, Reflected, and Coarse Single-Modulus Negative Moments

Extends `Conjectures.NegMoments.SingleModulusHybridMoment` to cover all Theorem 1.2(2) / Theorem 1.7
single-modulus engines:
1. **Supercritical regime `θ < r`** (unrestricted `0 < θ ≤ 1`, `θ < r`, including `r > 1`) on
   `K_{r,θ} D^{-θ/r} / log D ≤ η ≤ 1/4` via the `1 < ρ` branch of `ShortWindowStoppingAlgebra`.
2. **Conductor-1 (`q = 1`, RH only)** short windows `1 ≤ b ≤ T`, `θ log T ≤ log b`, in BOTH
   subcritical (`0 < r ≤ θ`) and supercritical (`θ < r`) regimes.
3. **Reflected negative-axis intervals** `[-(T + b), -T]` via complex conjugation and `χ ↦ χ⁻¹`.
4. **Coarse single-line exponential bounds** (`eq:all-coarse` / `lem:singleline`) for arbitrary
   single modulus `q ≥ 1` with `φ*(q) > 0` on both dyadic blocks `±[B, 2B]` (`B ≥ 10`) and the
   low range `[-20, 20]`, plus arbitrary `r > 0` under RH at `q = 1`.
-/

namespace SupercriticalSingleModulus

open MeasureTheory Set Filter Complex Real Finset SingleModulusHybrid
open scoped BigOperators Topology Pointwise

/-! ### Section 1: Reflection identity and conductor-1 (RH-only) basics -/

lemma primSet_one_eq : primSet 1 = {(1 : DirichletCharacter ℂ 1)} := by
  have hcard_r : ((primSet 1).card : ℝ) = 1 := by
    have heq : primSet 1 = ApAllModuli.primSet 1 := rfl
    rw [heq, ApAllModuli.primSet_card_eq_primCount le_rfl]
    unfold ApAllModuli.primCount
    norm_num
  have hcard : (primSet 1).card = 1 := by exact_mod_cast hcard_r
  obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp hcard
  have hχ1 : χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1]
    simp
  rw [hχ, hχ1]

lemma primSet_one_card : (primSet 1).card = 1 := by
  rw [primSet_one_eq, Finset.card_singleton]

lemma LFunction_modOne_lineS_ne_zero (hRH : RiemannHypothesis) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (t : ℝ) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t) ≠ 0 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  intro hz
  have htriv : ¬ ∃ n : ℕ, lineS η t = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, he⟩
    have := congrArg Complex.re he
    simp [lineS] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : lineS η t ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [lineS] at this; linarith
  have hre := hRH (lineS η t) hz htriv hne1
  simp [lineS] at hre
  linarith

lemma YVal_eq_neg_log_add_of_nz {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη0 : 0 < η) (t : ℝ)
    (hNZ : DirichletCharacter.LFunction χ (lineS η t) ≠ 0) :
    YVal flag χ η t =
      -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ +
        if flag then Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ else 0 := by
  have h1 := norm_ne_zero_iff.mpr hNZ
  have h2 := norm_ne_zero_iff.mpr (LFunction_two_lineS_ne_zero χ hη0 t)
  cases flag
  · simp only [YVal, Bool.false_eq_true, ite_false, add_zero, norm_inv, Real.log_inv]
  · simp only [YVal, ite_true, norm_div, Real.log_div h2 h1]; ring

lemma exp_r_YVal_eq_Fg_of_nz {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q)
    {r η : ℝ} (hη0 : 0 < η) (t : ℝ)
    (hNZ : DirichletCharacter.LFunction χ (lineS η t) ≠ 0) :
    Real.exp (r * YVal flag χ η t) = ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r := by
  have h1 := norm_pos_iff.mpr hNZ
  have h2 := norm_pos_iff.mpr (LFunction_two_lineS_ne_zero χ hη0 t)
  cases flag
  · simp only [YVal, ApAllModuli.Fg, Bool.false_eq_true, ite_false]
    rw [Real.rpow_def_of_pos (by rw [norm_inv]; exact inv_pos.mpr h1), mul_comm]
  · simp only [YVal, ApAllModuli.Fg, ite_true]
    rw [Real.rpow_def_of_pos (by rw [norm_div]; exact div_pos h2 h1), mul_comm]

lemma continuous_YVal_of_nz {q : ℕ} [NeZero q] (flag : Bool) (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hNZ : ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0) :
    Continuous (fun t : ℝ => YVal flag χ η t) := by
  have hline : Continuous (fun t : ℝ => lineS η t) := by unfold lineS; fun_prop
  have hne1 : ∀ t : ℝ, lineS η t ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp [lineS] at this; linarith
  have hL1 : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ (lineS η t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (DirichletCharacter.differentiableAt_LFunction χ (lineS η t) (Or.inl (hne1 t))).continuousAt.comp
        hline.continuousAt
  have hne2 : ∀ t : ℝ, 2 * lineS η t ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp [lineS] at this; linarith
  have hL2 : Continuous (fun t : ℝ => DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (g := DirichletCharacter.LFunction (χ ^ 2)) (f := fun u : ℝ => 2 * lineS η u)
        (DirichletCharacter.differentiableAt_LFunction (χ ^ 2) (2 * lineS η t) (Or.inl (hne2 t))).continuousAt
        (continuous_const.mul hline).continuousAt
  have hL2_ne := LFunction_two_lineS_ne_zero χ hη0
  cases flag
  · simp only [YVal, Bool.false_eq_true, ite_false]
    exact (hL1.inv₀ hNZ).norm.log fun t => norm_ne_zero_iff.mpr (inv_ne_zero (hNZ t))
  · simp only [YVal, ite_true]
    exact (hL2.div hL1 hNZ).norm.log fun t => norm_ne_zero_iff.mpr (div_ne_zero (hL2_ne t) (hNZ t))

lemma continuous_RVal_of_nz {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ} (hD : 10 ≤ D)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (i : ℕ) (χ : DirichletCharacter ℂ q)
    (hNZ : ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0) :
    Continuous (fun t : ℝ => RVal flag D η i χ t) :=
  (continuous_YVal_of_nz flag χ hη0 hη1 hNZ).sub
    (Complex.continuous_re.comp (continuous_SVal hD η (if flag then 1 else -1) i χ))

/-- Exact reflection identity: the normalized average of `|F_g(1/2 + η + it, χ)|^r` on
    `[-(T + b), -T]` equals the average on `[T, T + b]` for every `q ≥ 1`. -/
lemma single_modulus_reflected_eq (flag : Bool) (q : ℕ) [NeZero q] (T b η r : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (1 / (b * ((primSet q).card : ℝ))) *
      (∑ χ ∈ primSet q, ∫ t in Set.Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) =
      (1 / (b * ((primSet q).card : ℝ))) *
        (∑ χ ∈ primSet q, ∫ t in Set.Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) := by
  congr 1
  have hI : Set.Icc (-(T + b)) (-T) = -(Set.Icc T (T + b)) := by
    ext t
    simp only [Set.mem_Icc, Set.mem_neg]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hterm : ∀ χ ∈ primSet q,
      (∫ t in Set.Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) =
        ∫ t in Set.Icc T (T + b), ‖ApAllModuli.Fg flag χ⁻¹ (lineS η t)‖ ^ r := by
    intro χ _
    rw [hI, ← integral_indicator measurableSet_Icc.neg, ← integral_neg_eq_self,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Set.Icc T (T + b)
    · rw [Set.indicator_of_mem (Set.neg_mem_neg.mpr ht), Set.indicator_of_mem ht]
      have hne1 : lineS η t ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [lineS] at this; linarith
      have hneg := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t) (by linarith) (Or.inr hne1)
      have hrew : ((1 / 2 + η : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = lineS η (-t) := rfl
      have hrew2 : ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I = lineS η t := rfl
      rw [hrew, hrew2] at hneg
      rw [hneg]
    · have ht' : -t ∉ -(Set.Icc T (T + b)) := fun h => ht (Set.neg_mem_neg.mp h)
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  rw [Finset.sum_congr rfl hterm]
  exact CoarseBounds.primSet_inv_sum_eq q
    (fun χ => ∫ t in Set.Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r)

lemma zeta_reflected_eq (flag : Bool) (T b η r : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (1 / b) * ∫ t in Set.Icc (-(T + b)) (-T),
        ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r =
      (1 / b) * ∫ t in Set.Icc T (T + b),
        ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r := by
  have h := single_modulus_reflected_eq flag 1 T b η r hη0 hη1
  rw [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton,
    Finset.sum_singleton] at h
  exact h

/-! ### Section 2: Unrestricted-`r` short-prime polynomial `PPolyR` -/

noncomputable def degLayerR (r D : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (10 * max 1 r * LLayer D j)

noncomputable def PPolyR (r D η ε : ℝ) (i : ℕ) : ℕ →₀ ℂ :=
  dirProdList ((List.range (i + 1)).map (fun j => taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)))

private lemma dirSmooth_lin_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) :
    DirSmooth (∑ p ∈ Q, Finsupp.single p (d p)) Q := by
  refine dirSmooth_finset_sum Q _ fun p hp => ?_
  intro n hn
  have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
  subst n
  refine ⟨(hQ p hp).one_le, fun q hq => ?_⟩
  have hqp : q = p := by
    have h1 := (Nat.mem_primeFactors.mp hq).1
    have h2 := (Nat.mem_primeFactors.mp hq).2.1
    exact ((Nat.prime_dvd_prime_iff_eq h1 (hQ p hp)).mp h2)
  exact hqp ▸ hp

lemma PPolyR_smooth {r D η ε : ℝ} (hD : 10 ≤ D) (i : ℕ) :
    DirSmooth (PPolyR r D η ε i) (PLayer D i) := by
  have hP_prime : ∀ p ∈ PLayer D i, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  refine dirProdList_smooth _ fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  refine dirSmooth_finset_sum _ _ fun m _ => dirSmooth_smul _ (dirSmooth_pow ?_ m)
  exact layerBPoly_smooth hP_prime (QLayer_subset_PLayer hD hji) η ε

lemma PPolyR_suppBound {r D η ε : ℝ} (hD : 10 ≤ D) {i : ℕ} (hLi : 10 ≤ LLayer D i) :
    DirSuppBound (PPolyR r D η ε i) (Real.exp (26 * max 1 r * D / (LLayer D i) ^ 3)) := by
  set M : ℝ := max 1 r
  have hM1 : 1 ≤ M := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hfac : ∀ j ∈ List.range (i + 1),
      DirSuppBound (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j))
        (Real.exp (22 * M * D / (LLayer D j) ^ 3)) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have hLj : 10 ≤ LLayer D j := hLi.trans (LLayer_antitone hD0 hji)
    have hLj0 : 0 < LLayer D j := by linarith
    have hB_bound : DirSuppBound (BPoly D η ε j) ((zLayer D j) ^ 2) := by
      refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp => dirSuppBound_add ?_ ?_
      · intro n hn
        have heq : n = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
        rw [heq]
        have hp_mem := QLayer_subset_PLayer hD le_rfl hp
        have hpp := (Finset.mem_filter.mp hp_mem).2
        have hpz : (p : ℝ) ≤ zLayer D j :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        have hz1 : 1 ≤ zLayer D j := zLayer_ge_one hD0 j
        exact ⟨hpp.one_le, hpz.trans (by nlinarith)⟩
      · intro n hn
        have heq : n = p ^ 2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
        rw [heq]
        have hp_mem := QLayer_subset_PLayer hD le_rfl hp
        have hpp := (Finset.mem_filter.mp hp_mem).2
        have hpz : (p : ℝ) ≤ zLayer D j :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        exact ⟨Nat.one_le_pow 2 p hpp.one_le, by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg p) hpz 2⟩
    have hz1 : 1 ≤ (zLayer D j) ^ 2 := one_le_pow₀ (zLayer_ge_one hD0 j)
    refine dirSuppBound_finset_sum (Finset.range (degLayerR r D j + 1)) _ fun m hm =>
      dirSuppBound_smul _ fun n hn => ?_
    have ⟨hn1, hnM⟩ := dirSuppBound_pow hz1 hB_bound m n hn
    refine ⟨hn1, hnM.trans ?_⟩
    have hm_le : m ≤ degLayerR r D j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hdeg_le : (degLayerR r D j : ℝ) ≤ 11 * M * LLayer D j := by
      have hceil : (degLayerR r D j : ℝ) < 10 * M * LLayer D j + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith
    refine (pow_le_pow_right₀ hz1 hm_le).trans ?_
    unfold zLayer; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hdeg_le (show 0 ≤ 2 * (D / (LLayer D j) ^ 4) by positivity)
    refine h1.trans_eq ?_; field_simp [hLj0.ne']; ring
  have hprod := dirProdList_suppBound
    ((List.range (i + 1)).map (fun j => taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)))
    ((List.range (i + 1)).map (fun j => Real.exp (22 * M * D / (LLayer D j) ^ 3)))
    (by rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact hfac)
  intro n hn
  have ⟨hn1, hnM⟩ := hprod n hn
  refine ⟨hn1, hnM.trans ?_⟩
  have hlist_exp : ((List.range (i + 1)).map (fun j => Real.exp (22 * M * D / (LLayer D j) ^ 3))).prod =
      Real.exp (∑ j ∈ Finset.range (i + 1), (22 * M * D / (LLayer D j) ^ 3)) := by
    have haux : ∀ m : ℕ, ((List.range m).map (fun j => Real.exp (22 * M * D / (LLayer D j) ^ 3))).prod =
        Real.exp (∑ j ∈ Finset.range m, (22 * M * D / (LLayer D j) ^ 3)) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, Finset.sum_range_succ, Real.exp_add]
    exact haux (i + 1)
  rw [hlist_exp]; apply Real.exp_le_exp.mpr
  have hsum_eq : ∑ j ∈ Finset.range (i + 1), (22 * M * D / (LLayer D j) ^ 3) =
      (22 * M * D / (LLayer D i) ^ 3) * ∑ j ∈ Finset.range (i + 1), ((1 / 8 : ℝ) ^ (i - j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [LLayer_ratio hD0 hji, mul_pow, show ((2 : ℝ) ^ (i - j)) ^ 3 = (8 : ℝ) ^ (i - j) by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_div_pow]; ring
  rw [hsum_eq]
  have hgeo : ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) ≤ 8 / 7 := by
    rw [show ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) =
      ∑ m ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ m by
        simpa using Finset.sum_range_reflect (fun m => (1 / 8 : ℝ) ^ m) (i + 1)]
    have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).sum_le_tsum (Finset.range (i + 1)) (fun _ _ => by positivity)
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), show (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 by norm_num] at H
  have h1 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 22 * M * D / (LLayer D i) ^ 3)
  have hnn : 0 ≤ M * D / (LLayer D i) ^ 3 := by positivity
  linarith [show 22 * M * D / (LLayer D i) ^ 3 * (8 / 7) = (176 / 7 : ℝ) * (M * D / (LLayer D i) ^ 3) by ring,
    show 26 * M * D / (LLayer D i) ^ 3 = 26 * (M * D / (LLayer D i) ^ 3) by ring]

lemma PPolyR_l2_le {r D η ε C1H C2H : ℝ} (hD : 10 ≤ D) (hr0 : 0 < r) (hη : 0 < η) (hη1 : η ≤ 1 / 4)
    (hε : |ε| ≤ 1) (_hC1H : 0 < C1H) (hC2H : 0 < C2H) (i : ℕ)
    (hHTH : ∀ z : ℝ, 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θ : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        ((((r / 2) * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          (((r / 2) * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))
      let Mz : ℝ := ∫ θ in torusBox P, ‖E θ‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ ((r / 2) ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θ : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ))
        (∫ θ in torusBox P, ‖E θ * (U θ) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    let Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
    (∑ n ∈ (PPolyR r D η ε i).support, ‖PPolyR r D η ε i n‖ ^ 2 ≤ Mbound) ∧
    (∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
      let Upoly : ℕ →₀ ℂ := ∑ p ∈ PLayer D i, Finsupp.single p (d p)
      ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow Upoly m)).support,
        ‖dirMul (PPolyR r D η ε i) (dirPow Upoly m) n‖ ^ 2 ≤
        Mbound * (C2H * ((m : ℝ) * (∑ p ∈ PLayer D i, ‖d p‖ ^ 2) +
          (∑ p ∈ PLayer D i, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) := by
  intro Mbound
  set k : ℝ := r / 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hη_ge1 : (1 : ℝ) ≤ η ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hη.le, one_le_inv₀ (Real.rpow_pos_of_pos hη _)]
    exact Real.rpow_le_one hη.le (by linarith) (sq_nonneg k)
  by_cases hz2 : 2 ≤ zLayer D i
  · obtain ⟨hMz_le, hU_le⟩ := hHTH (zLayer D i) hz2
    have hmin_pos : 0 ≤ min η⁻¹ (1 + Real.log (zLayer D i)) :=
      le_min (inv_nonneg.mpr hη.le) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ zLayer D i)])
    have hmin_le : (min η⁻¹ (1 + Real.log (zLayer D i))) ^ (k ^ 2) ≤ η ^ (-(k ^ 2)) :=
      (Real.rpow_le_rpow hmin_pos (min_le_left ..) (sq_nonneg k)).trans_eq
        (by rw [Real.rpow_neg hη.le, Real.inv_rpow hη.le])
    have hMz_bound : (∫ θ in torusBox (PLayer D i), ‖∏ p : PLayer D i, Complex.exp
        (((k * primeAmp η p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          ((k * (primeAmp η p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))‖ ^ 2) ≤
        Mbound :=
      hMz_le.trans (mul_le_mul (le_max_right 1 C1H) hmin_le (Real.rpow_nonneg hmin_pos _) (by positivity))
    let Qs := (List.range (i + 1)).map (QLayer D)
    let ns := (List.range (i + 1)).map (degLayerR r D)
    have hzip_eq : (Qs.zip ns).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)) =
        (List.range (i + 1)).map (fun j => taylorDir k (degLayerR r D j) (BPoly D η ε j)) := by
      dsimp [Qs, ns, BPoly]
      have haux : ∀ l : List ℕ,
          ((l.map (QLayer D)).zip (l.map (degLayerR r D))).map (fun x => taylorDir k x.2 (layerBPoly η ε x.1)) =
          l.map (fun j => taylorDir k (degLayerR r D j) (layerBPoly η ε (QLayer D j))) := fun l => by
        induction l with
        | nil => simp
        | cons j l ih => simp [ih]
      exact haux (List.range (i + 1))
    constructor
    · have hbr := (tilted_l2_bridge hk hη hη1 hz2 hε Qs ns (by simp [Qs, ns])
        (fun Q hQ => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ; exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp (List.mem_range.mp hj)))
        (QLayer_pairwise_disjoint hD i) (QLayer_cover_PLayer hD i) (fun _ => 0) 1).1
      dsimp only at hbr; rw [hzip_eq] at hbr
      exact hbr.trans hMz_bound
    · intro d m hm Upoly
      have hbr := (tilted_l2_bridge hk hη hη1 hz2 hε Qs ns (by simp [Qs, ns])
        (fun Q hQ => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ; exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp (List.mem_range.mp hj)))
        (QLayer_pairwise_disjoint hD i) (QLayer_cover_PLayer hD i) d m).2
      dsimp only at hbr; rw [hzip_eq] at hbr
      have hU := hU_le (fun p => ((‖d p‖ : ℝ) : ℂ)) m hm
      dsimp only at hU
      have hnorm_d : ∀ p : ℕ, ‖((‖d p‖ : ℝ) : ℂ)‖ = ‖d p‖ := fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      simp_rw [hnorm_d] at hU
      refine (hbr.trans hU).trans (mul_le_mul_of_nonneg_right hMz_bound (pow_nonneg ?_ m))
      exact mul_nonneg hC2H.le (add_nonneg (mul_nonneg (Nat.cast_nonneg m)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
  · have hfl : ⌊zLayer D i⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos _).le).mpr (lt_of_not_ge hz2)
    have hP_empty : PLayer D i = ∅ := by unfold PLayer; rw [Finset.Icc_eq_empty (by omega)]; simp
    have hQ_empty : ∀ j ≤ i, QLayer D j = ∅ := fun j hji =>
      Finset.subset_empty.mp (hP_empty ▸ QLayer_subset_PLayer hD hji)
    have hP_one : PPolyR r D η ε i = Finsupp.single 1 1 := by
      unfold PPolyR
      have haux : ∀ l : List ℕ, (∀ j ∈ l, QLayer D j = ∅) →
          dirProdList (l.map (fun j => taylorDir k (degLayerR r D j) (BPoly D η ε j))) = Finsupp.single 1 1 := by
        intro l hl
        induction l with
        | nil => simp [dirProdList]
        | cons j l ih =>
          rw [List.map_cons, dirProdList, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
          have hB0 : BPoly D η ε j = 0 := by simp [BPoly, layerBPoly, hl j (List.mem_cons_self ..)]
          have ht1 : taylorDir k (degLayerR r D j) 0 = Finsupp.single 1 1 := by
            unfold taylorDir; rw [Finset.sum_eq_single 0]
            · simp [dirPow]
            · intro m _ hm0; cases m with | zero => exact absurd rfl hm0 | succ m => simp [dirPow, dirMul]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
          rw [hB0, ht1]
          ext n; unfold dirMul; simp only [Finsupp.sum_single_index, zero_mul, Finsupp.single_zero, one_mul]
      exact haux (List.range (i + 1)) fun j hj => hQ_empty j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
    constructor
    · rw [hP_one]; simpa using one_le_mul_of_one_le_of_one_le (le_max_left 1 C1H) hη_ge1
    · intro d m hm Upoly
      have hU0 : Upoly = 0 := by simp [Upoly, hP_empty]
      have hpow0 : dirPow Upoly m = 0 := by cases m with | zero => omega | succ m => simp [dirPow, hU0, dirMul]
      have hmul0 : dirMul (PPolyR r D η ε i) (dirPow Upoly m) = 0 := by simp [hpow0, dirMul]
      rw [hmul0]; simp [hP_empty, zero_pow (by omega : m ≠ 0)]

lemma PPolyR_lower {q : ℕ} {r D η ε : ℝ} (hD : 10 ≤ D) (hr0 : 0 < r)
    {i : ℕ} (hLi : 10 ≤ LLayer D i) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hgood : ∀ j ≤ i, ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j) :
    Real.exp (r * (SVal D η ε i χ t).re) ≤
      Real.exp 1 * ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 := by
  set M : ℝ := max 1 r
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMr : r ≤ M := le_max_right _ _
  have hD0 : 0 < D := by linarith
  have hP_eval : dirEval q χ t (PPolyR r D η ε i) =
      ∏ j ∈ Finset.range (i + 1), dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)) := by
    unfold PPolyR
    rw [dirProdList_evalDir]
    · rw [List.map_map]
      have haux : ∀ m : ℕ, ((List.range m).map (fun j => dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)))).prod =
          ∏ j ∈ Finset.range m, dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, ih, Finset.prod_range_succ]
      exact haux (i + 1)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      have hsm : DirSmooth (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)) (PLayer D i) :=
        dirSmooth_finset_sum _ _ fun m _ => dirSmooth_smul _ (dirSmooth_pow
          (layerBPoly_smooth (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD hji) η ε) m)
      exact fun n hn => (hsm n hn).1
  have hfac_lb : ∀ j ∈ Finset.range (i + 1),
      Real.exp (-(2 * Real.exp (-(2 * LLayer D j)))) *
        Real.exp ((r / 2) * (dirEval q χ t (BPoly D η ε j)).re) ≤
      ‖dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j))‖ := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have hLj : 10 ≤ LLayer D j := hLi.trans (LLayer_antitone hD0 hji)
    have hMLj : 10 ≤ M * LLayer D j := by nlinarith
    have hB_pos : ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := fun n hn =>
      (layerBPoly_smooth (fun p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD hji) η ε n hn).1
    have ht_eval : dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j)) =
        ∑ m ∈ Finset.range (degLayerR r D j + 1),
          (((r / 2 : ℝ) : ℂ) * dirEval q χ t (BPoly D η ε j)) ^ m / (m.factorial : ℂ) := by
      unfold taylorDir; rw [dirEval_finset_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [dirEval_smul, dirEval_pow χ t hB_pos m, mul_pow]; push_cast; ring
    rw [ht_eval]
    have hw_le : ‖(((r / 2 : ℝ) : ℂ)) * dirEval q χ t (BPoly D η ε j)‖ ≤ (M * LLayer D j) / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith [hgood j hji, norm_nonneg (dirEval q χ t (BPoly D η ε j))]
    have hdeg_eq : degLayerR r D j = Nat.ceil (10 * (M * LLayer D j)) := by
      simp [degLayerR, M, mul_assoc]
    have htl := taylor_exp_lower hMLj hw_le (by
      have hceil := Nat.le_ceil (10 * (M * LLayer D j))
      simpa [hdeg_eq] using hceil)
    rw [show (((r / 2 : ℝ) : ℂ) * dirEval q χ t (BPoly D η ε j)).re =
      (r / 2) * (dirEval q χ t (BPoly D η ε j)).re by simp] at htl
    rw [hdeg_eq]
    refine le_trans ?_ htl
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    set x := Real.exp (-(2 * LLayer D j))
    have hx_ge : Real.exp (-(2 * (M * LLayer D j))) ≤ x :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hx_half : x ≤ 1 / 2 := by
      dsimp [x]; rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith [Real.add_one_le_exp (2 * LLayer D j)]
    have h1mx : 0 < 1 - x := by linarith
    have hexp2x : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
      rw [inv_le_iff_one_le_mul₀ h1mx]
      nlinarith [Real.add_one_le_exp (2 * x), Real.exp_pos (-(2 * LLayer D j)),
        mul_nonneg (Real.exp_pos (-(2 * LLayer D j))).le (show 0 ≤ 1 - 2 * x by linarith)]
    exact ((Real.exp_neg (2 * x)).symm ▸ inv_le_of_inv_le₀ h1mx hexp2x).trans (by linarith)
  have hprod_lb : Real.exp (-(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
      Real.exp ((r / 2) * (SVal D η ε i χ t).re) ≤ ‖dirEval q χ t (PPolyR r D η ε i)‖ := by
    rw [hP_eval, norm_prod]
    calc Real.exp (-(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
          Real.exp ((r / 2) * (SVal D η ε i χ t).re)
        = ∏ j ∈ Finset.range (i + 1),
            (Real.exp (-(2 * Real.exp (-(2 * LLayer D j)))) *
              Real.exp ((r / 2) * (dirEval q χ t (BPoly D η ε j)).re)) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
          congr 1
          · congr 1; rw [Finset.mul_sum, Finset.sum_neg_distrib]
          · congr 1; unfold SVal; rw [Complex.re_sum, Finset.mul_sum]
      _ ≤ ∏ j ∈ Finset.range (i + 1), ‖dirEval q χ t (taylorDir (r / 2) (degLayerR r D j) (BPoly D η ε j))‖ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac_lb
  have hsum_err : ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)) ≤ 1 / 4 := by
    calc ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j))
        ≤ ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h2pow : ((i - j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i - j) := by
            have : i - j + 1 ≤ 2 ^ (i - j) := by
              clear hji hj; induction (i - j) with
              | zero => norm_num
              | succ m ih =>
                have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                omega
            exact_mod_cast this
          have hLge : 10 * ((i - j + 1 : ℕ) : ℝ) ≤ LLayer D j := by
            rw [LLayer_ratio hD0 hji]; nlinarith
          have h18 : Real.exp (-20) ≤ (1 / 8 : ℝ) := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 20) (by norm_num)]
            norm_num; linarith [Real.add_one_le_exp (20 : ℝ)]
          calc Real.exp (-(2 * LLayer D j))
              ≤ Real.exp (-(20 * ((i - j + 1 : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (-20)) ^ (i - j + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 8 : ℝ) ^ (i - j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h18 _
      _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      _ ≤ (1 / 8 : ℝ) * (8 / 7) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [show ∑ j ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ (i - j) =
            ∑ m ∈ Finset.range (i + 1), (1 / 8 : ℝ) ^ m by
              simpa using Finset.sum_range_reflect (fun m => (1 / 8 : ℝ) ^ m) (i + 1)]
          have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
            (by norm_num : (1 / 8 : ℝ) < 1)).sum_le_tsum (Finset.range (i + 1)) (fun _ _ => by positivity)
          rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), show (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 by norm_num] at H
      _ ≤ 1 / 4 := by norm_num
  have hsq := pow_le_pow_left₀ (by positivity) hprod_lb 2
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
  have hfac_ge : Real.exp (-1) ≤ Real.exp ((2 : ℕ) * -(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 1).le
  have h1 : Real.exp (r * (SVal D η ε i χ t).re) ≤
      Real.exp 1 * (Real.exp ((2 : ℕ) * -(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
        Real.exp ((2 : ℕ) * ((r / 2) * (SVal D η ε i χ t).re))) := by
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have he2 : (2 : ℕ) * ((r / 2) * (SVal D η ε i χ t).re) = r * (SVal D η ε i χ t).re := by
      push_cast; ring
    rw [he2]
    calc Real.exp (r * (SVal D η ε i χ t).re)
        = (Real.exp 1 * Real.exp (-1)) * Real.exp (r * (SVal D η ε i χ t).re) := by rw [he1, one_mul]
      _ = Real.exp 1 * (Real.exp (-1) * Real.exp (r * (SVal D η ε i χ t).re)) := by ring
      _ ≤ Real.exp 1 * (Real.exp ((2 : ℕ) * -(2 * ∑ j ∈ Finset.range (i + 1), Real.exp (-(2 * LLayer D j)))) *
            Real.exp (r * (SVal D η ε i χ t).re)) := by
          gcongr
  exact h1.trans hmul

/-! ### Section 3: Conductor-1 (`q = 1`, RH-only) short-window MVT, GW, cap, and residual cover -/

private lemma window_ge_quarter {u : ℝ} (hu : |u| ≤ 1) :
    (1 / 4 : ℝ) ≤ if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2 := by
  by_cases h0 : u = 0
  · simp only [h0, ite_true]; norm_num
  · simp only [h0, ite_false]
    have hne : u / 4 ≠ 0 := div_ne_zero h0 (by norm_num)
    rw [← Real.sinc_of_ne_zero hne]
    have hb : |u / 4| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [Real.pi_gt_three]
    have hc := Real.cos_le_sinc hb
    have hh := Real.one_sub_sq_div_two_le_cos (x := u / 4)
    have hsq : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u, mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
    nlinarith [sq_nonneg (Real.sinc (u / 4) - 1 / 2)]

/-- Diagonal Fejér mean-value bound for `q = 1` on any short window `[T, T + b]` with `N ≤ b`. -/
lemma zeta_short_mean_value_le {T b N : ℝ} (hb : 1 ≤ b)
    (hDb : Real.exp 100 ≤ Real.log b) (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log b - (8 / 10 : ℝ) * Real.log b / Real.log (Real.log b))
    (F : ℕ →₀ ℂ) (hF : DirSuppBound F N) :
    hybridAvg 1 T b (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := by
  classical
  have hb0 : 0 < b := by linarith
  have hNb : N ≤ b := by
    have hlogb_gt1 : 1 < Real.log b := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)]) hDb
    have hsub_nn : 0 ≤ (8 / 10 : ℝ) * Real.log b / Real.log (Real.log b) :=
      div_nonneg (by positivity) (Real.log_pos hlogb_gt1).le
    have hexp := Real.exp_le_exp.mpr (show Real.log N ≤ Real.log b by linarith)
    rwa [Real.exp_log (by linarith), Real.exp_log hb0] at hexp
  let S := F.support
  have hS_prop : ∀ n ∈ S, 1 ≤ n ∧ Nat.Coprime n 1 := fun n hn => ⟨(hF n hn).1, Nat.coprime_one_right n⟩
  let tc : ℝ := T + b / 2
  have hfejer := Conjectures.NegMoments.FejerFourierHybridIdentity 1 b tc S F le_rfl (by linarith) hS_prop
  dsimp only at hfejer
  let W (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2
  let M (m n : ℕ) : ℝ := max 0 (1 - 2 * b * |Real.log ((n : ℝ) / (m : ℝ))|)
  let c (n : ℕ) : ℂ := F n * dirWave n tc
  have hG1 : ∀ m n : ℕ, (∑ d ∈ (1 : ℕ).divisors,
      if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (1 / d) : ℝ) * (Nat.totient d : ℝ) else 0) = 1 := by
    intro m n; simp
  have hfejer_eq : (1 / (4 * Real.pi * b)) *
      (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, M m n * (c m * star (c n)).re := by
    have h1 : (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2) =
        letI := Classical.propDecidable
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
          ∫ t : ℝ, (if (t - tc) / b = 0 then 1 else (Real.sin ((t - tc) / b / 4) / ((t - tc) / b / 4)) ^ 2) *
            ‖∑ n ∈ S, F n * χ (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
      refine Finset.sum_congr (by ext χ; simp [primSet]) fun χ _ =>
        integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
    rw [h1]
    refine hfejer.trans (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_)
    dsimp only [M, c, dirWave]
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.div_one, one_dvd, ite_true,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one, mul_one, one_mul]
  have hM_off : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → M m n = 0 := by
    intro m hm n hn hne
    have hm1 := (hF m hm).1; have hn1 := (hF n hn).1
    have hmN := (hF m hm).2; have hnN := (hF n hn).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_lb : 1 / N ≤ |Real.log ((n : ℝ) / (m : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt1 : 1 < (n : ℝ) / (m : ℝ) := (one_lt_div hm0).mpr (by exact_mod_cast hlt)
        rw [abs_of_pos (Real.log_pos hgt1)]
        have h1 : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
        have h2 : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
          rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
        have hdiff : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have : m + 1 ≤ n := by omega
          have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have h3 : 1 / N ≤ 1 - (m : ℝ) / (n : ℝ) := by
          rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) by field_simp [hn0.ne']]
          exact div_le_div₀ (by linarith) hdiff hn0 hnN
        linarith
      · have hgt1 : 1 < (m : ℝ) / (n : ℝ) := (one_lt_div hn0).mpr (by exact_mod_cast hgt)
        have h2 : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
          rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
        rw [h2, abs_neg, abs_of_pos (Real.log_pos hgt1)]
        have h1 : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
        have hdiff : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have : n + 1 ≤ m := by omega
          have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have h3 : 1 / N ≤ 1 - (n : ℝ) / (m : ℝ) := by
          rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) by field_simp [hm0.ne']]
          exact div_le_div₀ (by linarith) hdiff hm0 hmN
        linarith
    have hprod : 2 ≤ 2 * b * |Real.log ((n : ℝ) / (m : ℝ))| := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lb (show 0 ≤ 2 * b by positivity)
      have h2 : 2 ≤ 2 * b * (1 / N) := by
        rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      linarith
    dsimp [M]; exact max_eq_left (by linarith)
  have hdiag : ∑ m ∈ S, ∑ n ∈ S, M m n * (c m * star (c n)).re = ∑ m ∈ S, ‖F m‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m (fun n hn hnm => by rw [hM_off m hm n hn hnm.symm, zero_mul])
      (fun h => absurd hm h)]
    have hM1 : M m m = 1 := by
      dsimp [M]; have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (hF m hm).1; omega)
      simp [div_self hm0]
    rw [hM1, one_mul]
    have hre : (c m * star (c m)).re = ‖c m‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre]; dsimp [c]; rw [norm_mul, norm_dirWave (hF m hm).1, mul_one]
  have hW_int : Integrable (fun t : ℝ => W ((t - tc) / b) * ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2) := by
    have hcont : Continuous (fun t : ℝ => ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2) :=
      (continuous_dirEval (1 : DirichletCharacter ℂ 1) (fun n hn => (hF n hn).1)).norm.pow 2
    have hW_eq (t : ℝ) : W ((t - tc) / b) = Real.sinc (((t - tc) / b) / 4) ^ 2 := by
      dsimp [W]; by_cases h0 : (t - tc) / b = 0
      · simp [h0]
      · simp only [h0, ite_false]; rw [Real.sinc_of_ne_zero (div_ne_zero h0 (by norm_num))]
    simp_rw [hW_eq]
    have hsinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
      refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h1 : Real.sinc x ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
      have h2 : (Real.sinc x * x) ^ 2 ≤ 1 := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
          nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
      nlinarith
    have hw1 : Integrable (fun t : ℝ => Real.sinc (((t - tc) / b) / 4) ^ 2) := by
      refine ((hsinc_int.comp_mul_left' (by positivity : (1 / (4 * b) : ℝ) ≠ 0)).comp_sub_right tc).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)
    refine hw1.mul_bdd (c := (∑ n ∈ S, ‖F n‖) ^ 2) hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le S _).trans (Finset.sum_le_sum fun n hn => ?_)) 2
    rw [norm_mul, norm_mul, norm_dirWave (hS_prop n hn).1, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) ((1 : DirichletCharacter ℂ 1).norm_le_one _)
  have hIcc_le : (1 / 4 : ℝ) * ∫ t in Icc T (T + b), ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2 ≤
      ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2 := by
    rw [← integral_const_mul]
    have hint1 : IntegrableOn (fun t : ℝ => (1 / 4 : ℝ) * ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2)
        (Icc T (T + b)) :=
      ((continuous_const.mul ((continuous_dirEval _ (fun n hn => (hF n hn).1)).norm.pow 2)).continuousOn).integrableOn_Icc
    refine (setIntegral_mono_on hint1 hW_int.integrableOn measurableSet_Icc fun t ht => ?_).trans
      (setIntegral_le_integral hW_int (Filter.Eventually.of_forall fun t =>
        mul_nonneg (by dsimp [W]; split_ifs <;> positivity) (sq_nonneg _)))
    have hu : |(t - tc) / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb0, div_le_one hb0, abs_le]
      dsimp [tc]; constructor <;> linarith [ht.1, ht.2]
    exact mul_le_mul_of_nonneg_right (window_ge_quarter hu) (sq_nonneg _)
  rw [primSet_one_eq, Finset.sum_singleton, hdiag] at hfejer_eq
  unfold hybridAvg
  rw [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
  have hsum_nn : 0 ≤ ∑ n ∈ S, ‖F n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h16 : (1 / b) * ∫ t in Icc T (T + b), ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2 ≤
      16 * Real.pi * ∑ n ∈ S, ‖F n‖ ^ 2 := by
    have hmul := congrArg ((4 * Real.pi * b) * ·) hfejer_eq
    have hcancel : (4 * Real.pi * b) * ((1 / (4 * Real.pi * b)) *
        ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2) =
        ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 (1 : DirichletCharacter ℂ 1) t F‖ ^ 2 := by
      field_simp [hb0.ne', Real.pi_pos.ne']
    rw [hcancel] at hmul
    rw [one_div, inv_mul_le_iff₀ hb0]
    nlinarith [hIcc_le, hmul, Real.pi_pos]
  nlinarith [h16, hsum_nn, Real.pi_pos]

lemma zeta_short_gw (hRH : RiemannHypothesis) :
    ∃ CGW : ℝ, 0 < CGW ∧
      ∀ (T b η h t : ℝ), 10 ≤ T → 0 < b → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log T →
        t ∈ Icc T (T + b) →
        let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
        let Dt : ℝ := Real.log ((1 : ℝ) * (2 + |t|));
        let bw (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
        -Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ≤
          Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            ((bw (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
              (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
              ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
          CGW * (1 + H1 / h + (1 + H1) / h ^ 2) := by
  obtain ⟨C0, hC0, hGW0⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality hRH
  refine ⟨3 * C0, by positivity, fun T b η h t hT _ hη0 hη1 hh0 hh4 ht => ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have hT_le_abs : T ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht.1
  have hinst := hGW0 η h t hη0 hη1 hh0 (by linarith)
  dsimp only at hinst ⊢
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
  have hH1_nn : 0 ≤ H1 := (HLoss_pos (mul_pos hη0 hh0)).le
  have hexp_le : Real.exp (h / 2) ≤ |t| ^ 2 := by
    have h2 : Real.exp (2 * Real.log T) = T ^ 2 := by
      rw [show 2 * Real.log T = ((2 : ℕ) : ℝ) * Real.log T by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact ((Real.exp_le_exp.mpr (by linarith)).trans_eq h2).trans (pow_le_pow_left₀ (by linarith) hT_le_abs 2)
  have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      1 + 2 * (1 + H1) / h ^ 2 := by
    have habs_sq_pos : 0 < |t| ^ 2 := by positivity
    have habs_sq_ge : 1 ≤ |t| ^ 2 := by nlinarith [hT_le_abs]
    rw [show |t| ^ (-2 : ℤ) = (|t| ^ 2)⁻¹ by rw [zpow_neg, zpow_two, sq]]
    have h1 : (|t| ^ 2)⁻¹ * 1 ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ habs_sq_ge
    have h2 : (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 2 * (1 + H1) / h ^ 2 := by
      have h3 : (|t| ^ 2)⁻¹ * (1 + Real.exp (h / 2)) ≤ 2 := by
        rw [inv_mul_le_iff₀ habs_sq_pos]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + H1) / h ^ 2 by positivity)
      linarith [show (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) =
        (|t| ^ 2)⁻¹ * (1 + Real.exp (h / 2)) * ((1 + H1) / h ^ 2) by ring,
        show 2 * ((1 + H1) / h ^ 2) = 2 * (1 + H1) / h ^ 2 by ring]
    linarith [show (|t| ^ 2)⁻¹ * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) =
      (|t| ^ 2)⁻¹ * 1 + (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) by ring]
  have hL_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t) =
      riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [DirichletCharacter.LFunction_modOne_eq]; rfl
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) *
          ∫ u in Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re =
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) *
          ∫ u in Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re := by
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 by rw [Subsingleton.elim (n : ZMod 1) 1, map_one], mul_one]
  rw [hL_eq, one_mul, hsum_eq]
  have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      3 * (1 + H1 / h + (1 + H1) / h ^ 2) := by
    nlinarith [div_nonneg hH1_nn hh0.le, show (0 : ℝ) ≤ (1 + H1) / h ^ 2 by positivity, hPt_le,
      show 2 * (1 + H1) / h ^ 2 = 2 * ((1 + H1) / h ^ 2) by ring]
  have hmul_c0 := mul_le_mul_of_nonneg_left hbr hC0.le
  linarith [hmul_c0, hinst,
    show 3 * C0 * (1 + H1 / h + (1 + H1) / h ^ 2) = C0 * (3 * (1 + H1 / h + (1 + H1) / h ^ 2)) by ring]

private lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hk1 : k = 1
      · subst hk1; norm_num [Finset.Icc_self]
      · have h2 : 2 ≤ k := by omega
        have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hle : ∀ n ∈ Finset.Icc 2 (k + 1), (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
          intro n hn
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
          nlinarith
        have htel : ∀ m : ℕ, 1 ≤ m →
            ∑ n ∈ Finset.Icc 2 (m + 1), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; norm_num [Finset.Icc_self]
            · have hI' : Finset.Icc 2 (j + 1 + 1) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI', Finset.sum_insert (by simp), ihj (by omega)]
              push_cast; ring
        exact (Finset.sum_le_sum hle).trans ((htel k (by omega)).le.trans (by
          have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
          linarith))

private lemma gwWeight_eq_bs_gen {η h y : ℝ} (hy : 0 < y) (hyh : y ≤ h) :
    gwWeight η h y =
      y * ∫ u in Icc η 2, Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) := by
  unfold gwWeight
  rw [abs_of_pos hy, ite_eq_left hyh]

private lemma primeAmp_exp_sqrt {η : ℝ} {p : ℕ} (hp : 0 < p) :
    primeAmp η p = Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_sub]
  congr 1; ring

private lemma primeAmp_sq_exp {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) := by
  rw [primeAmp_exp_sqrt hp, div_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity)]
  congr 2; push_cast; ring

private lemma primeAmp_sq_rpow {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = (p : ℝ) ^ (-(1 + 2 * η)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [primeAmp_sq_exp hp, Real.rpow_def_of_pos hp0]
  conv_lhs => rw [show Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) =
    Real.exp (-(2 * η * Real.log (p : ℝ))) / Real.exp (Real.log (p : ℝ)) by rw [Real.exp_log hp0]]
  rw [← Real.exp_sub]
  congr 1; ring

private lemma zeta_pointwise_Y_cap_thresholds {CGW C2BS c : ℝ}
    (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hc : 0 < c) :
    let K : ℝ := Real.log (1 + 1 / c)
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧ ∀ D : ℝ, Dcap ≤ D →
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / Real.log D ≤ (3 / 2 : ℝ) * D ∧
      CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D ∧
      C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) ≤ (1 / 10 : ℝ) * D ∧
      Real.log (1 + 1 / (2 * (c / D))) + 1 ≤ (1 / 10 : ℝ) * D := by
  intro K
  have hK_nn : 0 ≤ K := Real.log_nonneg (by linarith [div_pos one_pos hc])
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / Real.log D ≤ (3 / 2 : ℝ) * D ∧
      CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D ∧
      C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) ≤ (1 / 10 : ℝ) * D ∧
      Real.log (1 + 1 / (2 * (c / D))) + 1 ≤ (1 / 10 : ℝ) * D := by
    have h1 : Tendsto (fun D : ℝ => (D + 2) / D * (K / Real.log D + 1)) atTop (𝓝 (1 * (0 + 1))) := by
      have ha : Tendsto (fun D : ℝ => (D + 2) / D) atTop (𝓝 (1 + 0)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)).congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; dsimp only [id_eq]; field_simp [hD.ne'])
      simpa using ha.mul ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds)
    have h2 : Tendsto (fun D : ℝ => (1 + K + Real.log D) / D) atTop (𝓝 0) := by
      have ha : Tendsto (fun D : ℝ => (1 + K) / D + Real.log D / D) atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
      simpa [add_div] using ha
    have h3 : Tendsto (fun D : ℝ => (1 + K + Real.log D) / Real.sqrt D) atTop (𝓝 0) := by
      have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have hsq : Tendsto (fun D : ℝ => (1 + K) / Real.sqrt D + Real.log D / Real.sqrt D) atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).add
          (hl.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD; rw [Real.sqrt_eq_rpow]))
      simpa [add_div] using hsq
    filter_upwards [eventually_ge_atTop (Real.exp 100),
      h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) * (0 + 1) < 3 / 2)),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (20 * (1 + CGW)) by positivity)),
      h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (20 * (1 + C2BS)) by positivity)),
      eventually_ge_atTop (max (1 / c) (100 * (1 + |Real.log c|)))] with D hD hp1 hp2 hp3 hDc
    have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD
    have hlogD : 100 ≤ Real.log D := by simpa using Real.log_le_log (Real.exp_pos 100) hD
    have hlogD0 : 0 < Real.log D := by linarith
    refine ⟨hD, ?_, ?_, ?_, ?_⟩
    · have heq : (D + 2) * (K + Real.log D) / Real.log D = D * ((D + 2) / D * (K / Real.log D + 1)) := by
        field_simp [hD0.ne', hlogD0.ne']
      rw [heq]; nlinarith
    · have hbr : 1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2 ≤
          2 * (1 + K + Real.log D) := by
        have h1' : (K + Real.log D) / Real.log D ≤ K + Real.log D := div_le_self (by linarith) (by linarith)
        have h2' : (1 + K + Real.log D) / (Real.log D) ^ 2 ≤ 1 + K + Real.log D :=
          div_le_self (by linarith) (by nlinarith)
        linarith
      have hdiv := (div_lt_iff₀ hD0).mp hp2
      have hCGW_le : CGW * (2 * (1 + K + Real.log D)) ≤ (1 / 10 : ℝ) * D := by
        have : 2 * (1 + K + Real.log D) * (1 + CGW) ≤ (1 / 10 : ℝ) * D := by
          have := mul_lt_mul_of_pos_right hdiv (show 0 < 20 * (1 + CGW) by positivity)
          field_simp [(show (20 * (1 + CGW) : ℝ) ≠ 0 by positivity)] at this
          linarith
        nlinarith
      exact (mul_le_mul_of_nonneg_left hbr hCGW.le).trans hCGW_le
    · have hdiv := (div_lt_iff₀ (Real.sqrt_pos.mpr hD0)).mp hp3
      have hm := mul_lt_mul_of_pos_right hdiv (show 0 < 20 * (1 + C2BS) by positivity)
      field_simp [(show (20 * (1 + C2BS) : ℝ) ≠ 0 by positivity)] at hm
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
      have : C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) ≤ (1 + C2BS) * (1 + K + Real.log D) * (2 * Real.sqrt D) := by
        nlinarith [Real.sqrt_pos.mpr hD0]
      nlinarith [Real.sqrt_pos.mpr hD0]
    · have harg : 1 + 1 / (2 * (c / D)) ≤ D ^ 2 := by
        have h1c : 1 / c ≤ D := (le_max_left ..).trans hDc
        have heq : 1 / (2 * (c / D)) = D / (2 * c) := by field_simp [hc.ne', hD0.ne']
        rw [heq]; have : D / (2 * c) ≤ D ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 1 ≤ c * D := by rwa [div_le_iff₀ hc, mul_comm] at h1c
          nlinarith
        nlinarith [show (10 : ℝ) ≤ D by linarith [Real.add_one_le_exp (100 : ℝ)]]
      have hlog : Real.log (1 + 1 / (2 * (c / D))) ≤ 2 * Real.log D := by
        refine (Real.log_le_log (by positivity) harg).trans_eq ?_
        rw [Real.log_pow]; norm_num
      have hdiv := (div_lt_iff₀ hD0).mp hp2
      have : 1 + Real.log D ≤ (1 / 20 : ℝ) * D := by
        have hm := mul_lt_mul_of_pos_right hdiv (show 0 < 20 * (1 + CGW) by positivity)
        field_simp [(show (20 * (1 + CGW) : ℝ) ≠ 0 by positivity)] at hm
        nlinarith
      linarith
  obtain ⟨Dcap, hDcap⟩ := eventually_atTop.mp hev
  exact ⟨max (Real.exp 100) Dcap, le_max_left .., fun D hD => hDcap D ((le_max_right ..).trans hD)⟩

/-- Pointwise cap `YVal ≤ 2 D` for `q = 1` (RH only) on short windows `[T, T + b]`. -/
lemma zeta_pointwise_Y_cap (hRH : RiemannHypothesis) {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ (T b η : ℝ), 10 ≤ T → 1 ≤ b → b ≤ T → Dcap ≤ Real.log T →
        c / Real.log T ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool), ∀ t ∈ Icc T (T + b),
          YVal flag (1 : DirichletCharacter ℂ 1) η t ≤ 2 * Real.log T := by
  obtain ⟨CGW, hCGW, hGW⟩ := zeta_short_gw hRH
  obtain ⟨C1BS, C2BS, C3BS, hC1BS, hC2BS, hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let K : ℝ := Real.log (1 + 1 / c)
  obtain ⟨Dcap, hDcap_e100, hDcap⟩ := zeta_pointwise_Y_cap_thresholds hCGW hC2BS hc
  refine ⟨Dcap, hDcap_e100, fun T b η hT hb hbT hD hη_lo hη_hi flag t ht => ?_⟩
  set D : ℝ := Real.log T
  obtain ⟨hD_e100, hb1, hb2, hb3, hb4⟩ := hDcap D hD
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hlogD : 100 ≤ Real.log D := by simpa using Real.log_le_log (Real.exp_pos 100) hD_e100
  have hlogD0 : 0 < Real.log D := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hlogD_le : Real.log D ≤ 4 * D := by linarith [Real.log_le_sub_one_of_pos hD0]
  have hGW_inst := hGW T b η (Real.log D) t hT (by linarith) hη0 (by linarith) hlogD0 hlogD_le ht
  set H1 : ℝ := HLoss (η * Real.log D)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hlogD0)
  have hH1_le : H1 ≤ K + Real.log D := by
    refine (HLoss_le_log_one_add_inv (mul_pos hη0 hlogD0)).trans ?_
    have hinv : (η * Real.log D)⁻¹ ≤ D / c := by
      have : c / D ≤ η * Real.log D := by nlinarith
      exact (inv_anti₀ (div_pos hc hD0) this).trans_eq (inv_div c D)
    have h2 : 1 + (η * Real.log D)⁻¹ ≤ (1 + 1 / c) * D := by
      have hD1 : 1 ≤ D := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have : D / c = (1 / c) * D := by ring
      nlinarith [div_pos one_pos hc]
    exact (Real.log_le_log (by positivity) h2).trans_eq (Real.log_mul (by positivity) hD0.ne')
  have hDt_le : Real.log ((1 : ℝ) * (2 + |t|)) ≤ D + 2 := by
    rw [one_mul, abs_of_pos (by linarith [ht.1] : 0 < t)]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc Real.log (2 + t) ≤ Real.log (3 * T) := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      _ = Real.log 3 + D := Real.log_mul (by norm_num) (by linarith)
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((1 : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (3 / 2 : ℝ) * D := by
    have h1 := mul_le_mul hDt_le hH1_le hH1_pos.le (by linarith)
    exact (div_le_div_of_nonneg_right h1 hlogD0.le).trans hb1
  have hCGW_term : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D := by
    refine (mul_le_mul_of_nonneg_left ?_ hCGW.le).trans hb2
    have h1 := div_le_div_of_nonneg_right hH1_le hlogD0.le
    have h2 := div_le_div_of_nonneg_right (show 1 + H1 ≤ 1 + K + Real.log D by linarith) (sq_nonneg (Real.log D))
    linarith
  have hsum_le : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
      gwTerm (1 : DirichletCharacter ℂ 1) η (Real.log D) t n).re ≤ (1 / 10 : ℝ) * D := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hBS_d := (hBS η (Real.log D) hη0 (by linarith) hlogD0).2.2.2.2
    have hterm : ∀ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊,
        ‖gwTerm (1 : DirichletCharacter ℂ 1) η (Real.log D) t n‖ ≤
          C2BS * (1 + H1) / Real.sqrt (n : ℝ) := by
      intro n hn
      obtain ⟨hn2, hnD⟩ := Finset.mem_Icc.mp hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hln0 : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hln_le : Real.log (n : ℝ) ≤ Real.log D :=
        (Real.log_le_iff_le_exp (by linarith)).mpr ((Nat.cast_le.mpr hnD).trans (Nat.floor_le (Real.exp_pos _).le))
      have hb := hBS_d (Real.log (n : ℝ)) hln0 hln_le
      dsimp only at hb
      have hbw_eq : (Real.log (n : ℝ) * (if |Real.log (n : ℝ)| ≤ Real.log D then
          2 * Real.pi * ∫ u in Icc η 2, Real.sinh ((Real.log D - |Real.log (n : ℝ)|) * u) / (Real.cosh (Real.log D * u) - 1)
          else 0)) / (2 * Real.pi) = gwWeight η (Real.log D) (Real.log (n : ℝ)) := by
        rw [gwWeight_eq_bs_gen hln0 hln_le, abs_of_pos hln0, ite_eq_left hln_le]
        field_simp [Real.pi_ne_zero]
      rw [hbw_eq] at hb
      have hgw_le : gwWeight η (Real.log D) (Real.log (n : ℝ)) ≤ C2BS * (1 + H1) := by
        refine hb.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
        have hf1 : Real.log (n : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD0).mpr hln_le
        have hf2 : 0 ≤ Real.log (n : ℝ) / Real.log D := div_nonneg hln0.le hlogD0.le
        have hprod : Real.log (n : ℝ) / Real.log D * (1 - Real.log (n : ℝ) / Real.log D) ≤ 1 := by nlinarith
        change 1 + Real.log (n : ℝ) / Real.log D * (1 - Real.log (n : ℝ) / Real.log D) * H1 ≤ 1 + H1
        nlinarith [hH1_pos]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega), mul_one,
        show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 by rw [Subsingleton.elim (n : ZMod 1) 1, map_one],
        norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg hb.1 ArithmeticFunction.vonMangoldt_nonneg) (by positivity))]
      have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      have h1 : gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤
          gwWeight η (Real.log D) (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hvm hb.1
        nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < n by linarith)]
      exact h1.trans (div_le_div_of_nonneg_right hgw_le (Real.sqrt_nonneg _))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Real.exp_log hD0]
    have hsqrt_sum : ∀ N : ℕ, ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hkp)]
            have hsq1 := Real.sq_sqrt hk0
            have hsq2 := Real.sq_sqrt hkp.le
            have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by push_cast; linarith)
            nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ),
              show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring]
          linarith
    have hfl_le : Real.sqrt (⌊D⌋₊ : ℝ) ≤ Real.sqrt D := Real.sqrt_le_sqrt (Nat.floor_le hD0.le)
    have hcomb : ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, C2BS * (1 + H1) / Real.sqrt (n : ℝ) ≤
        C2BS * (1 + K + Real.log D) * (2 * Real.sqrt D) := by
      have hpull : ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, C2BS * (1 + H1) / Real.sqrt (n : ℝ) =
          C2BS * (1 + H1) * ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hpull]
      have hK_nn : 0 ≤ K := Real.log_nonneg (by linarith [div_pos one_pos hc])
      exact mul_le_mul (by nlinarith) ((hsqrt_sum ⌊D⌋₊).trans (by linarith))
        (Finset.sum_nonneg fun _ _ => by positivity) (by nlinarith [hK_nn, hlogD0, hC2BS])
    exact hcomb.trans hb3
  have hnum_le : (if flag then Real.log ‖DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) ^ 2) (2 * lineS η t)‖ else 0) ≤
      (1 / 10 : ℝ) * D := by
    cases flag
    · simp only [Bool.false_eq_true, ite_false]; linarith
    · simp only [ite_true]
      have h2s : 2 * lineS η t = (((1 + 2 * η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) := by
        unfold lineS; push_cast; ring
      rw [h2s]
      have hle := ApAllModuli.norm_LFunction_le_one_add_inv ((1 : DirichletCharacter ℂ 1) ^ 2)
        (t := 2 * t) (by linarith : (1 : ℝ) < 1 + 2 * η)
      rw [show (1 + 2 * η : ℝ) - 1 = 2 * η by ring] at hle
      have hpos := norm_pos_iff.mpr (LFunction_two_lineS_ne_zero (1 : DirichletCharacter ℂ 1) hη0 t)
      rw [h2s] at hpos
      have hmono : 1 + 1 / (2 * η) ≤ 1 + 1 / (2 * (c / D)) := by gcongr
      exact ((Real.log_le_log hpos (hle.trans hmono)).trans (by linarith)).trans hb4
  rw [YVal_eq_neg_log_add_of_nz flag _ hη0 t (LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t)]
  change -Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ≤
    Real.log ((1 : ℝ) * (2 + |t|)) * H1 / Real.log D -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊, gwTerm (1 : DirichletCharacter ℂ 1) η (Real.log D) t n).re +
      CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) at hGW_inst
  linarith

private lemma zeta_gw_split_aux {D η w : ℝ} {i J : ℕ} (_hD : 10 ≤ D) (hw : 0 < w)
    (hz_w : D / (LLayer D i) ^ 4 < w) (hJ : 4 ≤ J) (t : ℝ) :
    let χ : DirichletCharacter ℂ 1 := 1
    let h : ℝ := (J : ℝ) * w
    let S_sq_long : Finset ℕ := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    let S_hi : Finset ℕ := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) +
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
  intro χ h S_sq_long S_hi
  have hz_lt_ew : zLayer D i < Real.exp w := Real.exp_lt_exp.mpr hz_w
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hew_le_eh2 : Real.exp w ≤ Real.exp (h / 2) := Real.exp_le_exp.mpr (by dsimp [h]; nlinarith)
  have heh2_le_eh : Real.exp (h / 2) ≤ Real.exp h := Real.exp_le_exp.mpr (by dsimp [h]; nlinarith)
  have hfl_z_w : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp w⌋₊ := Nat.floor_mono hz_lt_ew.le
  have hfl_z_h2 : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp (h / 2)⌋₊ := Nat.floor_mono (hz_lt_ew.le.trans hew_le_eh2)
  have hfl_w_h : ⌊Real.exp w⌋₊ ≤ ⌊Real.exp h⌋₊ := Nat.floor_mono (hew_le_eh2.trans heh2_le_eh)
  have hfl_z_h : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp h⌋₊ := hfl_z_w.trans hfl_w_h
  set S_h := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hdrop : ∑ n ∈ S_h, gwTerm χ η h t n = ∑ n ∈ S_h.filter IsPrimePow, gwTerm χ η h t n := by
    rw [← Finset.sum_filter_add_sum_filter_not S_h IsPrimePow]
    have h0 : ∑ n ∈ S_h.filter (fun n => ¬ IsPrimePow n), gwTerm χ η h t n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp [gwTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
    rw [h0, add_zero]
  rw [hdrop, ← Finset.sum_filter_add_sum_filter_not (S_h.filter IsPrimePow) Nat.Prime]
  have hpr_eq : (S_h.filter IsPrimePow).filter Nat.Prime = S_h.filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.isPrimePow⟩, h3⟩⟩
  rw [hpr_eq]
  have hdisjJ : Set.PairwiseDisjoint (↑(Finset.Ico 1 J) : Set ℕ) (PLongJ w) := by
    intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := mem_primeBlock.mp hp1; have h2 := mem_primeBlock.mp hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((j1 + 1 : ℕ) : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : ((j2 + 1 : ℕ) : ℝ) ≤ (j1 : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hpr_part : ∑ p ∈ S_h.filter Nat.Prime, gwTerm χ η h t p =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) + (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_h.filter Nat.Prime) (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : (S_h.filter Nat.Prime).filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_h, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h⟩, hp⟩, hle⟩⟩
    rw [h1]
    have hrest : ∑ p ∈ (S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊), gwTerm χ η h t p =
        (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
        ∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ≤ ⌊Real.exp w⌋₊)]
      have h2 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => p ≤ ⌊Real.exp w⌋₊) =
          PLong0 D w i := by
        ext p; simp only [Finset.mem_filter, S_h, PLong0, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨⟨⟨_, _⟩, hpr⟩, hgt⟩, hle⟩ => ⟨⟨by omega, hle⟩, hpr⟩,
          fun ⟨⟨hgt, hle⟩, hpr⟩ => ⟨⟨⟨⟨hpr.two_le, hle.trans hfl_w_h⟩, hpr⟩, by omega⟩, hle⟩⟩
      have h3 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => ¬ p ≤ ⌊Real.exp w⌋₊) =
          (Finset.Ico 1 J).biUnion (PLongJ w) := by
        ext p; simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico, PLongJ, mem_primeBlock]
        constructor
        · intro ⟨⟨⟨⟨_, hle⟩, hpr⟩, _⟩, hgt⟩
          have hew_lt : Real.exp w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (by omega)
          have hw_lt : w < Real.log (p : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hew_lt
          have hlp_le : Real.log (p : ℝ) ≤ h := by
            simpa [Real.log_exp] using Real.log_le_log (by exact_mod_cast hpr.pos)
              ((Nat.le_floor_iff (Real.exp_pos _).le).mp hle)
          let k := ⌈Real.log (p : ℝ) / w⌉₊
          have hk2 : 2 ≤ k := by have : 1 < k := Nat.lt_ceil.mpr ((one_lt_div hw).mpr hw_lt); omega
          have hkJ : k ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hlp_le)
          refine ⟨k - 1, ⟨by omega, by omega⟩, hpr, (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp (by omega)), ?_⟩
          rw [show k - 1 + 1 = k by omega]; exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
        · intro ⟨j, ⟨hj1, hjJ⟩, hpr, hgt, hle⟩
          have hlp_le : Real.log (p : ℝ) ≤ h :=
            hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) hw.le)
          have hp_le : (p : ℝ) ≤ Real.exp h := by
            simpa [Real.exp_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p)] using Real.exp_le_exp.mpr hlp_le
          have hw_lt : w < Real.log (p : ℝ) := by
            have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
            nlinarith
          have hew_lt : Real.exp w < (p : ℝ) := by
            simpa [Real.exp_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p)] using Real.exp_lt_exp.mpr hw_lt
          have hgt_w : ⌊Real.exp w⌋₊ < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hew_lt
          exact ⟨⟨⟨⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_le⟩, hpr⟩, by omega⟩, by omega⟩
      rw [h2, h3, Finset.sum_biUnion hdisjJ]
    rw [hrest, add_assoc]
  have hnp_split : ∑ n ∈ (S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime), gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) + (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime))
      (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2)]
    congr 1
    · let S_sq := (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
      have hbij : ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
          (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2) = S_sq.image (fun p => p ^ 2) := by
        ext n; simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_image, S_sq]
        constructor
        · intro ⟨⟨⟨⟨_, hle⟩, _⟩, _⟩, ⟨p, _, hp, hsq⟩⟩
          subst hsq
          have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hp_le : (p : ℝ) ≤ Real.exp (h / 2) := by
            push_cast at hp2; nlinarith [Real.exp_pos (h / 2), Nat.cast_nonneg (α := ℝ) p]
          exact ⟨p, ⟨⟨hp.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_le⟩, hp⟩, rfl⟩
        · intro ⟨p, ⟨⟨_, hle⟩, hp⟩, hsq⟩
          subst hsq
          have hp_le : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
          have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := by
            push_cast
            rw [← show (Real.exp (h / 2)) ^ 2 = Real.exp h by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
            exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          exact ⟨⟨⟨⟨by have := hp.two_le; nlinarith, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp2⟩,
            hp.isPrimePow.pow (by norm_num)⟩, Nat.Prime.not_prime_pow (by norm_num)⟩,
            ⟨p, by have := hp.two_le; nlinarith, hp, rfl⟩⟩
      rw [hbij, Finset.sum_image (fun x _ y _ hxy => by nlinarith [show x * x = y * y by simpa [sq] using hxy]),
        ← Finset.sum_filter_add_sum_filter_not S_sq (fun p => p ≤ ⌊zLayer D i⌋₊)]
      congr 1
      · refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter, S_sq, PLayer, Finset.mem_Icc]; exact
          ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩, fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h2⟩, hp⟩, hle⟩⟩)
          fun _ _ => rfl
      · refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter, S_sq, S_sq_long, Finset.mem_Icc, Finset.mem_Ioc]; exact
          ⟨fun ⟨⟨⟨_, hle⟩, hp⟩, hgt⟩ => ⟨⟨by omega, hle⟩, hp⟩, fun ⟨⟨hgt, hle⟩, hp⟩ => ⟨⟨⟨hp.two_le, hle⟩, hp⟩, by omega⟩⟩)
          fun _ _ => rfl
    · refine Finset.sum_congr (by
        ext n; simp only [Finset.mem_filter, S_hi, S_h, Finset.mem_Icc]
        exact ⟨fun ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, hnsq⟩ => ⟨⟨h2, hle⟩, h2, hpp, hnp, fun p hpn hp hsq => hnsq ⟨p, hpn, hp, hsq⟩⟩,
          fun ⟨⟨h2, hle⟩, _, hpp, hnp, hnsq⟩ => ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, fun ⟨p, hpn, hp, hsq⟩ => hnsq p hpn hp hsq⟩⟩)
        fun _ _ => rfl
  rw [hpr_part, hnp_split]; ring

private lemma sum_inv_n_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    set a : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ)
    set b : ℝ := Real.sqrt (n : ℝ)
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n - 1 by omega))
    have hb0 : 0 < b := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (show n - 1 ≤ n by omega))
    have hdiff : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hrew : 2 * (1 / a - 1 / b) = 2 / ((b + a) * a * b) := by
      have h1 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha0.ne', hb0.ne']
      have h2 : b - a = 1 / (b + a) := by rw [eq_div_iff (by linarith)]; nlinarith
      rw [h1, h2]; field_simp [ha0.ne', hb0.ne', (show b + a ≠ 0 by linarith)]
    rw [hrew]
    have hden_le : (b + a) * a * b ≤ 2 * ((n : ℝ) * b) := by
      have hsqb : b ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have h1 : (b + a) * a ≤ 2 * b * b := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hb0.le
      nlinarith [hsqb]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hstrong : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 * (1 - 1 / Real.sqrt (M : ℝ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hst := hstep (m + 1) (by omega); simp only [Nat.add_sub_cancel] at hst; linarith
  by_cases hN : 1 ≤ N
  · have h1 := hstrong N hN
    have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
    linarith
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [this]

private lemma zeta_higher_pow_le {C2BS η h : ℝ} {J : ℕ} (hC2BS : 0 < C2BS)
    (hη0 : 0 < η) (hh0 : 0 < h) (hJH : HLoss (η * h) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ h →
      0 ≤ gwWeight η h y ∧ gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * HLoss (η * h)))
    (t : ℝ) :
    let S_hi : Finset ℕ := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2);
    -(∑ n ∈ S_hi, gwTerm (1 : DirichletCharacter ℂ 1) η h t n).re ≤ 8 * C2BS * (J : ℝ) := by
  intro S_hi
  have hH1_nn : 0 ≤ HLoss (η * h) := (HLoss_pos (mul_pos hη0 hh0)).le
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  -- Every n ∈ S_hi is p^k with k ≥ 3, so ∑ ‖gwTerm n‖ ≤ C2BS * J * ∑_{p^k, k≥3} p^{-k/2} / k
  have hterm : ∀ n ∈ S_hi,
      ‖gwTerm (1 : DirichletCharacter ℂ 1) η h t n‖ ≤
        C2BS * (J : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ) * 3) := by
    intro n hn
    obtain ⟨hIcc, hn2, hpp, hnp, hnsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · rw [pow_one] at hpk; exact hnp (hpk ▸ hp)
      · exact hnsq p (by rw [← hpk]; have := hp.two_le; nlinarith) hp hpk.symm
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hln0 : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hln_le : Real.log (n : ℝ) ≤ h :=
      (Real.log_le_iff_le_exp (by linarith)).mpr
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le (Real.exp_pos _).le))
    have hbs := hBS2 (Real.log (n : ℝ)) hln0 hln_le
    have hgw_ub : gwWeight η h (Real.log (n : ℝ)) ≤ C2BS * (J : ℝ) := by
      refine hbs.2.trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
      have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_le
      have hf2 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hln0.le hh0.le
      have hprod : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith
      nlinarith [hH1_nn, hJH]
    have hvm : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogn : Real.log (n : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
      rw [← hpk, Nat.cast_pow, Real.log_pow]
    have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    unfold gwTerm
    rw [norm_mul, norm_mul, norm_dirWave (by omega), mul_one,
      show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 by rw [Subsingleton.elim (n : ZMod 1) 1, map_one],
      norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, hvm, hlogn,
      abs_of_nonneg (div_nonneg (mul_nonneg (hlogn ▸ hbs.1) hlp_pos.le) (by positivity))]
    have hsimp : gwWeight η h ((k : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) /
        ((k : ℝ) * Real.log (p : ℝ) * Real.sqrt (n : ℝ)) =
        gwWeight η h ((k : ℝ) * Real.log (p : ℝ)) / (Real.sqrt (n : ℝ) * (k : ℝ)) := by
      field_simp [hlp_pos.ne', (show (k : ℝ) ≠ 0 by positivity), (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n)).ne']
    rw [hsimp, ← Real.sqrt_eq_rpow]
    have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hden : Real.sqrt (n : ℝ) * 3 ≤ Real.sqrt (n : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk3r (Real.sqrt_nonneg _)
    calc gwWeight η h ((k : ℝ) * Real.log (p : ℝ)) / (Real.sqrt (n : ℝ) * (k : ℝ))
        ≤ (C2BS * (J : ℝ)) / (Real.sqrt (n : ℝ) * (k : ℝ)) :=
          div_le_div_of_nonneg_right (hlogn ▸ hgw_ub) (by positivity)
      _ ≤ (C2BS * (J : ℝ)) / (Real.sqrt (n : ℝ) * 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  -- Bound ∑_{n ∈ S_hi} 1 / (√n * 3) ≤ 8 by bounding ∑_{p ≥ 2} ∑_{k ≥ 3} p^{-k/2}
  have hsum_pp : ∑ n ∈ S_hi, (1 : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ) * 3) ≤ 8 := by
    let P := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter Nat.Prime
    let K := Finset.Icc 3 (⌊Real.exp h⌋₊ + 3)
    have hsub : S_hi ⊆ (P ×ˢ K).image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hIcc, _, hpp, hnp, hnsq⟩ := Finset.mem_filter.mp hn
      obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp_nat
      have hk3 : 3 ≤ k := by
        by_contra hlt
        rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · rw [pow_one] at hpk; exact hnp (hpk ▸ hp)
        · exact hnsq p (by rw [← hpk]; have := hp.two_le; nlinarith) hp hpk.symm
      have hp_le_n : p ≤ n := by rw [← hpk]; exact Nat.le_self_pow hk_pos.ne' p
      have hk_le_n : k ≤ n := by
        rw [← hpk]; exact (Nat.lt_pow_self hp.one_lt).le
      refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_n.trans (Finset.mem_Icc.mp hIcc).2⟩, hp⟩
      · exact Finset.mem_Icc.mpr ⟨hk3, hk_le_n.trans (by have := (Finset.mem_Icc.mp hIcc).2; omega)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ P, ∑ k ∈ K, (1 : ℝ) / (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * 3) ≤ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hr : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ) ∧ 1 / Real.sqrt (p : ℝ) < 1 := by
        refine ⟨by positivity, (div_lt_one (Real.sqrt_pos.mpr (by linarith))).mpr ?_⟩
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (p : ℝ) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hterm_k : ∀ k ∈ K, (1 : ℝ) / (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * 3) =
          (1 / 3 : ℝ) * (1 / Real.sqrt (p : ℝ)) ^ k := by
        intro k _
        rw [Nat.cast_pow, Real.rpow_def_of_pos (by positivity), Real.log_pow,
          show (k : ℝ) * Real.log (p : ℝ) * (1 / 2 : ℝ) = (k : ℝ) * (Real.log (p : ℝ) * (1 / 2)) by ring,
          Real.exp_nat_mul, ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < p), ← Real.sqrt_eq_rpow,
          one_div_pow]
        ring
      rw [Finset.sum_congr rfl hterm_k, ← Finset.mul_sum]
      have hshift : ∑ k ∈ K, (1 / Real.sqrt (p : ℝ)) ^ k ≤
          (1 / Real.sqrt (p : ℝ)) ^ 3 / (1 - 1 / Real.sqrt (p : ℝ)) := by
        have hsubK : K ⊆ (Finset.range (⌊Real.exp h⌋₊ + 1)).image (· + 3) := by
          intro k hk; obtain ⟨h3, hhi⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_image.mpr ⟨k - 3, Finset.mem_range.mpr (by omega), by omega⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp_rw [pow_add, mul_comm _ ((1 / Real.sqrt (p : ℝ)) ^ 3), ← Finset.mul_sum]
        have hgeom := (summable_geometric_of_lt_one hr.1 hr.2).sum_le_tsum
          (Finset.range (⌊Real.exp h⌋₊ + 1)) (fun _ _ => by positivity)
        rw [tsum_geometric_of_lt_one hr.1 hr.2] at hgeom
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
      refine (mul_le_mul_of_nonneg_left hshift (by norm_num)).trans ?_
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p by linarith)
      have hsqrt2 : (14 / 10 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        have h2 : (14 / 10 : ℝ) ^ 2 ≤ (p : ℝ) := by norm_num; linarith
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)] using Real.sqrt_le_sqrt h2
      have hden_pos : 0 < 1 - 1 / Real.sqrt (p : ℝ) := by linarith [hr.2]
      have h1m : 1 / 4 ≤ 1 - 1 / Real.sqrt (p : ℝ) := by
        have : 1 / Real.sqrt (p : ℝ) ≤ 10 / 14 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have h32 : (1 / Real.sqrt (p : ℝ)) ^ 3 = 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [one_div_pow, show (Real.sqrt (p : ℝ)) ^ 3 = (Real.sqrt (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) by ring,
          Real.sq_sqrt (by linarith)]
      rw [h32]
      have h1 : 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) / (1 - 1 / Real.sqrt (p : ℝ)) ≤
          4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos (by linarith : (0 : ℝ) < p) (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < p))]
      have hpos_ps : 0 < (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
      have h2 : (1 / 3 : ℝ) * (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hpos_ps.le
      linarith
    have hP_le : ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 4 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)))
        (Finset.filter_subset Nat.Prime (Finset.Icc 2 ⌊Real.exp h⌋₊)) fun n _ _ =>
        div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))
      have h2 : ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, (2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          2 * ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith [h1, h2, sum_inv_n_sqrt_le ⌊Real.exp h⌋₊]
    exact (Finset.sum_le_sum hinner).trans (by linarith)
  calc ∑ n ∈ S_hi, ‖gwTerm (1 : DirichletCharacter ℂ 1) η h t n‖
      ≤ ∑ n ∈ S_hi, C2BS * (J : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ) * 3) := Finset.sum_le_sum hterm
    _ = (C2BS * (J : ℝ)) * ∑ n ∈ S_hi, (1 : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ) * 3) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (C2BS * (J : ℝ)) * 8 := mul_le_mul_of_nonneg_left hsum_pp (by positivity)
    _ = 8 * C2BS * (J : ℝ) := by ring

private lemma gwTerm_prime_sq_local {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t (p ^ 2) =
      ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
  unfold gwTerm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
    Real.sqrt_sq hp0.le]
  congr 2; exact congrArg ((↑) : ℝ → ℂ) (by push_cast; field_simp [hlp0.ne', hp0.ne'])

private lemma primeAmp_sq_eq_exp_div_local {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) :=
  primeAmp_sq_exp hp

private lemma zeta_short_sq_le {C3BS D η V : ℝ} {i J : ℕ}
    (hC3BS : 0 < C3BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_hi : V ≤ 2 * LLayer D i) (hJ4 : 4 ≤ J) (_hη0 : 0 < η)
    (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2) (hV0 : 0 < V)
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      |gwWeight η ((J : ℝ) * (D / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (D / V))) * (1 + HLoss (η * ((J : ℝ) * (D / V)))))
    (t : ℝ) :
    let h : ℝ := (J : ℝ) * (D / V)
    (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS := by
  intro h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 (div_pos hD0 hV0)
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have h2z_h : 2 * (D / L ^ 4) ≤ h := by
    dsimp [h]
    have h1 : D / L ^ 4 ≤ D / V := div_le_div_of_nonneg_left hD0.le hV0 (hV_hi.trans (by nlinarith))
    nlinarith [div_pos hD0 hV0]
  have h1H_h : (1 + HLoss (η * h)) / h ≤ V / D := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h]; ring
    have hle : 1 + HLoss (η * h) ≤ (J : ℝ) := by rw [heq]; linarith
    dsimp [h]; rw [div_le_div_iff₀ hh0 hD0]
    have hrew : (J : ℝ) * (D / V) * V = (J : ℝ) * D := by field_simp [hV0.ne']
    nlinarith [hrew]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ p ∈ PLayer D i,
      ‖(((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t‖ ≤
        1 / ((p : ℝ) ^ 2) + (C3BS * V / D) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hp_z : (p : ℝ) ≤ zLayer D i := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2
    have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
      have := Real.log_le_log hp0 hp_z; unfold zLayer at this; rwa [Real.log_exp] at this
    have hbs := hBS3 (2 * Real.log (p : ℝ)) (by linarith) (by linarith)
    have hdiff : |Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))| ≤
        Real.exp (-(4 * Real.log (p : ℝ))) + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have heq : Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ)) =
          Real.exp (-(4 * Real.log (p : ℝ))) -
            (gwWeight η h (2 * Real.log (p : ℝ)) -
              (Real.exp (-(η * (2 * Real.log (p : ℝ)))) - Real.exp (-(2 * (2 * Real.log (p : ℝ)))))) := by
        have h1 : η * (2 * Real.log (p : ℝ)) = 2 * η * Real.log (p : ℝ) := by ring
        have h2 : 2 * (2 * Real.log (p : ℝ)) = 4 * Real.log (p : ℝ) := by ring
        rw [h1, h2]; ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Real.exp_pos _)]; linarith
    have hexp4 : Real.exp (-(4 * Real.log (p : ℝ))) / (2 * (p : ℝ)) ≤ 1 / ((p : ℝ) ^ 2) := by
      have h1 : Real.exp (-(4 * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 4 := by
        rw [Real.exp_neg, show 4 * Real.log (p : ℝ) = ((4 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]
      rw [h1, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have hp24 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := pow_le_pow_right₀ hp1 (by norm_num)
      have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 * (2 * (p : ℝ)) := by nlinarith [pow_nonneg hp0.le 4]
      linarith
    rw [norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one,
      show (1 : DirichletCharacter ℂ 1) ((p ^ 2 : ℕ) : ZMod 1) = 1 by
        rw [Subsingleton.elim ((p ^ 2 : ℕ) : ZMod 1) 1, map_one],
      norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 2 * (p : ℝ))]
    calc |Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))| / (2 * (p : ℝ))
        ≤ (Real.exp (-(4 * Real.log (p : ℝ))) + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h))) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
      _ = Real.exp (-(4 * Real.log (p : ℝ))) / (2 * (p : ℝ)) +
          C3BS * ((1 + HLoss (η * h)) / h) * (Real.log (p : ℝ) / (p : ℝ)) := by field_simp [hp0.ne', hh0.ne']
      _ ≤ 1 / ((p : ℝ) ^ 2) + (C3BS * V / D) * (Real.log (p : ℝ) / (p : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1H_h hC3BS.le) (by positivity : 0 ≤ Real.log (p : ℝ) / (p : ℝ))
          linarith [hexp4, h2, show C3BS * (V / D) * (Real.log (p : ℝ) / (p : ℝ)) = C3BS * V / D * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq1 : ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (sum_inv_sq_le_one _)
  have hlog1 : ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (D / L ^ 4) := by
    have h1 := sum_log_div_prime_le_z (Real.one_le_exp (by positivity : 0 ≤ D / L ^ 4))
    rw [Real.log_exp] at h1
    have hsub : PLayer D i ⊆ (Finset.Icc 2 ⌊Real.exp (D / L ^ 4)⌋₊).filter Nat.Prime := fun p hp => hp
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)).trans h1
  have hpart2 : (C3BS * V / D) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 10 * C3BS := by
    refine (mul_le_mul_of_nonneg_left hlog1 (by positivity)).trans ?_
    have heq : C3BS * V / D * (5 * (D / L ^ 4)) = C3BS * (5 * V / L ^ 4) := by field_simp [hD0.ne', hL0.ne']
    rw [heq]
    have hV_L4 : 5 * V / L ^ 4 ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hV_hi, hLi, hL2, hL4eq]
    nlinarith
  linarith

private lemma zeta_long_sq_le {C2BS D η V : ℝ} {i J : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hη0 : 0 < η) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V)))))
    (t : ℝ) :
    -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (((J : ℝ) * (D / V)) / 2)⌋₊).filter Nat.Prime,
      gwTerm (1 : DirichletCharacter ℂ 1) η ((J : ℝ) * (D / V)) t (p ^ 2)).re ≤
      C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log (LLayer D i)) := by
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  set S_sq := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_w : H1 / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, heq] using hJH
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]; nlinarith [div_pos hD0 hV0]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hterm : ∀ p ∈ S_sq,
      ‖gwTerm (1 : DirichletCharacter ℂ 1) η h t (p ^ 2)‖ ≤
        (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by
      have := Real.log_le_log hp0 hp_eh2; rw [Real.log_exp] at this; linarith
    have hbs := hBS2 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    have hgw_ub : gwWeight η h (2 * Real.log (p : ℝ)) ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) := by
      refine hbs.2.trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
      have h1m : 1 - 2 * Real.log (p : ℝ) / h ≤ 1 := by linarith [div_nonneg (show 0 ≤ 2 * Real.log (p : ℝ) by linarith) hh0.le]
      have h1 : 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤ 2 * Real.log (p : ℝ) / h * H1 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1m) hH1_pos.le
      have h2 : 2 * Real.log (p : ℝ) / h * H1 ≤ 2 * Real.log (p : ℝ) / w := by
        rw [show 2 * Real.log (p : ℝ) / h * H1 = 2 * Real.log (p : ℝ) * (H1 / h) by ring, div_eq_mul_inv (2 * Real.log (p : ℝ)) w]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hH1_w) (by linarith)
      change 1 + 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤ 1 + 2 * Real.log (p : ℝ) / w
      linarith
    rw [gwTerm_prime_sq_local _ hpr, norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one,
      show (1 : DirichletCharacter ℂ 1) ((p ^ 2 : ℕ) : ZMod 1) = 1 by
        rw [Subsingleton.elim ((p ^ 2 : ℕ) : ZMod 1) 1, map_one],
      norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hbs.1 (by positivity))]
    calc gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ))
        ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) / (2 * (p : ℝ)) := div_le_div_of_nonneg_right hgw_ub (by positivity)
      _ = (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by field_simp [hp0.ne', hw0.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv_sum : ∑ p ∈ S_sq, (p : ℝ)⁻¹ ≤ 6 + 2 * (J : ℝ) + 6 * Real.log L := by
    let a' : ℝ := max (1 / 2 : ℝ) (D / L ^ 4)
    have ha'0 : 0 < a' := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    by_cases ha'_le : a' ≤ h / 2
    · have hsub : S_sq ⊆ primeBlock a' (h / 2) := fun p hp => by
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        rw [mem_primeBlock]
        have hp_gt : zLayer D i < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
        have hp_le : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
        have hlp_gt : D / L ^ 4 < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hp_gt; rwa [Real.log_exp] at this
        have hlp_half : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
          have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2p, Real.log_two_gt_d9]
        refine ⟨hpr, max_lt hlp_half hlp_gt, ?_⟩
        have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le; rwa [Real.log_exp] at this
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_prime_block_le ha'0 ha'_le)
      have hratio : (h / 2) / a' ≤ (J : ℝ) * L ^ 3 := by
        have hdiv_le : (h / 2) / a' ≤ (h / 2) / (D / L ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right ..)
        have heq : (h / 2) / (D / L ^ 4) = ((J : ℝ) * L ^ 4) / (2 * V) := by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hL0.ne']
        refine hdiv_le.trans ?_
        rw [heq, div_le_iff₀ (by positivity)]
        nlinarith [hV_lo, show (0 : ℝ) < (J : ℝ) * L ^ 3 by positivity, show (J : ℝ) * L ^ 4 = (J : ℝ) * L ^ 3 * L by ring]
      have hlog_r : Real.log ((h / 2) / a') ≤ (J : ℝ) + 3 * Real.log L := by
        have h1' := Real.log_le_log (by positivity) hratio
        rw [Real.log_mul hJ0.ne' (by positivity), Real.log_pow] at h1'
        have hlogJ : Real.log (J : ℝ) ≤ (J : ℝ) := by linarith [Real.log_le_sub_one_of_pos hJ0]
        push_cast at h1'; linarith
      have h1a' : 1 / a' ≤ 2 := by rw [div_le_iff₀ ha'0]; linarith [le_max_left (1 / 2 : ℝ) (D / L ^ 4)]
      have hlog4 : Real.log 4 ≤ 2 := by
        have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hbr_nn : 0 ≤ 1 / a' + Real.log ((h / 2) / a') :=
        add_nonneg (by positivity) (Real.log_nonneg ((one_le_div ha'0).mpr ha'_le))
      have hmul := mul_le_mul hlog4 (show 1 / a' + Real.log ((h / 2) / a') ≤ 2 + (J : ℝ) + 3 * Real.log L by linarith) hbr_nn (by norm_num)
      linarith [h1, hmul]
    · have hempty : S_sq = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        have hp_gt : zLayer D i < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
        have hp_le : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
        have hlp_gt : D / L ^ 4 < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hp_gt; rwa [Real.log_exp] at this
        have hlp_half : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
          have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2p, Real.log_two_gt_d9]
        have hlp_le : Real.log (p : ℝ) ≤ h / 2 := by
          have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le; rwa [Real.log_exp] at this
        have : a' < Real.log (p : ℝ) := max_lt hlp_half hlp_gt
        linarith
      rw [hempty, Finset.sum_empty]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L), hJ0]
  have hlog_sum : ∑ p ∈ S_sq, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (h / 2) := by
    have hsub : S_sq ⊆ (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2⟩
    have h1 := sum_log_div_prime_le_z (Real.one_le_exp (by linarith : 0 ≤ h / 2))
    rw [Real.log_exp] at h1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)).trans h1
  have hpart1 : (C2BS / 2) * ∑ p ∈ S_sq, (p : ℝ)⁻¹ ≤ C2BS * (3 + (J : ℝ) + 3 * Real.log L) := by
    have := mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ C2BS / 2); linarith
  have hpart2 : (C2BS / w) * ∑ p ∈ S_sq, Real.log (p : ℝ) / (p : ℝ) ≤ C2BS * (3 * (J : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_sum (div_nonneg hC2BS.le hw0.le)
    have heq : (C2BS / w) * (5 * (h / 2)) = C2BS * ((5 / 2 : ℝ) * (J : ℝ)) := by dsimp [h]; field_simp [hw0.ne']
    rw [heq] at hm; nlinarith [hC2BS, hJ0]
  linarith

private lemma zeta_flag_true_num_tail {D c η : ℝ} {i : ℕ}
    (hD : 10 ≤ D) (hc : 0 < c) (hη_lo : c / D ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer D i) :
    ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ zLayer D i < (p : ℝ)) →
      ∑ p ∈ F, (p : ℝ) ^ (-(1 + 2 * η)) ≤ 10 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
  intro F hF
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  rw [← Finset.sum_filter_add_sum_filter_not F (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)]
  have hpart2 : ∑ p ∈ F.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤ 2 :=
    sum_prime_tail_damped_le hη0 hη_hi _ fun p hp => by
      obtain ⟨hpF, hgt⟩ := Finset.mem_filter.mp hp
      exact ⟨(hF p hpF).1, lt_of_not_ge hgt⟩
  have hpart1 : ∑ p ∈ F.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
      6 + 8 * Real.log L + 2 * |Real.log c| := by
    let a' : ℝ := max (1 / 2 : ℝ) (D / L ^ 4)
    have ha'0 : 0 < a' := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    by_cases hcmp : a' ≤ 1 / η
    · have hsub : F.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) ⊆ primeBlock a' (1 / η) := fun p hp => by
        obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
        rw [mem_primeBlock]
        have hgt := Real.log_lt_log (Real.exp_pos _) (hF p hpF).2
        rw [Real.log_exp] at hgt
        have hlp_half : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
          have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hF p hpF).1.two_le
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2p, Real.log_two_gt_d9]
        exact ⟨(hF p hpF).1, max_lt hlp_half hgt, hle⟩
      have hterm : ∀ p ∈ F.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η),
          (p : ℝ) ^ (-(1 + 2 * η)) ≤ (p : ℝ)⁻¹ := fun p hp => by
        have hpr := (hF p (Finset.mem_filter.mp hp).1).1
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
        calc (p : ℝ) ^ (-(1 + 2 * η)) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      have h1 := (Finset.sum_le_sum hterm).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_prime_block_le ha'0 hcmp))
      have hratio : (1 / η) / a' ≤ L ^ 4 / c := by
        have hdiv_le : (1 / η) / a' ≤ (1 / η) / (D / L ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right ..)
        refine hdiv_le.trans ?_
        have hden : c / L ^ 4 ≤ η * (D / L ^ 4) := by
          have hm := mul_le_mul_of_nonneg_right hη_lo (by positivity : 0 ≤ D / L ^ 4)
          refine le_trans ?_ hm; field_simp [hD0.ne', hL0.ne']; exact le_rfl
        rw [show (1 / η) / (D / L ^ 4) = 1 / (η * (D / L ^ 4)) by ring, div_le_div_iff₀ (by positivity) hc]
        have heq : 1 * c = (c / L ^ 4) * L ^ 4 := by field_simp [hL0.ne']
        nlinarith [mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ L ^ 4)]
      have hl := Real.log_le_log (by positivity) hratio
      rw [Real.log_div (by positivity) hc.ne', Real.log_pow] at hl
      have hnegc : -Real.log c ≤ |Real.log c| := neg_le_abs _
      have h1a' : 1 / a' ≤ 2 := by rw [div_le_iff₀ ha'0]; linarith [le_max_left (1 / 2 : ℝ) (D / L ^ 4)]
      have hlog4 : Real.log 4 ≤ 2 := by
        have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hbr_nn : 0 ≤ 1 / a' + Real.log ((1 / η) / a') :=
        add_nonneg (by positivity) (Real.log_nonneg ((one_le_div ha'0).mpr hcmp))
      have hmul := mul_le_mul hlog4 (show 1 / a' + Real.log ((1 / η) / a') ≤ 2 + 4 * Real.log L + |Real.log c| by push_cast at hl; linarith) hbr_nn (by norm_num)
      linarith [h1, hmul]
    · have hempty : F.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨hpF, hle⟩ := Finset.mem_filter.mp hp
        have hgt := Real.log_lt_log (Real.exp_pos _) (hF p hpF).2
        rw [Real.log_exp] at hgt
        have hlp_half : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
          have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hF p hpF).1.two_le
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2p, Real.log_two_gt_d9]
        have : a' < Real.log (p : ℝ) := max_lt hlp_half hgt
        linarith
      rw [hempty, Finset.sum_empty]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L), abs_nonneg (Real.log c)]
  linarith

private lemma zeta_gw_algebraic_decomp {D η w h ε t : ℝ} {i J : ℕ} (hD : 10 ≤ D) :
    let χ : DirichletCharacter ℂ 1 := 1
    (-(∑ p ∈ PLong0 D w i, gwTerm χ η h t p) = dirEval 1 χ t (ULong0 D η w h i)) ∧
    (∀ j ∈ Finset.Ico 1 J, -(∑ p ∈ PLongJ w j, gwTerm χ η h t p) = dirEval 1 χ t (ULongJ η w h j)) ∧
    (-(∑ p ∈ PLayer D i, gwTerm χ η h t p) -
        (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod 1) * dirWave p t) =
      dirEval 1 χ t (UOv D η h i) +
      ∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) * χ (p : ZMod 1) * dirWave p t) ∧
    ((∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) * χ (p : ZMod 1) * dirWave p t).re ≤ 1) ∧
    (SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod 1) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t)) := by
  intro χ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ULong0 dLong gwTerm; rw [dirEval_finset_sum]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hlp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    rw [dirEval_single, ArithmeticFunction.vonMangoldt_apply_prime hpr,
      show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by field_simp [hlp0.ne', (Real.sqrt_pos.mpr (by exact_mod_cast hpr.pos : (0 : ℝ) < p)).ne']]
    push_cast; ring
  · intro j _
    unfold ULongJ dLong gwTerm; rw [dirEval_finset_sum]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_primeBlock.mp hp).1
    have hlp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    rw [dirEval_single, ArithmeticFunction.vonMangoldt_apply_prime hpr,
      show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by field_simp [hlp0.ne', (Real.sqrt_pos.mpr (by exact_mod_cast hpr.pos : (0 : ℝ) < p)).ne']]
    push_cast; ring
  · unfold UOv dOv gwTerm; rw [dirEval_finset_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hamp : primeAmp η p = Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by
      unfold primeAmp; rw [Real.rpow_def_of_pos hp0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_sub]; congr 1; ring
    rw [dirEval_single, ArithmeticFunction.vonMangoldt_apply_prime hpr, hamp,
      show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by field_simp [hlp0.ne', (Real.sqrt_pos.mpr hp0).ne']]
    push_cast; ring
  · refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ p ∈ PLayer D i, ‖((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod 1) * dirWave p t‖ ≤ ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2; have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [norm_mul, norm_mul, norm_dirWave hpr.one_le, mul_one,
        show χ (p : ZMod 1) = 1 by rw [Subsingleton.elim (p : ZMod 1) 1, map_one], norm_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp2 : Real.exp (-(2 * Real.log (p : ℝ))) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.exp_neg, show 2 * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]
      rw [hexp2]; exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hpr.one_le))
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans (sum_inv_sq_le_one _))
  · unfold SVal
    have hQ_disj := QLayer_pairwise_disjoint hD i
    have hQ_cov := QLayer_cover_PLayer hD i
    have hsum_B : ∀ j ∈ Finset.range (i + 1), dirEval 1 χ t (BPoly D η ε j) =
        (∑ p ∈ QLayer D j, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod 1) * dirWave p t) +
        (∑ p ∈ QLayer D j, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t) := fun j _ => by
      unfold BPoly layerBPoly
      rw [dirEval_finset_sum]
      simp_rw [dirEval_add, dirEval_single]
      rw [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hsum_B, Finset.sum_add_distrib]
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.range (i + 1)) : Set ℕ) (QLayer D) := by
      intro a ha b hb hab
      have h1 := List.pairwise_iff_getElem.mp hQ_disj
      have ha' : a < ((List.range (i + 1)).map (QLayer D)).length := by simp [Finset.mem_range.mp ha]
      have hb' : b < ((List.range (i + 1)).map (QLayer D)).length := by simp [Finset.mem_range.mp hb]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · simpa using h1 a b ha' hb' hlt
      · exact (by simpa using h1 b a hb' ha' hgt : Disjoint (QLayer D b) (QLayer D a)).symm
    have hbiu : (Finset.range (i + 1)).biUnion (QLayer D) = PLayer D i := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hp⟩; exact QLayer_subset_PLayer hD (Nat.lt_succ_iff.mp hj) hp
      · intro hp
        obtain ⟨Q, hQ_mem, hpQ⟩ := hQ_cov p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ_mem
        exact ⟨j, List.mem_range.mp hj, hpQ⟩
    rw [← Finset.sum_biUnion hdisj_fin, ← Finset.sum_biUnion hdisj_fin, hbiu]

private lemma zeta_sq_comb_false (D η h t : ℝ) (i : ℕ) (χ : DirichletCharacter ℂ 1) :
    -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re =
      (∑ p ∈ PLayer D i, (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re := by
  have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
      (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t) =
      ∑ p ∈ PLayer D i, (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [gwTerm_prime_sq_local χ hpr, primeAmp_sq_eq_exp_div_local hpr.pos]; push_cast; ring
  simpa only [Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce

private lemma zeta_sq_comb_true (D η h t : ℝ) (i : ℕ) (χ : DirichletCharacter ℂ 1) :
    -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re +
      (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod 1)) ^ 2 * dirWave p (2 * t)).re =
      (∑ p ∈ PLayer D i, (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re := by
  have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
      (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t) +
      (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod 1)) ^ 2 * dirWave p (2 * t)) =
      ∑ p ∈ PLayer D i, (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hχ2 : (χ (p : ZMod 1)) ^ 2 = χ ((p ^ 2 : ℕ) : ZMod 1) := by push_cast; rw [map_pow]
    have hdw2 : dirWave p (2 * t) = dirWave (p ^ 2) t := by
      unfold dirWave
      have hp0r : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpr.ne_zero),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast pow_ne_zero 2 hpr.ne_zero)]
      have hlog : Complex.log ((p ^ 2 : ℕ) : ℂ) = 2 * Complex.log (p : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0r.le]
        push_cast; rw [Real.log_pow]; push_cast; ring
      rw [hlog]; congr 1; push_cast; ring
    have hrp_sq : (p : ℝ) ^ (-(1 + 2 * η)) = (primeAmp η p) ^ 2 := by
      unfold primeAmp; have hp0r : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0r.le]; congr 1; push_cast; ring
    rw [gwTerm_prime_sq_local χ hpr, hrp_sq, primeAmp_sq_eq_exp_div_local hpr.pos, hχ2, hdw2]; push_cast; ring
  simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using congrArg Complex.re hce

private lemma zeta_gw_sum_eq (χ : DirichletCharacter ℂ 1) (η h t : ℝ) :
    (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n := by
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  have hln0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hln_le : Real.log (n : ℝ) ≤ h := (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))).mpr
    ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
  unfold gwTerm gwWeight dirWave
  rw [abs_of_pos hln0, ite_eq_left hln_le]

private lemma zeta_residual_deterministic_le (hRH : RiemannHypothesis)
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (T b η h t : ℝ), 10 ≤ T → 0 < b → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log T →
      t ∈ Icc T (T + b) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((1 : ℝ) * (2 + |t|));
      let bw (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((bw (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * (-Real.log (1 - Real.exp (-(η * h))))) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h) * (1 + (-Real.log (1 - Real.exp (-(η * h))))))
    {T b η c V : ℝ} {i J : ℕ}
    (hT : 10 ≤ T) (hb0 : 0 < b) (hbT : b ≤ T) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((1 : ℝ) * T))
    (hη_lo : c / Real.log ((1 : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((1 : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((1 : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((1 : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((1 : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hJ_le_V : (J : ℝ) ≤ 4 * V)
    (flag : Bool) (t : ℝ) (ht : t ∈ Icc T (T + b)) :
    let D : ℝ := Real.log ((1 : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let χ : DirichletCharacter ℂ 1 := 1
    RVal flag D η i χ t ≤
      (1 - 2 / (J : ℝ)) * V +
      (dirEval 1 χ t (UOv D η h i)).re +
      (dirEval 1 χ t (ULong0 D η w h i)).re +
      (∑ j ∈ Finset.Ico 1 J, (dirEval 1 χ t (ULongJ η w h j)).re) +
      (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
        (1 + (J : ℝ) + Real.log (LLayer D i)) := by
  intro D w h χ
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hD_eq : D = Real.log T := by dsimp [D]; rw [one_mul]
  have hh4 : h ≤ 4 * Real.log T := by
    rw [← hD_eq]; dsimp [h, w]; rw [show (J : ℝ) * (D / V) = ((J : ℝ) / V) * D by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hV0).mpr hJ_le_V) hD0.le
  have hGW_inst := hGW T b η h t hT hb0 hη0 (by linarith) hh0 hh4 ht
  dsimp only at hGW_inst; rw [zeta_gw_sum_eq χ η h t] at hGW_inst
  set H1 : ℝ := HLoss (η * h)
  have hH1_eq : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
  rw [hH1_eq] at hGW_inst; change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ _ at hGW_inst
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ (J : ℝ) - 2 := by
    have heq : η * h = η * Real.log ((1 : ℝ) * T) * (J : ℝ) / V := by dsimp [h, w, D]; ring
    dsimp [H1]; rw [heq]; exact hJH
  have hDt_term : Real.log ((1 : ℝ) * (2 + |t|)) * H1 / h ≤ (1 - 2 / (J : ℝ)) * V + 8 := by
    have h2t : (1 : ℝ) * (2 + |t|) ≤ 3 * T := by
      rw [one_mul, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    have hlog_le : Real.log ((1 : ℝ) * (2 + |t|)) ≤ D + 2 := by
      have h1 := Real.log_le_log (by positivity) h2t
      rw [one_mul] at h1 ⊢
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hD_eq]
    have hH1_div : H1 / h ≤ (1 - 2 / (J : ℝ)) * V / D := by
      dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) hD0]
      have hrew : (1 - 2 / (J : ℝ)) * V * ((J : ℝ) * (D / V)) = ((J : ℝ) - 2) * D := by field_simp [hJ0.ne', hV0.ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_right hH1_le hD0.le
    have h2H : 2 * H1 / h ≤ 8 := by
      have hL2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
      have h1 : 2 * (1 - 2 / (J : ℝ)) * V / D ≤ 8 := by
        rw [div_le_iff₀ hD0]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hJ0]
      have h2 := mul_le_mul_of_nonneg_left hH1_div (by norm_num : (0 : ℝ) ≤ 2)
      linarith [h1, h2, show 2 * (H1 / h) = 2 * H1 / h by ring,
        show 2 * ((1 - 2 / (J : ℝ)) * V / D) = 2 * (1 - 2 / (J : ℝ)) * V / D by ring]
    have hD_part : D * (H1 / h) ≤ (1 - 2 / (J : ℝ)) * V := by
      have hm := mul_le_mul_of_nonneg_left hH1_div hD0.le
      rwa [mul_div_cancel₀ _ hD0.ne'] at hm
    have h1 := mul_le_mul_of_nonneg_right hlog_le (div_nonneg hH1_pos.le hh0.le)
    rw [mul_div_assoc]
    linarith [h1, hD_part, h2H, show (D + 2) * (H1 / h) = D * (H1 / h) + 2 * H1 / h by ring]
  have hh_ge1 : 1 ≤ h := by
    have hL2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
    dsimp [h, w]; rw [show (J : ℝ) * (D / V) = (J : ℝ) * D / V by ring, one_le_div hV0]; nlinarith
  have hCGW_term : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 9 * CGW * (1 + (J : ℝ)) := by
    have h1 : H1 / h ≤ (J : ℝ) := (div_le_self hH1_pos.le hh_ge1).trans (by linarith)
    have h2 : (1 + H1) / h ^ 2 ≤ 1 + (J : ℝ) := (div_le_self (by linarith) (by nlinarith)).trans (by linarith)
    nlinarith
  have hBS_h := hBS η h hη0 (by linarith) hh0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  have hsplit := zeta_gw_split_aux (i := i) (J := J) (η := η) (t := t) hD hw0 hz_w hJ4; dsimp only at hsplit
  obtain ⟨hlong0_eq, hlongJ_eq, hlin_short_eq, hlin_err_le, hS_decomp⟩ :=
    zeta_gw_algebraic_decomp (D := D) (η := η) (w := w) (h := h) (ε := ε) (t := t) (i := i) (J := J) hD
  have hshort_sq_le := zeta_short_sq_le hC3BS hD hLi hV_hi hJ4 hη0 hJH hV0 (fun y hy hyh => (hBS_h y hy hyh).2.2) t
  have hlong_sq_le := zeta_long_sq_le hC2BS hD hLi hV_lo hV_hi hJ4 hη0 hJH (fun y hy hyh => let h' := hBS_h y hy hyh; ⟨h'.1, h'.2.1⟩) t
  have hhi_le := zeta_higher_pow_le hC2BS hη0 hh0 hH1_le
    (fun y hy hyh => let h' := hBS_h y hy hyh; ⟨h'.1, h'.2.1⟩) t
  have hNZ := LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t
  unfold RVal; rw [YVal_eq_neg_log_add_of_nz flag χ hη0 t hNZ]
  have hre_split : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re =
      -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re - (∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re -
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime, gwTerm χ η h t (p ^ 2)).re -
      (∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
        (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2), gwTerm χ η h t n).re := by
    rw [hsplit]; simp only [Complex.add_re]; ring
  have hre_long0 : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re = (dirEval 1 χ t (ULong0 D η w h i)).re := by
    rw [← Complex.neg_re, hlong0_eq]
  have hre_longJ : -(∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re =
      ∑ j ∈ Finset.Ico 1 J, (dirEval 1 χ t (ULongJ η w h j)).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [← Complex.neg_re, hlongJ_eq j hj]
  have hre_lin : -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod 1) * dirWave p t).re =
      (dirEval 1 χ t (UOv D η h i)).re +
      (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) * χ (p : ZMod 1) * dirWave p t).re := by
    simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using congrArg Complex.re hlin_short_eq
  have hS_re : (SVal D η ε i χ t).re =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod 1) * dirWave p t).re +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod 1) * dirWave (p ^ 2) t).re := by
    rw [hS_decomp, Complex.add_re]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith); have habs_c : 0 ≤ |Real.log c| := abs_nonneg _
  cases flag
  · dsimp only [ε] at hS_re; simp only [Bool.false_eq_true, ite_false, add_zero] at hS_re ⊢
    have hsq_comb := zeta_sq_comb_false D η h t i χ
    have hC_ge : 8 + 9 * CGW * (1 + (J : ℝ)) + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hH1_eq, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]
  · dsimp only [ε] at hS_re; simp only [ite_true] at hS_re ⊢
    have hnum := log_norm_LFunction_sq_le (t := t) χ hη0 hη_hi (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D / L ^ 4))
      (zeta_flag_true_num_tail hD hc hη_lo hη_hi hLi)
    change Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤
      (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod 1)) ^ 2 * dirWave p (2 * t)).re +
      (10 + 8 * Real.log L + 2 * |Real.log c|) + 5 at hnum
    have hsq_comb := zeta_sq_comb_true D η h t i χ
    have hC_ge : 8 + 9 * CGW * (1 + (J : ℝ)) + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) +
        (10 + 8 * Real.log L + 2 * |Real.log c| + 5) ≤
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) := by
      nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn, habs_c]
    linarith only [hGW_inst, hH1_eq, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb, hnum,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]

private lemma zeta_residual_cover (hRH : RiemannHypothesis)
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (T b η h t : ℝ), 10 ≤ T → 0 < b → 0 < η → η ≤ 1 → 0 < h → h ≤ 4 * Real.log T →
      t ∈ Icc T (T + b) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((1 : ℝ) * (2 + |t|));
      let bw (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((bw (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
            (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * (-Real.log (1 - Real.exp (-(η * h))))) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
          C3BS * (y / h) * (1 + (-Real.log (1 - Real.exp (-(η * h))))))
    {T b η c V : ℝ} {i J : ℕ}
    (hT : 10 ≤ T) (hb0 : 0 < b) (hbT : b ≤ T) (hc : 0 < c)
    (hD : 10 ≤ Real.log ((1 : ℝ) * T))
    (hη_lo : c / Real.log ((1 : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((1 : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((1 : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((1 : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((1 : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hJ_le_V : (J : ℝ) ≤ 4 * V)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((1 : ℝ) * T)) i)) ≤ V / (J : ℝ))
    (flag : Bool) (t : ℝ) (ht : t ∈ Icc T (T + b))
    (hR : V < RVal flag (Real.log ((1 : ℝ) * T)) η i (1 : DirichletCharacter ℂ 1) t) :
    let D : ℝ := Real.log ((1 : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let χ : DirichletCharacter ℂ 1 := 1
    V / (16 * (J : ℝ)) < ‖dirEval 1 χ t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖dirEval 1 χ t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval 1 χ t (ULongJ η w h j)‖ := by
  intro D w h χ
  have hdet := zeta_residual_deterministic_le hRH hCGW hC2BS hC3BS hGW hBS hT hb0 hbT hc hD hη_lo hη_hi
    hLi hV_lo hV_hi hJ4 hJH hJ_le_V flag t ht
  dsimp only at hdet
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hV0 : 0 < V := by linarith
  have hsumJ : ∑ j ∈ Finset.Ico 1 J, (dirEval 1 χ t (ULongJ η w h j)).re ≤ V / (8 * (J : ℝ)) := by
    have hle1 : ∑ j ∈ Finset.Ico 1 J, (dirEval 1 χ t (ULongJ η w h j)).re ≤
        (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => (Complex.re_le_norm _).trans ((h3 j hj).trans_eq ?_)
      ring
    have hsum_inv : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
      have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
        refine Finset.sum_bij (fun j _ => J - j) ?_ ?_ ?_ ?_
        · intro j hj; obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j1 hj1 j2 hj2 heq
          have := (Finset.mem_Ico.mp hj1).2; have := (Finset.mem_Ico.mp hj2).2; omega
        · intro k hk; obtain ⟨hk1, hkJ⟩ := Finset.mem_Icc.mp hk
          exact ⟨J - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hsplit : Finset.Icc 1 (J - 1) = insert 1 (Finset.Icc 2 (J - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      linarith [sum_inv_sq_le_one (J - 1)]
    refine hle1.trans ((mul_le_mul_of_nonneg_left hsum_inv (by positivity)).trans_eq ?_)
    ring
  have h1re : (dirEval 1 χ t (UOv D η h i)).re ≤ V / (16 * (J : ℝ)) := (Complex.re_le_norm _).trans h1
  have h2re : (dirEval 1 χ t (ULong0 D η w h i)).re ≤ V / (16 * (J : ℝ)) := (Complex.re_le_norm _).trans h2
  have hcomb : (1 - 2 / (J : ℝ)) * V + V / (16 * (J : ℝ)) + V / (16 * (J : ℝ)) + V / (8 * (J : ℝ)) + V / (J : ℝ) =
      V - (3 / 4 : ℝ) * (V / (J : ℝ)) := by ring
  have hpos : 0 < V / (J : ℝ) := div_pos hV0 hJ0
  linarith

/-! ### Section 4: Unified arbitrary-`r > 0`, arbitrary-`q` halving-tree engine -/

private lemma dirSmooth_linear_sum_local {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) :
    DirSmooth (∑ p ∈ Q, Finsupp.single p (d p)) Q :=
  dirSmooth_lin_sum hQ d

private lemma dirSuppBound_UOv_local (D η h : ℝ) (i : ℕ) :
    DirSuppBound (UOv D η h i) (zLayer D i) := by
  refine dirSuppBound_finset_sum (PLayer D i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma dirSuppBound_ULong0_local (D η w h : ℝ) (i : ℕ) :
    DirSuppBound (ULong0 D η w h i) (Real.exp w) := by
  refine dirSuppBound_finset_sum (PLong0 D w i) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2⟩

private lemma dirSuppBound_ULongJ_local (η w h : ℝ) (j : ℕ) :
    DirSuppBound (ULongJ η w h j) (Real.exp (((j + 1 : ℕ) : ℝ) * w)) := by
  refine dirSuppBound_finset_sum (PLongJ w j) _ fun p hp => ?_
  intro n hn
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  have hmb := mem_primeBlock.mp hp
  refine ⟨hmb.1.one_le, ?_⟩
  simpa [Real.exp_log (by exact_mod_cast hmb.1.pos : (0 : ℝ) < p)] using Real.exp_le_exp.mpr hmb.2.2

private lemma PLong0_disjoint_PLayer_local (D w : ℝ) (i : ℕ) : Disjoint (PLayer D i) (PLong0 D w i) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega

private lemma PLongJ_disjoint_PLayer_local {D w : ℝ} {i j : ℕ} (hz_w : D / (LLayer D i) ^ 4 < w) (hj : 1 ≤ j) :
    Disjoint (PLayer D i) (PLongJ w j) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  have h1 := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := mem_primeBlock.mp hp2
  have hlp : Real.log (p : ℝ) ≤ D / (LLayer D i) ^ 4 := by
    have h1' : (p : ℝ) ≤ Real.exp (D / (LLayer D i) ^ 4) := h1
    have := Real.log_le_log (by exact_mod_cast h2.1.pos) h1'; rwa [Real.log_exp] at this
  have hw0 : 0 < w := ((Real.log_pos (by exact_mod_cast h2.1.one_lt)).trans_le hlp).trans hz_w
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [h2.2.1]

private lemma BPoly_support_ge_one_local {D η ε : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := fun n hn =>
  (layerBPoly_smooth (P := PLayer D j) (Q := QLayer D j) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (QLayer_subset_PLayer hD le_rfl) η ε n hn).1

private lemma BPolyLin_suppBound_local {D η : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    DirSuppBound (BPolyLin D η j) (zLayer D j) := by
  refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp (QLayer_subset_PLayer hD le_rfl hp)
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

private lemma PLayer_pred_disjoint_QLayer_local {D : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    Disjoint (PLayer D (i - 1)) (QLayer D i) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  unfold QLayer at hp2; rw [ite_eq_right (by omega : i ≠ 0)] at hp2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega

private lemma integrableOn_ite_cont {a b' : ℝ} {f : ℝ → ℝ} {P : ℝ → Prop} [DecidablePred P]
    (hf : Continuous f) (hP : MeasurableSet {t : ℝ | P t}) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc a b') := by
  have heq : (fun t => if P t then f t else 0) = Set.indicator {t : ℝ | P t} f := by ext t; simp [Set.indicator]
  rw [heq]; exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hP

private lemma hybridAvg_markov_of_mv {q : ℕ} {T b N τ : ℝ}
    (hb0 : 0 < b) (hN1 : 1 ≤ N)
    (hN_le : Real.log N ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hτ : 0 < τ) (P U : ℕ →₀ ℂ) (m : ℕ)
    (hP1 : ∀ n ∈ P.support, 1 ≤ n) (hU1 : ∀ n ∈ U.support, 1 ≤ n)
    (hsupp : DirSuppBound (dirMul P (dirPow U m)) N)
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' →
      hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2) :
    hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t U‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * (32 * Real.pi * ∑ n ∈ (dirMul P (dirPow U m)).support, ‖dirMul P (dirPow U m) n‖ ^ 2) := by
  have hPU1 : ∀ n ∈ (dirMul P (dirPow U m)).support, 1 ≤ n := fun n hn => (hsupp n hn).1
  have hpt : hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t U‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * hybridAvg q T b (fun χ t => ‖dirEval q χ t (dirMul P (dirPow U m))‖ ^ 2) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      exact integrableOn_ite_cont ((continuous_dirEval χ hP1).norm.pow 2)
        (isOpen_lt continuous_const (continuous_dirEval χ hU1).norm).measurableSet
    · intro χ _
      exact (continuous_const.mul ((continuous_dirEval χ hPU1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
    · intro χ _ t _
      have hUpow1 : ∀ n ∈ (dirPow U m).support, 1 ≤ n := by
        let M : ℝ := max 1 ((U.support.sup id : ℕ) : ℝ)
        have hM1 : 1 ≤ M := le_max_left _ _
        have hU_sb : DirSuppBound U M := fun k hk =>
          ⟨hU1 k hk, (Nat.cast_le.mpr (Finset.le_sup (f := id) hk)).trans (le_max_right _ _)⟩
        exact fun n hn => (dirSuppBound_pow hM1 hU_sb m n hn).1
      by_cases hgt : τ < ‖dirEval q χ t U‖
      · rw [ite_eq_left hgt, dirEval_mul χ t hP1 hUpow1,
          dirEval_pow χ t hU1 m, norm_mul, norm_pow, mul_pow]
        have h1 : 1 ≤ (1 / τ ^ 2) ^ m * (‖dirEval q χ t U‖ ^ m) ^ 2 := by
          rw [show (‖dirEval q χ t U‖ ^ m) ^ 2 = (‖dirEval q χ t U‖ ^ 2) ^ m by rw [← pow_mul, mul_comm, pow_mul],
            ← mul_pow]
          exact one_le_pow₀ (by rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hτ)]; nlinarith)
        calc ‖dirEval q χ t P‖ ^ 2 = ‖dirEval q χ t P‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖dirEval q χ t P‖ ^ 2 * ((1 / τ ^ 2) ^ m * (‖dirEval q χ t U‖ ^ m) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (1 / τ ^ 2) ^ m * (‖dirEval q χ t P‖ ^ 2 * (‖dirEval q χ t U‖ ^ m) ^ 2) := by ring
      · rw [ite_eq_right hgt]; positivity
  exact hpt.trans (mul_le_mul_of_nonneg_left (hMV _ N hN1 hN_le hsupp) (by positivity))

private lemma weighted_tail_thresholds_gen {CGW C2BS C3BS C2H V0 r θ c : ℝ}
    (hθ0 : 0 < θ) (hr0 : 0 < r) (hC2BS : 0 < C2BS) (_hC3BS : 0 < C3BS) (_hC2H : 0 < C2H) :
    let ρ : ℝ := r / θ
    let M : ℝ := max 1 r
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
    let Jmax (L : ℝ) : ℝ := (1 / ρ) * Real.log (2 * L)
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ L : ℝ, Ltail ≤ L →
        V0 ≤ L / 2 ∧
        C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
        (26 * M) / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
        (26 * M + 2) / L ^ 3 ≤ θ / 2 ∧
        1 / Real.log (L / 2) ≤ θ / 4 ∧
        1 ≤ (θ / 4) * (L / 2) ∧
        Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
        Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
        1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
        (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
  intro ρ M C_det Jmax
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hM1 : 1 ≤ M := le_max_left 1 r
  have hlog_div : ∀ k : ℕ, Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ k / L) atTop (𝓝 0) := fun k => by
    have ha := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 k one_ne_zero).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    have hb := ha.const_mul 2; rw [mul_zero] at hb
    refine hb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    simp only [Function.comp_def, id_eq, one_mul, add_zero]
    field_simp [(show L ≠ 0 by linarith)]
  have hlog3 : Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 3 / L) atTop (𝓝 0) := hlog_div 3
  have hlog2 : Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 2 / L) atTop (𝓝 0) := hlog_div 2
  have hlog1 : Tendsto (fun L : ℝ => Real.log (2 * L) / L) atTop (𝓝 0) := by simpa using hlog_div 1
  have hA : ∀ᶠ L : ℝ in atTop,
      V0 ≤ L / 2 ∧ (26 * M) / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
      (26 * M + 2) / L ^ 3 ≤ θ / 2 ∧ 1 / Real.log (L / 2) ≤ θ / 4 ∧ 1 ≤ (θ / 4) * (L / 2) := by
    filter_upwards [eventually_ge_atTop (max 100 (max (2 * V0) (max (8 / θ) (max (260 * M) (max ((52 * M + 4) / θ) (2 * Real.exp (4 / θ))))))),
      hlog1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with L hL hlt
    have hL100 : 100 ≤ L := (le_max_left ..).trans hL
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    refine ⟨by linarith [(le_max_left ..).trans ((le_max_right ..).trans hL)], ?_, ?_, ?_, ?_⟩
    · have hM_le : 260 * M ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL)))
      have hlogL : Real.log (2 * L) ≤ L := by rw [div_lt_iff₀ hL0] at hlt; linarith
      rw [div_le_div_iff₀ (by positivity) hlog2L_pos]
      have hL2 : L ^ 2 * L = L ^ 3 := by ring
      nlinarith [show 26 * M * Real.log (2 * L) ≤ 26 * M * L by nlinarith,
        show (1 / 10 : ℝ) * L ^ 3 = ((1 / 10 : ℝ) * L) * L ^ 2 by ring,
        show 26 * M ≤ (1 / 10 : ℝ) * L by linarith, show L ≤ L ^ 2 by nlinarith]
    · have hB : (52 * M + 4) / θ ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))))
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 52 * M + 4 ≤ θ * L := by have := mul_le_mul_of_nonneg_left hB hθ0.le; rwa [mul_div_cancel₀ _ hθ0.ne'] at this
      have hL3 : L ≤ L ^ 3 := by nlinarith [show L ≤ L ^ 2 by nlinarith]
      nlinarith
    · have hE : 2 * Real.exp (4 / θ) ≤ L := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))))
      have hlog : 4 / θ ≤ Real.log (L / 2) := by
        have := Real.log_le_log (Real.exp_pos (4 / θ)) (show Real.exp (4 / θ) ≤ L / 2 by linarith)
        rwa [Real.log_exp] at this
      rw [div_le_div_iff₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hθ0]) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hlog hθ0.le; rw [mul_div_cancel₀ _ hθ0.ne'] at this; linarith
    · have h8 : 8 / θ ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))
      have := mul_le_mul_of_nonneg_left h8 hθ0.le; rw [mul_div_cancel₀ _ hθ0.ne'] at this; linarith
  let Kbig : ℝ := max 1 (max (|C_det| * (2 + 1 / ρ) * (1 / ρ) * 4)
    (max (max (4 / ρ) (2 / ρ ^ 2)) (max (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14 * Real.exp ((2 / θ) * (r + 3)))
      (1024 * (1 / ρ) ^ 2 * C2H * 140 * C3BS ^ 2 * Real.exp ((2 / θ) * (r + 3))))))
  have hKbig0 : 0 < Kbig := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hB : ∀ᶠ L : ℝ in atTop,
      C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
      Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
      Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)) := by
    filter_upwards [eventually_ge_atTop (100 : ℝ),
      hlog3.eventually (gt_mem_nhds (div_pos one_pos hKbig0)),
      hlog2.eventually (gt_mem_nhds (div_pos one_pos hKbig0))] with L hL hlt3 hlt2
    have hL0 : 0 < L := by linarith
    have hlog2L_ge1 : 1 ≤ Real.log (2 * L) := by
      have h1 : Real.exp 1 ≤ 2 * L := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have hJpos : 0 < Jmax L := mul_pos (div_pos one_pos hρ0) (by linarith)
    have h2 : Kbig * (Real.log (2 * L)) ^ 2 ≤ L := by
      have ha := (div_lt_iff₀ hL0).mp hlt2
      have hb := mul_le_mul_of_nonneg_left ha.le hKbig0.le
      rwa [← mul_assoc, mul_one_div_cancel hKbig0.ne', one_mul] at hb
    have h3 : Kbig * (Real.log (2 * L)) ^ 3 ≤ L := by
      have ha := (div_lt_iff₀ hL0).mp hlt3
      have hb := mul_le_mul_of_nonneg_left ha.le hKbig0.le
      rwa [← mul_assoc, mul_one_div_cancel hKbig0.ne', one_mul] at hb
    have hK1 : |C_det| * (2 + 1 / ρ) * (1 / ρ) * 4 ≤ Kbig := (le_max_left ..).trans (le_max_right ..)
    have hK2 : 4 / ρ ≤ Kbig := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have hK2sq : 2 / ρ ^ 2 ≤ Kbig := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have hK3 : 2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14 * Real.exp ((2 / θ) * (r + 3)) ≤ Kbig :=
      (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have hK4 : 1024 * (1 / ρ) ^ 2 * C2H * 140 * C3BS ^ 2 * Real.exp ((2 / θ) * (r + 3)) ≤ Kbig :=
      (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hJpos]
      have hsum : 1 + Jmax L + Real.log L ≤ (2 + 1 / ρ) * Real.log (2 * L) := by
        dsimp [Jmax]; nlinarith
      have hC : C_det * (1 + Jmax L + Real.log L) * Jmax L ≤
          (|C_det| * (2 + 1 / ρ) * (1 / ρ)) * (Real.log (2 * L)) ^ 2 := by
        have h1 : C_det * (1 + Jmax L + Real.log L) ≤ |C_det| * ((2 + 1 / ρ) * Real.log (2 * L)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self C_det) (by linarith)).trans
            (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
        have h2' := mul_le_mul_of_nonneg_right h1 hJpos.le
        refine h2'.trans_eq ?_; dsimp [Jmax]; ring
      have h1' : (|C_det| * (2 + 1 / ρ) * (1 / ρ) * 4) * (Real.log (2 * L)) ^ 2 ≤ L :=
        (mul_le_mul_of_nonneg_right hK1 (sq_nonneg _)).trans h2
      linarith
    · rw [div_le_one (by linarith)]; dsimp [Jmax]
      have h1 : (4 / ρ) * (Real.log (2 * L)) ^ 2 ≤ L :=
        (mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)).trans h2
      have hrew : Real.log (2 * L) * (1 / ρ * Real.log (2 * L)) = (1 / ρ) * (Real.log (2 * L)) ^ 2 := by ring
      have h4 : (4 / ρ) * (Real.log (2 * L)) ^ 2 = 4 * ((1 / ρ) * (Real.log (2 * L)) ^ 2) := by ring
      linarith
    · have hle : Jmax L ≤ (L / 2) / Jmax L := by
        rw [le_div_iff₀ hJpos]
        have h1 : (2 / ρ ^ 2) * (Real.log (2 * L)) ^ 2 ≤ L :=
          (mul_le_mul_of_nonneg_right hK2sq (sq_nonneg _)).trans h2
        have h2' : Jmax L * Jmax L = (1 / ρ ^ 2) * (Real.log (2 * L)) ^ 2 := by dsimp [Jmax]; ring
        have h3' : (2 / ρ ^ 2) * (Real.log (2 * L)) ^ 2 = 2 * ((1 / ρ ^ 2) * (Real.log (2 * L)) ^ 2) := by ring
        linarith
      exact hle.trans (by linarith [Real.add_one_le_exp ((L / 2) / Jmax L)])
    · rw [div_le_iff₀ (by linarith), show Real.exp (-(2 / θ) * (r + 3)) = (Real.exp ((2 / θ) * (r + 3)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      have h86 : 8 + 6 * Real.log L ≤ 14 * Real.log (2 * L) := by linarith
      have h1 : 1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) * Real.exp ((2 / θ) * (r + 3)) ≤
          1024 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14 * Real.exp ((2 / θ) * (r + 3)) * (Real.log (2 * L)) ^ 3 := by
        have ha : (Jmax L) ^ 2 * (8 + 6 * Real.log L) ≤ (1 / ρ) ^ 2 * 14 * (Real.log (2 * L)) ^ 3 := by
          dsimp [Jmax]
          have hm := mul_le_mul_of_nonneg_left h86 (sq_nonneg (1 / ρ * Real.log (2 * L)))
          refine hm.trans_eq ?_; ring
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1024 * C2BS ^ 2)) (Real.exp_pos ((2 / θ) * (r + 3))).le
        calc 1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) * Real.exp ((2 / θ) * (r + 3))
            = 1024 * C2BS ^ 2 * ((Jmax L) ^ 2 * (8 + 6 * Real.log L)) * Real.exp ((2 / θ) * (r + 3)) := by ring
          _ ≤ 1024 * C2BS ^ 2 * ((1 / ρ) ^ 2 * 14 * (Real.log (2 * L)) ^ 3) * Real.exp ((2 / θ) * (r + 3)) := hm
          _ = 1024 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14 * Real.exp ((2 / θ) * (r + 3)) * (Real.log (2 * L)) ^ 3 := by ring
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (2 * L)) 3]
    · have hrew : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) =
          (1024 * (1 / ρ) ^ 2 * C2H * 140 * C3BS ^ 2) * (Real.log (2 * L)) ^ 2 / L ^ 7 := by dsimp [Jmax]; ring
      rw [hrew, div_le_iff₀ (by positivity), show Real.exp (-(2 / θ) * (r + 3)) = (Real.exp ((2 / θ) * (r + 3)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      have hL7 : L ≤ L ^ 7 := by
        have : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
        nlinarith [show L ^ 7 = L * L ^ 6 by ring]
      have h1 : 1024 * (1 / ρ) ^ 2 * C2H * 140 * C3BS ^ 2 * (Real.log (2 * L)) ^ 2 * Real.exp ((2 / θ) * (r + 3)) =
          (1024 * (1 / ρ) ^ 2 * C2H * 140 * C3BS ^ 2 * Real.exp ((2 / θ) * (r + 3))) * (Real.log (2 * L)) ^ 2 := by ring
      nlinarith [sq_nonneg (Real.log (2 * L))]
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (hA.and hB)
  exact ⟨max 100 L0, le_max_left .., fun L hL => by
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩ := hL0 L ((le_max_right ..).trans hL)
    exact ⟨a1, b1, a2, a3, a4, a5, b2, b3, b4, b5⟩⟩

private lemma weighted_tail_m0_prep_gen {D Db L V r θ : ℝ} {J : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hDb_e100 : Real.exp 100 ≤ Db) (hDb_le_D : Db ≤ D) (hθD_Db : θ * D ≤ Db)
    (hL100 : 100 ≤ L) (hV_lo : L / 2 ≤ V) (hV_hi : V ≤ 2 * L) (hV_le_4D : V ≤ 4 * D) (hJ4 : 4 ≤ J)
    (hSWA1 : (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D))
    (hlen_26 : (26 * max 1 r) / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L))
    (hlen_28 : (26 * max 1 r + 2) / L ^ 3 ≤ θ / 2)
    (h1s_le : 1 / Real.log (L / 2) ≤ θ / 4) (hθ4V : 1 ≤ (θ / 4) * (L / 2)) :
    let s : ℝ := Real.log V
    let m0 : ℕ := ⌊(θ - 1 / s) * V⌋₊
    0 < s ∧ 0 ≤ θ - 1 / s ∧
    (26 * max 1 r) * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    (26 * max 1 r + 2) * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    1 ≤ m0 ∧ (m0 : ℝ) ≤ (θ - 1 / s) * V ∧ (m0 : ℝ) ≤ V ∧
    (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro s m0
  have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
  have hD0 : 0 < D := lt_of_lt_of_le hDb0 hDb_le_D
  have hV0 : 0 < V := by linarith only [hL100, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hlogL2_le_s : Real.log (L / 2) ≤ s := Real.log_le_log (by linarith only [hL100]) hV_lo
  have hlogL2_pos : 0 < Real.log (L / 2) := Real.log_pos (by linarith only [hL100])
  have hs_pos : 0 < s := lt_of_lt_of_le hlogL2_pos hlogL2_le_s
  have hs_le_log4D : s ≤ Real.log (4 * D) := Real.log_le_log hV0 hV_le_4D
  have h1s_le_θ4 : 1 / s ≤ θ / 4 := (div_le_div_of_nonneg_left zero_le_one hlogL2_pos hlogL2_le_s).trans h1s_le
  have hθms_ge : θ / 2 ≤ θ - 1 / s := by linarith only [h1s_le_θ4, hθ0]
  have hθms_nn : 0 ≤ θ - 1 / s := by linarith only [hθms_ge, hθ0]
  have hlen_main : (26 * max 1 r) * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have h2 : (9 / 10 : ℝ) * D / Real.log (4 * D) ≤ (9 / 10 : ℝ) * D / s :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_log4D
    have h3 : (26 * max 1 r) * D / L ^ 3 ≤ (1 / 10 : ℝ) * D / s := by
      have ha : (1 / 10 : ℝ) / Real.log (2 * L) ≤ (1 / 10 : ℝ) / s :=
        div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le_log2L
      have hm := mul_le_mul_of_nonneg_right (hlen_26.trans ha) hD0.le
      linarith only [hm, show (26 * max 1 r) / L ^ 3 * D = (26 * max 1 r) * D / L ^ 3 by ring,
        show (1 / 10 : ℝ) / s * D = (1 / 10 : ℝ) * D / s by ring]
    linarith only [hθD_Db, hSWA1, h2, h3, show (θ - 1 / s) * D = θ * D - D / s by ring,
      show (9 / 10 : ℝ) * D / s + (1 / 10 : ℝ) * D / s = D / s by ring]
  have hlen_ov : (26 * max 1 r + 2) * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have hlogDb : 100 ≤ Real.log Db := by
      have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
    have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by
      rw [div_le_iff₀ (by linarith only [hlogDb])]; nlinarith only [hlogDb, hDb0]
    have h28 : (26 * max 1 r + 2) * D / L ^ 3 ≤ (θ / 2) * D := by
      have hm := mul_le_mul_of_nonneg_right hlen_28 hD0.le
      linarith only [hm, show (26 * max 1 r + 2) / L ^ 3 * D = (26 * max 1 r + 2) * D / L ^ 3 by ring]
    linarith only [hθD_Db, hsmall, h28]
  have hm0_le : (m0 : ℝ) ≤ (θ - 1 / s) * V := Nat.floor_le (mul_nonneg hθms_nn hV0.le)
  have hm0_le_V : (m0 : ℝ) ≤ V := hm0_le.trans (by nlinarith only [hθ1, hV0, div_nonneg zero_le_one hs_pos.le])
  have h1_le_θ4V : 1 ≤ (θ / 4) * V := hθ4V.trans (mul_le_mul_of_nonneg_left hV_lo (by positivity))
  have hm0_ge : (θ / 2) * V ≤ (m0 : ℝ) := by
    have hsub := Nat.sub_one_lt_floor ((θ - 1 / s) * V); nlinarith only [hsub, h1s_le_θ4, hV0, h1_le_θ4V]
  have hm0_pos : 1 ≤ m0 := by
    have : (1 : ℝ) ≤ (m0 : ℝ) := by linarith only [hm0_ge, h1_le_θ4V, hθ0, hV0]
    exact_mod_cast this
  have hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have h1 : (m0 : ℝ) * (-(2 / θ) * (r + 3)) ≤ -(r + 3) * V := by
      have hm := mul_le_mul_of_nonneg_right hm0_ge (by positivity : 0 ≤ (2 / θ) * (r + 3))
      have heq : θ / 2 * V * (2 / θ * (r + 3)) = (r + 3) * V := by field_simp [hθ0.ne']
      linarith only [hm, heq]
    have h2 : 3 * V / (J : ℝ) ≤ 3 * V := by
      rw [div_le_iff₀ hJ0]
      have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
      nlinarith only [hJ4r, hV0]
    linarith only [h1, h2]
  exact ⟨hs_pos, hθms_nn, hlen_main, hlen_ov, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩

private lemma weighted_tail_UOv_gen {q : ℕ} {T b η V r θ C3BS C2H Mbound ε : ℝ} {i J m0 : ℕ}
    (hb0 : 0 < b) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (_hθ0 : 0 < θ) (_hr0 : 0 < r) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H)
    (hM_nn : 0 ≤ Mbound) (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_ov : (26 * max 1 r + 2) * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hUov_base : (1024 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 /
      (LLayer (Real.log ((q : ℝ) * T)) i) ^ 2) * (C2H * (140 * C3BS ^ 2 / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 5)) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      |gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * (1 + HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hl2_ov : ∑ n ∈ (dirMul (PPolyR r (Real.log ((q : ℝ) * T)) η ε i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0)).support,
      ‖dirMul (PPolyR r (Real.log ((q : ℝ) * T)) η ε i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0) n‖ ^ 2 ≤
      Mbound * (C2H * ((m0 : ℝ) * (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
        ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ ^ 2) +
        (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
          ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0)
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let h : ℝ := (J : ℝ) * (D / V)
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
      ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPolyR_suppBound (r := r) (η := η) (ε := ε) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPolyR r D η ε i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hUOv_1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv_local D η h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPolyR r D η ε i) (dirPow (UOv D η h i) m0))
      (Real.exp ((26 * max 1 r + 2) * D / L ^ 3)) := by
    have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_UOv_local D η h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hterm : (m0 : ℝ) * (D / L ^ 4) ≤ 2 * D / L ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right (hm0_le_V.trans hV_hi) (by positivity : 0 ≤ D / L ^ 4)
      refine hm.trans_eq ?_; field_simp [hL0.ne']
    linarith [show (26 * max 1 r) * D / L ^ 3 + 2 * D / L ^ 3 = (26 * max 1 r + 2) * D / L ^ 3 by ring]
  have hmk := hybridAvg_markov_of_mv hb0 (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp])
    (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hUOv_1 hsupp hMV
  refine hmk.trans ?_
  have hov_b := UOv_l2_bounds hC3BS hD_ge10 hη0 hη_hi hLi hV_lo hV_hi hJ4 hJH hBS3
  change (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ≤ 10 * C3BS / L ^ 3 ∧
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2) ≤ 20 * C3BS ^ 2 / L ^ 6 at hov_b
  have hinner : C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) ≤ C2H * (140 * C3BS ^ 2 / L ^ 5) := by
    apply mul_le_mul_of_nonneg_left _ hC2H.le
    have ha : (m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 40 * C3BS ^ 2 / L ^ 5 := by
      have hm := mul_le_mul (hm0_le_V.trans hV_hi) hov_b.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine hm.trans_eq ?_; field_simp [hL0.ne']; ring
    have hb' : (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 100 * C3BS ^ 2 / L ^ 5 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hov_b.1 2).trans ?_
      rw [show (10 * C3BS / L ^ 3) ^ 2 = 100 * C3BS ^ 2 / L ^ 6 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [show (0 : ℝ) < L ^ 5 by positivity, show L ^ 6 = L ^ 5 * L by ring])
    linarith [show 40 * C3BS ^ 2 / L ^ 5 + 100 * C3BS ^ 2 / L ^ 5 = 140 * C3BS ^ 2 / L ^ 5 by ring]
  have htau : 1 / (V / (16 * (J : ℝ))) ^ 2 ≤ 1024 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 / L ^ 2 := by
    rw [show 1 / (V / (16 * (J : ℝ))) ^ 2 = 256 * (J : ℝ) ^ 2 / V ^ 2 by field_simp [hV0.ne', hJ0.ne']; ring]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by positivity) hV_lo 2)).trans_eq (by ring)
  have hinner_nn : 0 ≤ C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) := by positivity
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hinner_nn) ((mul_le_mul htau hinner hinner_nn (by positivity)).trans hUov_base) m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow (UOv D η h i) m0)).support,
          ‖dirMul (PPolyR r D η ε i) (dirPow (UOv D η h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2_ov (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULong0_gen {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J m0 : ℕ}
    (hb0 : 0 < b) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (_hθ0 : 0 < θ) (_hr0 : 0 < r) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hθms_nn : 0 ≤ θ - 1 / Real.log V) (hm0_le : (m0 : ℝ) ≤ (θ - 1 / Real.log V) * V) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_main : (26 * max 1 r) * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hU0_base : 1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 *
      (8 + 6 * Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) / (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤
      Real.exp (-(2 / θ) * (r + 3)))
    (hexp_m0 : (Real.exp (-(2 / θ) * (r + 3))) ^ m0 ≤ Real.exp (-r * V - 3 * V / (J : ℝ)))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPolyR r (Real.log ((q : ℝ) * T)) η ε i).support, ‖PPolyR r (Real.log ((q : ℝ) * T)) η ε i n‖ ^ 2 ≤ Mbound)
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
      ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPolyR_suppBound (r := r) (η := η) (ε := ε) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPolyR r D η ε i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hULong0_1 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0_local D η w h i n hn).1
  have hsupp : DirSuppBound (dirMul (PPolyR r D η ε i) (dirPow (ULong0 D η w h i) m0))
      (Real.exp ((26 * max 1 r) * D / L ^ 3 + (θ - 1 / Real.log V) * D)) := by
    have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_ULong0_local D η w h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hm0_le (by positivity : 0 ≤ D / V)
    have heq : (θ - 1 / Real.log V) * V * (D / V) = (θ - 1 / Real.log V) * D := by field_simp [hV0.ne']
    linarith [hm, heq]
  have hmk := hybridAvg_markov_of_mv hb0 (Real.one_le_exp (by have := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 hP_1 hULong0_1 hsupp hMV
  refine hmk.trans ?_
  have hdisj := dirMul_l2_disjoint (PPolyR_smooth (r := r) (η := η) (ε := ε) hD_ge10 i)
    (dirSmooth_pow (dirSmooth_linear_sum_local (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h)) m0)
    (PLong0_disjoint_PLayer_local D w i)
  have hlin := linear_pow_l2_le (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h) m0
  have hl2_0 := ULong0_l2_bound hC2BS hD_ge10 hLi hV_lo hV_hi hJ4 hJH hBS2
  dsimp only at hl2_0
  have hfac_le : (m0.factorial : ℝ) ≤ V ^ m0 :=
    (by exact_mod_cast Nat.factorial_le_pow m0 : (m0.factorial : ℝ) ≤ (m0 : ℝ) ^ m0).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_V m0)
  have hprod_l2 : ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow (ULong0 D η w h i) m0)).support,
      ‖dirMul (PPolyR r D η ε i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2 ≤
      Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0 := by
    unfold ULong0; rw [hdisj, mul_pow]
    have ha := hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_0 m0)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m0) (pow_nonneg hV0.le m0))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have h86_nn : 0 ≤ 8 + 6 * Real.log L := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)]
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ≤
      Real.exp (-(2 / θ) * (r + 3)) := by
    rw [show (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) =
      1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) / V by field_simp [hV0.ne', hJ0.ne']; ring]
    have hnum : 1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) ≤
        1024 * C2BS ^ 2 * ((1 / (r / θ)) * Real.log (2 * L)) ^ 2 * (8 + 6 * Real.log L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2) (by positivity)) h86_nn
    exact (div_le_div₀ (by positivity) hnum (by positivity) hV_lo).trans hU0_base
  have hpow := pow_le_pow_left₀ (by positivity) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow (ULong0 D η w h i) m0)).support,
          ‖dirMul (PPolyR r D η ε i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (32 * Real.pi * (Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0) := by ring
    _ ≤ 32 * Real.pi * Mbound * (Real.exp (-(2 / θ) * (r + 3))) ^ m0 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := mul_le_mul_of_nonneg_left hexp_m0 (by positivity)

private lemma weighted_tail_ULongJ_single_gen {q : ℕ} {T b η V r θ C2BS Mbound ε : ℝ} {i J j : ℕ}
    (hb0 : 0 < b) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : (26 * max 1 r) * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) *
      ((1 / (r / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) / (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤ 1)
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ) ≤ Real.log V - (r / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPolyR r (Real.log ((q : ℝ) * T)) η ε i).support, ‖PPolyR r (Real.log ((q : ℝ) * T)) η ε i n‖ ^ 2 ≤ Mbound)
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i; set s : ℝ := Real.log V; let ρ : ℝ := r / θ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2); let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
  have hCblock_pos : 0 < C_block := lt_of_lt_of_le (Real.exp_pos 1) hCblock_ge
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
  have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
  have hκ_leρ : κ ≤ ρ / 2 := min_le_right _ _
  have hC'_pos : 0 < C' := by
    have h1 : 1 ≤ Real.log C_block := by have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C']; linarith only [h1, h2]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hP_supp := PPolyR_suppBound (r := r) (η := η) (ε := ε) hD_ge10 hLi
  have hP_1 : ∀ n ∈ (PPolyR r D η ε i).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
  have hP_smooth := PPolyR_smooth (r := r) (η := η) (ε := ε) hD_ge10 i
  have hθms_le1 : θ - 1 / s ≤ 1 := by linarith only [hθ1, div_nonneg zero_le_one hs_pos.le]
  set d : ℝ := ((J - j : ℕ) : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
  have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  let mj : ℕ := ⌊(θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)⌋₊
  have hmj_le : (mj : ℝ) ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hmj_le_Vj : (mj : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) :=
    hmj_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hθms_le1, hV0]) hj1_pos.le)
  have hULongJ_1 : ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun n hn => (dirSuppBound_ULongJ_local η w h j n hn).1
  have hsupp : DirSuppBound (dirMul (PPolyR r D η ε i) (dirPow (ULongJ η w h j) mj))
      (Real.exp ((26 * max 1 r) * D / L ^ 3 + (θ - 1 / s) * D)) := by
    have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_ULongJ_local η w h j) mj)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hmj_le (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * w)
    have heq : (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = (θ - 1 / s) * D := by
      dsimp [w]; field_simp [hj1_pos.ne', hV0.ne']
    linarith only [hm, heq]
  have hmk := hybridAvg_markov_of_mv hb0 (Real.one_le_exp (by have := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ) * d ^ 2)) _ _ mj hP_1 hULongJ_1 hsupp hMV
  refine hmk.trans ?_
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, show 100 ≤ L ^ 2 by nlinarith, show L ^ 4 = L ^ 2 * L ^ 2 by ring]) hD0
  have hdisj := dirMul_l2_disjoint hP_smooth
    (dirSmooth_pow (dirSmooth_linear_sum_local (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h)) mj)
    (PLongJ_disjoint_PLayer_local hz_w hj1)
  have hlin := linear_pow_l2_le (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h) mj
  have hl2_j := ULongJ_l2_bound hC2BS hD_ge10 hη0 hV0 hV_le_4D hJ4 hj1 hjJ hJH hBS2
  dsimp only at hl2_j
  have hfac_le : (mj.factorial : ℝ) ≤ (V / ((j + 1 : ℕ) : ℝ)) ^ mj :=
    (by exact_mod_cast Nat.factorial_le_pow mj : (mj.factorial : ℝ) ≤ (mj : ℝ) ^ mj).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmj_le_Vj mj)
  have hprod_l2 : ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow (ULongJ η w h j) mj)).support,
      ‖dirMul (PPolyR r D η ε i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2 ≤
      Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj := by
    unfold ULongJ; rw [hdisj, mul_pow]
    have ha := hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_j mj)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) mj) (by positivity))
    exact mul_le_mul hP_l2 ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have hbase_le : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
      ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ≤ C_block * d ^ 6 / V := by
    rw [show (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) =
      (256 * 60 * C2BS ^ 2) * d ^ 6 / V by field_simp [hV0.ne', hJ0.ne', (show d ≠ 0 by linarith only [hd1]), hj1_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV0.le
  have h6logd : 6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) := by
    have h1 : Real.log d = Real.log ((κ / 6) * d) + Real.log (6 / κ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hκ0.ne']
    linarith only [h1, Real.log_le_sub_one_of_pos (show 0 < (κ / 6) * d by positivity), hκ_le1]
  have hslope : κ ≤ (s - C') / (J : ℝ) := by
    rw [le_div_iff₀ hJ0]; have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
    nlinarith only [hgap', hκ_leρ, hJ0, div_pos (by norm_num : (0 : ℝ) < 12) hθ0, hρ0]
  have hgap_j : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) ≤ s - 6 * Real.log d - Real.log C_block := by
    have hrew : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) = (s - C') - (d - 1) * ((s - C') / (J : ℝ)) := by
      rw [show ((j + 1 : ℕ) : ℝ) = (J : ℝ) - (d - 1) by rw [hd_eq]; push_cast; ring]; field_simp [hJ0.ne']
    rw [hrew]; dsimp [C'] at h6logd ⊢
    linarith only [mul_le_mul_of_nonneg_left hslope (show 0 ≤ d - 1 by linarith only [hd1]), h6logd]
  have hgap_pos : 0 < s - 6 * Real.log d - Real.log C_block := by
    rw [le_div_iff₀ hJ0] at hslope
    exact lt_of_lt_of_le (div_pos (mul_pos hj1_pos (by linarith only [mul_pos hJ0 hκ0, hslope])) hJ0) hgap_j
  have hgap_le_s : s - 6 * Real.log d - Real.log C_block ≤ s := by
    linarith only [Real.log_nonneg hd1, Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hCblock_ge)]
  have hexp_base : (C_block * d ^ 6 / V) ^ mj ≤ Real.exp (-r * V - 10 * V / (J : ℝ)) := by
    have heq_base : C_block * d ^ 6 / V = Real.exp (-(s - 6 * Real.log d - Real.log C_block)) := by
      have h1 : Real.exp (-(s - 6 * Real.log d - Real.log C_block)) = Real.exp (Real.log C_block) * Real.exp (6 * Real.log d) / Real.exp s := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rw [h1, Real.exp_log hCblock_pos, Real.exp_log hV0, show (6 : ℝ) * Real.log d = ((6 : ℕ) : ℝ) * Real.log d by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity : 0 < d ^ 6)]
    rw [heq_base, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hprod_lb : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') - s ≤ (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) := by
      have h1 := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ))).le hgap_pos.le
      have h2 := mul_le_mul_of_nonneg_left hgap_j (by positivity : 0 ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ))
      rw [show ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) =
        ((θ - 1 / s) * V / (J : ℝ)) * (s - C') by field_simp [hj1_pos.ne', hJ0.ne']] at h2
      linarith only [h1, h2, hgap_le_s]
    have hθ_part : r * V + 12 * V / (J : ℝ) ≤ (θ * V / (J : ℝ)) * (s - C') := by
      have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
      have hm := mul_le_mul_of_nonneg_left (show ρ * (J : ℝ) + 12 / θ ≤ s - C' by linarith only [hgap']) (by positivity : 0 ≤ θ * V / (J : ℝ))
      linarith only [hm, show θ * V / (J : ℝ) * (ρ * (J : ℝ) + 12 / θ) = r * V + 12 * V / (J : ℝ) by dsimp [ρ]; field_simp [hθ0.ne', hJ0.ne']]
    have h1s_part : (1 / s * V / (J : ℝ)) * (s - C') ≤ V / (J : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left ((div_le_one hs_pos).mpr (show s - C' ≤ s by linarith only [hC'_pos])) (by positivity : 0 ≤ V / (J : ℝ))
      linarith only [hm, show 1 / s * V / (J : ℝ) * (s - C') = V / (J : ℝ) * ((s - C') / s) by ring]
    have hs_part : s ≤ V / (J : ℝ) := by
      have hlog2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hLi])
      have h1 : s * (J : ℝ) / V ≤ 1 :=
        (div_le_div₀ (mul_nonneg hlog2L_nn (mul_nonneg (div_nonneg zero_le_one hρ0.le) hlog2L_nn))
          (mul_le_mul hs_le_log2L hJ_le_Jmax hJ0.le hlog2L_nn) (by linarith only [hLi]) hV_lo).trans hsJ_le1
      rw [div_le_iff₀ hV0] at h1; rw [le_div_iff₀ hJ0]; linarith only [h1]
    linarith only [hprod_lb, hθ_part, h1s_part, hs_part,
      show ((θ - 1 / s) * V / (J : ℝ)) * (s - C') = (θ * V / (J : ℝ)) * (s - C') - (1 / s * V / (J : ℝ)) * (s - C') by ring,
      show (mj : ℝ) * -(s - 6 * Real.log d - Real.log C_block) = -((mj : ℝ) * (s - 6 * Real.log d - Real.log C_block)) by ring,
      show 12 * V / (J : ℝ) - V / (J : ℝ) - V / (J : ℝ) = 10 * V / (J : ℝ) by ring]
  have hpow := (pow_le_pow_left₀ (by positivity) hbase_le mj).trans hexp_base
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
        (32 * Real.pi * ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow (ULongJ η w h j) mj)).support,
          ‖dirMul (PPolyR r D η ε i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2)
      ≤ (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          (32 * Real.pi * (Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)
    _ = 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj) := by ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma weighted_tail_union_gen {q : ℕ} [NeZero q] {T b η V r : ℝ} {i J : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T)) (_hr0 : 0 < r) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0)
    (hCov : ∀ χ ∈ primSet q, ∀ t ∈ Icc T (T + b),
      V < RVal flag (Real.log ((q : ℝ) * T)) η i χ t →
      let D : ℝ := Real.log ((q : ℝ) * T); let w : ℝ := D / V; let h : ℝ := (J : ℝ) * w
      V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
      V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
      ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖) :
    let D : ℝ := Real.log ((q : ℝ) * T); let w : ℝ := D / V; let h : ℝ := (J : ℝ) * w
    let ε : ℝ := if flag then (1 : ℝ) else -1
    hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) +
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) +
      ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by
  intro D w h ε
  have hP1 : ∀ n ∈ (PPolyR r D η ε i).support, 1 ≤ n := fun n hn => (PPolyR_suppBound hD_ge10 hLi n hn).1
  have hU1 : ∀ n ∈ (UOv D η h i).support, 1 ≤ n := fun n hn => (dirSuppBound_UOv_local D η h i n hn).1
  have hU01 : ∀ n ∈ (ULong0 D η w h i).support, 1 ≤ n := fun n hn => (dirSuppBound_ULong0_local D η w h i n hn).1
  have hUJ1 : ∀ j, ∀ n ∈ (ULongJ η w h j).support, 1 ≤ n := fun j n hn => (dirSuppBound_ULongJ_local η w h j n hn).1
  have hint_R : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) (Icc T (T + b)) :=
    fun χ hχ => integrableOn_ite_cont ((continuous_dirEval χ hP1).norm.pow 2)
      (isOpen_lt continuous_const (continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi i χ (hNZ χ hχ))).measurableSet
  have hint_ov : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) (Icc T (T + b)) :=
    fun χ _ => integrableOn_ite_cont ((continuous_dirEval χ hP1).norm.pow 2)
      (isOpen_lt continuous_const (continuous_dirEval χ hU1).norm).measurableSet
  have hint_0 : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) (Icc T (T + b)) :=
    fun χ _ => integrableOn_ite_cont ((continuous_dirEval χ hP1).norm.pow 2)
      (isOpen_lt continuous_const (continuous_dirEval χ hU01).norm).measurableSet
  have hint_J : ∀ j ∈ Finset.Ico 1 J, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) (Icc T (T + b)) :=
    fun j _ χ _ => integrableOn_ite_cont ((continuous_dirEval χ hP1).norm.pow 2)
      (isOpen_lt continuous_const (continuous_dirEval χ (hUJ1 j)).norm).measurableSet
  have hint_sumJ : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ j ∈ Finset.Ico 1 J,
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) (Icc T (T + b)) :=
    fun χ hχ => integrable_finsetSum (Finset.Ico 1 J) fun j hj => hint_J j hj χ hχ
  have hint_ov0 : ∀ χ ∈ primSet q, IntegrableOn (fun t =>
      (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) +
      (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0)) (Icc T (T + b)) :=
    fun χ hχ => (hint_ov χ hχ).add (hint_0 χ hχ)
  rw [← hybridAvg_finset_sum (Finset.Ico 1 J) _ hint_J, ← hybridAvg_add hint_ov hint_0,
    ← hybridAvg_add hint_ov0 hint_sumJ]
  refine hybridAvg_mono hb0 hint_R (fun χ hχ => (hint_ov0 χ hχ).add (hint_sumJ χ hχ)) fun χ hχ t ht => ?_
  by_cases hR : V < RVal flag D η i χ t
  · rw [ite_eq_left hR]
    have hnn1 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by split_ifs <;> positivity
    have hnn2 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by split_ifs <;> positivity
    have hnn3 : 0 ≤ ∑ j ∈ Finset.Ico 1 J, if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    rcases hCov χ hχ t ht hR with h1 | h2 | ⟨j, hj, h3⟩
    · rw [ite_eq_left h1]; linarith
    · rw [ite_eq_left h2]; linarith
    · have hle : (if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
            ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
          ∑ k ∈ Finset.Ico 1 J,
            if V / (16 * (J : ℝ) * ((J - k : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h k)‖ then
              ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0 :=
        Finset.single_le_sum (f := fun k =>
          if V / (16 * (J : ℝ) * ((J - k : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h k)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) hj
      rw [ite_eq_left h3] at hle
      linarith
  · rw [ite_eq_right hR]
    have h1 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by split_ifs <;> positivity
    have h2 : 0 ≤ (if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by split_ifs <;> positivity
    have h3 : 0 ≤ ∑ j ∈ Finset.Ico 1 J, if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith

private lemma compact_layer_cake_gen {q : ℕ} {T b a b' r : ℝ} (hr : 0 < r) (hb0 : 0 < b) (_hab : a ≤ b')
    {f w : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, Continuous (f χ)) (hw : ∀ χ ∈ primSet q, Continuous (w χ))
    (hw_nn : ∀ χ ∈ primSet q, ∀ t, 0 ≤ w χ t) :
    IntegrableOn (fun V => Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') ∧
    hybridAvg q T b (fun χ t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * hybridAvg q T b (fun χ t => if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) := by
  have hsing : ∀ χ ∈ primSet q,
      IntegrableOn (fun V => Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) (Icc a b') ∧
      (∫ t in Icc T (T + b), if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
        Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
        r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    intro χ hχ
    let g (p : ℝ × ℝ) : ℝ := if p.2 < f χ p.1 then Real.exp (r * p.2) * w χ p.1 else 0
    have hA : MeasurableSet {p : ℝ × ℝ | p.2 < f χ p.1} := (isOpen_lt continuous_snd ((hf χ hχ).comp continuous_fst)).measurableSet
    have hg_int : Integrable g ((volume.restrict (Icc T (T + b))).prod (volume.restrict (Icc a b'))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      change IntegrableOn g (Icc T (T + b) ×ˢ Icc a b') volume
      have heq : g = Set.indicator {p : ℝ × ℝ | p.2 < f χ p.1} (fun p => Real.exp (r * p.2) * w χ p.1) := by ext p; simp [g, Set.indicator]
      rw [heq]; exact (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul ((hw χ hχ).comp continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).indicator hA
    have hpull (V : ℝ) : (∫ t in Icc T (T + b), g (t, V)) = Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun t => by dsimp [g]; split_ifs <;> simp)
    refine ⟨show Integrable _ (volume.restrict (Icc a b')) from by simpa only [hpull] using hg_int.integral_prod_right, ?_⟩
    have hpt : ∀ t ∈ Icc T (T + b), (if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
        Real.exp (r * a) * (if a < f χ t then w χ t else 0) + r * ∫ V in Icc a b', g (t, V) := by
      intro t _
      by_cases hft : a < f χ t ∧ f χ t ≤ b'
      · rw [ite_eq_left hft, ite_eq_left hft.1]
        have hd : ∀ V ∈ uIcc a (f χ t), HasDerivAt (fun x => Real.exp (r * x)) (r * Real.exp (r * V)) V := fun V _ =>
          (((hasDerivAt_id V).const_mul r).exp).congr_deriv (by dsimp; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable a (f χ t))
        rw [intervalIntegral.integral_of_le hft.1.le, integral_const_mul, integral_Ioc_eq_integral_Ioo] at hftc
        have hmono_V : (∫ V in Ioo a (f χ t), Real.exp (r * V)) ≤ ∫ V in Icc a b', if V < f χ t then Real.exp (r * V) else 0 := by
          rw [show (∫ V in Ioo a (f χ t), Real.exp (r * V)) = ∫ V in Ioo a (f χ t), if V < f χ t then Real.exp (r * V) else 0 from
            setIntegral_congr_fun measurableSet_Ioo fun V hV => by rw [ite_eq_left hV.2]]
          exact setIntegral_mono_set
            (integrableOn_ite_cont (Real.continuous_exp.comp (continuous_const.mul continuous_id))
              (isOpen_lt continuous_id continuous_const).measurableSet)
            (Eventually.of_forall fun V => by simp only [Pi.zero_apply]; split_ifs <;> positivity)
            (Eventually.of_forall fun V hV => ⟨hV.1.le, hV.2.le.trans hft.2⟩)
        have hmul := mul_le_mul_of_nonneg_right (show Real.exp (r * f χ t) ≤ Real.exp (r * a) +
          r * ∫ V in Icc a b', if V < f χ t then Real.exp (r * V) else 0 by linarith [mul_le_mul_of_nonneg_left hmono_V hr.le]) (hw_nn χ hχ t)
        refine hmul.trans_eq ?_
        have hpull_w : (∫ V in Icc a b', if V < f χ t then Real.exp (r * V) else 0) * w χ t = ∫ V in Icc a b', g (t, V) := by
          rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun V => by dsimp [g]; split_ifs <;> simp)
        rw [add_mul, mul_assoc, hpull_w]
      · rw [ite_eq_right hft]
        have h1 : 0 ≤ Real.exp (r * a) * (if a < f χ t then w χ t else 0) := by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hw_nn χ hχ t)
          · simp
        have h2 : 0 ≤ r * ∫ V in Icc a b', g (t, V) := mul_nonneg hr.le (integral_nonneg fun V => by
          dsimp [g]; split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hw_nn χ hχ t)
          · exact le_rfl)
        linarith
    have hint_lhs : IntegrableOn (fun t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) (Icc T (T + b)) :=
      integrableOn_ite_cont ((Real.continuous_exp.comp (continuous_const.mul (hf χ hχ))).mul (hw χ hχ))
        ((isOpen_lt continuous_const (hf χ hχ)).measurableSet.inter (isClosed_le (hf χ hχ) continuous_const).measurableSet)
    have hint_r1 : IntegrableOn (fun t => Real.exp (r * a) * (if a < f χ t then w χ t else 0)) (Icc T (T + b)) :=
      (integrableOn_ite_cont (hw χ hχ) (isOpen_lt continuous_const (hf χ hχ)).measurableSet).const_mul (Real.exp (r * a))
    have hint_r2 := hg_int.integral_prod_left.const_mul r
    have hmono := setIntegral_mono_on hint_lhs (hint_r1.add hint_r2) measurableSet_Icc hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul] at hmono
    have hswap := MeasureTheory.integral_integral_swap (f := fun t V => g (t, V)) hg_int
    change (∫ t in Icc T (T + b), ∫ V in Icc a b', g (t, V)) = ∫ V in Icc a b', ∫ t in Icc T (T + b), g (t, V) at hswap
    rw [hswap] at hmono; simpa only [hpull] using hmono
  have hpull_avg (V : ℝ) : Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) =
      (1 / (b * ((primSet q).card : ℝ))) * ∑ χ ∈ primSet q, (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    unfold hybridAvg; rw [Finset.mul_sum]; ring_nf; simp_rw [← Finset.mul_sum]; ring
  have hint_sum := integrable_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1
  refine ⟨by change Integrable _ (volume.restrict (Icc a b')); simpa only [hpull_avg] using hint_sum.const_mul _, ?_⟩
  have hsum_le : ∑ χ ∈ primSet q, (∫ t in Icc T (T + b), if a < f χ t ∧ f χ t ≤ b' then Real.exp (r * f χ t) * w χ t else 0) ≤
      Real.exp (r * a) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
      r * ∫ V in Icc a b', ∑ χ ∈ primSet q, (Real.exp (r * V) * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := by
    calc _ ≤ ∑ χ ∈ primSet q, (Real.exp (r * a) * (∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
              r * ∫ V in Icc a b', Real.exp (r * V) * (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0)) :=
            Finset.sum_le_sum fun χ hχ => (hsing χ hχ).2
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, integral_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1]
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (b * ((primSet q).card : ℝ)))).trans_eq ?_
  simp_rw [hpull_avg, integral_const_mul]; rw [Finset.mul_sum]; ring

private lemma section4_thresholds_gen {r θ Ltail : ℝ} (hθ0 : 0 < θ) (hr0 : 0 < r) (_hLt : 100 ≤ Ltail) :
    ∃ L_star : ℝ, max 1000 Ltail ≤ L_star ∧
      ∀ L : ℝ, L_star ≤ L →
        (26 * max 1 r + r + 2) / L ^ 3 ≤ θ / 2 ∧
        40 * (r + 2) / L ≤ Real.exp (-3) ∧
        32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
        Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) *
          Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L)) ≤ 1 / L := by
  let α : ℝ := 3 * (r / θ) / 2
  have hα0 : 0 < α := by dsimp [α]; positivity
  let M : ℝ := max 1 r
  have hM1 : 1 ≤ M := le_max_left ..
  have hlog2 : Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 2 / L) atTop (𝓝 0) := by
    have ha := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    have hb := ha.const_mul 2; rw [mul_zero] at hb
    refine hb.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    simp only [Function.comp_def, id_eq, one_mul, add_zero]
    field_simp [(show L ≠ 0 by linarith)]
  let K : ℝ := Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r)
  have hK0 : 0 < K := by dsimp [K]; positivity
  have hall : ∀ᶠ L : ℝ in atTop,
      (26 * M + r + 2) / L ^ 3 ≤ θ / 2 ∧
      40 * (r + 2) / L ≤ Real.exp (-3) ∧
      32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    filter_upwards [eventually_ge_atTop (max 10 (max ((52 * M + 2 * r + 4) / θ)
        (max (40 * (r + 2) * Real.exp 3) (max (32 * Real.pi * Real.exp 4) K)))),
      hlog2.eventually (gt_mem_nhds (show (0 : ℝ) < α / 4 by positivity))] with L hL hlt
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hL0 : 0 < L := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hB : (52 * M + 2 * r + 4) / θ ≤ L := (le_max_left ..).trans ((le_max_right ..).trans hL)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 52 * M + 2 * r + 4 ≤ θ * L := by have := mul_le_mul_of_nonneg_left hB hθ0.le; rwa [mul_div_cancel₀ _ hθ0.ne'] at this
      have hL3 : L ≤ L ^ 3 := by nlinarith [show L ≤ L ^ 2 by nlinarith]
      nlinarith
    · have hE : 40 * (r + 2) * Real.exp 3 ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))
      rw [div_le_iff₀ hL0, Real.exp_neg]
      have hm := mul_le_mul_of_nonneg_right hE (inv_nonneg.mpr (Real.exp_pos 3).le)
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 3).ne', mul_one] at hm; linarith
    · have hC : 32 * Real.pi * Real.exp 4 ≤ L := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL)))
      have hexp : L ^ 2 ≤ Real.exp (2 * L) := by
        have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * L by linarith) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs; nlinarith
      have hinv : Real.exp (-2 * L) ≤ 1 / L ^ 2 := by rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp
      refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]; nlinarith
    · have hLK : K ≤ L := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL)))
      have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
      have hexp_cmp : 4 * Real.log (2 * L) ≤ α * L / Real.log (2 * L) := by
        rw [le_div_iff₀ hlog2L_pos]; rw [div_lt_iff₀ hL0] at hlt
        linarith [show 4 * Real.log (2 * L) * Real.log (2 * L) = 4 * (Real.log (2 * L)) ^ 2 by ring]
      have hexp_le : Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / (16 * L ^ 4) := by
        calc Real.exp (-α * L / Real.log (2 * L))
            ≤ Real.exp (-(4 * Real.log (2 * L))) := Real.exp_le_exp.mpr
              (by linarith [show -α * L / Real.log (2 * L) = -(α * L / Real.log (2 * L)) by ring])
          _ = 1 / (16 * L ^ 4) := by
              rw [Real.exp_neg, show (4 : ℝ) * Real.log (2 * L) = ((4 : ℕ) : ℝ) * Real.log (2 * L) by norm_num,
                ← Real.log_pow, Real.exp_log (by positivity), one_div]; ring
      have hlin : 1 + (3 / 2) * r * L ≤ (1 + (3 / 2) * r) * L := by nlinarith
      have ha : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) ≤ K * L :=
        (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq (by dsimp [K]; ring)
      refine (mul_le_mul ha hexp_le (Real.exp_pos _).le (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]
      have hL2 : L ≤ L ^ 2 := by nlinarith
      have hL4 : L ^ 3 ≤ L ^ 4 := by nlinarith [show (0 : ℝ) < L ^ 3 by positivity, show L ^ 4 = L ^ 3 * L by ring]
      have hKL2 : K * L ^ 2 ≤ L ^ 3 := by nlinarith [show (0 : ℝ) < L ^ 2 by positivity, show L ^ 3 = L * L ^ 2 by ring]
      nlinarith [show K * L * L = K * L ^ 2 by ring]
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hall
  exact ⟨max (max 1000 Ltail) L0, le_max_left .., fun L hL => hL0 L ((le_max_right ..).trans hL)⟩

private lemma block_exit_bound_gen {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hθ0 : 0 < θ) (hr0 : 0 < r)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) (hDb_le_D : Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * T))
    (hθD_Db : θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 100 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hlen : (26 * max 1 r + r + 2) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤ θ / 2)
    (h40 : 40 * (r + 2) / LLayer (Real.log ((q : ℝ) * T)) i ≤ Real.exp (-3))
    (hexp : 32 * Real.pi * Real.exp 4 * Real.exp (-2 * LLayer (Real.log ((q : ℝ) * T)) i) ≤ 1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0)
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPolyR r (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) j).support,
      ‖PPolyR r (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) j n‖ ^ 2 ≤ Mbound)
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤ Mbound / LLayer D i := by
  intro D; classical
  set Db : ℝ := Real.log ((q : ℝ) * b); set L : ℝ := LLayer D i; set ε : ℝ := if flag then (1 : ℝ) else -1
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), (if BlockExit flag D η 0 χ t then Real.exp (r * YVal flag χ η t) else 0) = 0 := fun χ t =>
      ite_eq_right fun hbe => by
        have hB0 : BPoly D η ε 0 = 0 := by simp [BPoly, layerBPoly, QLayer_zero_empty hD_ge10]
        have hlt := hbe.2.2; change L < ‖dirEval q χ t (BPoly D η ε 0)‖ at hlt
        rw [hB0, show dirEval q χ t 0 = 0 by simp [dirEval], norm_zero] at hlt; linarith
    simp_rw [hzero]; unfold hybridAvg; simp only [integral_zero, Finset.sum_const_zero, mul_zero]
    exact div_nonneg hM_nn hL0.le
  · have hi1 : 1 ≤ i := by omega
    have hLprev : LLayer D (i - 1) = 2 * L := by
      have heq : i = (i - 1) + 1 := by omega
      have h1 := LLayer_succ D (i - 1); rw [← heq] at h1; linarith
    have hLprev10 : 10 ≤ LLayer D (i - 1) := by linarith
    let m : ℕ := ⌊(r + 2) * L⌋₊
    have hm_le : (m : ℝ) ≤ (r + 2) * L := Nat.floor_le (by positivity)
    have hm_gt : (r + 2) * L - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hP_supp := PPolyR_suppBound (r := r) (η := η) (ε := ε) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPolyR r D η ε (i - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hBL_supp := BPolyLin_suppBound_local (η := η) hD_ge10 i
    have hBL_1 : ∀ n ∈ (BPolyLin D η i).support, 1 ≤ n := fun n hn => (hBL_supp n hn).1
    have hpt_le : hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L + 1) * hybridAvg q T b (fun χ t =>
          if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then ‖dirEval q χ t (PPolyR r D η ε (i - 1))‖ ^ 2 else 0) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ hχ
        refine integrableOn_ite_cont (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag χ hη0 hη_hi (hNZ χ hχ)))) ?_
        have h1 : MeasurableSet {t : ℝ | GoodBlocks D η ε i χ t} := by
          rw [show {t : ℝ | GoodBlocks D η ε i χ t} = ⋂ j ∈ Finset.range i, {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} by ext t; simp [GoodBlocks]]
          exact Finset.measurableSet_biInter _ fun j _ => (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 j)).norm continuous_const).measurableSet
        have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} := by
          rw [show {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ L} by ext t; simp [hi0]]
          exact (isClosed_le (continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi (i - 1) χ (hNZ χ hχ)) continuous_const).measurableSet
        have h3 : MeasurableSet {t : ℝ | L < ‖dirEval q χ t (BPoly D η ε i)‖} :=
          (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 i)).norm).measurableSet
        unfold BlockExit; dsimp only; exact h1.inter (h2.inter h3)
      · intro χ _; exact (integrableOn_ite_cont ((continuous_dirEval χ hP_1).norm.pow 2)
          (isOpen_lt continuous_const (continuous_dirEval χ hBL_1).norm).measurableSet).const_mul _
      · intro χ _ t _
        by_cases hbe : BlockExit flag D η i χ t
        · rw [ite_eq_left hbe]; obtain ⟨hgood, hRor, hBgt⟩ := hbe
          have hR_le : RVal flag D η (i - 1) χ t ≤ L := hRor.resolve_left hi0
          have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
          have hBL_gt : L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ := by
            linarith [(BPoly_quad_bound hD_ge10 hη0 hε_le1 i χ t).1,
              norm_sub_norm_le (dirEval q χ t (BPoly D η ε i)) (dirEval q χ t (BPolyLin D η i))]
          rw [ite_eq_left hBL_gt]
          have hPlb := PPolyR_lower hD_ge10 hr0 hLprev10 χ t (fun j hj => hgood j (by omega))
          have hY_eq : YVal flag χ η t = RVal flag D η (i - 1) χ t + (SVal D η ε (i - 1) χ t).re := by unfold RVal; ring
          rw [hY_eq, mul_add, Real.exp_add]
          exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)) hPlb
            (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add])
        · rw [ite_eq_right hbe]; split_ifs <;> positivity
    refine hpt_le.trans ?_
    have hsupp : DirSuppBound (dirMul (PPolyR r D η ε (i - 1)) (dirPow (BPolyLin D η i) m))
        (Real.exp ((26 * max 1 r + r + 2) * D / L ^ 3)) := by
      have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) hBL_supp m)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      rw [hLprev, ← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hm1 : (m : ℝ) * (D / L ^ 4) ≤ (r + 2) * D / L ^ 3 := by
        have := mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ D / L ^ 4)
        refine this.trans_eq ?_; field_simp [hL0.ne']
      have h26 : 26 * max 1 r * D / (2 * L) ^ 3 ≤ 26 * max 1 r * D / L ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hL0 3])
      linarith [show (26 * max 1 r) * D / L ^ 3 + (r + 2) * D / L ^ 3 = (26 * max 1 r + r + 2) * D / L ^ 3 by ring]
    have hlen_5 : (26 * max 1 r + r + 2) * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hm := mul_le_mul_of_nonneg_right hlen hD0.le
      linarith [hθD_Db, hsmall, show (26 * max 1 r + r + 2) / L ^ 3 * D = (26 * max 1 r + r + 2) * D / L ^ 3 by ring]
    have hmk := hybridAvg_markov_of_mv hb0 (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp])
      (by positivity : 0 < L / 2) _ _ m hP_1 hBL_1 hsupp hMV
    have hdisj := dirMul_l2_disjoint (PPolyR_smooth (r := r) (η := η) (ε := ε) hD_ge10 (i - 1))
      (dirSmooth_pow (dirSmooth_linear_sum_local (Q := QLayer D i)
        (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2) (fun p => (-(primeAmp η p : ℝ) : ℂ))) m)
      (PLayer_pred_disjoint_QLayer_local hi1)
    have hlin := linear_pow_l2_le (Q := QLayer D i)
      (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2) (fun p => (-(primeAmp η p : ℝ) : ℂ)) m
    have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
    have hquad2 : ∑ p ∈ QLayer D i, ‖(-(primeAmp η p : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
      simpa only [Complex.ofReal_neg] using (BPoly_quad_bound hD_ge10 hη0 hε_le1 i (1 : DirichletCharacter ℂ q) 0).2
    have hfac_le : (m.factorial : ℝ) ≤ ((r + 2) * L) ^ m :=
      (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial : ℝ) ≤ (m : ℝ) ^ m).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le m)
    have hprod_l2 : ∑ n ∈ (dirMul (PPolyR r D η ε (i - 1)) (dirPow (BPolyLin D η i) m)).support,
        ‖dirMul (PPolyR r D η ε (i - 1)) (dirPow (BPolyLin D η i) m) n‖ ^ 2 ≤ Mbound * (10 * (r + 2) * L) ^ m := by
      unfold BPolyLin; rw [hdisj, show 10 * (r + 2) * L = ((r + 2) * L) * 10 by ring, mul_pow]
      have ha := hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hquad2 m)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m) (by positivity))
      exact mul_le_mul (hP_l2 (i - 1)) ha (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have hbase : (1 / (L / 2) ^ 2) * (10 * (r + 2) * L) ≤ Real.exp (-3) := by
      rw [show (1 / (L / 2) ^ 2) * (10 * (r + 2) * L) = 40 * (r + 2) / L by field_simp [hL0.ne']; ring]; exact h40
    have hpow : (1 / (L / 2) ^ 2) ^ m * (10 * (r + 2) * L) ^ m ≤ Real.exp (3 - 3 * (r + 2) * L) := by
      rw [← mul_pow]; refine (pow_le_pow_left₀ (by positivity) hbase m).trans ?_
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith
    have hfinal : Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * (r + 2) * L)) ≤ Mbound / L := by
      have h1 : Real.exp (r * L + 1) * Real.exp (3 - 3 * (r + 2) * L) ≤ Real.exp 4 * Real.exp (-2 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * Real.pi * Mbound)
      exact (by linarith : _ ≤ Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L))).trans
        ((mul_le_mul_of_nonneg_left hexp hM_nn).trans_eq (by ring))
    calc Real.exp (r * L + 1) * hybridAvg q T b (fun χ t => if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
            ‖dirEval q χ t (PPolyR r D η ε (i - 1))‖ ^ 2 else 0)
        ≤ Real.exp (r * L + 1) * ((1 / (L / 2) ^ 2) ^ m * (32 * Real.pi * (Mbound * (10 * (r + 2) * L) ^ m))) :=
          mul_le_mul_of_nonneg_left (hmk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity))) (Real.exp_pos _).le
      _ = Real.exp (r * L + 1) * (32 * Real.pi * Mbound * ((1 / (L / 2) ^ 2) ^ m * (10 * (r + 2) * L) ^ m)) := by ring
      _ ≤ Real.exp (r * L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * (r + 2) * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
      _ ≤ Mbound / L := hfinal

private lemma residual_exit_bound_gen {q : ℕ} [NeZero q] {T b η r θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hr0 : 0 < r) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hdecay : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * LLayer (Real.log ((q : ℝ) * T)) i) *
      Real.exp (-(3 * (r / θ) / 2) * LLayer (Real.log ((q : ℝ) * T)) i / Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ≤
      1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0)
    (htail : ∀ V : ℝ, LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
      let D := Real.log ((q : ℝ) * T); let L := LLayer D i; let ε := if flag then (1 : ℝ) else -1
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L))) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤ Mbound / LLayer D i := by
  intro D; classical
  set L : ℝ := LLayer D i; set ε : ℝ := if flag then (1 : ℝ) else -1
  have hL0 : 0 < L := by linarith
  have hP_1 : ∀ n ∈ (PPolyR r D η ε i).support, 1 ≤ n := fun n hn => (PPolyR_suppBound hD_ge10 hLi n hn).1
  have hpt : hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      Real.exp 1 * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t ∧ RVal flag D η i χ t ≤ 2 * L then
          Real.exp (r * RVal flag D η i χ t) * ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ hχ
      refine integrableOn_ite_cont (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag χ hη0 hη_hi (hNZ χ hχ)))) ?_
      have h1 : MeasurableSet {t : ℝ | GoodBlocks D η ε (i + 1) χ t} := by
        rw [show {t : ℝ | GoodBlocks D η ε (i + 1) χ t} = ⋂ j ∈ Finset.range (i + 1), {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} by ext t; simp [GoodBlocks]]
        exact Finset.measurableSet_biInter _ fun j _ => (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 j)).norm continuous_const).measurableSet
      have hR := continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi i χ (hNZ χ hχ)
      unfold ResidExit; dsimp only
      exact h1.inter ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)
    · intro χ hχ
      have hR := continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi i χ (hNZ χ hχ)
      exact (integrableOn_ite_cont ((Real.continuous_exp.comp (continuous_const.mul hR)).mul ((continuous_dirEval χ hP_1).norm.pow 2))
        ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)).const_mul _
    · intro χ _ t _
      by_cases hre : ResidExit flag D η i χ t
      · rw [ite_eq_left hre]; obtain ⟨hgood, hRlo, hRhi⟩ := hre; rw [ite_eq_left ⟨hRlo, hRhi⟩]
        have hPlb := PPolyR_lower hD_ge10 hr0 hLi χ t (fun j hj => hgood j (Nat.lt_succ_of_le hj))
        rw [show YVal flag χ η t = RVal flag D η i χ t + (SVal D η ε i χ t).re by unfold RVal; ring, mul_add, Real.exp_add]
        linarith [mul_le_mul_of_nonneg_left hPlb (Real.exp_pos (r * RVal flag D η i χ t)).le]
      · rw [ite_eq_right hre]; split_ifs <;> positivity
  refine hpt.trans ?_
  have hlc := compact_layer_cake_gen (q := q) (T := T) (b := b) (a := L / 2) (b' := 2 * L) hr0 hb0 (by linarith)
    (fun χ hχ => continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi i χ (hNZ χ hχ))
    (fun χ _ => (continuous_dirEval χ hP_1).norm.pow 2) (fun _ _ _ => sq_nonneg _)
  set E_decay : ℝ := Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L))
  have hbdry : Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t =>
      if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤ 96 * Real.pi * Mbound * E_decay := by
    have ht0 := htail (L / 2) le_rfl (by linarith); dsimp only at ht0
    refine (mul_le_mul_of_nonneg_left ht0 (Real.exp_pos _).le).trans_eq ?_
    have hex : Real.exp (r * (L / 2)) * Real.exp (-r * (L / 2) - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
      rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
    have hLL : LLayer (Real.log ((q : ℝ) * T)) i = L := rfl; rw [hLL, ← hex]; ring
  have hint_le : ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t =>
      if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤ (3 / 2 : ℝ) * L * (96 * Real.pi * Mbound * E_decay) := by
    refine (setIntegral_mono_on hlc.1 (integrableOn_const (C := 96 * Real.pi * Mbound * E_decay) isCompact_Icc.measure_ne_top) measurableSet_Icc fun V hV => ?_).trans_eq ?_
    · have htV := htail V hV.1 hV.2; dsimp only at htV
      refine (mul_le_mul_of_nonneg_left htV (Real.exp_pos _).le).trans_eq ?_
      have hex : Real.exp (r * V) * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
        rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
      have hLL : LLayer (Real.log ((q : ℝ) * T)) i = L := rfl; rw [hLL, ← hex]; ring
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L - L / 2)]; ring
  have h1 : Real.exp 1 * (Real.exp (r * (L / 2)) * hybridAvg q T b (fun χ t => if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) +
      r * ∫ V in Icc (L / 2) (2 * L), Real.exp (r * V) * hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0)) ≤
      Mbound * (Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * E_decay) :=
    (mul_le_mul_of_nonneg_left (add_le_add hbdry (mul_le_mul_of_nonneg_left hint_le hr0.le)) (Real.exp_pos 1).le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hlc.2 (Real.exp_pos 1).le).trans (h1.trans ((mul_le_mul_of_nonneg_left hdecay hM_nn).trans_eq (by ring)))

private lemma halving_tree_partition_gen {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ}
    (hD : 10 ≤ D) (χ : DirichletCharacter ℂ q) (t : ℝ) (hY_cap : YVal flag χ η t ≤ 2 * D)
    (I : ℕ) (f : ℝ) (hf_nn : 0 ≤ f) :
    letI := Classical.propDecidable
    f ≤ (if Surv flag D η I χ t then f else 0) +
      ∑ i ∈ Finset.range I, ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
  classical
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hsg : ∀ i, Surv flag D η i χ t → GoodBlocks D η ε i χ t := by
    intro i; induction i with
    | zero => intro _ j hj; omega
    | succ i ih => intro hs j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact ih hs.1 j hlt; exact hs.2.1
  have hsp : ∀ i, 1 ≤ i → Surv flag D η i χ t → RVal flag D η (i - 1) χ t ≤ LLayer D i := by
    intro i hi hs
    have heq : i = (i - 1) + 1 := by omega
    have h1 : RVal flag D η (i - 1) χ t ≤ LLayer D (i - 1) / 2 := (heq ▸ hs).2.2
    rw [← LLayer_succ D (i - 1), ← heq] at h1; exact h1
  have hstep : ∀ i : ℕ, (if Surv flag D η i χ t then f else 0) ≤
      (if Surv flag D η (i + 1) χ t then f else 0) +
      ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
    intro i; by_cases hs : Surv flag D η i χ t
    · rw [ite_eq_left hs]; by_cases hs1 : Surv flag D η (i + 1) χ t
      · rw [ite_eq_left hs1]
        have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_right hs1, zero_add]; have hgood := hsg i hs
        by_cases hB : LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖
        · have hbe : BlockExit flag D η i χ t := ⟨hgood, if hi0 : i = 0 then Or.inl hi0 else Or.inr (hsp i (by omega) hs), hB⟩
          rw [ite_eq_left hbe]
          have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
        · have hBle : ‖dirEval q χ t (BPoly D η ε i)‖ ≤ LLayer D i := le_of_not_gt hB
          have hRgt : LLayer D i / 2 < RVal flag D η i χ t := by by_contra hRle; exact hs1 ⟨hs, hBle, le_of_not_gt hRle⟩
          have hgood1 : GoodBlocks D η ε (i + 1) χ t := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact hgood j hlt; exact hBle
          have hRhi : RVal flag D η i χ t ≤ 2 * LLayer D i := by
            by_cases hi0 : i = 0
            · subst hi0; have hS0 : SVal D η ε 0 χ t = 0 := by unfold SVal; simp [BPoly, layerBPoly, QLayer_zero_empty hD, dirEval]
              unfold RVal; rw [hS0, Complex.zero_re, sub_zero, show LLayer D 0 = 2 * D by simp [LLayer]]; linarith
            · have hprev := hsp i (by omega) hs
              have hSstep : SVal D η ε i χ t = SVal D η ε (i - 1) χ t + dirEval q χ t (BPoly D η ε i) := by
                unfold SVal; rw [show i + 1 = (i - 1 + 1) + 1 by omega, Finset.sum_range_succ, show i - 1 + 1 = i by omega]
              have hRstep : RVal flag D η i χ t = RVal flag D η (i - 1) χ t - (dirEval q χ t (BPoly D η ε i)).re := by
                unfold RVal; rw [hSstep, Complex.add_re]; ring
              linarith [(neg_le_abs _).trans (Complex.abs_re_le_norm (dirEval q χ t (BPoly D η ε i)))]
          rw [ite_eq_left (show ResidExit flag D η i χ t from ⟨hgood1, hRgt, hRhi⟩)]
          have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
    · rw [ite_eq_right hs]
      have h0 : 0 ≤ (if Surv flag D η (i + 1) χ t then f else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      linarith
  induction I with
  | zero => simp [Surv]
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hstep k]

private lemma meas_exit_sets {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ} (hD_ge10 : 10 ≤ D)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (χ : DirichletCharacter ℂ q)
    (hNZ : ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0) :
    (∀ k, MeasurableSet {t : ℝ | Surv flag D η k χ t}) ∧
    (∀ i, MeasurableSet {t : ℝ | BlockExit flag D η i χ t}) ∧
    (∀ i, MeasurableSet {t : ℝ | ResidExit flag D η i χ t}) := by
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hG : ∀ k, MeasurableSet {t : ℝ | GoodBlocks D η ε k χ t} := fun k => by
    rw [show {t : ℝ | GoodBlocks D η ε k χ t} = ⋂ j ∈ Finset.range k, {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} by ext t; simp [GoodBlocks]]
    exact Finset.measurableSet_biInter _ fun j _ => (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 j)).norm continuous_const).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · intro k; induction k with
    | zero => simp [Surv]
    | succ k ih =>
      unfold Surv
      exact ih.inter ((isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 k)).norm continuous_const).measurableSet.inter
        (isClosed_le (continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi k χ hNZ) continuous_const).measurableSet)
  · intro i
    have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} := by
      by_cases hi0 : i = 0; simp [hi0]
      rw [show {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ LLayer D i} by ext t; simp [hi0]]
      exact (isClosed_le (continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi (i - 1) χ hNZ) continuous_const).measurableSet
    unfold BlockExit; dsimp only
    exact (hG i).inter (h2.inter (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one_local hD_ge10 i)).norm).measurableSet)
  · intro i
    have hR := continuous_RVal_of_nz flag hD_ge10 hη0 hη_hi i χ hNZ
    unfold ResidExit; dsimp only
    exact (hG (i + 1)).inter ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)

private lemma halving_tree_moment_core {q : ℕ} [NeZero q] {T b η r θ L_star C1H : ℝ} (flag : Bool)
    (hb0 : 0 < b) (hθ0 : 0 < θ) (hr0 : 0 < r) (_hC1H : 0 < C1H)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) (hDb_le_D : Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * T))
    (hθD_Db : θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hLstar_1000 : 1000 ≤ L_star) (hD_Lstar : L_star ≤ Real.log ((q : ℝ) * T))
    (hLstar_spec : ∀ L : ℝ, L_star ≤ L →
      (26 * max 1 r + r + 2) / L ^ 3 ≤ θ / 2 ∧
      40 * (r + 2) / L ≤ Real.exp (-3) ∧
      32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * r * L) * Real.exp (-(3 * (r / θ) / 2) * L / Real.log (2 * L)) ≤ 1 / L)
    (hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0)
    (hYcap : ∀ χ ∈ primSet q, ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * T))
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPolyR r (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) j).support,
      ‖PPolyR r (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) j n‖ ^ 2 ≤ max 1 C1H * η ^ (-((r / 2) ^ 2)))
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2)
    (htail : ∀ (i : ℕ) (V : ℝ), L_star ≤ LLayer (Real.log ((q : ℝ) * T)) i →
      LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
      let D := Real.log ((q : ℝ) * T); let L := LLayer D i; let ε := if flag then (1 : ℝ) else -1
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
        96 * Real.pi * (max 1 C1H * η ^ (-((r / 2) ^ 2))) * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L))) :
    hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤
      ((32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H) * η ^ (-(r ^ 2 / 4)) := by
  classical
  set D : ℝ := Real.log ((q : ℝ) * T); set Db : ℝ := Real.log ((q : ℝ) * b)
  set ε : ℝ := if flag then (1 : ℝ) else -1; set Mbound : ℝ := max 1 C1H * η ^ (-((r / 2) ^ 2))
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hex_I : ∃ i : ℕ, LLayer D i < L_star := by
    refine ⟨⌈2 * D / L_star⌉₊ + 1, ?_⟩; unfold LLayer; rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 * D / L_star < ((⌈2 * D / L_star⌉₊ + 1 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by push_cast; linarith)
    have h2 : ((⌈2 * D / L_star⌉₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (⌈2 * D / L_star⌉₊ + 1) := by exact_mod_cast Nat.lt_two_pow_self
    have hm := mul_lt_mul_of_pos_left (h1.trans h2) (show 0 < L_star by linarith)
    rwa [mul_div_cancel₀ _ (show L_star ≠ 0 by linarith)] at hm
  let I : ℕ := Nat.find hex_I
  have hI_lt : LLayer D I < L_star := Nat.find_spec hex_I
  have hI_min : ∀ i < I, L_star ≤ LLayer D i := fun i hi => le_of_not_gt (Nat.find_min hex_I hi)
  have hI_pos : 1 ≤ I := by
    by_contra h0
    have hI0 : I = 0 := by omega
    rw [hI0, LLayer, pow_zero, div_one] at hI_lt
    linarith
  have hL_Iprev : L_star ≤ LLayer D (I - 1) := hI_min (I - 1) (by omega)
  have hmeas_Surv : ∀ k, ∀ χ ∈ primSet q, MeasurableSet {t : ℝ | Surv flag D η k χ t} :=
    fun k χ hχ => (meas_exit_sets flag hD_ge10 hη0 hη_hi χ (hNZ χ hχ)).1 k
  have hpart : hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) ≤
      hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) +
      ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) := by
    have hcontY : ∀ χ ∈ primSet q, Continuous (fun t => Real.exp (r * YVal flag χ η t)) :=
      fun χ hχ => Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag χ hη0 hη_hi (hNZ χ hχ)))
    have hint_S : ∀ χ ∈ primSet q, IntegrableOn (fun t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun χ hχ => integrableOn_ite_cont (hcontY χ hχ) (hmeas_Surv I χ hχ)
    have hint_B : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun i _ χ hχ => integrableOn_ite_cont (hcontY χ hχ) ((meas_exit_sets flag hD_ge10 hη0 hη_hi χ (hNZ χ hχ)).2.1 i)
    have hint_R : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun i _ χ hχ => integrableOn_ite_cont (hcontY χ hχ) ((meas_exit_sets flag hD_ge10 hη0 hη_hi χ (hNZ χ hχ)).2.2 i)
    have hint_BR : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        (if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) (Icc T (T + b)) :=
      fun i hi χ hχ => (hint_B i hi χ hχ).add (hint_R i hi χ hχ)
    have hint_sum : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
         (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) (Icc T (T + b)) :=
      fun χ hχ => integrable_finsetSum (Finset.range I) fun i hi => hint_BR i hi χ hχ
    have hrew : ∑ i ∈ Finset.range I, (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) =
        hybridAvg q T b (fun χ t => ∑ i ∈ Finset.range I, ((if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
          (if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0))) := by
      rw [hybridAvg_finset_sum (Finset.range I) _ hint_BR]
      exact Finset.sum_congr rfl fun i hi => (hybridAvg_add (hint_B i hi) (hint_R i hi)).symm
    rw [hrew, ← hybridAvg_add hint_S hint_sum]
    exact hybridAvg_mono hb0 (fun χ hχ => (hcontY χ hχ).continuousOn.integrableOn_compact isCompact_Icc)
      (fun χ hχ => (hint_S χ hχ).add (hint_sum χ hχ)) fun χ hχ t ht =>
      halving_tree_partition_gen flag hD_ge10 χ t (hYcap χ hχ t ht) I _ (Real.exp_pos _).le
  have hsurv_le : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
      32 * Real.pi * Real.exp (r * L_star + 1) * Mbound := by
    have hLprev10 : 10 ≤ LLayer D (I - 1) := by linarith
    have hP_supp := PPolyR_suppBound (r := r) (η := η) (ε := ε) hD_ge10 hLprev10
    have hP_1 : ∀ n ∈ (PPolyR r D η ε (I - 1)).support, 1 ≤ n := fun n hn => (hP_supp n hn).1
    have hpt : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (r * YVal flag χ η t) else 0) ≤
        Real.exp (r * L_star + 1) * hybridAvg q T b (fun χ t => ‖dirEval q χ t (PPolyR r D η ε (I - 1))‖ ^ 2) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0
        (fun χ hχ => integrableOn_ite_cont (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag χ hη0 hη_hi (hNZ χ hχ)))) (hmeas_Surv I χ hχ))
        (fun χ _ => (continuous_const.mul ((continuous_dirEval χ hP_1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc) fun χ _ t _ => ?_
      by_cases hs : Surv flag D η I χ t
      · rw [ite_eq_left hs]
        have hsg : ∀ k, Surv flag D η k χ t → GoodBlocks D η ε k χ t := by
          intro k; induction k with | zero => intro _ j hj; omega | succ k ih => intro h j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact ih h.1 j hlt; exact h.2.1
        have hR_le : RVal flag D η (I - 1) χ t ≤ L_star := by
          have heq : I = (I - 1) + 1 := by omega
          have h1 : RVal flag D η (I - 1) χ t ≤ LLayer D (I - 1) / 2 := (heq ▸ hs).2.2
          rw [← LLayer_succ D (I - 1), ← heq] at h1; exact h1.trans hI_lt.le
        have hPlb := PPolyR_lower hD_ge10 hr0 hLprev10 χ t (fun j hj => hsg I hs j (by omega))
        rw [show YVal flag χ η t = RVal flag D η (I - 1) χ t + (SVal D η ε (I - 1) χ t).re by unfold RVal; ring, mul_add, Real.exp_add]
        exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hr0.le)) hPlb (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
          (by rw [← mul_assoc, ← Real.exp_add])
      · rw [ite_eq_right hs]; positivity
    have hlen_term : (26 * max 1 r) * D / (LLayer D (I - 1)) ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have h26 : (26 * max 1 r) / (LLayer D (I - 1)) ^ 3 ≤ θ / 2 :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (hLstar_spec (LLayer D (I - 1)) hL_Iprev).1
      have hm := mul_le_mul_of_nonneg_right h26 hD0_pos.le
      linarith [hθD_Db, hsmall, show (26 * max 1 r) / (LLayer D (I - 1)) ^ 3 * D = (26 * max 1 r) * D / (LLayer D (I - 1)) ^ 3 by ring]
    have hmv := hMV (PPolyR r D η ε (I - 1)) _ (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp]) hP_supp
    exact (hpt.trans (mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left (hP_l2 (I - 1)) (by positivity))) (Real.exp_pos _).le)).trans_eq (by ring)
  have hexits_le : ∑ i ∈ Finset.range I,
      (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
       hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0)) ≤ Mbound := by
    have hlayer : ∀ i ∈ Finset.range I,
        hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) +
        hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (r * YVal flag χ η t) else 0) ≤ 2 * Mbound / LLayer D i := by
      intro i hi; have hLi_star := hI_min i (Finset.mem_range.mp hi)
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hLstar_spec (LLayer D i) hLi_star
      have hB := block_exit_bound_gen (r := r) flag hb0 hθ0 hr0 hDb_e100 hDb_le_D hθD_Db hη0 hη_hi hM_nn
        (by linarith) hs1 hs2 hs3 hNZ hP_l2 hMV
      have hR := residual_exit_bound_gen (r := r) (θ := θ) flag hb0 hr0 hD_ge10 hη0 hη_hi hM_nn (by linarith) hs4 hNZ
        (fun V hVlo hVhi => htail i V hLi_star hVlo hVhi)
      dsimp only at hB hR; linarith [show Mbound / LLayer D i + Mbound / LLayer D i = 2 * Mbound / LLayer D i by ring]
    have hgeo : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i ≤ 2 / L_star := by
      have hsum_pow : ∑ i ∈ Finset.range I, (2 : ℝ) ^ i = (2 : ℝ) ^ I - 1 := by linarith [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) I]
      have hrew : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i = ((2 : ℝ) ^ I - 1) / (2 * D) := by
        simp_rw [show ∀ i : ℕ, (1 : ℝ) / LLayer D i = (2 : ℝ) ^ i / (2 * D) from fun i => by unfold LLayer; field_simp [hD0_pos.ne'],
          ← Finset.sum_div, hsum_pow]
      rw [hrew]
      have hLI_ge : L_star / 2 ≤ LLayer D I := by
        have heq : I = (I - 1) + 1 := by omega
        rw [heq, LLayer_succ]
        linarith
      calc ((2 : ℝ) ^ I - 1) / (2 * D) ≤ (2 : ℝ) ^ I / (2 * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / LLayer D I := by unfold LLayer; field_simp [hD0_pos.ne']
        _ ≤ 1 / (L_star / 2) := one_div_le_one_div_of_le (by linarith) hLI_ge
        _ = 2 / L_star := by ring
    calc _ ≤ (2 * Mbound) * ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i := by
          refine (Finset.sum_le_sum hlayer).trans_eq ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * Mbound) * (2 / L_star) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ Mbound := by
          have := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith : (4 : ℝ) ≤ L_star)) hM_nn
          linarith [show 2 * Mbound * (2 / L_star) = Mbound * (4 / L_star) by ring]
  refine (hpart.trans (add_le_add hsurv_le hexits_le)).trans_eq ?_
  dsimp [Mbound]; rw [show -((r / 2) ^ 2) = -(r ^ 2 / 4) by ring]; ring

/-! ### Section 5: Supercritical (`θ < r`), Conductor-1 (`q = 1`, RH only), and Reflected Moment Theorems -/

private lemma weighted_tail_step_gen {q : ℕ} [NeZero q] {T b η V r θ c C2BS C3BS C1H C2H CGW V0 Ltail : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r)
    (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS) (hC1H : 0 < C1H) (hC2H : 0 < C2H)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) (hDb_le_D : Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * T))
    (hθD_Db : θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (hLtail : 100 ≤ Ltail) (hL_ge : Ltail ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hLtail_spec : ∀ L : ℝ, Ltail ≤ L →
      let ρ := r / θ; let M := max 1 r
      let C_det := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|
      let Jmax := (1 / ρ) * Real.log (2 * L)
      V0 ≤ L / 2 ∧ C_det * (1 + Jmax + Real.log L) ≤ (L / 2) / Jmax ∧
      (26 * M) / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧ (26 * M + 2) / L ^ 3 ≤ θ / 2 ∧
      1 / Real.log (L / 2) ≤ θ / 4 ∧ 1 ≤ (θ / 4) * (L / 2) ∧ Real.log (2 * L) * Jmax / (L / 2) ≤ 1 ∧
      Jmax ≤ Real.exp ((L / 2) / Jmax) ∧
      1024 * C2BS ^ 2 * Jmax ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * (r + 3)) ∧
      (1024 * Jmax ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * (r + 3)))
    (hSWA_gap : let J := leastJ_of (mul_pos hη0 (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (0 : ℝ) < Real.exp 100) (hDb_e100.trans hDb_le_D))) (by linarith : 0 < V)
      Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) + 6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ ≤
        Real.log V - (r / θ) * (J : ℝ))
    (hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' → ∀ y : ℝ, 0 < y → y ≤ h' →
      0 ≤ gwWeight η' h' y ∧
      gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * HLoss (η' * h')) ∧
      |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h') * (1 + HLoss (η' * h')))
    (hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0)
    (hP_l2 : let D := Real.log ((q : ℝ) * T); let ε := if flag then (1 : ℝ) else -1
      let Mbound := max 1 C1H * η ^ (-((r / 2) ^ 2))
      (∑ n ∈ (PPolyR r D η ε i).support, ‖PPolyR r D η ε i n‖ ^ 2 ≤ Mbound) ∧
      (∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let Upoly : ℕ →₀ ℂ := ∑ p ∈ PLayer D i, Finsupp.single p (d p)
        ∑ n ∈ (dirMul (PPolyR r D η ε i) (dirPow Upoly m)).support, ‖dirMul (PPolyR r D η ε i) (dirPow Upoly m) n‖ ^ 2 ≤
          Mbound * (C2H * ((m : ℝ) * (∑ p ∈ PLayer D i, ‖d p‖ ^ 2) + (∑ p ∈ PLayer D i, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
      DirSuppBound F N' → hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2)
    (hCov : let D := Real.log ((q : ℝ) * T)
      let J := leastJ_of (mul_pos hη0 (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)] : (0 : ℝ) < Real.exp 100) (hDb_e100.trans hDb_le_D))) (by linarith : 0 < V)
      (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log (LLayer D i)) ≤ V / (J : ℝ) →
      (J : ℝ) ≤ 4 * V →
      ∀ χ ∈ primSet q, ∀ t ∈ Icc T (T + b), V < RVal flag D η i χ t →
        let w := D / V; let h := (J : ℝ) * w
        V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
        V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
        ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖) :
    let D := Real.log ((q : ℝ) * T); let L := LLayer D i; let ε := if flag then (1 : ℝ) else -1
    let Mbound := max 1 C1H * η ^ (-((r / 2) ^ 2))
    hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-r * V - (3 * (r / θ) / 2) * L / Real.log (2 * L)) := by
  intro D L ε Mbound
  set Db : ℝ := Real.log ((q : ℝ) * b); let ρ : ℝ := r / θ
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith
  have hL_ge100 : 100 ≤ L := hLtail.trans hL_ge
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hρ0 : 0 < ρ := div_pos hr0 hθ0
  have hV_le_4D : V ≤ 4 * D := by linarith [LLayer_le_two_D hD0.le i]
  have hA : 0 < η * D := mul_pos hη0 hD0
  set J : ℕ := leastJ_of hA hV0
  have hJ4 : 4 ≤ J := leastJ_ge_four hA hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2 := leastJ_H_le hA hV0
  obtain ⟨_, hdet_max, hlen_26, hlen_28, h1s_le, hθ4V, hsJ_le1, hJ_exp, hU0_base, hUov_base⟩ := hLtail_spec L hL_ge
  have hC1_pos : 0 < Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) + 6 * Real.log (6 / min (1 / 3 : ℝ) (ρ / 2)) + 12 / θ := by
    have h1 : 1 ≤ Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) := by
      have := Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) (256 * 60 * C2BS ^ 2)); rwa [Real.log_exp] at this
    have hκ0 : 0 < min (1 / 3 : ℝ) (ρ / 2) := lt_min (by norm_num) (by positivity)
    have h2 : 0 < Real.log (6 / min (1 / 3 : ℝ) (ρ / 2)) := Real.log_pos (by rw [one_lt_div hκ0]; linarith [min_le_left (1 / 3 : ℝ) (ρ / 2)])
    exact add_pos (add_pos (lt_of_lt_of_le zero_lt_one h1) (mul_pos (by norm_num) h2)) (div_pos (by norm_num) hθ0)
  have hJ_le_Jmax : (J : ℝ) ≤ (1 / ρ) * Real.log (2 * L) := by
    have h1 : ρ * (J : ℝ) ≤ Real.log V := by linarith [hSWA_gap, hC1_pos]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (Real.log_le_log hV0 hV_hi)) (inv_nonneg.mpr hρ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul] at h2; simpa [one_div] using h2
  have hJ_le_4V : (J : ℝ) ≤ 4 * V := by
    have hlog2L_ge1 : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have h1 : (J : ℝ) ≤ Real.log (2 * L) * ((1 / ρ) * Real.log (2 * L)) :=
      hJ_le_Jmax.trans (le_mul_of_one_le_left (by positivity) hlog2L_ge1)
    dsimp only [ρ] at h1
    rw [div_le_one (by linarith)] at hsJ_le1
    linarith [h1, hsJ_le1, hV_lo]
  have hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c|) * (1 + (J : ℝ) + Real.log L) ≤ V / (J : ℝ) := by
    have hC_nn : 0 ≤ 25 + 9 * CGW + 10 * C3BS + 12 * C2BS + 2 * |Real.log c| := by linarith [abs_nonneg (Real.log c)]
    have h1 := mul_le_mul_of_nonneg_left (show 1 + (J : ℝ) + Real.log L ≤ 1 + (1 / ρ) * Real.log (2 * L) + Real.log L by linarith) hC_nn
    exact (h1.trans hdet_max).trans (div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax)
  have hSWA1 := Conjectures.NegMoments.ShortWindowStoppingAlgebra.1 D Db hDb_e100 hDb_le_D
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    weighted_tail_m0_prep_gen hθ0 hθ1 hr0 hDb_e100 hDb_le_D hθD_Db hL_ge100 hV_lo hV_hi hV_le_4D hJ4 hSWA1 hlen_26 hlen_28 h1s_le hθ4V
  have hh0 : 0 < (J : ℝ) * (D / V) := mul_pos hJ0 (div_pos hD0 hV0)
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hunion := weighted_tail_union_gen (r := r) (J := J) flag hb0 hD_ge10 hr0 hη0 hη_hi (by linarith) hNZ (hCov hdet_small hJ_le_4V)
  have hB_ov := weighted_tail_UOv_gen (r := r) (θ := θ) (C3BS := C3BS) (C2H := C2H) (Mbound := Mbound) (ε := ε)
    hb0 hD_ge10 hη0 hη_hi hθ0 hr0 hC3BS hC2H hM_nn (by linarith) hV_lo hV_hi hJ4 hJH hm0_le_V hlen_ov hJ_le_Jmax hUov_base hexp_m0
    (fun y hy hyh => (hBS_conv η _ hη0 (by linarith) hh0 y hy hyh).2.2) (hP_l2.2 (dOv η _) _ hm0_pos) hMV
  have hB_0 := weighted_tail_ULong0_gen (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hb0 hD_ge10 hθ0 hr0 hC2BS hM_nn (by linarith) hV_lo hV_hi hJ4 hJH hθms_nn hm0_le hm0_le_V hlen_main hJ_le_Jmax hU0_base hexp_m0
    (fun y hy hyh => let h' := hBS_conv η _ hη0 (by linarith) hh0 y hy hyh; ⟨h'.1, h'.2.1⟩) hP_l2.1 hMV
  have hB_J : ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η (D / V) ((J : ℝ) * (D / V)) j)‖ then
        ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by
    have hterm : ∀ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η (D / V) ((J : ℝ) * (D / V)) j)‖ then
          ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)) := fun j hj => by
      obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
      exact weighted_tail_ULongJ_single_gen (r := r) (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
        hb0 hD_ge10 hη0 hθ0 hθ1 hr0 hC2BS hM_nn (by linarith) hV_lo hV_hi hJ4 hj1 hjJ hJH hs_pos hθms_nn hlen_main
        hJ_le_Jmax hsJ_le1 hSWA_gap (fun y hy hyh => let h' := hBS_conv η _ hη0 (by linarith) hh0 y hy hyh; ⟨h'.1, h'.2.1⟩) hP_l2.1 hMV
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
    have hJ_le_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) :=
      (hJ_le_Jmax.trans hJ_exp).trans (Real.exp_le_exp.mpr (div_le_div₀ (by positivity) hV_lo hJ0 hJ_le_Jmax))
    calc ((J - 1 : ℕ) : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ)))
        ≤ (J : ℝ) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-r * V - 10 * V / (J : ℝ))) := mul_le_mul_of_nonneg_right hJ_le_exp (by positivity)
      _ = 32 * Real.pi * Mbound * Real.exp (-r * V - 9 * V / (J : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 32 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have : 0 < V / (J : ℝ) := div_pos hV0 hJ0
            linarith [show 9 * V / (J : ℝ) = 9 * (V / (J : ℝ)) by ring,
              show 3 * V / (J : ℝ) = 3 * (V / (J : ℝ)) by ring])) (by positivity)
  have htot : hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then ‖dirEval q χ t (PPolyR r D η ε i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-r * V - 3 * V / (J : ℝ)) := by linarith only [hunion, hB_ov, hB_0, hB_J]
  refine htot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
  have hstep : (3 * ρ / 2) * L / Real.log (2 * L) ≤ 3 * V / (J : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax) (by norm_num : (0 : ℝ) ≤ 3)
    have e1 : 3 * ((L / 2) / ((1 / ρ) * Real.log (2 * L))) = (3 * ρ / 2) * L / Real.log (2 * L) := by field_simp [hρ0.ne', hlog2L_pos.ne']
    linarith [h1, e1, show 3 * (V / (J : ℝ)) = 3 * V / (J : ℝ) by ring]
  dsimp [ρ] at hstep; linarith

/-- Supercritical lower-threshold lemma: when `0 < θ < r` and `1 ≤ K`, `1 / D ≤ K * D ^ (-θ / r) / log D`
    for all sufficiently large `D`. -/
lemma supercritical_eta_ge_inv_D {r θ K : ℝ} (hθ0 : 0 < θ) (hθr : θ < r) (hK : 1 ≤ K) :
    ∃ D1 : ℝ, Real.exp 100 ≤ D1 ∧ ∀ D : ℝ, D1 ≤ D → 1 / D ≤ K * D ^ (-θ / r) / Real.log D := by
  have hr0 : 0 < r := hθ0.trans hθr
  set δ : ℝ := 1 - θ / r
  have hδ0 : 0 < δ := by dsimp [δ]; rw [sub_pos, div_lt_one hr0]; exact hθr
  have hlim : Tendsto (fun D : ℝ => Real.log D / D ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ0).tendsto_div_nhds_zero
  obtain ⟨D1, hD1⟩ := eventually_atTop.mp ((hlim.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (Real.exp 100)))
  refine ⟨max (Real.exp 100) D1, le_max_left .., fun D hD => ?_⟩
  obtain ⟨hlt, hDe⟩ := hD1 D ((le_max_right ..).trans hD)
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hDe
  have hlogD0 : 0 < Real.log D := by have := Real.log_le_log (Real.exp_pos 100) hDe; rw [Real.log_exp] at this; linarith
  have hlog_le : Real.log D ≤ D ^ δ := (div_lt_one (Real.rpow_pos_of_pos hD0 δ)).mp hlt |>.le
  rw [div_le_div_iff₀ hD0 hlogD0]
  have hpow : D ^ (-θ / r) * D = D ^ δ := by
    conv_lhs => rhs; rw [← Real.rpow_one D]
    rw [← Real.rpow_add hD0]; congr 1; dsimp [δ]; ring
  calc 1 * Real.log D ≤ D ^ δ := by linarith
    _ = 1 * (D ^ (-θ / r) * D) := by rw [one_mul, hpow]
    _ ≤ K * (D ^ (-θ / r) * D) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = K * D ^ (-θ / r) * D := by ring

/-- **Deliverable A1**: Supercritical single-modulus hybrid negative moment (`q ≥ 3`, `0 < θ ≤ 1`,
    unrestricted `θ < r`), covering BOTH `[T, T + b]` and reflected `[-(T + b), -T]`. -/
theorem single_modulus_supercritical_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθr : θ < r) :
    ∃ K C D0 : ℝ, 1 ≤ K ∧ 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (flag : Bool) (q : ℕ) [NeZero q] (T b η : ℝ),
        3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
        D0 ≤ Real.log ((q : ℝ) * b) → θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        K * (Real.log ((q : ℝ) * T)) ^ (-θ / r) / Real.log (Real.log ((q : ℝ) * T)) ≤ η → η ≤ 1 / 4 →
        (1 / (b * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) ∧
        (1 / (b * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) := by
  have hr0 : 0 < r := hθ0.trans hθr
  have hρ_gt1 : 1 < r / θ := (one_lt_div hθ0).mpr hθr
  obtain ⟨CGW, hCGW, hGW_raw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨C1BS, C2BS, C3BS, _, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap_raw⟩ := pointwise_Y_cap hGRH zero_lt_one
  let C1 : ℝ := Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) + 6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ
  obtain ⟨K, D0_swa, V0, hK1, hD0_swa, hV0_1, hSWA_gt⟩ := (Conjectures.NegMoments.ShortWindowStoppingAlgebra.2 r θ 1 C1 hr0 hθ0 hθ1 zero_lt_one).2 hρ_gt1
  obtain ⟨D1_inv, hD1_e100, hD1_inv⟩ := supercritical_eta_ge_inv_D hθ0 hθr hK1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ := weighted_tail_thresholds_gen (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0) (c := 1) hθ0 hr0 hC2BS hC3BS hC2H
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds_gen hθ0 hr0 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max (max Dcap D1_inv) (max (max (Real.exp 100) D0_swa) L_star)
  refine ⟨K, C, D0, hK1, by positivity, (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  intro flag q _ T b η hq hT hb hbT hprim hDb_D0 hθD_Db hη_lo hη_hi
  set D : ℝ := Real.log ((q : ℝ) * T); set Db : ℝ := Real.log ((q : ℝ) * b)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := Real.log_le_log (by positivity) (by nlinarith)
  have hDb_e100 : Real.exp 100 ≤ Db := ((le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))).trans hDb_D0
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hD_inv : 1 / D ≤ η := (hD1_inv D (((le_max_right ..).trans (le_max_left ..)).trans (hDb_D0.trans hDb_le_D))).trans hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos one_pos hD0_pos) hD_inv
  have hNZ : ∀ χ ∈ primSet q, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0 :=
    fun χ _ t => LFunction_lineS_ne_zero hGRH χ hη0 hη_hi t
  have hpos_bd : (1 / (b * ((primSet q).card : ℝ))) *
      (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)) := by
    have heq : (1 / (b * ((primSet q).card : ℝ))) * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) =
        hybridAvg q T b (fun χ t => Real.exp (r * YVal flag χ η t)) := by
      unfold hybridAvg; congr 1; refine Finset.sum_congr rfl fun χ hχ => integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (exp_r_YVal_eq_Fg_of_nz flag χ hη0 t (hNZ χ hχ t)).symm
    rw [heq]
    have hε1 : |(if flag then (1 : ℝ) else -1)| ≤ 1 := by cases flag <;> simp
    have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' → ∀ y : ℝ, 0 < y → y ≤ h' →
        0 ≤ gwWeight η' h' y ∧ gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * HLoss (η' * h')) ∧
        |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h') * (1 + HLoss (η' * h')) := by
      intro η' h' hη'0 hη'1 hh'0 y hy hyh
      have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
      dsimp only at hb'
      have heq_w : (y * (if |y| ≤ h' then 2 * Real.pi * ∫ u in Icc η' 2, Real.sinh ((h' - |y|) * u) / (Real.cosh (h' * u) - 1) else 0)) / (2 * Real.pi) =
          gwWeight η' h' y := by
        unfold gwWeight; simp only [abs_of_pos hy, hyh, ite_true]; field_simp [Real.pi_ne_zero]
      rw [heq_w] at hb'; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
    have hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' → Real.log N' ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db → DirSuppBound F N' →
        hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 := fun F N' hN1 hN_le hsupp => by
      have hmv := hybrid_mean_value_le (T := T) hq hb hprim hDb_e100 hN1 hN_le F.support (fun n hn => hsupp n hn) (fun n => F n)
      have hev : ∀ χ t, dirEval q χ t F = ∑ n ∈ F.support, F n * χ (n : ZMod q) * dirWave n t := fun χ t => rfl
      simpa only [hev] using hmv
    refine halving_tree_moment_core (q := q) (T := T) (b := b) (η := η) (r := r) (θ := θ) (L_star := L_star) (C1H := C1H) flag
      hb0 hθ0 hr0 hC1H hDb_e100 hDb_le_D hθD_Db hη0 hη_hi ((le_max_left ..).trans hLstar_ge)
      (((le_max_right ..).trans (le_max_right ..)).trans (hDb_D0.trans hDb_le_D)) hLstar_spec hNZ
      (fun χ hχ t ht => hYcap_raw q T b η hq hT hb hbT (((le_max_left ..).trans (le_max_left ..)).trans (hDb_D0.trans hDb_le_D))
        hD_inv hη_hi flag χ (by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2) t ht)
      (fun j => (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1) hMV ?_
    intro i V hLi_star hVlo hVhi
    have hLi_tail : Ltail ≤ LLayer D i := ((le_max_right ..).trans hLstar_ge).trans hLi_star
    have hV0 : 0 < V := by
      have h1000 : (1000 : ℝ) ≤ L_star := (le_max_left 1000 Ltail).trans hLstar_ge
      have hL1000 : (1000 : ℝ) ≤ LLayer D i := h1000.trans hLi_star
      have h500 : (500 : ℝ) ≤ LLayer D i / 2 := by linarith
      exact lt_of_lt_of_le (by norm_num) (h500.trans hVlo)
    have hSWA_inst := hSWA_gt D η V (leastJ_of (mul_pos hη0 hD0_pos) hV0)
      (((le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))).trans (hDb_D0.trans hDb_le_D))
      (by simpa [show (-1 : ℝ) / (r / θ) = -θ / r by field_simp [hr0.ne', hθ0.ne']] using hη_lo) hη_hi
      ((hLtail_spec (LLayer D i) hLi_tail).1.trans hVlo) (by linarith [LLayer_le_two_D hD0_pos.le i])
      (leastJ_spec (mul_pos hη0 hD0_pos) hV0) (leastJ_min (mul_pos hη0 hD0_pos) hV0)
    refine weighted_tail_step_gen (c := 1) (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C1H := C1H) (C2H := C2H) (V0 := V0) (Ltail := Ltail)
      flag hb0 hθ0 hθ1 hr0 hCGW hC2BS hC3BS hC1H hC2H hDb_e100 hDb_le_D hθD_Db hη0 hη_hi hLtail_ge hLi_tail hVlo hVhi
      hLtail_spec hSWA_inst hBS_conv hNZ (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H i (hHTH_raw η · hη0 hη_hi)) hMV ?_
    dsimp only; intro hdet_small _ χ hχ t ht hR
    exact residual_cover hCGW hC2BS hC3BS hGW_raw hBS_conv hGRH hq hT hbT zero_lt_one hD_ge10 hD_inv hη_hi
      (by linarith [(le_max_left 1000 Ltail).trans hLstar_ge, hLi_star]) hVlo hVhi (leastJ_ge_four (mul_pos hη0 hD0_pos) hV0)
      (leastJ_H_le (mul_pos hη0 hD0_pos) hV0) hdet_small flag χ (by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2) ht hR
  exact ⟨hpos_bd, (single_modulus_reflected_eq flag q T b η r hη0 hη_hi).le.trans hpos_bd⟩

/-- **Deliverable A3 (subcritical reflected)**: Reflected negative-axis `[-(T+b), -T]` for `q ≥ 3`, `0 < r ≤ θ`. -/
theorem single_modulus_subcritical_reflected_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (flag : Bool) (q : ℕ) [NeZero q] (T b η : ℝ),
        3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
        D0 ≤ Real.log ((q : ℝ) * b) → θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        (1 / (b * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) := by
  obtain ⟨C, D0, hC, hD0, hMain⟩ := Conjectures.NegMoments.SingleModulusHybridMoment hGRH r θ c hθ0 hθ1 hr0 hrθ hc
  refine ⟨C, D0, hC, hD0, fun flag q _ T b η hq hT hb hbT hprim hDb hθDb hη_lo hη_hi => ?_⟩
  have hDpos : 0 < Real.log ((q : ℝ) * T) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hDpos) hη_lo
  rw [single_modulus_reflected_eq flag q T b η r hη0 hη_hi]
  have hres := hMain q T b η hq hT hb hbT (by convert hprim using 2; ext χ; simp [primSet]) hDb hθDb hη_lo hη_hi
  cases flag
  · simpa [ApAllModuli.Fg, lineS, primSet] using hres.1
  · simpa [ApAllModuli.Fg, lineS, primSet] using hres.2

/-- **Deliverable A2 (subcritical `q = 1`, RH only)**: Conductor-1 short windows `1 ≤ b ≤ T`, `θ log T ≤ log b`,
    `0 < r ≤ θ`, `c / log T ≤ η ≤ 1/4`, BOTH `[T, T+b]` and `[-(T+b), -T]`. -/
theorem zeta_short_subcritical_rh (hRH : RiemannHypothesis)
    {r θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr0 : 0 < r) (hrθ : r ≤ θ) (hc : 0 < c) :
    ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (flag : Bool) (T b η : ℝ), 10 ≤ T → 1 ≤ b → b ≤ T →
        D0 ≤ Real.log b → θ * Real.log T ≤ Real.log b → c / Real.log T ≤ η → η ≤ 1 / 4 →
        (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) ∧
        (1 / b) * (∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) := by
  have hρ1 : r / θ ≤ 1 := (div_le_one hθ0).mpr hrθ
  obtain ⟨CGW, hCGW, hGW_raw⟩ := zeta_short_gw hRH
  obtain ⟨C1BS, C2BS, C3BS, _, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap_raw⟩ := zeta_pointwise_Y_cap hRH hc
  let C1 : ℝ := Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) + 6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ
  obtain ⟨V0, hV0_1, hSWA_le⟩ := (Conjectures.NegMoments.ShortWindowStoppingAlgebra.2 r θ c C1 hr0 hθ0 hθ1 hc).1 hρ1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ := weighted_tail_thresholds_gen (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0) (c := c) hθ0 hr0 hC2BS hC3BS hC2H
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds_gen hθ0 hr0 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max Dcap (max (Real.exp 100) L_star)
  refine ⟨C, D0, by positivity, (le_max_left ..).trans (le_max_right ..), ?_⟩
  intro flag T b η hT hb hbT hDb_D0 hθD_Db hη_lo hη_hi
  have hDb_e100 : Real.exp 100 ≤ Real.log ((1 : ℕ) * b) := by simpa using ((le_max_left ..).trans (le_max_right ..)).trans hDb_D0
  have hDb_le_D : Real.log ((1 : ℕ) * b) ≤ Real.log ((1 : ℕ) * T) := by simpa using Real.log_le_log (by linarith) hbT
  have hD_ge10 : 10 ≤ Real.log ((1 : ℕ) * T) := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) (hDb_e100.trans hDb_le_D)
  have hD0_pos : 0 < Real.log ((1 : ℕ) * T) := by linarith
  have hη_lo' : c / Real.log ((1 : ℕ) * T) ≤ η := by simpa using hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hc hD0_pos) hη_lo'
  have hNZ : ∀ χ ∈ primSet 1, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0 := by
    intro χ hχ t; rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ; exact LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t
  have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' → ∀ y : ℝ, 0 < y → y ≤ h' →
      0 ≤ gwWeight η' h' y ∧ gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * HLoss (η' * h')) ∧
      |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h') * (1 + HLoss (η' * h')) := by
    intro η' h' hη'0 hη'1 hh'0 y hy hyh
    have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
    dsimp only at hb'
    have heq_w : (y * (if |y| ≤ h' then 2 * Real.pi * ∫ u in Icc η' 2, Real.sinh ((h' - |y|) * u) / (Real.cosh (h' * u) - 1) else 0)) / (2 * Real.pi) =
        gwWeight η' h' y := by
      unfold gwWeight; simp only [abs_of_pos hy, hyh, ite_true]; field_simp [Real.pi_ne_zero]
    rw [heq_w] at hb'; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  have hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((1 : ℕ) * b) - (8 / 10 : ℝ) * Real.log ((1 : ℕ) * b) / Real.log (Real.log ((1 : ℕ) * b)) →
      DirSuppBound F N' → hybridAvg 1 T b (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 :=
    fun F N' hN1 hN_le hsupp =>
      zeta_short_mean_value_le (T := T) hb (by simpa using hDb_e100) hN1 (by simpa using hN_le) F hsupp
  have hpos_bd : (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
      C * η ^ (-(r ^ 2 / 4)) := by
    have heq : (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) =
        hybridAvg 1 T b (fun χ t => Real.exp (r * YVal flag χ η t)) := by
      unfold hybridAvg; rw [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (exp_r_YVal_eq_Fg_of_nz flag 1 hη0 t (LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t)).symm
    rw [heq]
    have hε1 : |(if flag then (1 : ℝ) else -1)| ≤ 1 := by cases flag <;> simp
    refine halving_tree_moment_core (q := 1) (T := T) (b := b) (η := η) (r := r) (θ := θ) (L_star := L_star) (C1H := C1H) flag
      (by linarith) hθ0 hr0 hC1H hDb_e100 hDb_le_D (by simpa using hθD_Db) hη0 hη_hi ((le_max_left ..).trans hLstar_ge)
      (by simpa using ((le_max_right ..).trans (le_max_right ..)).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT)))
      hLstar_spec hNZ
      (fun χ hχ t ht => by
        rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ
        simpa using hYcap_raw T b η hT hb hbT ((le_max_left ..).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT))) hη_lo hη_hi flag t ht)
      (fun j => (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1) hMV ?_
    intro i V hLi_star hVlo hVhi
    have hLi_tail : Ltail ≤ LLayer (Real.log ((1 : ℕ) * T)) i := ((le_max_right ..).trans hLstar_ge).trans hLi_star
    have hV0 : 0 < V := by
      have hL1000 := ((le_max_left (1000 : ℝ) Ltail).trans hLstar_ge).trans hLi_star
      have h500 : (500 : ℝ) ≤ LLayer (Real.log ((1 : ℕ) * T)) i / 2 :=
        (show (500 : ℝ) = 1000 / 2 by norm_num).le.trans (div_le_div_of_nonneg_right hL1000 (by norm_num))
      exact lt_of_lt_of_le (by norm_num) (h500.trans hVlo)
    have hSWA_inst := hSWA_le (Real.log ((1 : ℕ) * T)) η V (leastJ_of (mul_pos hη0 hD0_pos) hV0) hD_ge10 hη_lo' hη_hi
      ((hLtail_spec _ hLi_tail).1.trans hVlo) (by linarith [LLayer_le_two_D hD0_pos.le i])
      (leastJ_spec (mul_pos hη0 hD0_pos) hV0) (leastJ_min (mul_pos hη0 hD0_pos) hV0)
    refine weighted_tail_step_gen (c := c) (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C1H := C1H) (C2H := C2H) (V0 := V0) (Ltail := Ltail)
      flag (by linarith) hθ0 hθ1 hr0 hCGW hC2BS hC3BS hC1H hC2H hDb_e100 hDb_le_D (by simpa using hθD_Db) hη0 hη_hi
      hLtail_ge hLi_tail hVlo hVhi hLtail_spec hSWA_inst hBS_conv hNZ
      (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H i (hHTH_raw η · hη0 hη_hi)) hMV ?_
    dsimp only; intro hdet_small hJ_le_4V χ hχ t ht hR
    rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ
    exact zeta_residual_cover hRH hCGW hC2BS hC3BS hGW_raw hBS_conv hT (by linarith) hbT hc (by simpa using hD_ge10)
      (by simpa using hη_lo') hη_hi (by simpa using show 10 ≤ LLayer (Real.log ((1 : ℕ) * T)) i by linarith [(le_max_left ..).trans hLstar_ge])
      (by simpa using hVlo) (by simpa using hVhi) (leastJ_ge_four (mul_pos hη0 hD0_pos) hV0)
      (by simpa using leastJ_H_le (mul_pos hη0 hD0_pos) hV0) hJ_le_4V (by simpa using hdet_small) flag t ht (by simpa using hR)
  exact ⟨hpos_bd, (zeta_reflected_eq flag T b η r hη0 hη_hi).le.trans hpos_bd⟩

/-- **Deliverable A2 (supercritical `q = 1`, RH only)**: Conductor-1 short windows `1 ≤ b ≤ T`, `θ log T ≤ log b`,
    unrestricted `θ < r`, `K * (log T)^(-θ/r) / log(log T) ≤ η ≤ 1/4`, BOTH `[T, T+b]` and `[-(T+b), -T]`. -/
theorem zeta_short_supercritical_rh (hRH : RiemannHypothesis)
    {r θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθr : θ < r) :
    ∃ K C D0 : ℝ, 1 ≤ K ∧ 0 < C ∧ Real.exp 100 ≤ D0 ∧
      ∀ (flag : Bool) (T b η : ℝ), 10 ≤ T → 1 ≤ b → b ≤ T →
        D0 ≤ Real.log b → θ * Real.log T ≤ Real.log b →
        K * (Real.log T) ^ (-θ / r) / Real.log (Real.log T) ≤ η → η ≤ 1 / 4 →
        (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) ∧
        (1 / b) * (∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          C * η ^ (-(r ^ 2 / 4)) := by
  have hr0 : 0 < r := hθ0.trans hθr
  have hρ_gt1 : 1 < r / θ := (one_lt_div hθ0).mpr hθr
  obtain ⟨CGW, hCGW, hGW_raw⟩ := zeta_short_gw hRH
  obtain ⟨C1BS, C2BS, C3BS, _, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (r / 2) (by linarith)
  obtain ⟨Dcap, hDcap_e100, hYcap_raw⟩ := zeta_pointwise_Y_cap hRH zero_lt_one
  let C1 : ℝ := Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) + 6 * Real.log (6 / min (1 / 3 : ℝ) ((r / θ) / 2)) + 12 / θ
  obtain ⟨K, D0_swa, V0, hK1, hD0_swa, hV0_1, hSWA_gt⟩ := (Conjectures.NegMoments.ShortWindowStoppingAlgebra.2 r θ 1 C1 hr0 hθ0 hθ1 zero_lt_one).2 hρ_gt1
  obtain ⟨D1_inv, hD1_e100, hD1_inv⟩ := supercritical_eta_ge_inv_D hθ0 hθr hK1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ := weighted_tail_thresholds_gen (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0) (c := 1) hθ0 hr0 hC2BS hC3BS hC2H
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := section4_thresholds_gen hθ0 hr0 hLtail_ge
  let C : ℝ := (32 * Real.pi * Real.exp (r * L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max (max Dcap D1_inv) (max (max (Real.exp 100) D0_swa) L_star)
  refine ⟨K, C, D0, hK1, by positivity, (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  intro flag T b η hT hb hbT hDb_D0 hθD_Db hη_lo hη_hi
  have hDb_e100 : Real.exp 100 ≤ Real.log ((1 : ℕ) * b) := by simpa using ((le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))).trans hDb_D0
  have hDb_le_D : Real.log ((1 : ℕ) * b) ≤ Real.log ((1 : ℕ) * T) := by simpa using Real.log_le_log (by linarith) hbT
  have hD_ge10 : 10 ≤ Real.log ((1 : ℕ) * T) := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) (hDb_e100.trans hDb_le_D)
  have hD0_pos : 0 < Real.log ((1 : ℕ) * T) := by linarith
  have hD_inv : 1 / Real.log T ≤ η := (hD1_inv (Real.log T) (((le_max_right ..).trans (le_max_left ..)).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT)))).trans hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos one_pos (by simpa using hD0_pos)) hD_inv
  have hNZ : ∀ χ ∈ primSet 1, ∀ t : ℝ, DirichletCharacter.LFunction χ (lineS η t) ≠ 0 := by
    intro χ hχ t; rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ; exact LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t
  have hBS_conv : ∀ (η' h' : ℝ), 0 < η' → η' ≤ 1 → 0 < h' → ∀ y : ℝ, 0 < y → y ≤ h' →
      0 ≤ gwWeight η' h' y ∧ gwWeight η' h' y ≤ C2BS * (1 + (y / h') * (1 - y / h') * HLoss (η' * h')) ∧
      |gwWeight η' h' y - (Real.exp (-(η' * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h') * (1 + HLoss (η' * h')) := by
    intro η' h' hη'0 hη'1 hh'0 y hy hyh
    have hb' := (hBS_raw η' h' hη'0 hη'1 hh'0).2.2.2.2 y hy hyh
    dsimp only at hb'
    have heq_w : (y * (if |y| ≤ h' then 2 * Real.pi * ∫ u in Icc η' 2, Real.sinh ((h' - |y|) * u) / (Real.cosh (h' * u) - 1) else 0)) / (2 * Real.pi) =
        gwWeight η' h' y := by
      unfold gwWeight; simp only [abs_of_pos hy, hyh, ite_true]; field_simp [Real.pi_ne_zero]
    rw [heq_w] at hb'; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  have hMV : ∀ (F : ℕ →₀ ℂ) (N' : ℝ), 1 ≤ N' →
      Real.log N' ≤ Real.log ((1 : ℕ) * b) - (8 / 10 : ℝ) * Real.log ((1 : ℕ) * b) / Real.log (Real.log ((1 : ℕ) * b)) →
      DirSuppBound F N' → hybridAvg 1 T b (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) ≤ 32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2 :=
    fun F N' hN1 hN_le hsupp =>
      zeta_short_mean_value_le (T := T) hb (by simpa using hDb_e100) hN1 (by simpa using hN_le) F hsupp
  have hpos_bd : (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
      C * η ^ (-(r ^ 2 / 4)) := by
    have heq : (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) =
        hybridAvg 1 T b (fun χ t => Real.exp (r * YVal flag χ η t)) := by
      unfold hybridAvg; rw [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact (exp_r_YVal_eq_Fg_of_nz flag 1 hη0 t (LFunction_modOne_lineS_ne_zero hRH hη0 hη_hi t)).symm
    rw [heq]
    have hε1 : |(if flag then (1 : ℝ) else -1)| ≤ 1 := by cases flag <;> simp
    refine halving_tree_moment_core (q := 1) (T := T) (b := b) (η := η) (r := r) (θ := θ) (L_star := L_star) (C1H := C1H) flag
      (by linarith) hθ0 hr0 hC1H hDb_e100 hDb_le_D (by simpa using hθD_Db) hη0 hη_hi ((le_max_left ..).trans hLstar_ge)
      (by simpa using ((le_max_right ..).trans (le_max_right ..)).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT))) hLstar_spec hNZ
      (fun χ hχ t ht => by
        rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ
        simpa using hYcap_raw T b η hT hb hbT (((le_max_left ..).trans (le_max_left ..)).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT))) hD_inv hη_hi flag t ht)
      (fun j => (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1) hMV ?_
    intro i V hLi_star hVlo hVhi
    have hLi_tail : Ltail ≤ LLayer (Real.log ((1 : ℕ) * T)) i := ((le_max_right ..).trans hLstar_ge).trans hLi_star
    have hV0 : 0 < V := by
      have hL1000 := ((le_max_left (1000 : ℝ) Ltail).trans hLstar_ge).trans hLi_star
      have h500 : (500 : ℝ) ≤ LLayer (Real.log ((1 : ℕ) * T)) i / 2 :=
        (show (500 : ℝ) = 1000 / 2 by norm_num).le.trans (div_le_div_of_nonneg_right hL1000 (by norm_num))
      exact lt_of_lt_of_le (by norm_num) (h500.trans hVlo)
    have hSWA_inst := hSWA_gt (Real.log ((1 : ℕ) * T)) η V (leastJ_of (mul_pos hη0 hD0_pos) hV0)
      (by simpa using ((le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))).trans (hDb_D0.trans (Real.log_le_log (by linarith) hbT)))
      (by simpa [show (-1 : ℝ) / (r / θ) = -θ / r by field_simp [hr0.ne', hθ0.ne']] using hη_lo) hη_hi
      ((hLtail_spec _ hLi_tail).1.trans hVlo) (by linarith [LLayer_le_two_D hD0_pos.le i])
      (leastJ_spec (mul_pos hη0 hD0_pos) hV0) (leastJ_min (mul_pos hη0 hD0_pos) hV0)
    refine weighted_tail_step_gen (c := 1) (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C1H := C1H) (C2H := C2H) (V0 := V0) (Ltail := Ltail)
      flag (by linarith) hθ0 hθ1 hr0 hCGW hC2BS hC3BS hC1H hC2H hDb_e100 hDb_le_D (by simpa using hθD_Db) hη0 hη_hi
      hLtail_ge hLi_tail hVlo hVhi hLtail_spec hSWA_inst hBS_conv hNZ
      (PPolyR_l2_le hD_ge10 hr0 hη0 hη_hi hε1 hC1H hC2H i (hHTH_raw η · hη0 hη_hi)) hMV ?_
    dsimp only; intro hdet_small hJ_le_4V χ hχ t ht hR
    rw [primSet_one_eq, Finset.mem_singleton] at hχ; subst hχ
    exact zeta_residual_cover hRH hCGW hC2BS hC3BS hGW_raw hBS_conv hT (by linarith) hbT zero_lt_one (by simpa using hD_ge10)
      (by simpa using hD_inv) hη_hi (by simpa using show 10 ≤ LLayer (Real.log ((1 : ℕ) * T)) i by linarith [(le_max_left ..).trans hLstar_ge])
      (by simpa using hVlo) (by simpa using hVhi) (leastJ_ge_four (mul_pos hη0 hD0_pos) hV0)
      (by simpa using leastJ_H_le (mul_pos hη0 hD0_pos) hV0) hJ_le_4V (by simpa using hdet_small) flag t ht (by simpa using hR)
  exact ⟨hpos_bd, (zeta_reflected_eq flag T b η r hη0 hη_hi).le.trans hpos_bd⟩

/-! ### Section 6: Coarse single-line exponential bounds (`eq:all-coarse` / `lem:singleline`) -/

private lemma dir_logH_bound_local {a h : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ h) :
    SingleLineWeight.H (Real.exp (-a) * h) ≤ a + 1 := by
  let u := Real.exp (-a)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hanti := MertensRH.H_strictAnti.antitoneOn hu (hu.trans_le (le_mul_of_one_le_right hu.le hh)) (le_mul_of_one_le_right hu.le hh)
  refine hanti.trans ?_
  change -Real.log (1 - Real.exp (-u)) ≤ a + 1
  have hdiv : u / 2 ≤ 1 - Real.exp (-u) := by
    rw [Real.exp_neg, le_sub_comm, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (show 0 ≤ 1 - u / 2 by linarith),
      mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have hl := Real.log_le_log (by positivity : 0 < u / 2) hdiv
  rw [Real.log_div hu.ne' (by norm_num), show Real.log u = -a from Real.log_exp _] at hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma dirFull_bound_local {l : ℕ} (χ : DirichletCharacter ℂ l) {η h : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(CoarseBounds.dirFull χ η h t).re ≤ Real.exp h * (4 + 18 * SingleLineWeight.H (η * h)) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let B := 4 + 18 * SingleLineWeight.H (η * h)
  have hL : 0 ≤ SingleLineWeight.H (η * h) := (MertensRH.H_pos (mul_pos hη hh)).le
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm : ∀ n ∈ S, ‖(SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t‖ ≤ B := by
    intro n hn; obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    let y := Real.log (n : ℝ)
    have hy : 0 < y := Real.log_pos hn1
    have hyh : y ≤ h := (Real.log_le_iff_le_exp (by linarith)).mpr ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hv := SingleLineWeight.weight_bound hh hy hyh hη hη2
    have he : Real.exp (-(η * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y / h - 1 / 2)] : y / h * (1 - y / h) ≤ 1) hL
    have hb : SingleLineWeight.weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4 * he + 18 * hcor
    have hnw := SingleLineWeight.weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (Real.sqrt_nonneg _))
    rw [norm_mul, norm_mul, show ‖SingleLinePrime.wave n t‖ = 1 from norm_dirWave (by omega) t, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hpos]
    refine (mul_le_of_le_one_right hpos (χ.norm_le_one _)).trans ?_
    unfold SingleLineMass.term
    have h1 : SingleLineWeight.weight η h y * ArithmeticFunction.vonMangoldt n / (y * Real.sqrt (n : ℝ)) ≤
        SingleLineWeight.weight η h y := by
      rw [div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr (by linarith)))]
      have hvm : ArithmeticFunction.vonMangoldt n ≤ y * Real.sqrt (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (le_mul_of_one_le_right hy.le (Real.one_le_sqrt.mpr hn1.le))
      exact mul_le_mul_of_nonneg_left hvm hnw
    exact h1.trans hb
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ Real.exp h := by
    have h1 : S.card ≤ ⌊Real.exp h⌋₊ := by dsimp [S]; rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right hcard hB

private lemma dir_pointwise_small_D_local
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (a t : ℝ),
      3 ≤ l → χ.IsPrimitive → a0 ≤ a → Real.log ((l : ℝ) * (2 + |t|)) ≤ 2 * MertensRH.E 1 a →
      ‖ApAllModuli.Fg flag χ (lineS (Real.exp (-a)) t)‖ ≤ Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  have hev : ∀ᶠ a : ℝ in atTop,
      20 ≤ a ∧ Real.exp 4 ≤ MertensRH.E 1 a ∧ a / 2 ≤ Real.log (MertensRH.E 1 a) ∧
      (4 + 18 * (a + 1)) ^ 2 ≤ MertensRH.E 1 a ∧ 1 + Real.exp a / 2 ≤ Real.exp (MertensRH.E 1 a) := by
    filter_upwards [eventually_ge_atTop (20 : ℝ), SingleLineMass.eventual_scales zero_lt_one 0 (Real.exp 4),
      SingleLineMass.eventual_scales zero_lt_one 2 400,
      MertensRH.eventually_linear_log (show (0 : ℝ) < 1 / 2 by norm_num) 2 0] with a ha hE4 hE2 hlin
    have hlogE : Real.log (MertensRH.E 1 a) = a - 2 * Real.log a := by linarith [MertensRH.log_E (r := 1) (a := a)]
    refine ⟨ha, by simpa using hE4, by linarith, by nlinarith [hE2], ?_⟩
    have haE : a + 1 ≤ MertensRH.E 1 a := by nlinarith [hE2]
    have h1 : 1 + Real.exp a / 2 ≤ Real.exp (a + 1) := by
      rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp (by linarith : (0 : ℝ) ≤ a)]
    exact h1.trans (Real.exp_le_exp.mpr haE)
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  refine ⟨15 + 10 * CGW, max 2 a0, by positivity, le_max_left .., fun flag l _ χ a t hl3 hprim ha hDt_le => ?_⟩
  obtain ⟨ha20, hE4, hlogE_lo, hsq_E, hfac_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  set E : ℝ := MertensRH.E 1 a; set η : ℝ := Real.exp (-a); set h : ℝ := Real.log E / 2
  have hE_pos : 0 < E := MertensRH.E_pos 1 a
  have hE_ge : 4 ≤ E := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hE4
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc η = Real.exp (-a) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hh_lo : a / 4 ≤ h := by dsimp [h]; linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hgw := hGW l χ η h t hl3 hprim hη0 (by linarith) hh0; dsimp only at hgw
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) = CoarseBounds.dirFull χ η h t := by
    unfold CoarseBounds.dirFull; refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hlog := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
    have hlog' : Real.log (n : ℝ) ≤ h := (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))).mpr
      ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
    simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]
  rw [hsum_eq] at hgw
  set H1 : ℝ := SingleLineWeight.H (η * h)
  have hH1_nn : 0 ≤ H1 := (MertensRH.H_pos (mul_pos hη0 hh0)).le
  have hH1_le : H1 ≤ a + 1 := dir_logH_bound_local (by linarith) hh1
  have hH1_div_h : H1 / h ≤ 5 := by rw [div_le_iff₀ hh0]; linarith
  have hmain : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h ≤ 10 * E := by
    rw [mul_div_assoc]; nlinarith [mul_le_mul hDt_le hH1_div_h (by positivity) (by linarith)]
  have hfull : -(CoarseBounds.dirFull χ η h t).re ≤ E := by
    have hf := dirFull_bound_local χ hη0 (by linarith) hh0 t
    rw [show Real.exp h = Real.sqrt E by dsimp [h]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hE_pos]; ring_nf] at hf
    have h418 : 4 + 18 * H1 ≤ Real.sqrt E := Real.le_sqrt_of_sq_le
      ((pow_le_pow_left₀ (by linarith) (by linarith : 4 + 18 * H1 ≤ 4 + 18 * (a + 1)) 2).trans hsq_E)
    exact hf.trans ((mul_le_mul_of_nonneg_left h418 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hE_pos.le))
  have herr : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 10 * CGW * E := by
    have h1 : (1 + H1) / h ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hh0)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + H1 / h + (1 + H1) / h ^ 2 ≤ 10 * E by linarith) hCGW.le]
  have hlog_bd : -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ (14 + 10 * CGW) * E := by
    have hH1_eq : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
    change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ _ at hgw
    rw [hH1_eq] at hgw; linarith
  have hpos : 0 < ‖DirichletCharacter.LFunction χ (lineS η t)‖ := norm_pos_iff.mpr (LFunction_lineS_ne_zero hGRH χ hη0 hη1 t)
  have hinv_le : ‖(DirichletCharacter.LFunction χ (lineS η t))⁻¹‖ ≤ Real.exp ((14 + 10 * CGW) * E) := by
    rw [norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]; exact Real.exp_le_exp.mpr hlog_bd
  have hfac_le : 1 + 1 / (2 * η) ≤ Real.exp E := by
    rwa [show 1 + 1 / (2 * η) = 1 + Real.exp a / 2 by dsimp [η]; rw [Real.exp_neg]; field_simp]
  calc ‖ApAllModuli.Fg flag χ (lineS η t)‖
      ≤ (1 + 1 / (2 * η)) * ‖(DirichletCharacter.LFunction χ (lineS η t))⁻¹‖ := CoarseBounds.norm_Fg_le_factor_mul_inv flag χ hη0 t
    _ ≤ Real.exp E * Real.exp ((14 + 10 * CGW) * E) := mul_le_mul hfac_le hinv_le (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((15 + 10 * CGW) * E) := by rw [← Real.exp_add]; congr 1; ring

private lemma zeta_compact_lower_20 (rh : RiemannHypothesis) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ η t : ℝ, 0 < η → η ≤ 1 / 4 → |t| ≤ 20 →
      ‖(riemannZeta (lineS η t))⁻¹‖ ≤ C / η ^ k := by
  let U0 : Set ℂ := {z : ℂ | z.re < 1}
  have hU0_open : IsOpen U0 := isOpen_lt Complex.continuous_re continuous_const
  have hU0_conv : Convex ℝ U0 := fun x hx y hy a b ha hb hab => by
    show (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re < 1 := hx; have hy' : y.re < 1 := hy
    rcases ha.eq_or_lt with rfl | _ <;> nlinarith
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U0 :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta (fun h => by subst h; norm_num [U0] at hz)).differentiableWithinAt) hU0_open
  have hzone_ne : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0 := fun z h1 h2 hz => by
    have htriv : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩; have := congrArg Complex.re he; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have := rh z hz htriv (fun h => by subst h; norm_num at h2); linarith
  have h34_mem : ((3 / 4 : ℝ) : ℂ) ∈ U0 := by show ((3 / 4 : ℝ) : ℂ).re < 1; norm_num
  have h34_ne : riemannZeta ((3 / 4 : ℝ) : ℂ) ≠ 0 := hzone_ne _ (by norm_num) (by norm_num)
  let S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Icc (-20 : ℝ) 20)
  have hS_comp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hS_sub : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 3 / 4 := by
    rintro z ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]; exact hx
  let P : Set ℂ → Prop := fun U => ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ z ∈ U, 1 / 2 < z.re → z.re ≤ 3 / 4 → (z.re - 1 / 2) ^ k ≤ C * ‖riemannZeta z‖
  have hPS : P S := by
    apply hS_comp.induction_on (p := P)
    · exact ⟨0, 1, zero_lt_one, by simp⟩
    · intro U V huv ⟨k, C, hC, H⟩; exact ⟨k, C, hC, fun z hz => H z (huv hz)⟩
    · intro U V ⟨k, C, hC, H⟩ ⟨j, D, hD, G⟩
      refine ⟨k + j, C + D, by positivity, fun z hz hz1 hz2 => ?_⟩
      rcases hz with hz | hz
      · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_right k j)).trans ((H z hz hz1 hz2).trans (by gcongr; linarith))
      · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_left j k)).trans ((G z hz hz1 hz2).trans (by gcongr; linarith))
    · intro w hw
      have hw_mem : w ∈ U0 := by show w.re < 1; linarith [(hS_sub w hw).2]
      have horder : analyticOrderAt riemannZeta w ≠ ⊤ :=
        hzeta_an.analyticOrderAt_ne_top_of_isPreconnected hU0_conv.isPreconnected h34_mem hw_mem
          (by rw [analyticOrderAt_eq_zero.mpr (.inr h34_ne)]; simp)
      rcases (hS_sub w hw).1.eq_or_lt with he | hl
      · let k := analyticOrderNatAt riemannZeta w
        obtain ⟨C, hC, H⟩ := ((hzeta_an w hw_mem).isTheta_pow_sub horder).2.exists_pos
        have hb : ∀ᶠ z in 𝓝 w, ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖ := by simpa only [k, Asymptotics.IsBigOWith, norm_pow] using H
        refine ⟨{z : ℂ | ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hb, k, C, hC, fun z hz hzr _ => ?_⟩
        exact le_trans (pow_le_pow_left₀ (by linarith) (by simpa [Complex.sub_re, ← he] using (Complex.re_le_norm (z - w))) k) hz
      · have hne : riemannZeta w ≠ 0 := hzone_ne w hl (by linarith [(hS_sub w hw).2])
        let δ0 := ‖riemannZeta w‖ / 2
        have hδ0 : 0 < δ0 := by dsimp [δ0]; positivity
        have hmem : ∀ᶠ z in 𝓝 w, δ0 < ‖riemannZeta z‖ :=
          (hzeta_an w hw_mem).continuousAt.norm (lt_mem_nhds (by dsimp [δ0]; linarith [norm_pos_iff.mpr hne] : δ0 < ‖riemannZeta w‖))
        refine ⟨{z : ℂ | δ0 < ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hmem, 0, δ0⁻¹, inv_pos.mpr hδ0, fun z hz _ _ => ?_⟩
        rw [pow_zero, ← div_eq_inv_mul]; exact (one_le_div hδ0).mpr hz.le
  obtain ⟨k, C, hC, H⟩ := hPS
  refine ⟨k, C, hC, fun η t hη0 hη1 ht => ?_⟩
  have hre : (lineS η t).re = 1 / 2 + η := by simp [lineS]
  have hle := H (lineS η t) ⟨(1 / 2 + η, t), ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩, rfl⟩ (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [hre, show (1 / 2 + η : ℝ) - 1 / 2 = η by ring] at hle
  have hpos : 0 < ‖riemannZeta (lineS η t)‖ := norm_pos_iff.mpr (hzone_ne _ (by rw [hre]; linarith) (by rw [hre]; linarith))
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hpos (pow_pos hη0 k)]; linarith

private lemma zeta_mid_pointwise_r_rh (rh : RiemannHypothesis) {r : ℝ} (hr0 : 0 < r) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (a t : ℝ), a0 ≤ a → 10 ≤ t → Real.log t ≤ 2 * MertensRH.E r a →
      ‖(riemannZeta (lineS (Real.exp (-a)) t))⁻¹‖ ^ r ≤ Real.exp (C * MertensRH.E r a) := by
  obtain ⟨CGW, hCGW, hGW⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality rh
  have hev : ∀ᶠ a : ℝ in atTop,
      max 20 (8 / r) ≤ a ∧ Real.exp 4 ≤ MertensRH.E r a ∧ (r / 2) * a ≤ Real.log (MertensRH.E r a) ∧
      (4 + 18 * (a + 1)) ^ 2 ≤ MertensRH.E r a := by
    filter_upwards [eventually_ge_atTop (max 20 (8 / r)), SingleLineMass.eventual_scales hr0 0 (Real.exp 4),
      SingleLineMass.eventual_scales hr0 2 400,
      MertensRH.eventually_linear_log (show (0 : ℝ) < r / 2 by positivity) (r + 1) 0] with a ha hE4 hE2 hlin
    have ha20 : 20 ≤ a := (le_max_left ..).trans ha
    have hlogE : Real.log (MertensRH.E r a) = r * a - (r + 1) * Real.log a := MertensRH.log_E (r := r) (a := a)
    refine ⟨ha, by simpa using hE4, by linarith, by nlinarith [hE2]⟩
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  refine ⟨20 + r + (10 * r + 10) * CGW, max 2 a0, by positivity, le_max_left .., fun a t ha ht10 hlog_le => ?_⟩
  obtain ⟨ha_lo, hE4, hlogE_lo, hsq_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  have ha20 : 20 ≤ a := (le_max_left ..).trans ha_lo
  have har : 8 / r ≤ a := (le_max_right ..).trans ha_lo
  set E : ℝ := MertensRH.E r a; set η : ℝ := Real.exp (-a); set h : ℝ := Real.log E / 2
  have hE_pos : 0 < E := MertensRH.E_pos r a
  have hE_ge : 4 ≤ E := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hE4
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc η = Real.exp (-a) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hh_lo : (r / 4) * a ≤ h := by dsimp [h]; linarith
  have hh1 : 2 ≤ h := by
    have : 8 ≤ r * a := by have := mul_le_mul_of_nonneg_left har hr0.le; rwa [mul_div_cancel₀ _ hr0.ne'] at this
    linarith
  have hh0 : 0 < h := by linarith
  have hgw := hGW η h t hη0 (by linarith) hh0 (by rw [abs_of_pos (by linarith)]; exact ht10); dsimp only at hgw
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) = CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t := by
    unfold CoarseBounds.dirFull; refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hlog := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
    have hlog' : Real.log (n : ℝ) ≤ h := (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))).mpr
      ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave, h1, mul_one]
  rw [hsum_eq] at hgw
  set H1 : ℝ := SingleLineWeight.H (η * h)
  have hH1_nn : 0 ≤ H1 := (MertensRH.H_pos (mul_pos hη0 hh0)).le
  have hH1_le : H1 ≤ a + 1 := dir_logH_bound_local (by linarith) (by linarith)
  have hH1_div_h : H1 / h ≤ 6 / r := by
    rw [div_le_div_iff₀ hh0 hr0]; nlinarith [show a + 1 ≤ (3 / 2 : ℝ) * a by linarith, show (r / 4) * a * 6 = (3 / 2 : ℝ) * (r * a) by ring]
  have hmain : Real.log (2 + |t|) * H1 / h ≤ (18 / r) * E := by
    rw [abs_of_pos (by linarith : 0 < t), mul_div_assoc]
    have hlog2t : Real.log (2 + t) ≤ 3 * E := by
      calc Real.log (2 + t) ≤ Real.log (2 * t) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log t := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 3 * E := by linarith [Real.log_two_lt_d9, hlog_le, hE_ge]
    exact (mul_le_mul hlog2t hH1_div_h (by positivity) (by linarith)).trans_eq (by ring)
  have hfull : -(CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t).re ≤ E := by
    have hf := dirFull_bound_local (1 : DirichletCharacter ℂ 1) hη0 (by linarith) hh0 t
    rw [show Real.exp h = Real.sqrt E by dsimp [h]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hE_pos]; ring_nf] at hf
    have h418 : 4 + 18 * H1 ≤ Real.sqrt E := Real.le_sqrt_of_sq_le
      ((pow_le_pow_left₀ (by linarith) (by linarith : 4 + 18 * H1 ≤ 4 + 18 * (a + 1)) 2).trans hsq_E)
    exact hf.trans ((mul_le_mul_of_nonneg_left h418 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hE_pos.le))
  have h1H1_h2 : (1 + H1) / h ^ 2 ≤ 1 + 6 / r := by
    have h1 : 1 / h ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hh0)]; nlinarith
    have h2 : H1 / h ^ 2 ≤ H1 / h := div_le_div_of_nonneg_left hH1_nn hh0 (by nlinarith)
    linarith [show (1 + H1) / h ^ 2 = 1 / h ^ 2 + H1 / h ^ 2 by ring]
  have hPt : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ (1 + 6 / r) * E := by
    have hexp_h2 : Real.exp (h / 2) ≤ E := by
      have h1 := Real.exp_le_exp.mpr (show h / 2 ≤ Real.log E by dsimp [h]; linarith [Real.log_pos (by linarith : (1 : ℝ) < E)])
      rwa [Real.exp_log hE_pos] at h1
    have htinv : |t| ^ (-2 : ℤ) ≤ 1 / 100 := by
      rw [zpow_neg, zpow_ofNat, abs_of_pos (by linarith : 0 < t), one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
    have hbr : 1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 ≤ (1 + 6 / r) * (2 + E) := by
      rw [mul_div_assoc]; have := mul_le_mul_of_nonneg_left h1H1_h2 (by positivity : 0 ≤ 1 + Real.exp (h / 2))
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hr0]
    have h1 := mul_le_mul htinv hbr (by positivity) (by norm_num)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hr0]
  have herr : CGW * (1 + H1 / h + (1 + H1) / h ^ 2 + |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤
      (10 + 10 / r) * CGW * E := by
    have h12 : 12 / r ≤ (3 / r) * E := by
      rw [show (3 / r) * E = (3 * E) / r by ring]
      exact div_le_div_of_nonneg_right (by linarith) hr0.le
    have hsum : 1 + H1 / h + (1 + H1) / h ^ 2 + |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
        2 + 12 / r + (1 + 6 / r) * E := by
      linarith [show 6 / r + 6 / r = 12 / r by ring]
    have hbr : 1 + H1 / h + (1 + H1) / h ^ 2 + |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
        (10 + 10 / r) * E := by
      have hpos_rE : 0 < (1 / r) * E := mul_pos (div_pos one_pos hr0) hE_pos
      linarith [hsum, h12, hE_ge, hpos_rE,
        show (10 + 10 / r) * E = (1 + 6 / r) * E + 9 * E + (3 / r) * E + (1 / r) * E by ring]
    nlinarith [mul_le_mul_of_nonneg_left hbr hCGW.le]
  have hlog_bd : -Real.log ‖riemannZeta (lineS η t)‖ ≤ (18 / r + 1 + (10 + 10 / r) * CGW) * E := by
    have hH1_eq : -Real.log (1 - Real.exp (-(η * h))) = H1 := rfl
    change -Real.log ‖riemannZeta (lineS η t)‖ ≤ _ at hgw
    rw [hH1_eq] at hgw; linarith
  have hrmul : r * (-Real.log ‖riemannZeta (lineS η t)‖) ≤ (20 + r + (10 * r + 10) * CGW) * E := by
    have hm := mul_le_mul_of_nonneg_left hlog_bd hr0.le
    have hrew : r * ((18 / r + 1 + (10 + 10 / r) * CGW) * E) = (18 + r + (10 * r + 10) * CGW) * E := by
      field_simp [hr0.ne']
    linarith [hm, hrew, hE_pos]
  have hne : riemannZeta (lineS η t) ≠ 0 := by
    have := LFunction_modOne_lineS_ne_zero rh hη0 hη1 t; rwa [DirichletCharacter.LFunction_modOne_eq] at this
  have hpos : 0 < ‖riemannZeta (lineS η t)‖ := norm_pos_iff.mpr hne
  rw [norm_inv, Real.rpow_def_of_pos (inv_pos.mpr hpos), Real.log_inv]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Deliverable A4 (`q = 1`, RH only, arbitrary `r > 0`)**: Coarse single-line exponential bound on
    `[B, 2B]`, `[-2B, -B]` (for all `B ≥ 10`), and `[-20, 20]`. -/
theorem coarse_single_line_zeta_rh (hRH : RiemannHypothesis) {r : ℝ} (hr0 : 0 < r) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (a : ℝ), a0 ≤ a →
      let η : ℝ := Real.exp (-a)
      (∀ B : ℝ, 10 ≤ B →
        (1 / B) * (∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          Real.exp (C * MertensRH.E r a) ∧
        (1 / B) * (∫ t in Icc (-2 * B) (-B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
          Real.exp (C * MertensRH.E r a)) ∧
      (1 / 40 : ℝ) * (∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
        Real.exp (C * MertensRH.E r a) := by
  obtain ⟨k_lo, C_lo, hC_lo, hlo⟩ := zeta_compact_lower_20 hRH
  obtain ⟨C_mid, a0_mid, hC_mid, ha0_mid, hmid⟩ := zeta_mid_pointwise_r_rh hRH hr0
  obtain ⟨C_hi, a0_hi, hC_hi, ha0_hi, hhi⟩ := Conjectures.NegMoments.ZetaSingleLineMoment hRH r hr0
  have hev : ∀ᶠ a : ℝ in atTop,
      Real.log 4 ≤ a ∧ a0_mid ≤ a ∧ a0_hi ≤ a ∧ 2 ≤ MertensRH.E r a ∧
      r * (Real.log C_lo + (k_lo : ℝ) * a) ≤ MertensRH.E r a ∧
      (1 + Real.exp a / 2) ^ r ≤ Real.exp (MertensRH.E r a) := by
    filter_upwards [eventually_ge_atTop (max (Real.log 4) (max a0_mid a0_hi)), eventually_ge_atTop (2 : ℝ),
      SingleLineMass.eventual_scales hr0 1 (r * ((k_lo : ℝ) + |Real.log C_lo| + 3) + 2)] with a ha1 ha2 hE
    have hk_nn : (0 : ℝ) ≤ k_lo := Nat.cast_nonneg k_lo
    have hr_nn : 0 ≤ r * ((k_lo : ℝ) + |Real.log C_lo| + 3) := mul_nonneg hr0.le (by linarith [hk_nn, abs_nonneg (Real.log C_lo)])
    have hE' : (r * ((k_lo : ℝ) + |Real.log C_lo| + 3) + 2) * a ≤ MertensRH.E r a := by simpa using hE
    refine ⟨(le_max_left ..).trans ha1, ((le_max_left ..).trans (le_max_right ..)).trans ha1,
      ((le_max_right ..).trans (le_max_right ..)).trans ha1, by nlinarith [hr_nn, ha2], ?_, ?_⟩
    · have h1 : Real.log C_lo ≤ |Real.log C_lo| * a := by nlinarith [le_abs_self (Real.log C_lo), abs_nonneg (Real.log C_lo)]
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log C_lo + (k_lo : ℝ) * a ≤ (|Real.log C_lo| + (k_lo : ℝ)) * a by linarith) hr0.le]
    · have h1 : 1 + Real.exp a / 2 ≤ Real.exp (a + 1) := by
        rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp (by linarith : (0 : ℝ) ≤ a)]
      have h3r : 3 * r ≤ r * ((k_lo : ℝ) + |Real.log C_lo| + 3) := by
        nlinarith [hk_nn, abs_nonneg (Real.log C_lo), hr0]
      calc (1 + Real.exp a / 2) ^ r ≤ (Real.exp (a + 1)) ^ r := Real.rpow_le_rpow (by positivity) h1 hr0.le
        _ = Real.exp ((a + 1) * r) := (Real.exp_mul (a + 1) r).symm
        _ ≤ Real.exp (MertensRH.E r a) := Real.exp_le_exp.mpr (by nlinarith [h3r, ha2, hr0])
  obtain ⟨a0, ha0⟩ := eventually_atTop.mp hev
  let C : ℝ := max 1 (max C_mid C_hi) + 1
  refine ⟨C, max 2 a0, by positivity, le_max_left .., fun flag a ha => ?_⟩
  intro η
  obtain ⟨ha_log4, ha_mid, ha_hi, hE2, hlow_E, hfac_E⟩ := ha0 a ((le_max_right 2 a0).trans ha)
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    calc η = Real.exp (-a) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hfac_r : (1 + 1 / (2 * η)) ^ r ≤ Real.exp (MertensRH.E r a) := by
    rwa [show 1 + 1 / (2 * η) = 1 + Real.exp a / 2 by dsimp [η]; rw [Real.exp_neg]; field_simp]
  have hfg_le : ∀ t : ℝ, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r ≤
      Real.exp (MertensRH.E r a) * ‖(riemannZeta (lineS η t))⁻¹‖ ^ r := fun t => by
    have h1 := CoarseBounds.norm_Fg_le_factor_mul_inv flag (1 : DirichletCharacter ℂ 1) hη0 t
    rw [DirichletCharacter.LFunction_modOne_eq] at h1
    calc ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r
        ≤ ((1 + 1 / (2 * η)) * ‖(riemannZeta (lineS η t))⁻¹‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
      _ = (1 + 1 / (2 * η)) ^ r * ‖(riemannZeta (lineS η t))⁻¹‖ ^ r := Real.mul_rpow (by positivity) (norm_nonneg _)
      _ ≤ Real.exp (MertensRH.E r a) * ‖(riemannZeta (lineS η t))⁻¹‖ ^ r := mul_le_mul_of_nonneg_right hfac_r (Real.rpow_nonneg (norm_nonneg _) _)
  have hcont_fg : Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) := by
    have h1 : (fun t : ℝ => ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) =
        fun t : ℝ => Real.exp (r * YVal flag (1 : DirichletCharacter ℂ 1) η t) :=
      funext fun t => (exp_r_YVal_eq_Fg_of_nz flag 1 hη0 t (LFunction_modOne_lineS_ne_zero hRH hη0 hη1 t)).symm
    rw [h1]; exact Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag 1 hη0 hη1 (LFunction_modOne_lineS_ne_zero hRH hη0 hη1)))
  constructor
  · intro B hB
    have hpos_B : (1 / B) * (∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤
        Real.exp (C * MertensRH.E r a) := by
      by_cases hE_le : MertensRH.E r a ≤ Real.log B
      · have hE_eq : Real.exp (r * a) / a ^ (r + 1) = MertensRH.E r a := (MertensRH.E_eq_exp_div_rpow (by linarith : 0 < a)).symm
        have hZ := hhi a B ha_hi hB (hE_eq.symm ▸ hE_le); rw [hE_eq] at hZ
        have hint_inv : IntegrableOn (fun t : ℝ => ‖(riemannZeta (lineS η t))⁻¹‖ ^ r) (Icc B (2 * B)) := by
          have h1 : (fun t : ℝ => ‖(riemannZeta (lineS η t))⁻¹‖ ^ r) = fun t : ℝ => Real.exp (r * YVal false (1 : DirichletCharacter ℂ 1) η t) :=
            funext fun t => by
              have := exp_r_YVal_eq_Fg_of_nz (r := r) false 1 hη0 t (LFunction_modOne_lineS_ne_zero hRH hη0 hη1 t)
              simpa [ApAllModuli.Fg, DirichletCharacter.LFunction_modOne_eq] using this.symm
          rw [h1]; exact (Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz false 1 hη0 hη1 (LFunction_modOne_lineS_ne_zero hRH hη0 hη1)))).continuousOn.integrableOn_Icc
        have hmono := setIntegral_mono_on hcont_fg.continuousOn.integrableOn_Icc (hint_inv.const_mul _) measurableSet_Icc (fun t _ => hfg_le t)
        rw [integral_const_mul] at hmono
        have hZ' : (1 / B) * ∫ t in Icc B (2 * B), ‖(riemannZeta (lineS η t))⁻¹‖ ^ r ≤ Real.exp (C_hi * MertensRH.E r a) := by
          refine le_trans ?_ hZ
          rw [one_div_mul_eq_div]
          refine div_le_div_of_nonneg_right (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t _ => ?_)) (by linarith)
          have hpos : 0 < ‖riemannZeta (lineS η t)‖ := norm_pos_iff.mpr (by have := LFunction_modOne_lineS_ne_zero hRH hη0 hη1 t; rwa [DirichletCharacter.LFunction_modOne_eq] at this)
          rw [norm_inv, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]; rfl
        calc (1 / B) * ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r
            ≤ Real.exp (MertensRH.E r a) * ((1 / B) * ∫ t in Icc B (2 * B), ‖(riemannZeta (lineS η t))⁻¹‖ ^ r) := by
              have hm := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / B); linarith
          _ ≤ Real.exp (MertensRH.E r a) * Real.exp (C_hi * MertensRH.E r a) := mul_le_mul_of_nonneg_left hZ' (Real.exp_pos _).le
          _ = Real.exp ((C_hi + 1) * MertensRH.E r a) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (C * MertensRH.E r a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by dsimp [C]; linarith [(le_max_right C_mid C_hi).trans (le_max_right 1 _)]) (MertensRH.E_pos r a).le)
      · have hlogB_lt : Real.log B < MertensRH.E r a := lt_of_not_ge hE_le
        have hpt : ∀ t ∈ Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r ≤ Real.exp (C * MertensRH.E r a) := by
          intro t ht
          have hlogt : Real.log t ≤ 2 * MertensRH.E r a := by
            have h1 := Real.log_le_log (by linarith [ht.1]) ht.2
            rw [Real.log_mul (by norm_num) (by linarith)] at h1; linarith [Real.log_two_lt_d9]
          have hm := hmid a t ha_mid (by linarith [ht.1]) hlogt
          calc ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r
              ≤ Real.exp (MertensRH.E r a) * Real.exp (C_mid * MertensRH.E r a) :=
                (hfg_le t).trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
            _ = Real.exp ((C_mid + 1) * MertensRH.E r a) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (C * MertensRH.E r a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                (by dsimp [C]; linarith [(le_max_left C_mid C_hi).trans (le_max_right 1 _)]) (MertensRH.E_pos r a).le)
        have hmono := setIntegral_mono_on hcont_fg.continuousOn.integrableOn_Icc (integrableOn_const (μ := volume) (C := Real.exp (C * MertensRH.E r a)) isCompact_Icc.measure_ne_top) measurableSet_Icc hpt
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * B - B),
          show 2 * B - B = B by ring] at hmono
        have hm := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / B)
        rwa [← mul_assoc, show (1 / B) * B = 1 by field_simp [(show B ≠ 0 by linarith)], one_mul] at hm
    refine ⟨hpos_B, ?_⟩
    have href := zeta_reflected_eq flag B B η r hη0 hη1
    rw [show B + B = 2 * B by ring, show -(2 * B) = -2 * B by ring] at href
    exact href.le.trans hpos_B
  · have hpt : ∀ t ∈ Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r ≤ Real.exp (C * MertensRH.E r a) := by
      intro t ht
      have h1 := hlo η t hη0 hη1 (abs_le.mpr ht)
      have h2 : (C_lo / η ^ k_lo) ^ r ≤ Real.exp (MertensRH.E r a) := by
        have heq : C_lo / η ^ k_lo = Real.exp (Real.log C_lo + (k_lo : ℝ) * a) := by
          dsimp [η]
          conv_lhs => rw [← Real.exp_log hC_lo]
          rw [← Real.exp_nat_mul, ← Real.exp_sub]
          congr 1; ring
        rw [heq, ← Real.exp_mul]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r
          ≤ Real.exp (MertensRH.E r a) * (C_lo / η ^ k_lo) ^ r :=
            (hfg_le t).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le) (Real.exp_pos _).le)
        _ ≤ Real.exp (MertensRH.E r a) * Real.exp (MertensRH.E r a) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (2 * MertensRH.E r a) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (C * MertensRH.E r a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [le_max_left 1 (max C_mid C_hi)]) (MertensRH.E_pos r a).le)
    have hmono := setIntegral_mono_on hcont_fg.continuousOn.integrableOn_Icc (integrableOn_const (μ := volume) (C := Real.exp (C * MertensRH.E r a)) isCompact_Icc.measure_ne_top) measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hmono
    have hm := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1 / 40); linarith

/-- **Deliverable A4 (unified `eq:all-coarse` for arbitrary `q ≥ 1` with `φ*(q) > 0`)**:
    Covers dyadic blocks `[B, 2B]`, reflected `[-2B, -B]` (for all `B ≥ 10`), and low range `[-20, 20]`,
    for BOTH `flag = false` (`1 / L(s, χ)`) and `flag = true` (`L(2s, χ²) / L(s, χ)`). -/
theorem coarse_single_line_all_moduli_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (q : ℕ) [NeZero q] (a : ℝ),
      0 < (primSet q).card → a0 ≤ a →
      let η : ℝ := Real.exp (-a)
      (∀ B : ℝ, 10 ≤ B →
        (1 / (B * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤
          Real.exp (C * MertensRH.E 1 a) ∧
        (1 / (B * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc (-2 * B) (-B), ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤
          Real.exp (C * MertensRH.E 1 a)) ∧
      (1 / (40 * ((primSet q).card : ℝ))) *
        (∑ χ ∈ primSet q, ∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤
        Real.exp (C * MertensRH.E 1 a) := by
  obtain ⟨Cz, a0z, hCz, ha0z, hZ⟩ := coarse_single_line_zeta_rh (ApAllModuli.GRH_implies_RH hGRH) zero_lt_one
  obtain ⟨Cb, a0b, hCb, ha0b, hB_blk⟩ := CoarseBounds.dirichlet_coarse_single_block hGRH
  obtain ⟨Cp, a0p, hCp, ha0p, hP_pt⟩ := dir_pointwise_small_D_local hGRH
  obtain ⟨a0_e, ha0_e⟩ := eventually_atTop.mp (SingleLineMass.eventual_scales zero_lt_one 0 4)
  let C : ℝ := max Cz (max Cb Cp)
  let a0 : ℝ := max (max a0z (max a0b a0p)) (max (Real.log 4) a0_e)
  refine ⟨C, a0, lt_of_lt_of_le hCz (le_max_left ..), ha0z.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro flag q _ a hprim ha η
  have hE4 : 4 ≤ MertensRH.E 1 a := by simpa using ha0_e a ((le_max_right ..).trans ((le_max_right ..).trans ha))
  have ha_log4 : Real.log 4 ≤ a := ((le_max_left ..).trans (le_max_right ..)).trans ha
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 4 := by
    calc η = Real.exp (-a) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hq_cases : q = 1 ∨ 3 ≤ q := by
    by_contra h
    have hq2 : q = 2 := by have := NeZero.ne q; omega
    subst hq2
    have hcard0 : ((primSet 2).card : ℝ) = 0 := by
      have heq : primSet 2 = ApAllModuli.primSet 2 := rfl
      rw [heq, ApAllModuli.primSet_card_eq_primCount (by norm_num)]
      unfold ApAllModuli.primCount
      rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Nat.div_one, Nat.div_self (by norm_num : 0 < 2), Nat.totient_one, Nat.totient_two,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
    have : (0 : ℝ) < ((primSet 2).card : ℝ) := by exact_mod_cast hprim
    linarith
  rcases hq_cases with rfl | hq3
  · obtain ⟨hZ_B, hZ_low⟩ := hZ flag a (((le_max_left ..).trans (le_max_left ..)).trans ha)
    have hC_le : Real.exp (Cz * MertensRH.E 1 a) ≤ Real.exp (C * MertensRH.E 1 a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (MertensRH.E_pos 1 a).le)
    simp only [primSet_one_eq, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
    refine ⟨fun B hB => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hZ_B B hB
      have h1' : (1 / B) * (∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖) ≤
          Real.exp (Cz * MertensRH.E 1 a) := by simpa only [Real.rpow_one] using h1
      have h2' : (1 / B) * (∫ t in Icc (-2 * B) (-B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖) ≤
          Real.exp (Cz * MertensRH.E 1 a) := by simpa only [Real.rpow_one] using h2
      exact ⟨h1'.trans hC_le, h2'.trans hC_le⟩
    · have hl' : (1 / 40 : ℝ) * (∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖) ≤
          Real.exp (Cz * MertensRH.E 1 a) := by simpa only [Real.rpow_one] using hZ_low
      exact hl'.trans hC_le
  · have ha_b : a0b ≤ a := ((le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))).trans ha
    have ha_p : a0p ≤ a := ((le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))).trans ha
    have hcard_pos : (0 : ℝ) < ((primSet q).card : ℝ) := by exact_mod_cast hprim
    have hcont : ∀ χ ∈ primSet q, Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag χ (lineS η t)‖) := fun χ _ => by
      have heq : (fun t : ℝ => ‖ApAllModuli.Fg flag χ (lineS η t)‖) = fun t => Real.exp (1 * YVal flag χ η t) :=
        funext fun t => by simpa [Real.rpow_one] using (exp_r_YVal_eq_Fg_of_nz (r := 1) flag χ hη0 t (LFunction_lineS_ne_zero hGRH χ hη0 hη1 t)).symm
      rw [heq]; exact Real.continuous_exp.comp (continuous_const.mul (continuous_YVal_of_nz flag χ hη0 hη1 (LFunction_lineS_ne_zero hGRH χ hη0 hη1)))
    have hCb_le : Real.exp (Cb * MertensRH.E 1 a) ≤ Real.exp (C * MertensRH.E 1 a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (MertensRH.E_pos 1 a).le)
    have hCp_le : Real.exp (Cp * MertensRH.E 1 a) ≤ Real.exp (C * MertensRH.E 1 a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (MertensRH.E_pos 1 a).le)
    constructor
    · intro B hB
      have hpos_B : (1 / (B * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤ Real.exp (C * MertensRH.E 1 a) := by
        by_cases hE_le : MertensRH.E 1 a ≤ Real.log ((q : ℝ) * B)
        · have hprim_ap : 0 < (ApAllModuli.primSet q).card := hprim
          have hb := hB_blk flag q B B a hq3 (by linarith)
            (fun u hu => by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]) hprim_ap ha_b hE_le
          rw [show B + B = 2 * B by ring] at hb
          exact hb.trans hCb_le
        · have hlog_lt : Real.log ((q : ℝ) * B) < MertensRH.E 1 a := lt_of_not_ge hE_le
          have hsum_le : ∑ χ ∈ primSet q, ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ≤
              ((primSet q).card : ℝ) * (B * Real.exp (Cp * MertensRH.E 1 a)) := by
            refine (Finset.sum_le_sum fun χ hχ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
            have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
            have hmono := setIntegral_mono_on (s := Icc B (2 * B)) (hcont χ hχ).continuousOn.integrableOn_Icc
              (integrableOn_const (μ := volume) (C := Real.exp (Cp * MertensRH.E 1 a)) isCompact_Icc.measure_ne_top)
              measurableSet_Icc fun t ht => hP_pt flag q χ a t hq3 hprim_χ ha_p (by
                have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
                have h2t : (q : ℝ) * (2 + |t|) ≤ 3 * ((q : ℝ) * B) := by
                  rw [abs_of_pos (by linarith [ht.1])]; nlinarith [ht.2]
                calc Real.log ((q : ℝ) * (2 + |t|))
                    ≤ Real.log (3 * ((q : ℝ) * B)) := Real.log_le_log (by positivity) h2t
                  _ = Real.log 3 + Real.log ((q : ℝ) * B) := Real.log_mul (by norm_num) (by positivity)
                  _ ≤ 2 * MertensRH.E 1 a := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), show 2 * B - B = B by ring] at hmono
            exact hmono
          have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (B * ((primSet q).card : ℝ)))
          refine (hm.trans_eq ?_).trans hCp_le; field_simp [(show B ≠ 0 by linarith), hcard_pos.ne']
      refine ⟨hpos_B, ?_⟩
      have href := single_modulus_reflected_eq flag q B B η 1 hη0 hη1
      simp only [Real.rpow_one, show B + B = 2 * B by ring, show -(2 * B) = -2 * B by ring] at href
      exact href.le.trans hpos_B
    · by_cases hE_le : MertensRH.E 1 a ≤ Real.log ((q : ℝ) * 40)
      · have hprim_ap : 0 < (ApAllModuli.primSet q).card := hprim
        have hb := hB_blk flag q (-20) 40 a hq3 (by norm_num)
          (fun u hu => by have := abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩; linarith) hprim_ap ha_b hE_le
        rw [show (-20 : ℝ) + 40 = 20 by norm_num] at hb
        exact hb.trans hCb_le
      · have hlog_lt : Real.log ((q : ℝ) * 40) < MertensRH.E 1 a := lt_of_not_ge hE_le
        have hsum_le : ∑ χ ∈ primSet q, ∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag χ (lineS η t)‖ ≤
            ((primSet q).card : ℝ) * (40 * Real.exp (Cp * MertensRH.E 1 a)) := by
          refine (Finset.sum_le_sum fun χ hχ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
          have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; classical exact (Finset.mem_filter.mp hχ).2
          have hmono := setIntegral_mono_on (s := Icc (-20 : ℝ) 20) (hcont χ hχ).continuousOn.integrableOn_Icc
            (integrableOn_const (μ := volume) (C := Real.exp (Cp * MertensRH.E 1 a)) isCompact_Icc.measure_ne_top)
            measurableSet_Icc fun t ht => hP_pt flag q χ a t hq3 hprim_χ ha_p (by
              have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
              have h2t : (q : ℝ) * (2 + |t|) ≤ (q : ℝ) * 40 := by
                have := abs_le.mpr ht; nlinarith
              linarith [Real.log_le_log (by positivity) h2t])
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), show (20 : ℝ) - (-20) = 40 by norm_num] at hmono
          exact hmono
        have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (40 * ((primSet q).card : ℝ)))
        refine (hm.trans_eq ?_).trans hCp_le; field_simp [hcard_pos.ne']

end SupercriticalSingleModulus

/-! ### Top-level bundled theorem (`Conjectures.NegMoments.SupercriticalSingleModulusMoment`) -/

theorem Conjectures.NegMoments.SupercriticalSingleModulusMoment :
    open MeasureTheory Set SingleModulusHybrid in
    -- (1) Supercritical single-modulus (q ≥ 3, unrestricted 0 < θ ≤ 1, θ < r), positive & reflected
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∀ r θ : ℝ, 0 < θ → θ ≤ 1 → θ < r →
        ∃ K C D0 : ℝ, 1 ≤ K ∧ 0 < C ∧ Real.exp 100 ≤ D0 ∧
          ∀ (flag : Bool) (q : ℕ) [NeZero q] (T b η : ℝ),
            3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
            D0 ≤ Real.log ((q : ℝ) * b) → θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
            K * (Real.log ((q : ℝ) * T)) ^ (-θ / r) / Real.log (Real.log ((q : ℝ) * T)) ≤ η → η ≤ 1 / 4 →
            (1 / (b * ((primSet q).card : ℝ))) *
              (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)) ∧
            (1 / (b * ((primSet q).card : ℝ))) *
              (∑ χ ∈ primSet q, ∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4))) ∧
    -- (2) Conductor-1 (q = 1, RH only) short windows: subcritical (0 < r ≤ θ) & supercritical (θ < r), positive & reflected
    (RiemannHypothesis →
      (∀ r θ c : ℝ, 0 < θ → θ ≤ 1 → 0 < r → r ≤ θ → 0 < c →
        ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
          ∀ (flag : Bool) (T b η : ℝ), 10 ≤ T → 1 ≤ b → b ≤ T →
            D0 ≤ Real.log b → θ * Real.log T ≤ Real.log b → c / Real.log T ≤ η → η ≤ 1 / 4 →
            (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)) ∧
            (1 / b) * (∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4))) ∧
      (∀ r θ : ℝ, 0 < θ → θ ≤ 1 → θ < r →
        ∃ K C D0 : ℝ, 1 ≤ K ∧ 0 < C ∧ Real.exp 100 ≤ D0 ∧
          ∀ (flag : Bool) (T b η : ℝ), 10 ≤ T → 1 ≤ b → b ≤ T →
            D0 ≤ Real.log b → θ * Real.log T ≤ Real.log b →
            K * (Real.log T) ^ (-θ / r) / Real.log (Real.log T) ≤ η → η ≤ 1 / 4 →
            (1 / b) * (∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)) ∧
            (1 / b) * (∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4)))) ∧
    -- (3) Reflected negative-axis subcritical single-modulus (q ≥ 3, 0 < r ≤ θ)
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∀ r θ c : ℝ, 0 < θ → θ ≤ 1 → 0 < r → r ≤ θ → 0 < c →
        ∃ C D0 : ℝ, 0 < C ∧ Real.exp 100 ≤ D0 ∧
          ∀ (flag : Bool) (q : ℕ) [NeZero q] (T b η : ℝ),
            3 ≤ q → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
            D0 ≤ Real.log ((q : ℝ) * b) → θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
            c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
            (1 / (b * ((primSet q).card : ℝ))) *
              (∑ χ ∈ primSet q, ∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ ^ r) ≤ C * η ^ (-(r ^ 2 / 4))) ∧
    -- (4) Coarse single-line exponential bounds (eq:all-coarse / lem:singleline)
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (q : ℕ) [NeZero q] (a : ℝ),
        0 < (primSet q).card → a0 ≤ a →
        let η : ℝ := Real.exp (-a)
        (∀ B : ℝ, 10 ≤ B →
          (1 / (B * ((primSet q).card : ℝ))) *
            (∑ χ ∈ primSet q, ∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤ Real.exp (C * MertensRH.E 1 a) ∧
          (1 / (B * ((primSet q).card : ℝ))) *
            (∑ χ ∈ primSet q, ∫ t in Icc (-2 * B) (-B), ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤ Real.exp (C * MertensRH.E 1 a)) ∧
        (1 / (40 * ((primSet q).card : ℝ))) *
          (∑ χ ∈ primSet q, ∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag χ (lineS η t)‖) ≤ Real.exp (C * MertensRH.E 1 a)) ∧
    (RiemannHypothesis → ∀ r : ℝ, 0 < r →
      ∃ (C a0 : ℝ), 0 < C ∧ 2 ≤ a0 ∧ ∀ (flag : Bool) (a : ℝ), a0 ≤ a →
        let η : ℝ := Real.exp (-a)
        (∀ B : ℝ, 10 ≤ B →
          (1 / B) * (∫ t in Icc B (2 * B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ Real.exp (C * MertensRH.E r a) ∧
          (1 / B) * (∫ t in Icc (-2 * B) (-B), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ Real.exp (C * MertensRH.E r a)) ∧
        (1 / 40 : ℝ) * (∫ t in Icc (-20 : ℝ) 20, ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (lineS η t)‖ ^ r) ≤ Real.exp (C * MertensRH.E r a)) :=
  ⟨fun hGRH _ _ hθ0 hθ1 hθr => SupercriticalSingleModulus.single_modulus_supercritical_grh hGRH hθ0 hθ1 hθr,
   fun hRH => ⟨fun _ _ _ hθ0 hθ1 hr0 hrθ hc => SupercriticalSingleModulus.zeta_short_subcritical_rh hRH hθ0 hθ1 hr0 hrθ hc,
               fun _ _ hθ0 hθ1 hθr => SupercriticalSingleModulus.zeta_short_supercritical_rh hRH hθ0 hθ1 hθr⟩,
   fun hGRH _ _ _ hθ0 hθ1 hr0 hrθ hc => SupercriticalSingleModulus.single_modulus_subcritical_reflected_grh hGRH hθ0 hθ1 hr0 hrθ hc,
   fun hGRH => SupercriticalSingleModulus.coarse_single_line_all_moduli_grh hGRH,
   fun hRH _ hr0 => SupercriticalSingleModulus.coarse_single_line_zeta_rh hRH hr0⟩
