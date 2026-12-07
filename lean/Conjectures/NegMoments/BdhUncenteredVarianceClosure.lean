import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Conjectures.NegMoments.EulerDivisorWeightSqAndR
import Conjectures.NegMoments.BdhSmoothShortRegrouping
import Conjectures.NegMoments.CriticalEndpointDirichletMoment
import Conjectures.NegMoments.MertensLiouvilleRhClosure

namespace Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux

open scoped Classical

abbrev DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

lemma rh_of_grh (h : DirichletGRH) : RiemannHypothesis := by
  intro s hs hn _
  have hpos : 0 < s.re := lt_of_not_ge fun hle =>
    hn ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hlt : s.re < 1 := lt_of_not_ge fun hle => riemannZeta_ne_zero_of_one_le_re hle hs
  exact h 1 1 s hpos hlt (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hs)

noncomputable def twist (g : ℕ → ℝ) (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n : ℂ) * χ (n : ZMod q)

noncomputable def classSum (g : ℕ → ℝ) (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = Nat.mod a q), g n

noncomputable def classEnergy (g : ℕ → ℝ) (x : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (classSum g x q a) ^ 2

private lemma twist_by_classes (g : ℕ → ℝ) (x : ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    twist g x χ = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (classSum g x q a : ℂ) * χ (a : ZMod q) := by
  classical
  have hm (n : ℕ) : Nat.mod n q ∈ Finset.range q :=
    Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos q))
  have hcast (n : ℕ) : ((Nat.mod n q : ℕ) : ZMod q) = (n : ZMod q) := ZMod.natCast_mod n q
  unfold twist
  rw [← Finset.sum_fiberwise_of_maps_to (fun n (_ : n ∈ Finset.Icc 1 ⌊x⌋₊) => hm n)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have har : Nat.mod a q = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
  have he (n : ℕ) (hn : Nat.mod n q = a) : (n : ZMod q) = (a : ZMod q) := by
    rw [← hcast n, hn]
  have hterm : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = a),
      (g n : ℂ) * χ (n : ZMod q)) = (classSum g x q a : ℂ) * χ (a : ZMod q) := by
    simp only [classSum, har, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by rw [he n (Finset.mem_filter.mp hn).2]
  rw [hterm]
  split_ifs with h
  · rfl
  · rw [χ.map_nonunit (fun hu => h ((ZMod.isUnit_iff_coprime a q).mp hu)), mul_zero]

lemma class_parseval (g : ℕ → ℝ) (x : ℝ) (q : ℕ) [NeZero q] :
    classEnergy g x q = (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖twist g x χ‖ ^ 2 := by
  classical
  let S := (Finset.range q).filter (fun a => Nat.Coprime a q)
  let c := classSum g x q
  have orth (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) :
      (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * χ (b : ZMod q)) =
        if a = b then (q.totient : ℂ) else 0 := by
    have hunit := (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
    have hstar (χ : DirichletCharacter ℂ q) : star (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
      obtain ⟨u, hu⟩ := hunit
      rw [← hu, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    have heq : ((a : ZMod q) = (b : ZMod q)) ↔ a = b := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)]
    simp_rw [hstar]
    simpa only [heq] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (b : ZMod q)
  have expand (χ : DirichletCharacter ℂ q) : ((‖twist g x χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ((c a : ℂ) * (c b : ℂ)) * (star (χ (a : ZMod q)) * χ (b : ZMod q)) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, twist_by_classes, star_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun b _ => by dsimp only [c]; ring
  have he : (∑ χ : DirichletCharacter ℂ q, ((‖twist g x χ‖ ^ 2 : ℝ) : ℂ)) =
      (q.totient : ℂ) * ∑ a ∈ S, ((c a : ℂ) ^ 2) := by
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc _ = ∑ b ∈ S, ((c a : ℂ) * (c b : ℂ)) * (if a = b then (q.totient : ℂ) else 0) :=
            Finset.sum_congr rfl fun b hb => by rw [orth a ha b hb]
      _ = _ := by simp [Finset.sum_ite_eq, ha, sq, mul_comm]
  have hr : (∑ χ : DirichletCharacter ℂ q, ‖twist g x χ‖ ^ 2) =
      (q.totient : ℝ) * classEnergy g x q := by
    apply Complex.ofReal_injective
    simpa only [classEnergy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] using he
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [hr, ← mul_assoc, one_div_mul_cancel hφ.ne', one_mul]

-- The conductor partition follows the argument of taco2815 in PrimitiveCharGramIdentity.
lemma sum_conductors {q : ℕ} [NeZero q] (F : DirichletCharacter ℂ q → ℝ) :
    (∑ ψ, F ψ) = ∑ l ∈ q.divisors,
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive),
        if h : l ∣ q then F (DirichletCharacter.changeLevel h χ) else 0 := by
  classical
  have maps (ψ : DirichletCharacter ℂ q) (_ : ψ ∈ Finset.univ) : ψ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨ψ.conductor_dvd_level, NeZero.ne q⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hd := Nat.dvd_of_mem_divisors hl
  simp only [dite_eq_left hd]
  symm
  apply Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel hd χ)
  · intro χ hχ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (χ.conductor_changeLevel hd).trans (Finset.mem_filter.mp hχ).2⟩
  · exact fun _ _ _ _ heq => DirichletCharacter.changeLevel_injective hd heq
  · intro ψ hψ
    have he := (Finset.mem_filter.mp hψ).2
    subst l
    exact ⟨ψ.primitiveCharacter, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ψ.primitiveCharacter_isPrimitive⟩,
      ψ.changeLevel_primitiveCharacter⟩
  · intro _ _
    rfl

noncomputable def inducedEnergy (g : ℕ → ℝ) (x : ℝ) (q l : ℕ) (χ : DirichletCharacter ℂ l) : ℝ :=
  if h : l ∣ q then ‖twist g x (DirichletCharacter.changeLevel h χ)‖ ^ 2 else 0

noncomputable def familyMean (R : ℝ) (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ) : ℝ :=
  (1 / R ^ 2) * ∑ l ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ((l : ℝ) / l.totient) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F l χ

noncomputable def inducedMean (g : ℕ → ℝ) (x Q : ℝ) (m : ℕ) : ℝ :=
  familyMean (Q / m) (fun l χ => inducedEnergy g x (l * m) l χ)

lemma variance_regroup (g : ℕ → ℝ) (x Q : ℝ) (hQ : 2 ≤ Q) :
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, classEnergy g x q) ≤
      ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
        (2 * Q / (m : ℝ) ^ 2) * ((m : ℝ) / m.totient) * inducedMean g x Q m := by
  classical
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_))
    (BdhSmoothShortRegrouping.1 Q (inducedEnergy g x) hQ (fun q l χ => ?_))
  · have : NeZero q := ⟨by have := (Finset.mem_Ioc.mp hq).1; omega⟩
    rw [class_parseval, sum_conductors]
    rfl
  · unfold inducedEnergy
    split <;> positivity

-- Mellin smoothing

section
open Complex MeasureTheory Set

noncomputable def boxFactor (d : ℝ) (s : ℂ) : ℂ :=
  (Complex.exp (-(d : ℂ) * s) - 1) / (-(d : ℂ) * s)

noncomputable def boxMellin (d : ℝ) (J : ℕ) (s : ℂ) : ℂ :=
  boxFactor d s ^ J / s

lemma boxFactor_eq_integral {d : ℝ} (hd : 0 < d) {s : ℂ} (hs : s ≠ 0) :
    boxFactor d s =
      ∫ u in (0 : ℝ)..1, Complex.exp ((-(d : ℂ) * s) * (u : ℂ)) := by
  have hc : -(d : ℂ) * s ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne')) hs
  simpa [boxFactor] using (integral_exp_mul_complex (a := 0) (b := 1) hc).symm

lemma boxFactor_norm_le_one {d : ℝ} (hd : 0 < d) {s : ℂ} (hs : s ≠ 0)
    (hsre : 0 ≤ s.re) : ‖boxFactor d s‖ ≤ 1 := by
  rw [boxFactor_eq_integral hd hs]
  have hb (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
      ‖Complex.exp ((-(d : ℂ) * s) * (u : ℂ))‖ ≤ 1 := by
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hsre) hu.1.le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

lemma boxFactor_norm_le_div {d : ℝ} (hd : 0 < d) {s : ℂ} (hsre : 0 ≤ s.re) :
    ‖boxFactor d s‖ ≤ 2 / (d * ‖s‖) := by
  have hc : (-(d : ℂ) * s).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hsre
  have he : ‖Complex.exp (-(d : ℂ) * s) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp (-(d : ℂ) * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [Complex.norm_exp, norm_one]
        linarith [Real.exp_le_one_iff.mpr hc]
  simpa [boxFactor, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd] using
    (div_le_div_of_nonneg_right he (mul_nonneg hd.le (norm_nonneg s)))

lemma boxMellin_norm_le {d : ℝ} (hd : 0 < d) (J : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hsre : 0 ≤ s.re) :
    ‖boxMellin d J s‖ ≤ (min 1 (2 / (d * ‖s‖))) ^ J / ‖s‖ := by
  rw [boxMellin, norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (le_min (boxFactor_norm_le_one hd hs hsre)
    (boxFactor_norm_le_div hd hsre)) J

lemma boxMellin_differentiableAt {d : ℝ} (hd : 0 < d) (J : ℕ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (boxMellin d J) s := by
  have hc : -(d : ℂ) * s ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne')) hs
  unfold boxMellin boxFactor
  fun_prop (disch := assumption)

lemma boxMellin_vertical_decay {d : ℝ} (hd : 0 < d) (J : ℕ) {s : ℂ}
    (hsre : 1 / 2 ≤ s.re) :
    ‖boxMellin d J s‖ * (1 + |s.im|) * (1 + d * |s.im|) ^ J ≤ 3 * 3 ^ J := by
  have hr : 0 < s.re := by linarith only [hsre]
  have hs : s ≠ 0 := by rintro rfl; simpa using hr
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have ha := Complex.abs_im_le_norm s
  have hb := boxFactor_norm_le_one hd hs hr.le
  have hbt : ‖boxFactor d s‖ * (d * |s.im|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd.le) (norm_nonneg _)).trans
      ((le_div_iff₀ (mul_pos hd hn)).mp (boxFactor_norm_le_div hd hr.le))
  have hfactor : ‖boxFactor d s‖ * (1 + d * |s.im|) ≤ 3 := by
    rw [mul_add, mul_one]
    linarith only [hb, hbt]
  have hline : (1 + |s.im|) / ‖s‖ ≤ 3 := (div_le_iff₀ hn).mpr
    (by linarith only [hsre, Complex.re_le_norm s, ha])
  calc
    _ = ((1 + |s.im|) / ‖s‖) * (‖boxFactor d s‖ * (1 + d * |s.im|)) ^ J := by
      rw [boxMellin, norm_div, norm_pow, mul_pow]
      ring
    _ ≤ 3 * 3 ^ J := mul_le_mul hline (pow_le_pow_left₀ (by positivity) hfactor J)
      (by positivity) (by norm_num)

noncomputable def boxCutoff (d : ℝ) : ℕ → ℝ → ℝ
  | 0, v => if v < 1 then 1 else 0
  | j + 1, v => ∫ u in (0 : ℝ)..1, boxCutoff d j (v * Real.exp (d * u))

lemma boxCutoff_mem (d : ℝ) (j : ℕ) (v : ℝ) : boxCutoff d j v ∈ Set.Icc 0 1 := by
  induction j generalizing v with
  | zero =>
    simp only [boxCutoff]
    split <;> norm_num
  | succ j ih =>
    have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) zero_le_one
      (fun u : ℝ => (ih (v * Real.exp (d * u))).1)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := 1) (f := fun u : ℝ => boxCutoff d j (v * Real.exp (d * u)))
      (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (ih _).1]; exact (ih _).2)
    exact ⟨hn, by simpa [boxCutoff, Real.norm_eq_abs, abs_of_nonneg hn] using hb⟩

lemma boxCutoff_zero {d : ℝ} (hd : 0 ≤ d) (j : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    boxCutoff d j v = 0 := by
  induction j generalizing v with
  | zero => simp [boxCutoff, not_lt.mpr hv]
  | succ j ih =>
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact ih (one_le_mul_of_one_le_of_one_le hv (Real.one_le_exp (mul_nonneg hd hu.1)))
      _ = 0 := by simp

lemma boxCutoff_one {d : ℝ} (hd : 0 ≤ d) (j : ℕ) {v : ℝ}
    (hv : v < Real.exp (-(d * (j : ℝ)))) : boxCutoff d j v = 1 := by
  induction j generalizing v with
  | zero =>
    have hv' : v < 1 := by simpa using hv
    simp [boxCutoff, hv']
  | succ j ih =>
    calc
      _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        apply ih
        calc
          v * Real.exp (d * u) <
              Real.exp (-(d * ((j + 1 : ℕ) : ℝ))) * Real.exp (d * u) :=
            mul_lt_mul_of_pos_right hv (Real.exp_pos _)
          _ = Real.exp (-(d * ((j + 1 : ℕ) : ℝ)) + d * u) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(d * (j : ℝ))) := by
            apply Real.exp_le_exp.mpr
            push_cast
            nlinarith [mul_nonneg hd (sub_nonneg.mpr hu.2)]
      _ = 1 := by simp

lemma boxCutoff_plateau {H : ℝ} (hH : 0 < H) {J : ℕ} (hJ : 0 < J) {v : ℝ}
    (hv : v ≤ 1 - 1 / H) : boxCutoff (1 / ((J : ℝ) * H)) J v = 1 := by
  have hJR : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  apply boxCutoff_one (by positivity)
  have hs : 1 / ((J : ℝ) * H) * (J : ℝ) = 1 / H := by field_simp
  rw [hs]
  have he := Real.add_one_lt_exp (x := -(1 / H)) (neg_ne_zero.mpr (one_div_ne_zero hH.ne'))
  exact hv.trans_lt (by linarith only [he])

lemma boxCutoff_half_nat {J : ℕ} (hJ : 0 < J) (k n : ℕ) :
    let z : ℝ := (k : ℝ) + 1 / 2
    boxCutoff (1 / ((J : ℝ) * (4 * z))) J (n / z) = if n ≤ k then 1 else 0 := by
  intro z
  have hz : 0 < z := by dsimp [z]; positivity
  have hJR : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  split_ifs with h
  · apply boxCutoff_plateau (mul_pos (by norm_num) hz) hJ
    have hnk : (n : ℝ) ≤ k := Nat.cast_le.mpr h
    field_simp [hz.ne']
    dsimp [z]
    nlinarith only [hnk]
  · apply boxCutoff_zero (by positivity)
    apply (one_le_div hz).mpr
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
    dsimp [z]
    linarith only [hkn]

lemma boxCutoff_measurable (d : ℝ) (j : ℕ) : Measurable (boxCutoff d j) := by
  induction j with
  | zero =>
    change Measurable (fun v : ℝ => if v < 1 then (1 : ℝ) else 0)
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  | succ j ih =>
    have hm : Measurable (fun p : ℝ × ℝ => boxCutoff d j (p.1 * Real.exp (d * p.2))) :=
      ih.comp (by fun_prop)
    simp only [boxCutoff, intervalIntegral.integral_of_le zero_le_one]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma boxCutoff_hasMellin {d : ℝ} (hd : 0 < d) {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    HasMellin (fun v : ℝ => (boxCutoff d j v : ℂ)) s (boxMellin d j s) := by
  classical
  have hs' : s ≠ 0 := by rintro rfl; simpa using hs
  let seed := (Set.Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℂ))
  have hseed : HasMellin seed s (1 / s) := hasMellin_one_Ioc hs
  induction j with
  | zero =>
    have he : (fun v : ℝ => (v : ℂ) ^ (s - 1) • seed v) =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun v : ℝ => (v : ℂ) ^ (s - 1) • (boxCutoff d 0 v : ℂ)) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
        (volume.restrict (Set.Ioi (0 : ℝ))).ae_ne 1] with v hv hv1
      by_cases h : v < 1
      · simp [seed, boxCutoff, h, Set.indicator_of_mem (show v ∈ Set.Ioc (0 : ℝ) 1 from ⟨hv, h.le⟩)]
      · have hn : v ∉ Set.Ioc (0 : ℝ) 1 := fun hh => h (lt_of_le_of_ne hh.2 hv1)
        simp [seed, boxCutoff, h, hn]
    refine ⟨hseed.1.congr he, ?_⟩
    calc
      _ = mellin seed s := (integral_congr_ae he).symm
      _ = _ := by simpa [boxMellin] using hseed.2
  | succ j ih =>
    let K (v u : ℝ) : ℂ :=
      (v : ℂ) ^ (s - 1) * (boxCutoff d j (v * Real.exp (d * u)) : ℂ)
    let A (v : ℝ) : ℝ := ‖(v : ℂ) ^ (s - 1) • seed v‖
    have hA : Integrable A (volume.restrict (Set.Ioi 0)) := hseed.1.norm
    have hB : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc 0 1)) := by
      exact integrable_const _
    have hInt : Integrable (Function.uncurry K)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 1))) := by
      apply (hA.mul_prod hB).mono'
      · have hj := boxCutoff_measurable d j
        dsimp [Function.uncurry, K]
        fun_prop
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((measurableSet_Ioi (a := (0 : ℝ))).prod
          (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)))] with p hp
        obtain ⟨hv, hu⟩ := hp
        dsimp only [Function.uncurry, K, A]
        rw [mul_one, norm_mul]
        by_cases h : p.1 ≤ 1
        · have hm : p.1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hv, h⟩
          simp only [seed, Set.indicator_of_mem hm, smul_eq_mul, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (boxCutoff_mem d j _).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (boxCutoff_mem d j _).2
        · have he := boxCutoff_zero hd.le j
            (one_le_mul_of_one_le_of_one_le (le_of_not_ge h)
              (Real.one_le_exp (mul_nonneg hd.le hu.1.le)))
          rw [he]
          simp <;> positivity
    have hinner (v : ℝ) :
        (v : ℂ) ^ (s - 1) • (boxCutoff d (j + 1) v : ℂ) =
          ∫ u in Set.Ioc (0 : ℝ) 1, K v u := by
      simp only [boxCutoff, intervalIntegral.integral_of_le zero_le_one, K, smul_eq_mul,
        integral_const_mul]
      exact congrArg ((v : ℂ) ^ (s - 1) * ·)
        (integral_complex_ofReal (f := fun u : ℝ => boxCutoff d j (v * Real.exp (d * u)))).symm
    refine ⟨?_, ?_⟩
    · exact hInt.integral_prod_left.congr (Filter.Eventually.of_forall fun v => (hinner v).symm)
    · calc
        _ = ∫ v in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) 1, K v u :=
          setIntegral_congr_fun measurableSet_Ioi fun v _ => hinner v
        _ = ∫ u in Set.Ioc (0 : ℝ) 1, ∫ v in Set.Ioi (0 : ℝ), K v u :=
          integral_integral_swap hInt
        _ = ∫ u in Set.Ioc (0 : ℝ) 1,
            Complex.exp ((-(d : ℂ) * s) * (u : ℂ)) * boxMellin d j s := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro u _
          change mellin (fun v : ℝ => (boxCutoff d j (v * Real.exp (d * u)) : ℂ)) s = _
          rw [mellin_comp_mul_right (fun v : ℝ => (boxCutoff d j v : ℂ)) s (Real.exp_pos _),
            ih.2, smul_eq_mul, Complex.cpow_def_of_ne_zero
              (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
            ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
          congr 2
          push_cast
          ring
        _ = boxMellin d (j + 1) s := by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
            ← boxFactor_eq_integral hd hs']
          simp only [boxMellin, pow_succ]
          ring

private lemma boxCutoff_continuous_step {d : ℝ} (hd : 0 < d) {j : ℕ}
    (hc : ∀ y : ℝ, 0 < y → y ≠ 1 → ContinuousAt (boxCutoff d j) y) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (boxCutoff d (j + 1)) x := by
  change ContinuousAt (fun v : ℝ => ∫ u in (0 : ℝ)..1, boxCutoff d j (v * Real.exp (d * u))) x
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuousAt_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
  · exact Filter.Eventually.of_forall fun v =>
      ((boxCutoff_measurable d j).comp (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (boxCutoff_mem d j _).1]
      exact (boxCutoff_mem d j _).2
  · exact integrable_const _
  · filter_upwards [(volume.restrict (Set.Ioc (0 : ℝ) 1)).ae_ne (-Real.log x / d)] with u hu
    have hne : x * Real.exp (d * u) ≠ 1 := by
      intro he
      have hl := congrArg Real.log he
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at hl
      exact hu ((eq_div_iff hd.ne').mpr (by linarith only [hl, mul_comm d u]))
    have hin : ContinuousAt (fun v : ℝ => v * Real.exp (d * u)) x :=
      continuousAt_id.mul_const _
    exact (hc _ (mul_pos hx (Real.exp_pos _)) hne).comp
      (f := fun v : ℝ => v * Real.exp (d * u)) hin

lemma boxCutoff_continuousAt {d : ℝ} (hd : 0 < d) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (boxCutoff d (j + 1)) x := by
  induction j generalizing x with
  | zero =>
    apply boxCutoff_continuous_step hd _ hx
    intro y _ hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [gt_mem_nhds hy] with v hv
      simp [boxCutoff, hv]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [lt_mem_nhds hy] with v hv
      simp [boxCutoff, not_lt.mpr hv.le]
  | succ j ih => exact boxCutoff_continuous_step hd (fun _ h _ => ih h) hx

lemma boxMellin_integrable_two {d : ℝ} (hd : 0 < d) (j : ℕ) :
    Complex.VerticalIntegrable (boxMellin d (j + 1)) 2 := by
  apply (integrable_inv_one_add_sq.const_mul (2 / d)).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    let z : ℝ → ℂ := fun u => (2 : ℝ) + (u : ℂ) * Complex.I
    have hz : z t ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      norm_num [z] at he
    have hzc : Continuous z := by unfold z; fun_prop
    exact (boxMellin_differentiableAt hd _ hz).continuousAt.comp hzc.continuousAt
  · filter_upwards with t
    let s : ℂ := (2 : ℝ) + (t : ℂ) * Complex.I
    have hsre : s.re = 2 := by simp [s]
    have hs : s ≠ 0 := by intro h; simp [h] at hsre
    have hr : 0 ≤ s.re := by rw [hsre]; norm_num
    have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hpow := pow_le_one₀ (n := j) (norm_nonneg (boxFactor d s)) (boxFactor_norm_le_one hd hs hr)
    have hsq : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
      have he := Complex.sq_norm_sub_sq_re s
      have him : s.im = t := by simp [s]
      rw [hsre, him] at he
      linarith only [he]
    change ‖boxMellin d (j + 1) s‖ ≤ (2 / d) * (1 + t ^ 2)⁻¹
    rw [boxMellin, norm_div, norm_pow, pow_succ]
    calc
      _ ≤ (1 * (2 / (d * ‖s‖))) / ‖s‖ := by
        apply div_le_div_of_nonneg_right _ hn.le
        exact mul_le_mul hpow (boxFactor_norm_le_div hd hr) (norm_nonneg _) zero_le_one
      _ = (2 / d) / (‖s‖ ^ 2) := by field_simp <;> ring
      _ ≤ (2 / d) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = _ := div_eq_mul_inv _ _

lemma boxCutoff_inversion {d : ℝ} (hd : 0 < d) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    mellinInv 2 (boxMellin d (j + 1)) x = (boxCutoff d (j + 1) x : ℂ) := by
  let f : ℝ → ℂ := fun v => (boxCutoff d (j + 1) v : ℂ)
  have hline (t : ℝ) :
      mellin f ((2 : ℝ) + (t : ℂ) * Complex.I) =
        boxMellin d (j + 1) ((2 : ℝ) + (t : ℂ) * Complex.I) :=
    (boxCutoff_hasMellin hd (by simp) _).2
  have hi : Complex.VerticalIntegrable (mellin f) 2 :=
    (boxMellin_integrable_two hd j).congr (Filter.Eventually.of_forall fun t => (hline t).symm)
  have h := mellinInv_mellin_eq 2 f hx (boxCutoff_hasMellin hd (by norm_num) _).1 hi
    (Complex.continuous_ofReal.continuousAt.comp (boxCutoff_continuousAt hd j hx))
  simpa only [mellinInv, hline] using h

lemma boxCutoff_sum_inversion {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (j : ℕ)
    {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (boxCutoff d (j + 1) (n / x) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        let s : ℂ := (2 : ℝ) + (t : ℂ) * Complex.I
        LSeries a s * ((x : ℂ) ^ s * boxMellin d (j + 1) s) := by
  let z (t : ℝ) : ℂ := (2 : ℝ) + (t : ℂ) * Complex.I
  let W (t : ℝ) := boxMellin d (j + 1) (z t)
  let Y (n : ℕ) (t : ℝ) := LSeries.term a (z t) n * ((x : ℂ) ^ z t * W t)
  let c : ℝ := 1 / (2 * Real.pi)
  have hW : Integrable W := boxMellin_integrable_two hd j
  have hYn (n : ℕ) (t : ℝ) :
      ‖Y n t‖ = (‖LSeries.term a 2 n‖ * x ^ 2) * ‖W t‖ := by
    simp only [Y, norm_mul, LSeries.norm_term_eq, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht : (z t).re = 2 := by simp [z]
    rw [ht, Real.rpow_two]
    norm_num [mul_assoc, Real.rpow_two]
  have hYi (n : ℕ) : Integrable (Y n) := by
    apply ((hW.norm).const_mul (‖LSeries.term a 2 n‖ * x ^ 2)).mono'
    · have hzc : Continuous z := by unfold z; fun_prop
      have hxc := hzc.const_cpow (b := (x : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      have hmc : Measurable (fun t : ℝ => LSeries.term a (z t) n) := by
        by_cases hn : n = 0
        · simpa [hn] using (measurable_const (a := (0 : ℂ)) : Measurable (fun _ : ℝ => (0 : ℂ)))
        · simp only [LSeries.term_of_ne_zero hn]
          exact measurable_const.div (hzc.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))).measurable
      exact hmc.aestronglyMeasurable.mul (hxc.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun t => (hYn n t).le
  have hYsum : Summable (fun n => ∫ t : ℝ, ‖Y n t‖) := by
    have hab : Summable (fun n => ‖LSeries.term a 2 n‖) := summable_norm_iff.mpr ha
    simpa only [hYn, integral_const_mul] using
      (hab.mul_right (x ^ 2)).mul_right (∫ t : ℝ, ‖W t‖)
  have hsingle (n : ℕ) :
      c • (∫ t : ℝ, Y n t) = a n * (boxCutoff d (j + 1) (n / x) : ℂ) := by
    by_cases hn : n = 0
    · simp [hn, Y, ha0]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have he (t : ℝ) : Y n t =
        a n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-z t) * W t) := by
      dsimp only [Y]
      rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg hnR.le hx.le]
      simp [Complex.cpow_neg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have hi := boxCutoff_inversion hd j (div_pos hnR hx)
    change c • (∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-z t) * W t) = _ at hi
    simp only [he, integral_const_mul, Complex.real_smul] at hi ⊢
    rw [← hi]
    ring
  calc
    _ = ∑' n : ℕ, a n * (boxCutoff d (j + 1) (n / x) : ℂ) := by
      symm
      apply tsum_eq_sum
      intro n hn
      by_cases h : n = 0
      · simp [h, ha0]
      · have hxlt : x < (n : ℝ) := lt_of_not_ge fun hnx =>
          hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, Nat.le_floor hnx⟩)
        rw [boxCutoff_zero hd.le _ ((one_le_div hx).mpr hxlt.le)]
        simp
    _ = ∑' n : ℕ, c • (∫ t : ℝ, Y n t) := tsum_congr fun n => (hsingle n).symm
    _ = c • ∫ t : ℝ, ∑' n : ℕ, Y n t := by
      rw [tsum_const_smul'', integral_tsum_of_summable_integral_norm hYi hYsum]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp only [Y, LSeries, tsum_mul_right, z, W]

open private NegMomentsDirichletGW.rectangle_limit_chi NegMomentsDirichletGW.V
  NegMomentsDirichletGW.vertical NegMomentsDirichletGW.rectBdInt
  NegMomentsDirichletGW.decay from Conjectures.NegMoments.DirichletGuinandWeilInequality

open NegMomentsDirichletGW

lemma vertical_shift {F : ℂ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ F z)
    (ha : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I)))
    (hb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I)))
    (hdec : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B * (1 + |y|) ^ (-(3/2 : ℝ))) :
    (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I) := by
  have h := NegMomentsDirichletGW.rectangle_limit_chi (F := F) (l_end := a) (r_end := b)
    (B := B) (c := 0) hab ha hb hdec (fun Y _ => by
      apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -Y⟩ ⟨b, Y⟩
      intro z hz
      have hre := hz.1
      change z.re ∈ Set.uIcc a b at hre
      rw [Set.uIcc_of_le hab] at hre
      exact (hd z hre).differentiableWithinAt)
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp h)

lemma boxCutoff_shift_from_majorant {d x σ B : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (j : ℕ) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : LSeriesSummable a 2) {F : ℂ → ℂ}
    (hseries : ∀ t : ℝ, LSeries a ((2 : ℝ) + (t : ℂ) * Complex.I) =
      F ((2 : ℝ) + (t : ℂ) * Complex.I))
    (hhol : ∀ s : ℂ, s.re ∈ Set.Icc σ 2 → DifferentiableAt ℂ F s)
    (hbound : ∀ s : ℂ, s.re ∈ Set.Icc σ 2 →
      ‖F s * ((x : ℂ) ^ s * boxMellin d (j + 1) s)‖ ≤
        B * (1 + |s.im|) ^ (-(3 / 2 : ℝ))) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (boxCutoff d (j + 1) (n / x) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        F s * ((x : ℂ) ^ s * boxMellin d (j + 1) s) := by
  let G (s : ℂ) := F s * ((x : ℂ) ^ s * boxMellin d (j + 1) s)
  let line (v t : ℝ) : ℂ := (v : ℂ) + (t : ℂ) * Complex.I
  have hre (v t : ℝ) : (line v t).re = v := by simp [line]
  have him (v t : ℝ) : (line v t).im = t := by simp [line]
  have hdiff (s : ℂ) (hs : s.re ∈ Set.Icc σ 2) : DifferentiableAt ℂ G s := by
    have hs0 : s ≠ 0 := by rintro rfl; exact (not_le_of_gt hσ) hs.1
    have hxp : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    exact (hhol s hs).mul (hxp.mul (boxMellin_differentiableAt hd _ hs0))
  have henv : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num))
  have henvG (v : ℝ) (hv : v ∈ Set.Icc σ 2) (t : ℝ) :
      ‖G (line v t)‖ ≤ B * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    simpa only [G, him] using hbound (line v t) (by rwa [hre])
  have hi (v : ℝ) (hv : v ∈ Set.Icc σ 2) : Integrable (fun t : ℝ => G (line v t)) := by
    apply (henv.const_mul B).mono'
    · apply Continuous.aestronglyMeasurable
      apply continuous_iff_continuousAt.mpr
      intro t
      have hl : Continuous (line v) := by unfold line; fun_prop
      exact (hdiff (line v t) (by rwa [hre])).continuousAt.comp hl.continuousAt
    · exact Filter.Eventually.of_forall (henvG v hv)
  have hshift := vertical_shift (F := G) hσ2 hdiff (hi σ ⟨le_rfl, hσ2⟩)
    (hi 2 ⟨hσ2, le_rfl⟩) (fun v hv t _ => henvG v hv t)
  rw [boxCutoff_sum_inversion hd hx j ha0 ha]
  exact congrArg ((1 / (2 * Real.pi) : ℝ) • ·) (by simpa only [G, hseries] using hshift)

end

-- Hybrid character sieve

-- Gallagher's inequality and its application below are adapted from lixiang90,
-- SieveMethods/DirichletPolynomials.lean in the AnalyticNumberTheory library.
noncomputable section
open Complex Real Finset MeasureTheory Filter
open scoped Topology Matrix Classical InnerProductSpace FourierTransform

private theorem continuous_finset_sum_dp {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun t : ℝ => ∑ i ∈ S, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact continuous_const
  | insert a s ha ih =>
    have hfun : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t : ℝ => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem character_large_sieve_dirichlet (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hinterval : Finset.Ioc M (M + N) = Finset.Ico (M + 1) (M + 1 + N) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hinterval]
  exact Conjectures.Goldbach.SharpMultiplicativeLargeSieve (M + 1) N Q a

theorem character_large_sieve_dirichlet_Icc (a : ℕ → ℂ) (N Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  simpa [hIoc] using character_large_sieve_dirichlet a 0 N Q

open scoped FourierTransform

/-- The unit tent (Fejér) kernel `max (1 - |x|) 0` supported on `[-1, 1]`. -/
def tentKernel (x : ℝ) : ℝ :=
  max (1 - |x|) 0

/-- Nonnegativity of `tentKernel`. -/
theorem tentKernel_nonneg (x : ℝ) : 0 ≤ tentKernel x :=
  le_max_right _ _

/-- Upper bound `tentKernel x ≤ 1`. -/
theorem tentKernel_le_one (x : ℝ) : tentKernel x ≤ 1 := by
  dsimp [tentKernel]
  exact max_le (sub_le_self 1 (abs_nonneg x)) zero_le_one

/-- Symmetry of `tentKernel`. -/
theorem tentKernel_neg (x : ℝ) : tentKernel (-x) = tentKernel x := by
  simp [tentKernel, abs_neg]

/-- `tentKernel` is continuous on `ℝ`. -/
theorem continuous_tentKernel : Continuous tentKernel :=
  (continuous_const.sub continuous_abs).max continuous_const

private theorem tentKernel_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : tentKernel x = 0 := by
  dsimp [tentKernel]
  exact max_eq_right (by linarith)

private def boxHalfDP (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then 1 else 0

private theorem boxHalfDP_eq_indicator (a : ℝ) :
    (fun u : ℝ => boxHalfDP (u - a)) =
      (Set.Icc (a - 1 / 2) (a + 1 / 2)).indicator (fun _ => (1 : ℝ)) := by
  ext u
  dsimp [boxHalfDP]
  rw [Set.indicator_apply]
  have hmem : (u ∈ Set.Icc (a - 1 / 2) (a + 1 / 2)) ↔ |u - a| ≤ 1 / 2 := by
    rw [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  by_cases h : |u - a| ≤ 1 / 2
  · have hm : u ∈ Set.Icc (a - 1 / 2) (a + 1 / 2) := hmem.mpr h
    simp only [h, hm, ↓reduceIte]
  · have hm : u ∉ Set.Icc (a - 1 / 2) (a + 1 / 2) := fun hm => h (hmem.mp hm)
    simp only [h, hm, ↓reduceIte]

private theorem integrable_boxHalfDP_sub (a : ℝ) :
    Integrable (fun u : ℝ => boxHalfDP (u - a)) := by
  rw [boxHalfDP_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))

private theorem integrable_finset_sum_dp {ι β : Type*} [NormedAddCommGroup β]
    (s : Finset ι) (f : ι → ℝ → β) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero ℝ β volume
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum_dp {ι β : Type*} [NormedAddCommGroup β]
    (s : Finset ι) (f : ι → ℝ → β) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IntervalIntegrable.zero
  | insert c s hc ih =>
    have hfun : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hc
    rw [hfun]
    exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_ofReal_dp {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ x : ℝ, (f x : ℂ) = ((∫ x : ℝ, f x : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- Convolution representation of `tentKernel`:
`tentKernel x = ∫ u : ℝ, (if |u| ≤ 1/2 then 1 else 0) * (if |u - x| ≤ 1/2 then 1 else 0)`. -/
theorem tentKernel_eq_conv (x : ℝ) :
    tentKernel x =
      ∫ u : ℝ, (if |u| ≤ 1 / 2 then (1 : ℝ) else 0) * (if |u - x| ≤ 1 / 2 then (1 : ℝ) else 0) := by
  let a : ℝ := max (-(1 / 2 : ℝ)) (x - 1 / 2)
  let b : ℝ := min (1 / 2 : ℝ) (x + 1 / 2)
  have hfun :
      (fun u : ℝ => (if |u| ≤ 1 / 2 then (1 : ℝ) else 0) *
          (if |u - x| ≤ 1 / 2 then (1 : ℝ) else 0)) =
        (Set.Icc a b).indicator (fun _ => (1 : ℝ)) := by
    ext u
    rw [Set.indicator_apply]
    have hmem : u ∈ Set.Icc a b ↔ |u| ≤ 1 / 2 ∧ |u - x| ≤ 1 / 2 := by
      simp only [Set.mem_Icc, a, b, max_le_iff, le_min_iff, abs_le]
      constructor
      · intro h
        exact ⟨⟨by linarith [h.1.1], by linarith [h.2.1]⟩,
          ⟨by linarith [h.1.2], by linarith [h.2.2]⟩⟩
      · intro h
        exact ⟨⟨by linarith [h.1.1], by linarith [h.2.1]⟩,
          ⟨by linarith [h.1.2], by linarith [h.2.2]⟩⟩
    by_cases h1 : |u| ≤ 1 / 2 <;> by_cases h2 : |u - x| ≤ 1 / 2
    · have hm : u ∈ Set.Icc a b := hmem.mpr ⟨h1, h2⟩
      simp only [h1, h2, hm, ↓reduceIte, mul_one]
    · have hm : u ∉ Set.Icc a b := fun hm => h2 (hmem.mp hm).2
      simp only [h1, h2, hm, ↓reduceIte, mul_zero]
    · have hm : u ∉ Set.Icc a b := fun hm => h1 (hmem.mp hm).1
      simp only [h1, h2, hm, ↓reduceIte, zero_mul]
    · have hm : u ∉ Set.Icc a b := fun hm => h1 (hmem.mp hm).1
      simp only [h1, h2, hm, ↓reduceIte, zero_mul]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one]
  dsimp [tentKernel, a, b]
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx]
    have hmin : min (1 / 2 : ℝ) (x + 1 / 2) = x + 1 / 2 := min_eq_right (by linarith)
    have hmax : max (-(1 / 2 : ℝ)) (x - 1 / 2) = -(1 / 2 : ℝ) := max_eq_left (by linarith)
    rw [hmin, hmax]
    congr 1; ring
  · rw [abs_of_nonneg hx]
    have hmin : min (1 / 2 : ℝ) (x + 1 / 2) = 1 / 2 := min_eq_left (by linarith)
    have hmax : max (-(1 / 2 : ℝ)) (x - 1 / 2) = x - 1 / 2 := max_eq_right (by linarith)
    rw [hmin, hmax]
    congr 1; ring

/-- The squared Fejér sinc kernel `fejerSincSq t = (sin(π t) / (π t))^2` (with value `1` at `0`). -/
def fejerSincSq (t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2

/-- Nonnegativity of `fejerSincSq`. -/
theorem fejerSincSq_nonneg (t : ℝ) : 0 ≤ fejerSincSq t := by
  dsimp [fejerSincSq]
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg _

/-- Uniform bound `fejerSincSq t ≤ 1`. -/
theorem fejerSincSq_le_one (t : ℝ) : fejerSincSq t ≤ 1 := by
  dsimp [fejerSincSq]
  split_ifs with ht
  · exact le_rfl
  · have hpi_t : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    have hratio : |Real.sin (Real.pi * t) / (Real.pi * t)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hpi_t)).mpr (Real.abs_sin_le_abs (x := Real.pi * t))
    nlinarith [sq_abs (Real.sin (Real.pi * t) / (Real.pi * t)),
      abs_nonneg (Real.sin (Real.pi * t) / (Real.pi * t))]

private theorem fejerSincSq_le_two_div (t : ℝ) :
    fejerSincSq t ≤ 2 / (1 + (Real.pi * t) ^ 2) := by
  let x := Real.pi * t
  have hx1 : 0 < 1 + x ^ 2 := by positivity
  by_cases hsmall : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have h1 : (1 : ℝ) ≤ 2 / (1 + x ^ 2) := (one_le_div hx1).mpr (by linarith)
    exact (fejerSincSq_le_one t).trans h1
  · have hgt : 1 < |x| := lt_of_not_ge hsmall
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
    have ht_ne : t ≠ 0 := fun h0 => hx_ne (by dsimp [x]; rw [h0, mul_zero])
    have hsq1 : 1 < x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have h1_le : (1 : ℝ) / x ^ 2 ≤ 2 / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hx1]
      nlinarith
    dsimp [fejerSincSq]
    simp only [ht_ne, ↓reduceIte]
    calc
      (Real.sin x / x) ^ 2 = Real.sin x ^ 2 / x ^ 2 := div_pow _ _ _
      _ ≤ 1 / x ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg x)
        have := Real.sin_sq_le_one x
        exact this
      _ ≤ 2 / (1 + x ^ 2) := h1_le

private theorem integrable_fejerSincSq :
    Integrable (fun t : ℝ => (fejerSincSq t : ℂ)) := by
  have hdom : Integrable (fun t : ℝ => 2 / (1 + (Real.pi * t) ^ 2)) := by
    have hbase := integrable_inv_one_add_mul_sq Real.pi_ne_zero
    have hconst := hbase.const_mul (2 : ℝ)
    refine hconst.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [div_eq_mul_inv]
  have hmeas : Measurable (fun t : ℝ => (fejerSincSq t : ℂ)) := by
    refine Complex.continuous_ofReal.measurable.comp ?_
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).div
        (measurable_const.mul measurable_id) |>.pow_const 2)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (fejerSincSq_nonneg t)]
  exact fejerSincSq_le_two_div t

/-- Explicit Fourier transform of the unit tent kernel:
`𝓕 (fun x => (tentKernel x : ℂ)) t = (fejerSincSq t : ℂ)`. -/
theorem fourier_tentKernel (t : ℝ) :
    𝓕 (fun x : ℝ => (tentKernel x : ℂ)) t = (fejerSincSq t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∀ x ∉ Set.Ioc (-1 : ℝ) 1,
      Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) • (tentKernel x : ℂ) = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have h1 : 1 ≤ |x| := by
      rcases hx with hx1 | hx1
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact hx1.le
    rw [tentKernel_eq_zero_of_one_le h1, Complex.ofReal_zero, smul_zero]
  have hIoc :
      (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) • (tentKernel x : ℂ)) =
        ∫ x in (-1 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => smul_eq_mul _ _
  rw [hIoc]
  have hint :
      (∫ x in (-1 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ)) =
        (∫ x in (-1 : ℝ)..0, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ)) +
          ∫ x in (0 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ) := by
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp continuous_tentKernel)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hleft :
      (∫ x in (-1 : ℝ)..0, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ)) =
        ∫ x in (-1 : ℝ)..0, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 + (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), Set.mem_Icc] at hx
    have htent : tentKernel x = 1 + x := by
      dsimp [tentKernel]
      rw [abs_of_nonpos hx.2, sub_neg_eq_add]
      exact max_eq_left (by linarith [hx.1])
    rw [htent, Complex.ofReal_add, Complex.ofReal_one]
  have hright :
      (∫ x in (0 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (tentKernel x : ℂ)) =
        ∫ x in (0 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 - (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Icc] at hx
    have htent : tentKernel x = 1 - x := by
      dsimp [tentKernel]
      rw [abs_of_nonneg hx.1]
      exact max_eq_left (by linarith [hx.2])
    rw [htent, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hint, hleft, hright]
  have hX : ∀ x : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) x := fun _ =>
    Complex.ofRealCLM.hasDerivAt
  by_cases ht0 : t = 0
  · subst ht0
    simp only [fejerSincSq, ↓reduceIte, Complex.ofReal_one, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, one_mul]
    have hL : (∫ x in (-1 : ℝ)..0, (1 : ℂ) + (x : ℂ)) = 1 / 2 := by
      have hreal : (∫ x in (-1 : ℝ)..0, ((1 + x : ℝ) : ℂ)) =
          ((∫ x in (-1 : ℝ)..0, (1 + x : ℝ) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      have hrew : (∫ x in (-1 : ℝ)..0, (1 : ℂ) + (x : ℂ)) =
          ∫ x in (-1 : ℝ)..0, ((1 + x : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun x _ => by simp
      rw [hrew, hreal, intervalIntegral.integral_add (f := fun _ : ℝ => (1 : ℝ))
        (g := fun x : ℝ => x) (μ := volume) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num
    have hR : (∫ x in (0 : ℝ)..1, (1 : ℂ) - (x : ℂ)) = 1 / 2 := by
      have hreal : (∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ)) =
          ((∫ x in (0 : ℝ)..1, (1 - x : ℝ) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      have hrew : (∫ x in (0 : ℝ)..1, (1 : ℂ) - (x : ℂ)) =
          ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun x _ => by simp
      rw [hrew, hreal, intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
        (g := fun x : ℝ => x) (μ := volume) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hL, hR]
    norm_num
  · let c : ℂ := ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht0)) Complex.I_ne_zero
    have harg : ∀ x : ℝ, (↑(-2 * Real.pi * x * t) * Complex.I : ℂ) = c * (x : ℂ) := by
      intro x
      dsimp [c]
      push_cast
      ring
    have hL :
        (∫ x in (-1 : ℝ)..0, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 + (x : ℂ))) =
          1 / c - 1 / c ^ 2 + Complex.exp (-c) / c ^ 2 := by
      have hrew :
          (∫ x in (-1 : ℝ)..0, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 + (x : ℂ))) =
            ∫ x in (-1 : ℝ)..0, Complex.exp (c * (x : ℂ)) * (1 + (x : ℂ)) :=
        intervalIntegral.integral_congr fun x _ => by rw [harg x]
      rw [hrew]
      let F₁ : ℝ → ℂ := fun u => Complex.exp (c * (u : ℂ)) * ((1 + (u : ℂ)) / c - 1 / c ^ 2)
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt F₁ (Complex.exp (c * (x : ℂ)) * (1 + (x : ℂ))) x := by
        intro x _
        have hcexp : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
            (Complex.exp (c * (x : ℂ)) * (c * 1)) x := ((hX x).const_mul c).cexp
        have hlin : HasDerivAt (fun u : ℝ => (1 + (u : ℂ)) / c - 1 / c ^ 2) (1 / c) x := by
          simpa using (((hX x).const_add 1).div_const c).sub_const (1 / c ^ 2)
        have hmul := hcexp.mul hlin
        refine hmul.congr_deriv ?_
        field_simp [hc]
        ring
      have hcont : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ)) * (1 + (u : ℂ))) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_const.add Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      dsimp [F₁]
      push_cast
      rw [mul_zero, Complex.exp_zero]
      field_simp [hc]
      ring
    have hR :
        (∫ x in (0 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 - (x : ℂ))) =
          Complex.exp c / c ^ 2 - 1 / c - 1 / c ^ 2 := by
      have hrew :
          (∫ x in (0 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) * (1 - (x : ℂ))) =
            ∫ x in (0 : ℝ)..1, Complex.exp (c * (x : ℂ)) * (1 - (x : ℂ)) :=
        intervalIntegral.integral_congr fun x _ => by rw [harg x]
      rw [hrew]
      let F₂ : ℝ → ℂ := fun u => Complex.exp (c * (u : ℂ)) * ((1 - (u : ℂ)) / c + 1 / c ^ 2)
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F₂ (Complex.exp (c * (x : ℂ)) * (1 - (x : ℂ))) x := by
        intro x _
        have hcexp : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
            (Complex.exp (c * (x : ℂ)) * (c * 1)) x := ((hX x).const_mul c).cexp
        have hlin : HasDerivAt (fun u : ℝ => (1 - (u : ℂ)) / c + 1 / c ^ 2) ((-1) / c) x := by
          simpa using (((hX x).const_sub 1).div_const c).add_const (1 / c ^ 2)
        have hmul := hcexp.mul hlin
        refine hmul.congr_deriv ?_
        field_simp [hc]
        ring
      have hcont : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ)) * (1 - (u : ℂ))) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_const.sub Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      dsimp [F₂]
      push_cast
      rw [mul_zero, Complex.exp_zero]
      field_simp [hc]
      ring
    rw [hL, hR]
    dsimp [fejerSincSq]
    simp only [ht0, ↓reduceIte]
    have hexp_cos : Complex.exp c + Complex.exp (-c) = 2 * Complex.cos (2 * ((Real.pi * t : ℝ) : ℂ)) := by
      have hc1 : c = (-((2 * (Real.pi * t) : ℝ) : ℂ)) * Complex.I := by
        dsimp [c]; push_cast; ring
      have hc2 : -c = (((2 * (Real.pi * t) : ℝ) : ℂ)) * Complex.I := by
        dsimp [c]; push_cast; ring
      have he1 : Complex.exp c =
          Complex.cos (-(2 * ((Real.pi * t : ℝ) : ℂ))) +
            Complex.sin (-(2 * ((Real.pi * t : ℝ) : ℂ))) * Complex.I := by
        rw [hc1]; push_cast; rw [Complex.exp_mul_I]
      have he2 : Complex.exp (-c) =
          Complex.cos (2 * ((Real.pi * t : ℝ) : ℂ)) +
            Complex.sin (2 * ((Real.pi * t : ℝ) : ℂ)) * Complex.I := by
        rw [hc2]; push_cast; rw [Complex.exp_mul_I]
      rw [he1, he2, Complex.cos_neg, Complex.sin_neg]
      ring
    have hcos_sin : Complex.exp c + Complex.exp (-c) - 2 =
        -4 * Complex.sin ((Real.pi * t : ℝ) : ℂ) ^ 2 := by
      rw [hexp_cos, Complex.cos_two_mul]
      linear_combination 4 * Complex.sin_sq_add_cos_sq ((Real.pi * t : ℝ) : ℂ)
    have hc_sq : c ^ 2 = -4 * ((Real.pi * t : ℝ) : ℂ) ^ 2 := by
      dsimp [c]
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    have hpi_t : ((Real.pi * t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht0)
    calc
      1 / c - 1 / c ^ 2 + Complex.exp (-c) / c ^ 2 + (Complex.exp c / c ^ 2 - 1 / c - 1 / c ^ 2)
          = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by ring
      _ = (-4 * Complex.sin ((Real.pi * t : ℝ) : ℂ) ^ 2) / (-4 * ((Real.pi * t : ℝ) : ℂ) ^ 2) := by
          rw [hcos_sin, hc_sq]
      _ = (Complex.sin ((Real.pi * t : ℝ) : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ 2 := by
          field_simp [hpi_t]
      _ = (((Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl

/-- Fourier inversion representation of the tent kernel:
`(tentKernel ξ : ℂ) = ∫ t : ℝ, Complex.exp (↑(2 * Real.pi * t * ξ) * Complex.I) * (fejerSincSq t : ℂ)`. -/
theorem tentKernel_eq_integral_fejerSincSq (ξ : ℝ) :
    (tentKernel ξ : ℂ) =
      ∫ t : ℝ, Complex.exp (↑(2 * Real.pi * t * ξ) * Complex.I) * (fejerSincSq t : ℂ) := by
  have hf_int : Integrable (fun x : ℝ => (tentKernel x : ℂ)) := by
    have hind :
        (fun x : ℝ => (tentKernel x : ℂ)) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ => (tentKernel x : ℂ)) := by
      ext x
      rw [Set.indicator_apply]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        rw [Set.mem_Icc, not_and_or, not_le] at hx
        have h1 : 1 ≤ |x| := by
          rcases hx with hx1 | hx1
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        rw [tentKernel_eq_zero_of_one_le h1, Complex.ofReal_zero]
    rw [hind]
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      ((Complex.continuous_ofReal.comp continuous_tentKernel).continuousOn.integrableOn_Icc)
  have hFf_eq : 𝓕 (fun x : ℝ => (tentKernel x : ℂ)) = fun t : ℝ => (fejerSincSq t : ℂ) :=
    funext fourier_tentKernel
  have hFf_int : Integrable (𝓕 (fun x : ℝ => (tentKernel x : ℂ))) := by
    rw [hFf_eq]
    exact integrable_fejerSincSq
  have hinv := (Complex.continuous_ofReal.comp continuous_tentKernel).fourierInv_fourier_eq
    hf_int hFf_int
  have hinv' : 𝓕⁻ (𝓕 (fun x : ℝ => (tentKernel x : ℂ))) = fun x : ℝ => (tentKernel x : ℂ) := hinv
  have hat := congrFun hinv' ξ
  rw [hFf_eq, Real.fourierInv_eq'] at hat
  refine hat.symm.trans ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring_nf

private theorem integrable_fejerSincSq_div (T : ℝ) (hT : 0 < T) :
    Integrable (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T))) := by
  have hre : Integrable (fun t : ℝ => fejerSincSq t) := by
    have hC := integrable_fejerSincSq.re
    refine hC.congr (Filter.Eventually.of_forall fun t => Complex.ofReal_re _)
  have ha : (2 * Real.pi * T)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  refine (hre.comp_mul_left' ha).congr (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [div_eq_inv_mul]

private theorem integrable_fejerSincSq_div_cexp (T ξ : ℝ) (hT : 0 < T) :
    Integrable (fun τ : ℝ =>
      (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ))) := by
  have hdom : Integrable (fun τ : ℝ => ‖fejerSincSq (τ / (2 * Real.pi * T))‖) :=
    (integrable_fejerSincSq_div T hT).norm
  have hmeas : AEStronglyMeasurable (fun τ : ℝ =>
      (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ))) volume := by
    have hm1 : Measurable (fun τ : ℝ => (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp <|
        (Measurable.ite (measurableSet_singleton 0) measurable_const
          ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).div
            (measurable_const.mul measurable_id) |>.pow_const 2)).comp
          (measurable_id.div_const _)
    have hc2 : Continuous (fun τ : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact (hm1.mul hc2.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Complex.norm_real]
  have he : ‖Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ))‖ = 1 := by
    have harg : Complex.I * (τ : ℂ) * (ξ : ℂ) = ((τ * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [he, mul_one]

private theorem tentKernel_scale_integral_eq (T ξ : ℝ) (hT : 0 < T) :
    ((2 * Real.pi * T : ℝ) : ℂ) * (tentKernel (T * ξ) : ℂ) =
      ∫ τ : ℝ, (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)) := by
  let a : ℝ := (2 * Real.pi * T)⁻¹
  have hsc := Measure.integral_comp_mul_left
    (fun t : ℝ => (fejerSincSq t : ℂ) * Complex.exp (↑(2 * Real.pi * t * (T * ξ)) * Complex.I)) a
  have ha_inv : |a⁻¹| = 2 * Real.pi * T := by
    dsimp [a]; rw [inv_inv, abs_of_pos (by positivity)]
  rw [ha_inv] at hsc
  have htent := tentKernel_eq_integral_fejerSincSq (T * ξ)
  have htent' : (tentKernel (T * ξ) : ℂ) =
      ∫ t : ℝ, (fejerSincSq t : ℂ) * Complex.exp (↑(2 * Real.pi * t * (T * ξ)) * Complex.I) := by
    rw [htent]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)
  rw [← htent', Complex.real_smul] at hsc
  rw [← hsc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp [a]
  have h1 : (2 * Real.pi * T)⁻¹ * τ = τ / (2 * Real.pi * T) := (div_eq_inv_mul _ _).symm
  have h2 : (↑(2 * Real.pi * (τ / (2 * Real.pi * T)) * (T * ξ)) * Complex.I : ℂ) =
      Complex.I * (τ : ℂ) * (ξ : ℂ) := by
    have hreal : 2 * Real.pi * (τ / (2 * Real.pi * T)) * (T * ξ) = τ * ξ := by
      field_simp [hT.ne', Real.pi_ne_zero]
    rw [hreal]
    push_cast
    ring
  rw [h1, h2]

private theorem integrable_boxHalfDP_prod (a b : ℝ) :
    Integrable (fun u : ℝ => boxHalfDP (u - a) * boxHalfDP (u - b)) := by
  refine (integrable_boxHalfDP_sub a).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have hm : ∀ c : ℝ, Measurable (fun u : ℝ => boxHalfDP (u - c)) := fun c => by
      rw [boxHalfDP_eq_indicator]
      exact measurable_const.indicator measurableSet_Icc
    exact ((hm a).mul (hm b)).aestronglyMeasurable
  · have hnonneg : ∀ c u : ℝ, 0 ≤ boxHalfDP (u - c) := fun c u => by
      dsimp [boxHalfDP]; split_ifs <;> norm_num
    have hle1 : ∀ c u : ℝ, boxHalfDP (u - c) ≤ 1 := fun c u => by
      dsimp [boxHalfDP]; split_ifs <;> norm_num
    rw [Real.norm_of_nonneg (mul_nonneg (hnonneg a u) (hnonneg b u))]
    exact mul_le_of_le_one_right (hnonneg a u) (hle1 b u)

private theorem tentKernel_eq_conv_boxHalfDP (x : ℝ) :
    tentKernel x = ∫ u : ℝ, boxHalfDP u * boxHalfDP (u - x) :=
  tentKernel_eq_conv x

private theorem tent_integral_identity_frequencies (S : Finset ℕ) (ξ : ℕ → ℝ)
    (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ τ : ℝ, fejerSincSq (τ / (2 * Real.pi * T)) *
        ‖∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))‖ ^ 2 =
      (2 * Real.pi * T) *
        ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 := by
  let F : ℝ → ℂ := fun τ => ∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))
  have hstar_phase : ∀ (n : ℕ) (τ : ℝ),
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))) =
        Complex.exp (Complex.I * (τ : ℂ) * (ξ n : ℂ)) := by
    intro n τ
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hnorm_sq : ∀ τ : ℝ,
      ((‖F τ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * (starRingEnd ℂ) (c n)) *
            Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)) := by
    intro τ
    dsimp [F]
    have hC :
        ((‖∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
          (∑ m ∈ S, c m * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ m : ℂ)))) *
            (starRingEnd ℂ) (∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [hC, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, hstar_phase n τ]
    have hexp :
        Complex.exp (-(Complex.I * (τ : ℂ) * (ξ m : ℂ))) *
            Complex.exp (Complex.I * (τ : ℂ) * (ξ n : ℂ)) =
          Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      c m * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ m : ℂ))) *
          ((starRingEnd ℂ) (c n) * Complex.exp (Complex.I * (τ : ℂ) * (ξ n : ℂ)))
          = (c m * (starRingEnd ℂ) (c n)) *
              (Complex.exp (-(Complex.I * (τ : ℂ) * (ξ m : ℂ))) *
                Complex.exp (Complex.I * (τ : ℂ) * (ξ n : ℂ))) := by ring
      _ = (c m * (starRingEnd ℂ) (c n)) *
            Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)) := by
          rw [hexp]
  have hLHS_int :
      Integrable (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2) := by
    let C₀ : ℝ := (∑ n ∈ S, ‖c n‖) ^ 2
    have hF_bd : ∀ τ : ℝ, ‖F τ‖ ^ 2 ≤ C₀ := by
      intro τ
      have h1 : ‖F τ‖ ≤ ∑ n ∈ S, ‖c n‖ := by
        dsimp [F]
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        have harg : -(Complex.I * (τ : ℂ) * (ξ n : ℂ)) =
            ((-(τ * ξ n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hdom : Integrable (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * C₀) :=
      (integrable_fejerSincSq_div T hT).mul_const C₀
    have hcontF : Continuous F := by
      dsimp [F]
      refine continuous_finset_sum_dp S _ fun n hn => continuous_const.mul ?_
      exact Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
    have hmeas : AEStronglyMeasurable
        (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2) volume :=
      ((integrable_fejerSincSq_div T hT).aestronglyMeasurable.mul
        ((continuous_norm.comp hcontF).pow 2).aestronglyMeasurable)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (fejerSincSq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hF_bd τ) (fejerSincSq_nonneg _)
  have hRHS_pair_int : ∀ m n : ℕ,
      Integrable (fun u : ℝ =>
        (c m * (starRingEnd ℂ) (c n)) *
          ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ)) := by
    intro m n
    exact (Complex.ofRealCLM.integrable_comp (integrable_boxHalfDP_prod _ _)).const_mul _
  have hRHS_box_eq : ∀ u : ℝ,
      ((‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * (starRingEnd ℂ) (c n)) *
            ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ) := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hfil :
        (∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n) =
          ∑ n ∈ S, ((boxHalfDP (u - T * ξ n) : ℝ) : ℂ) * c n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [boxHalfDP]
      split_ifs <;> simp
    rw [hfil, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hRHS_int :
      Integrable (fun u : ℝ =>
        ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2) := by
    have hsum_int :
        Integrable (fun u : ℝ => ∑ m ∈ S, ∑ n ∈ S,
          (c m * (starRingEnd ℂ) (c n)) *
            ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ)) :=
      integrable_finset_sum_dp S _ fun m _ =>
        integrable_finset_sum_dp S _ fun n _ => hRHS_pair_int m n
    have hre := Complex.reCLM.integrable_comp hsum_int
    have hre' : (fun u : ℝ => Complex.reCLM (∑ m ∈ S, ∑ n ∈ S,
          (c m * (starRingEnd ℂ) (c n)) *
            ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ))) =
        fun u : ℝ => ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 := by
      funext u
      change (∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
        ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ)).re = _
      rw [← hRHS_box_eq u, Complex.ofReal_re]
    rwa [hre'] at hre
  have hL1 :
      ((∫ τ : ℝ, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
          ∫ τ : ℝ, (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
            Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)) := by
    rw [← integral_ofReal_dp hLHS_int]
    have hrew :
        (∫ τ : ℝ, ((fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 : ℝ) : ℂ)) =
          ∫ τ : ℝ, ∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
            ((fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ))) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [Complex.ofReal_mul, hnorm_sq τ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hrew, MeasureTheory.integral_finsetSum S (fun m _ =>
      integrable_finset_sum_dp S _ fun n _ => (integrable_fejerSincSq_div_cexp T _ hT).const_mul _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_finsetSum S (fun n _ =>
      (integrable_fejerSincSq_div_cexp T _ hT).const_mul _)]
    refine Finset.sum_congr rfl fun n _ => MeasureTheory.integral_const_mul _ _
  have hconv_id : ∀ m n : ℕ,
      ∫ τ : ℝ, (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)) =
        ((2 * Real.pi * T : ℝ) : ℂ) *
          ∫ u : ℝ, ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ) := by
    intro m n
    rw [← tentKernel_scale_integral_eq T (ξ n - ξ m) hT,
      tentKernel_eq_conv_boxHalfDP]
    congr 1
    have hshift :
        (∫ u : ℝ, boxHalfDP u * boxHalfDP (u - T * (ξ n - ξ m))) =
          ∫ u : ℝ, boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) := by
      have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ => boxHalfDP u * boxHalfDP (u - T * (ξ n - ξ m)))
        (T * ξ m)
      rw [← hsub]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      congr 2
      ring
    rw [hshift, integral_ofReal_dp (integrable_boxHalfDP_prod _ _)]
  have hR1 :
      (∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
          ∫ τ : ℝ, (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
            Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ))) =
        (((2 * Real.pi * T) *
          ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
          ∫ τ : ℝ, (fejerSincSq (τ / (2 * Real.pi * T)) : ℂ) *
            Complex.exp (Complex.I * (τ : ℂ) * ((ξ n - ξ m : ℝ) : ℂ)))
          = ((2 * Real.pi * T : ℝ) : ℂ) * ∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)) *
              ∫ u : ℝ, ((boxHalfDP (u - T * ξ m) *
                boxHalfDP (u - T * ξ n) : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hconv_id m n]
            ring
      _ = ((2 * Real.pi * T : ℝ) : ℂ) * ∫ u : ℝ, ∑ m ∈ S, ∑ n ∈ S,
            (c m * (starRingEnd ℂ) (c n)) *
              ((boxHalfDP (u - T * ξ m) * boxHalfDP (u - T * ξ n) : ℝ) : ℂ) := by
            congr 1
            symm
            rw [MeasureTheory.integral_finsetSum S (fun m _ =>
              integrable_finset_sum_dp S _ fun n _ => hRHS_pair_int m n)]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [MeasureTheory.integral_finsetSum S (fun n _ => hRHS_pair_int m n)]
            refine Finset.sum_congr rfl fun n _ => MeasureTheory.integral_const_mul _ _
      _ = ((2 * Real.pi * T : ℝ) : ℂ) *
            ∫ u : ℝ, ((‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 : ℝ) : ℂ) := by
            congr 1
            exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => (hRHS_box_eq u).symm)
      _ = (((2 * Real.pi * T) *
            ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 : ℝ) : ℂ) := by
            rw [integral_ofReal_dp hRHS_int, Complex.ofReal_mul (2 * Real.pi * T)]
  exact Complex.ofReal_injective (hL1.trans hR1)

/-- Gallagher's integral bound for arbitrary real frequencies. Only pairs
lying in a common window of width `1/T` contribute on the right. -/
theorem tent_gallagher_frequency_bound (S : Finset ℕ) (ξ : ℕ → ℝ)
    (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ τ in (-T)..T, ‖∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))‖ ^ 2 ≤
      (Real.pi ^ 3 / 2) * T *
        ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 := by
  let F : ℝ → ℂ := fun τ => ∑ n ∈ S, c n * Complex.exp (-(Complex.I * (τ : ℂ) * (ξ n : ℂ)))
  have hcontF : Continuous F := by
    dsimp [F]
    refine continuous_finset_sum_dp S _ fun n hn => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
  have hFejer_lb : ∀ τ ∈ Set.Icc (-T) T,
      (2 / Real.pi) ^ 2 ≤ fejerSincSq (τ / (2 * Real.pi * T)) := by
    intro τ hτ
    rw [Set.mem_Icc] at hτ
    by_cases hτ0 : τ = 0
    · subst hτ0
      simp only [zero_div, fejerSincSq, ↓reduceIte]
      have h2pi : 2 ≤ Real.pi := Real.two_le_pi
      have hle : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr h2pi
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le]
    · have hdiv_ne : τ / (2 * Real.pi * T) ≠ 0 :=
        div_ne_zero hτ0 (by positivity)
      have harg_le : |τ / (2 * T)| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hT)]
        have h1 : |τ| ≤ T := abs_le.mpr hτ
        have h2 : |τ| / (2 * T) ≤ 1 / 2 := (div_le_iff₀ (mul_pos two_pos hT)).mpr (by linarith)
        have h3 : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
        exact h2.trans h3
      have hjordan := Real.mul_abs_le_abs_sin harg_le
      have harg_ne : |τ / (2 * T)| ≠ 0 := by
        rw [abs_ne_zero]
        exact div_ne_zero hτ0 (by positivity)
      have hsin_ge : 2 / Real.pi ≤ |Real.sin (τ / (2 * T)) / (τ / (2 * T))| := by
        rw [abs_div, le_div_iff₀ (lt_of_le_of_ne (abs_nonneg _) harg_ne.symm)]
        exact hjordan
      have hpi_eq : Real.pi * (τ / (2 * Real.pi * T)) = τ / (2 * T) := by
        field_simp [Real.pi_ne_zero]
      dsimp [fejerSincSq]
      simp only [hdiv_ne, ↓reduceIte, hpi_eq]
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / Real.pi) hsin_ge 2
      rwa [sq_abs] at hsq
  have hLHS_int :
      Integrable (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2) := by
    let C₀ : ℝ := (∑ n ∈ S, ‖c n‖) ^ 2
    have hF_bd : ∀ τ : ℝ, ‖F τ‖ ^ 2 ≤ C₀ := by
      intro τ
      have h1 : ‖F τ‖ ≤ ∑ n ∈ S, ‖c n‖ := by
        dsimp [F]
        refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        have harg : -(Complex.I * (τ : ℂ) * (ξ n : ℂ)) =
            ((-(τ * ξ n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hdom : Integrable (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * C₀) :=
      (integrable_fejerSincSq_div T hT).mul_const C₀
    have hmeas : AEStronglyMeasurable
        (fun τ : ℝ => fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2) volume :=
      ((integrable_fejerSincSq_div T hT).aestronglyMeasurable.mul
        ((continuous_norm.comp hcontF).pow 2).aestronglyMeasurable)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (fejerSincSq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hF_bd τ) (fejerSincSq_nonneg _)
  have hint_Ioc :
      ∫ τ in (-T)..T, ‖F τ‖ ^ 2 = ∫ τ in Set.Ioc (-T) T, ‖F τ‖ ^ 2 :=
    intervalIntegral.integral_of_le (by linarith)
  have hIoc_le :
      ∫ τ in Set.Ioc (-T) T, ‖F τ‖ ^ 2 ≤
        (Real.pi / 2) ^ 2 * ∫ τ in Set.Ioc (-T) T, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (((continuous_norm.comp hcontF).pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hLHS_int.integrableOn.const_mul _) measurableSet_Ioc fun τ hτ => ?_
    have hτ_icc : τ ∈ Set.Icc (-T) T := Set.Ioc_subset_Icc_self hτ
    have hlb := hFejer_lb τ hτ_icc
    have h1 : 1 ≤ (Real.pi / 2) ^ 2 * fejerSincSq (τ / (2 * Real.pi * T)) := by
      have hpi2 : (0 : ℝ) < (Real.pi / 2) ^ 2 := by positivity
      calc
        (1 : ℝ) = (Real.pi / 2) ^ 2 * (2 / Real.pi) ^ 2 := by field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) ^ 2 * fejerSincSq (τ / (2 * Real.pi * T)) :=
            mul_le_mul_of_nonneg_left hlb hpi2.le
    calc
      ‖F τ‖ ^ 2 = 1 * ‖F τ‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.pi / 2) ^ 2 * fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (Real.pi / 2) ^ 2 * (fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2) := mul_assoc _ _ _
  have hset_le_univ :
      ∫ τ in Set.Ioc (-T) T, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 ≤
        ∫ τ : ℝ, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 :=
    MeasureTheory.setIntegral_le_integral hLHS_int
      (Filter.Eventually.of_forall fun _ => mul_nonneg (fejerSincSq_nonneg _) (sq_nonneg _))
  calc
    ∫ τ in (-T)..T, ‖F τ‖ ^ 2
        = ∫ τ in Set.Ioc (-T) T, ‖F τ‖ ^ 2 := hint_Ioc
    _ ≤ (Real.pi / 2) ^ 2 *
          ∫ τ in Set.Ioc (-T) T, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 := hIoc_le
    _ ≤ (Real.pi / 2) ^ 2 * ∫ τ : ℝ, fejerSincSq (τ / (2 * Real.pi * T)) * ‖F τ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hset_le_univ (by positivity)
    _ = (Real.pi / 2) ^ 2 * ((2 * Real.pi * T) *
          ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2) := by
        rw [tent_integral_identity_frequencies S ξ c hT]
    _ = (Real.pi ^ 3 / 2) * T *
          ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * ξ n| ≤ 1 / 2), c n‖ ^ 2 := by
        ring

/-- **Gallagher's Integral Mean-Value Bound for Dirichlet Polynomials**:
for any finite set `S ⊆ [1, ∞)`, complex coefficients `c`, and `T > 0`,
`∫ t in (-T)..T, ‖∑ n ∈ S, c n * n^(-I * t)‖^2 ≤ (π^3 / 2) * T * ∫ u : ℝ, ‖∑_{n ∈ S, |u - T log n| ≤ 1/2} c n‖^2`. -/
theorem tent_gallagher_integral_bound (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ τ in (-T)..T, ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(Complex.I * (τ : ℂ)))‖ ^ 2 ≤
      (Real.pi ^ 3 / 2) * T *
        ∫ u : ℝ, ‖∑ n ∈ S.filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2), c n‖ ^ 2 := by
  have hcpow : ∀ (n : ℕ) (τ : ℝ), 1 ≤ n →
      (n : ℂ) ^ (-(Complex.I * (τ : ℂ))) =
        Complex.exp (-(Complex.I * (τ : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
    intro n τ hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
    congr 1; ring
  apply le_trans _ (tent_gallagher_frequency_bound S (fun n => Real.log n) c hT)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro τ _
  have hsum := Finset.sum_congr (s₁:=S) (s₂:=S) rfl
    (fun n hn => congrArg (fun z => c n*z) (hcpow n τ (hS n hn)))
  exact congrArg (fun z : ℂ => ‖z‖^2) hsum

private theorem real_exp_sub_one_le_two_mul_dp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ - 1 ≤ 2 * θ := by
  have hz : ‖(θ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1
  have hbd := Complex.norm_exp_sub_one_sub_id_le hz
  have hre : |Real.exp θ - 1 - θ| ≤ θ ^ 2 := by
    have hre1 : |((Complex.exp (θ : ℂ) - 1 - (θ : ℂ)).re)| ≤
        ‖Complex.exp (θ : ℂ) - 1 - (θ : ℂ)‖ := Complex.abs_re_le_norm _
    have hre2 : (Complex.exp (θ : ℂ) - 1 - (θ : ℂ)).re = Real.exp θ - 1 - θ := by
      rw [Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hsq : ‖(θ : ℂ)‖ ^ 2 = θ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hre2] at hre1
    rw [hsq] at hbd
    exact hre1.trans hbd
  have hle : Real.exp θ - 1 - θ ≤ θ ^ 2 := (abs_le.mp hre).2
  have hsq : θ ^ 2 ≤ θ := by nlinarith
  linarith

set_option maxHeartbeats 1800000 in
/-- **Hybrid Large Sieve Inequality on `[1, N]`**:
for any `N, Q : ℕ`, `0 < T`, and `a : ℕ → ℂ`,
`∑ q ∈ Icc 1 Q, (q / φ(q)) ∑^*_{χ mod q} ∫_{-T}^T ‖∑_{n=1}^N a n * χ n * n^{-it}‖^2 dt ≤ π^3 * (N + Q^2 * T) * ∑_{n=1}^N ‖a n‖^2`. -/
theorem hybrid_large_sieve (a : ℕ → ℂ) (N Q : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive),
            ∫ t in (-T)..T,
              ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    nlinarith
  have hS1 : ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  by_cases hT1 : T ≤ 1
  · have hpt : ∀ t : ℝ,
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
          ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
      intro t
      let at_t : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
      have hcls := character_large_sieve_dirichlet_Icc at_t N Q
      have heq_sum :
          ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ Finset.Icc 1 N, at_t n * χ n‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hinner :
            (∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
              ∑ n ∈ Finset.Icc 1 N, at_t n * χ n :=
          Finset.sum_congr rfl fun n _ => by dsimp [at_t]; ring
        rw [hinner]
      have hnorm_at : ∑ n ∈ Finset.Icc 1 N, ‖at_t n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp [at_t]
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hcpow : (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
            Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
          congr 1; push_cast; ring
        rw [norm_mul, hcpow, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq_sum]
      exact hcls.trans_eq (by rw [hnorm_at])
    have hint_chi : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        IntervalIntegrable (fun t : ℝ =>
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2)
          volume (-T) T := by
      intro q χ
      refine Continuous.intervalIntegrable ?_ _ _
      refine (continuous_norm.comp (continuous_finset_sum_dp _ _ fun n hn =>
        continuous_const.mul ?_)).pow 2
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hfn : (fun t : ℝ => (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
          fun t : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
        congr 1; ring
      rw [hfn]
      exact Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
    have hsum_int :
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ∫ t in (-T)..T,
                  ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
          ∫ t in (-T)..T,
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        exact (intervalIntegral.integral_finsetSum fun χ _ => hint_chi q χ).symm
      · intro q _
        exact (intervalIntegrable_finset_sum_dp _ _ fun χ _ => hint_chi q χ).const_mul _
    have hLHS_int :
        IntervalIntegrable (fun t : ℝ =>
          ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2)
          volume (-T) T :=
      intervalIntegrable_finset_sum_dp _ _ fun q _ =>
        (intervalIntegrable_finset_sum_dp _ _ fun χ _ => hint_chi q χ).const_mul _
    have hbd_int :
        ∫ t in (-T)..T,
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
          ∫ _t in (-T)..T, ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) hLHS_int intervalIntegrable_const
        fun t _ => hpt t
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd_int
    have h2pi3 : (2 : ℝ) ≤ Real.pi ^ 3 := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      calc
        (2 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ Real.pi ^ 3 := by gcongr
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsum_int]
    refine hbd_int.trans ?_
    have hcoef : (T - -T) * ((N : ℝ) + (Q : ℝ) ^ 2) ≤ Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
      have hlen : T - -T = 2 * T := by ring
      rw [hlen]
      have h1 : 2 * T * ((N : ℝ) + (Q : ℝ) ^ 2) ≤ 2 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
        nlinarith [mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ N)]
      have h2 : 2 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) ≤ Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h2pi3 (by positivity)
      exact h1.trans h2
    calc
      (T - -T) * (((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
          = ((T - -T) * ((N : ℝ) + (Q : ℝ) ^ 2)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
      _ ≤ (Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef hsum_nn
  · have h1T : 1 ≤ T := le_of_not_ge hT1
    have hstep1 :
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ∫ t in (-T)..T,
                  ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
          (Real.pi ^ 3 / 2) * T *
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ∫ u : ℝ,
                    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                      a n * χ n‖ ^ 2 := by
      have h1 : ∀ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
              ∫ t in (-T)..T,
                ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
              ((Real.pi ^ 3 / 2) * T *
                ∫ u : ℝ,
                  ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                    a n * χ n‖ ^ 2) := by
        intro q _
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
        exact tent_gallagher_integral_bound (Finset.Icc 1 N) hS1 (fun n => a n * χ n) hT
      refine (Finset.sum_le_sum h1).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]
      ring_nf
    have hint_u : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        Integrable (fun u : ℝ =>
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2), a n * χ n‖ ^ 2) := by
      intro q χ
      have heqC : ∀ u : ℝ,
          ((‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
            a n * χ n‖ ^ 2 : ℝ) : ℂ) =
            ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (a m * χ m * (starRingEnd ℂ) (a n * χ n)) *
                ((boxHalfDP (u - T * Real.log (m : ℝ)) * boxHalfDP (u - T * Real.log (n : ℝ)) : ℝ) : ℂ) := by
        intro u
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        have hfil :
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2), a n * χ n) =
              ∑ n ∈ Finset.Icc 1 N, ((boxHalfDP (u - T * Real.log (n : ℝ)) : ℝ) : ℂ) * (a n * χ n) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp [boxHalfDP]
          split_ifs <;> simp
        rw [hfil, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have hsum_int :
          Integrable (fun u : ℝ => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (a m * χ m * (starRingEnd ℂ) (a n * χ n)) *
              ((boxHalfDP (u - T * Real.log (m : ℝ)) * boxHalfDP (u - T * Real.log (n : ℝ)) : ℝ) : ℂ)) :=
        integrable_finset_sum_dp _ _ fun m _ =>
          integrable_finset_sum_dp _ _ fun n _ =>
            (Complex.ofRealCLM.integrable_comp (integrable_boxHalfDP_prod _ _)).const_mul _
      have hre := Complex.reCLM.integrable_comp hsum_int
      have hre' : (fun u : ℝ => Complex.reCLM (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (a m * χ m * (starRingEnd ℂ) (a n * χ n)) *
              ((boxHalfDP (u - T * Real.log (m : ℝ)) * boxHalfDP (u - T * Real.log (n : ℝ)) : ℝ) : ℂ))) =
          fun u : ℝ =>
            ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2), a n * χ n‖ ^ 2 := by
        funext u
        change (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * χ m * (starRingEnd ℂ) (a n * χ n)) *
            ((boxHalfDP (u - T * Real.log (m : ℝ)) * boxHalfDP (u - T * Real.log (n : ℝ)) : ℝ) : ℂ)).re = _
        rw [← heqC u, Complex.ofReal_re]
      rwa [hre'] at hre
    have hsum_swap :
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ∫ u : ℝ,
                  ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                    a n * χ n‖ ^ 2 =
          ∫ u : ℝ,
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                    a n * χ n‖ ^ 2 := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [MeasureTheory.integral_const_mul]
        congr 1
        exact (MeasureTheory.integral_finsetSum _ fun χ _ => hint_u q χ).symm
      · intro q _
        exact (integrable_finset_sum_dp _ _ fun χ _ => hint_u q χ).const_mul _
    have hpt_u : ∀ u : ℝ,
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                  a n * χ n‖ ^ 2 ≤
          ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ)) := by
      intro u
      let x_u : ℝ := Real.exp ((u - 1 / 2) / T)
      have hx_pos : 0 < x_u := Real.exp_pos _
      let M_u : ℕ := Nat.ceil x_u - 1
      let K_u : ℕ := Nat.floor (2 * (N : ℝ) / T) + 1
      have hM_succ : M_u + 1 = Nat.ceil x_u :=
        Nat.sub_add_cancel (Nat.ceil_pos.mpr hx_pos)
      let au : ℕ → ℂ := fun n =>
        if n ∈ Finset.Icc 1 N ∧ |u - T * Real.log (n : ℝ)| ≤ 1 / 2 then a n else 0
      by_cases hne :
          ((Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2)).Nonempty
      · obtain ⟨n₀, hn₀⟩ := hne
        rw [Finset.mem_filter, Finset.mem_Icc] at hn₀
        have hx_le_n₀ : x_u ≤ (n₀ : ℝ) := by
          have h1 : (u - 1 / 2) / T ≤ Real.log (n₀ : ℝ) :=
            (div_le_iff₀ hT).mpr (by linarith [(abs_le.mp hn₀.2).2])
          simpa only [x_u, Real.exp_log (by exact_mod_cast hn₀.1.1 : (0 : ℝ) < n₀)] using
            Real.exp_le_exp.mpr h1
        have hx_le_N : x_u ≤ (N : ℝ) :=
          hx_le_n₀.trans (by exact_mod_cast hn₀.1.2)
        have hsub :
            (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2) ⊆
              Finset.Ioc M_u (M_u + K_u) := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
          have hlo : x_u ≤ (n : ℝ) := by
            have h1 : (u - 1 / 2) / T ≤ Real.log (n : ℝ) :=
              (div_le_iff₀ hT).mpr (by linarith [(abs_le.mp hn.2).2])
            simpa only [x_u, Real.exp_log hn_pos] using Real.exp_le_exp.mpr h1
          have hceil_le : Nat.ceil x_u ≤ n := Nat.ceil_le.mpr hlo
          have hM_lt : M_u < n := by omega
          have hhi : (n : ℝ) ≤ x_u * Real.exp (1 / T) := by
            have h1 : Real.log (n : ℝ) ≤ (u + 1 / 2) / T :=
              (le_div_iff₀ hT).mpr (by linarith [(abs_le.mp hn.2).1])
            calc
              (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
              _ ≤ Real.exp ((u + 1 / 2) / T) := Real.exp_le_exp.mpr h1
              _ = Real.exp ((u - 1 / 2) / T + 1 / T) := by congr 1; ring
              _ = x_u * Real.exp (1 / T) := Real.exp_add _ _
          have hexp_bd : Real.exp (1 / T) - 1 ≤ 2 / T := by
            have h0 : 0 ≤ 1 / T := by positivity
            have h1 : 1 / T ≤ 1 := (div_le_one hT).mpr h1T
            simpa only [div_eq_mul_inv, one_mul] using real_exp_sub_one_le_two_mul_dp h0 h1
          have hn_lt_real : (n : ℝ) < ((M_u + K_u + 1 : ℕ) : ℝ) := by
            have hx_ceil : x_u ≤ ((M_u + 1 : ℕ) : ℝ) := by
              rw [hM_succ]; exact Nat.le_ceil x_u
            have hfl : 2 * (N : ℝ) / T < (K_u : ℝ) := by
              dsimp [K_u]; push_cast; exact Nat.lt_floor_add_one _
            calc
              (n : ℝ) ≤ x_u + x_u * (Real.exp (1 / T) - 1) := by linarith
              _ ≤ x_u + (N : ℝ) * (2 / T) := by
                  refine add_le_add_right ?_ _
                  have hnn : 0 ≤ Real.exp (1 / T) - 1 := by
                    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / T)]
                  exact mul_le_mul hx_le_N hexp_bd hnn (by positivity)
              _ < ((M_u + 1 : ℕ) : ℝ) + (K_u : ℝ) := by
                  have h2N : (N : ℝ) * (2 / T) = 2 * (N : ℝ) / T := by ring
                  rw [h2N]; linarith
              _ = ((M_u + K_u + 1 : ℕ) : ℝ) := by push_cast; ring
          have hn_lt : n < M_u + K_u + 1 := by exact_mod_cast hn_lt_real
          exact Finset.mem_Ioc.mpr ⟨hM_lt, by omega⟩
        have hcls := character_large_sieve_dirichlet au M_u K_u Q
        have heq_sum :
            ∑ q ∈ Finset.Icc 1 Q,
                ((q : ℝ) / (Nat.totient q : ℝ)) *
                  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                      (fun χ => χ.IsPrimitive),
                    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                      a n * χ n‖ ^ 2 =
              ∑ q ∈ Finset.Icc 1 Q,
                ((q : ℝ) / (Nat.totient q : ℝ)) *
                  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                      (fun χ => χ.IsPrimitive),
                    ‖∑ n ∈ Finset.Ioc M_u (M_u + K_u), au n * χ n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun χ _ => ?_
          have hinner :
              (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                a n * χ n) =
                ∑ n ∈ Finset.Ioc M_u (M_u + K_u), au n * χ n := by
            rw [← Finset.sum_subset hsub ?_]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hn' := Finset.mem_filter.mp hn
              simp only [au, hn'.1, hn'.2, and_self, ↓reduceIte]
            · intro n _ hnot
              rw [Finset.mem_filter] at hnot
              dsimp [au]
              simp only [hnot, ↓reduceIte, zero_mul]
          rw [hinner]
        have heq_norm :
            ∑ n ∈ Finset.Ioc M_u (M_u + K_u), ‖au n‖ ^ 2 ≤
              ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ)) := by
          have h1 :
              ∑ n ∈ Finset.Ioc M_u (M_u + K_u), ‖au n‖ ^ 2 =
                ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                  ‖a n‖ ^ 2 := by
            rw [← Finset.sum_subset hsub ?_]
            · refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_filter] at hn
              dsimp [au]
              simp only [hn.1, hn.2, and_self, ↓reduceIte]
            · intro n _ hnot
              rw [Finset.mem_filter] at hnot
              dsimp [au]
              simp only [if_neg hnot, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          rw [h1, Finset.sum_filter]
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp [boxHalfDP]
          split_ifs <;> simp
        have hK_le : (K_u : ℝ) ≤ 2 * (N : ℝ) / T + 1 := by
          dsimp [K_u]; push_cast
          linarith [Nat.floor_le (by positivity : 0 ≤ 2 * (N : ℝ) / T)]
        rw [heq_sum]
        calc
          ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ Finset.Ioc M_u (M_u + K_u), au n * χ n‖ ^ 2
              ≤ ((K_u : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M_u (M_u + K_u), ‖au n‖ ^ 2 := hcls
          _ ≤ ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) *
                ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ)) :=
              mul_le_mul (add_le_add_left hK_le _) heq_norm
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
        refine mul_nonneg (sq_nonneg _) ?_
        dsimp [boxHalfDP]; split_ifs <;> norm_num
    have hRHS_u_int :
        Integrable (fun u : ℝ =>
          ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ))) := by
      refine (integrable_finset_sum_dp _ _ fun n _ => ?_).const_mul _
      exact (integrable_boxHalfDP_sub _).const_mul _
    have hLHS_u_int :
        Integrable (fun u : ℝ =>
          ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.IsPrimitive),
                ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                  a n * χ n‖ ^ 2) :=
      integrable_finset_sum_dp _ _ fun q _ =>
        (integrable_finset_sum_dp _ _ fun χ _ => hint_u q χ).const_mul _
    have hint_le :
        ∫ u : ℝ,
            ∑ q ∈ Finset.Icc 1 Q,
              ((q : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.IsPrimitive),
                  ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                    a n * χ n‖ ^ 2 ≤
          ∫ u : ℝ,
            ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) *
              ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ)) :=
      MeasureTheory.integral_mono hLHS_u_int hRHS_u_int hpt_u
    have hRHS_val :
        ∫ u : ℝ,
            ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) *
              ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * boxHalfDP (u - T * Real.log (n : ℝ)) =
          ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [MeasureTheory.integral_const_mul]
        have hbox1 : ∫ u : ℝ, boxHalfDP (u - T * Real.log (n : ℝ)) = 1 := by
          rw [boxHalfDP_eq_indicator, MeasureTheory.integral_indicator measurableSet_Icc,
            MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]
          rw [max_eq_left (by linarith)]
          ring
        rw [hbox1, mul_one]
      · exact fun n _ => (integrable_boxHalfDP_sub _).const_mul _
    rw [hRHS_val] at hint_le
    calc
      ∑ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive),
              ∫ t in (-T)..T,
                ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2
          ≤ (Real.pi ^ 3 / 2) * T *
              ∫ u : ℝ,
                ∑ q ∈ Finset.Icc 1 Q,
                  ((q : ℝ) / (Nat.totient q : ℝ)) *
                    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                        (fun χ => χ.IsPrimitive),
                      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2),
                        a n * χ n‖ ^ 2 := by
            rw [← hsum_swap]
            exact hstep1
      _ ≤ (Real.pi ^ 3 / 2) * T *
            (((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
          have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hcoef : (Real.pi ^ 3 / 2) * T * ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) ≤
              Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
            have hTmul : T * ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) =
                2 * (N : ℝ) + T * (1 + (Q : ℝ) ^ 2) := by
              field_simp [hT.ne'] <;> ring
            have hTle : T * (1 + (Q : ℝ) ^ 2) ≤ 2 * ((Q : ℝ) ^ 2 * T) := by
              nlinarith [mul_le_mul_of_nonneg_left hQ1R hT.le]
            calc
              _ = (Real.pi ^ 3 / 2) * (2 * (N : ℝ) + T * (1 + (Q : ℝ) ^ 2)) := by
                rw [← hTmul]; ring
              _ ≤ (Real.pi ^ 3 / 2) * (2 * (N : ℝ) + 2 * ((Q : ℝ) ^ 2 * T)) := by gcongr
              _ = _ := by ring
          calc
            (Real.pi ^ 3 / 2) * T *
                  (((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
                = ((Real.pi ^ 3 / 2) * T * ((2 * (N : ℝ) / T + 1) + (Q : ℝ) ^ 2)) *
                    ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
            _ ≤ (Real.pi ^ 3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) *
                  ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef hsum_nn

end

-- Translated moment

open MeasureTheory in
set_option maxHeartbeats 800000 in
lemma translated_family_sieve {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (T : ℝ)
    (N : ℕ) (a : ℕ → ℂ) :
    familyMean R (fun _ χ => ∫ t in T..T+b,
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) ≤
      Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  classical
  let v := b / 2
  let c := T + v
  let ph (n : ℕ) (t : ℝ) : ℂ := (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let a' (n : ℕ) := a n * ph n c
  let P (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * ph n t‖ ^ 2
  have hv : 0 < v := half_pos hb
  have hph (n : ℕ) (hn : 0 < n) (u : ℝ) : ph n (u + c) = ph n c * ph n u := by
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only [ph]
    rw [← Complex.cpow_add _ _ hne, Complex.ofReal_add]
    congr 1
    ring
  have hi (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∫ u in (-v)..v, ‖∑ n ∈ Finset.Icc 1 N, a' n * χ n * ph n u‖ ^ 2) =
        ∫ t in T..T+b, P q χ t := by
    calc
      _ = ∫ u in (-v)..v, P q χ (u + c) := by
        apply intervalIntegral.integral_congr
        intro u _
        apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hph n (Finset.mem_Icc.mp hn).1 u]; dsimp only [a']; ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right,
          show -v + c = T by dsimp only [c]; ring,
          show v + c = T + b by dsimp only [c,v]; ring]
  have ha : (∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [a', ph, norm_mul, Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hn).1, Complex.mul_re]
  have h := hybrid_large_sieve a' N ⌊R⌋₊ hv
  change (∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ∫ u in (-v)..v, ‖∑ n ∈ Finset.Icc 1 N, a' n * χ n * ph n u‖ ^ 2) ≤ _ at h
  simp only [hi, ha] at h
  have hsub : Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊ ⊆ Finset.Icc 1 ⌊R⌋₊ := by
    intro q hq
    have hq' := Finset.mem_Ioc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩
  let S := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm (q : ℕ) : 0 ≤ (q : ℝ) / q.totient *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ∫ t in T..T+b, P q χ t :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ =>
      intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hb.le) (fun t => sq_nonneg _))
  have hfloor : (⌊R⌋₊ : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR.le) _
  calc
    _ ≤ (1 / R ^ 2) * (Real.pi ^ 3 * ((N : ℝ) + (⌊R⌋₊ : ℝ) ^ 2 * v) * S) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => hterm q)).trans h) (by positivity)
    _ ≤ (1 / R ^ 2) * (Real.pi ^ 3 * ((N : ℝ) + R ^ 2 * b) * S) := by
      have hvb : v ≤ b := half_le_self hb.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul hfloor hvb hv.le (sq_nonneg _)))
          (by positivity)) hS) (by positivity)
    _ = _ := by dsimp only [S]; field_simp [hR.ne']; ring

section

open Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux
open Real Complex MeasureTheory Set Finset ArithmeticFunction

-- The multinomial expansion and prime weight bounds follow maris205.
private noncomputable def pFreq (S : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ e p
private noncomputable def pCoeff (S : Finset ℕ) (c : ℕ → ℂ) (e : ℕ → ℕ) : ℂ :=
  (Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p

private lemma pFreq_factorization {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ)
    (n : ℕ) (hn : n ∈ S) : (pFreq S e).factorization n = e n := by
  unfold pFreq
  rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  trans ∑ p ∈ S, if p = n then e n else 0
  · apply Finset.sum_congr rfl; intro p h
    rw [Nat.Prime.factorization_pow (hp p h)]
    by_cases hpn : p = n <;> simp [hpn]
  · simp [hn]

private lemma pFreq_inj {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    Set.InjOn (pFreq S) (Finset.piAntidiag S m : Set (ℕ → ℕ)) := by
  intro e1 he1 e2 he2 heq
  funext p
  by_cases h : p ∈ S
  · rw [← pFreq_factorization hp e1 p h, heq, pFreq_factorization hp e2 p h]
  · rw [show e1 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp he1).2 p) h,
      show e2 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp he2).2 p) h]

private lemma pCoeff_sq_sum (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ) :
    ∑ e ∈ Finset.piAntidiag S m, ‖pCoeff S c e‖ ^ 2 ≤
      (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hm : Nat.multinomial S e ≤ m.factorial := by
    unfold Nat.multinomial
    rw [(Finset.mem_piAntidiag.mp he).1]
    exact Nat.div_le_self _ _
  have hm' : (Nat.multinomial S e : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast hm
  have hprod : (∏ p ∈ S, ‖c p‖ ^ e p) ^ 2 = ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [pCoeff, norm_mul, Complex.norm_natCast, norm_prod, norm_pow, mul_pow, hprod]
  rw [sq, mul_assoc]
  gcongr

private noncomputable def hybridTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ℕ →* ℂ where
  toFun n := χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    ring

private lemma eval_twisted_pow {S : Finset ℕ} (c : ℕ → ℂ) (m : ℕ) (Z : ℕ →* ℂ) :
    (∑ p ∈ S, c p * Z p) ^ m =
      ∑ e ∈ Finset.piAntidiag S m, pCoeff S c e * Z (pFreq S e) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro e _
  simp only [pFreq, pCoeff, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, mul_assoc]

private lemma hybrid_coefficients {S : Finset ℕ} {X : ℝ} {N : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ X) (c : ℕ → ℂ) (m : ℕ)
    (hlen : ⌊X ^ m⌋₊ ≤ N) :
    ∃ a : ℕ → ℂ, (∀ Z : ℕ →* ℂ, ∑ n ∈ Finset.Icc 1 N, a n * Z n =
      (∑ p ∈ S, c p * Z p) ^ m) ∧
      ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by
  classical
  let img := (Finset.piAntidiag S m).image (pFreq S)
  let a : ℕ → ℂ := fun n =>
    if h : ∃ e ∈ Finset.piAntidiag S m, pFreq S e = n then pCoeff S c h.choose else 0
  have hinj := pFreq_inj (fun p hp => (hS p hp).1) m
  have ha (e) (he : e ∈ Finset.piAntidiag S m) : a (pFreq S e) = pCoeff S c e := by
    have hx : ∃ e' ∈ Finset.piAntidiag S m, pFreq S e' = pFreq S e := ⟨e, he, rfl⟩
    simp only [a, hx, ↓reduceDIte]
    rw [hinj hx.choose_spec.1 he hx.choose_spec.2]
  have hz (n) (hn : n ∉ img) : a n = 0 := by
    have hx : ¬ ∃ e ∈ Finset.piAntidiag S m, pFreq S e = n := fun ⟨e, he, h⟩ =>
      hn (Finset.mem_image.mpr ⟨e, he, h⟩)
    exact dite_eq_right hx
  have hsub : img ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    have hp : 0 < pFreq S e := by
      unfold pFreq
      exact Finset.prod_pos (fun p hp => pow_pos (hS p hp).1.pos _)
    refine Finset.mem_Icc.mpr ⟨hp, ?_⟩
    have hreal : (pFreq S e : ℝ) ≤ X ^ m := by
      unfold pFreq
      push_cast
      calc ∏ p ∈ S, (p : ℝ) ^ e p ≤ ∏ p ∈ S, X ^ e p :=
            Finset.prod_le_prod₀ (fun p _ => by positivity)
              (fun p hp => pow_le_pow_left₀ (by positivity) (hS p hp).2 _)
        _ = X ^ (∑ p ∈ S, e p) := Finset.prod_pow_eq_pow_sum S e X
        _ = X ^ m := by rw [(Finset.mem_piAntidiag.mp he).1]
    exact ((Nat.le_floor_iff ((Nat.cast_nonneg _).trans hreal)).mpr hreal).trans hlen
  refine ⟨a, fun Z => ?_, ?_⟩
  · rw [eval_twisted_pow c m Z]
    rw [← Finset.sum_subset hsub (fun n _ hn => by rw [hz n hn, zero_mul])]
    rw [Finset.sum_image (fun _ he _ hf hi => hinj he hf hi)]
    exact Finset.sum_congr rfl (fun e he => by rw [ha e he])
  · calc
      ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = ∑ n ∈ img, ‖a n‖ ^ 2 :=
        (Finset.sum_subset hsub (fun n _ hn => by simp [hz n hn])).symm
      _ = ∑ e ∈ Finset.piAntidiag S m, ‖pCoeff S c e‖ ^ 2 := by
        rw [Finset.sum_image (fun _ he _ hf hi => hinj he hf hi)]
        exact Finset.sum_congr rfl (fun e he => by rw [ha e he])
      _ ≤ _ := pCoeff_sq_sum S c m

private lemma hybrid_block_moment {R T b X : ℝ} {N : ℕ}
    (sieve : ∀ a : ℕ → ℂ,
      familyMean R (fun _ χ => ∫ t in T..T+b,
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) ≤
        Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hRb : 0 < R ^ 2 * b) (hN : (N : ℝ) ≤ R ^ 2 * b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ X) (c : ℕ → ℂ) (m : ℕ)
    (hlen : ⌊X ^ m⌋₊ ≤ N) :
    familyMean R (fun _ χ => ∫ t in T..T+b,
      ‖∑ p ∈ S, c p * hybridTwist χ t p‖ ^ (2 * m))
      ≤ (2 * Real.pi ^ 3 * b) * ((m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m) := by
  obtain ⟨a, hpol, hcoeff⟩ := hybrid_coefficients hS c m hlen
  have he (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
      ‖∑ p ∈ S, c p * hybridTwist χ t p‖ ^ (2 * m) := by
    have h := hpol (hybridTwist χ t)
    have hh : ∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        (∑ p ∈ S, c p * hybridTwist χ t p) ^ m := by
      simpa only [mul_assoc, hybridTwist, MonoidHom.coe_mk, OneHom.coe_mk] using h
    rw [hh, norm_pow, ← pow_mul, Nat.mul_comm m 2]
  have hh := sieve a
  simp_rw [he] at hh
  have hR₂ : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg _) (fun h => by rw [← h, zero_mul] at hRb; exact hRb.false)
  have hb : 0 < b := pos_of_mul_pos_right hRb hR₂.le
  have hfrac : (N : ℝ) / R ^ 2 ≤ b := (div_le_iff₀ hR₂).mpr (by simpa only [mul_comm b] using hN)
  exact hh.trans (mul_le_mul
    (calc Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) ≤ Real.pi ^ 3 * (2 * b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring)
    hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end


section

open Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux
open Real Complex MeasureTheory Set Finset ArithmeticFunction

lemma window_gw_primes {Cgw : ℝ} (hCgw : 0 < Cgw)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    {D0 η h t : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hh : 1 ≤ h)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq3 : 3 ≤ q)
    (hχ_prim : χ.IsPrimitive) (hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D0) :
    Yval q χ η t ≤ D0 * H (η * h) / h +
      (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re +
      64 * Real.log (1 / η) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * H (η * h) := by
  have hh0 : 0 < h := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  have hraw := hgw q χ η h t hq3 hχ_prim hη hη1 hh0
  dsimp only at hraw
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h ≤
      D0 * H (η * h) / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDt_le hH) hh0.le
  -- Bound Cgw error
  have hCgw_term : Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) ≤
      2 * Cgw + 2 * Cgw * H (η * h) := by
    have h1 : H (η * h) / h ≤ H (η * h) := div_le_self hH hh
    have h2 : (1 + H (η * h)) / h ^ 2 ≤ 1 + H (η * h) := div_le_self (by linarith) (by nlinarith)
    nlinarith
  -- Split the sum over Icc 2 ⌊exp h⌋₊ into primes and non-primes
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hP_eq : S.filter Nat.Prime = primeIoc 0 h := by
    ext n; simp only [S, primeIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  let f : ℕ → ℂ := fun n =>
    (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
      ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))
  have hsplit : ∑ n ∈ S, f n = ∑ n ∈ S.filter Nat.Prime, f n + ∑ n ∈ S.filter (fun n => ¬ n.Prime), f n :=
    (Finset.sum_filter_add_sum_filter_not S Nat.Prime f).symm
  have hprime_eq : ∑ n ∈ S.filter Nat.Prime, f n =
      ∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q) := by
    rw [hP_eq]
    apply Finset.sum_congr rfl; intro p hp
    have hmem := mem_primeIoc.mp hp
    have hl0 : 0 < Real.log (p : ℝ) := hmem.2.1
    have hle : Real.log (p : ℝ) ≤ h := hmem.2.2
    have habs : |Real.log (p : ℝ)| = Real.log (p : ℝ) := abs_of_pos hl0
    dsimp only [f]
    rw [habs, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot), vonMangoldt_apply_prime hmem.1]
    have hcoef : (Real.log (p : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - Real.log (p : ℝ)) * u) / (Real.cosh (h * u) - 1)) *
        Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
      unfold gwWeight; field_simp [hl0.ne']
    rw [hcoef]; ring
  have hnonprime_le : (-(∑ n ∈ S.filter (fun n => ¬ n.Prime), f n)).re ≤
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), gwTerm η h n := by
    rw [Complex.neg_re, Complex.re_sum]
    calc -(∑ n ∈ S.filter (fun n => ¬ n.Prime), (f n).re)
        ≤ |∑ n ∈ S.filter (fun n => ¬ n.Prime), (f n).re| := neg_le_abs _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), |(f n).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), gwTerm η h n := by
          apply Finset.sum_le_sum; intro n hn
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hnI.1
          have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
          have hle : Real.log (n : ℝ) ≤ h :=
            (Real.log_le_iff_le_exp (by linarith)).mpr ((Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (Real.exp_pos _).le))
          have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) := abs_of_pos hl0
          apply (Complex.abs_re_le_norm (f n)).trans
          dsimp only [f]
          rw [norm_mul, norm_mul, habs, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot)]
          have hphase : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)), ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by linarith)]
            have : ((Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hterm_nn : 0 ≤ gwTerm η h n := by
            unfold gwTerm
            exact div_nonneg (mul_nonneg (gwWeight_nonneg hl0.le hle hη) vonMangoldt_nonneg) (by positivity)
          rw [hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          change |gwTerm η h n| * ‖χ (n : ZMod q)‖ ≤ gwTerm η h n
          rw [abs_of_nonneg hterm_nn]
          exact mul_le_of_le_one_right hterm_nn hχ1
  have hpow2 := powers_ge2_cost hη hη1 hh
  have hre_split : (-(∑ n ∈ S, f n)).re =
      (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re +
      (-(∑ n ∈ S.filter (fun n => ¬ n.Prime), f n)).re := by
    rw [hsplit, hprime_eq, neg_add, Complex.add_re]
  have hraw' : Yval q χ η t ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h +
      (-(∑ n ∈ S, f n)).re + Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) := by
    unfold Yval H
    have hneg : -(∑ n ∈ S, f n).re = (-(∑ n ∈ S, f n)).re := by simp
    linarith [hraw]
  rw [hre_split] at hraw'
  linarith [hDt_term, hCgw_term, hnonprime_le, hpow2]

private lemma conductor_on_window {q R B b t : ℝ}
    (hq : 0 < q) (hqR : q ≤ R) (hB : 1 ≤ B) (hb : 0 < b) (ht : |t| ≤ 2 * B) :
    Real.log (q * (2 + |t|)) ≤ Real.log (R * b) + Real.log (B / b) + Real.log 4 := by
  have hR : 0 < R := hq.trans_le hqR
  have hB0 : 0 < B := by linarith
  calc
    Real.log (q * (2 + |t|)) ≤ Real.log (R * (4 * B)) :=
      Real.log_le_log (by positivity) (mul_le_mul hqR (by linarith) (by positivity) hR.le)
    _ = _ := by
      rw [Real.log_mul hR.ne' (by positivity), Real.log_mul (by norm_num) hB0.ne',
        Real.log_mul hR.ne' hb.ne', Real.log_div hB0.ne' hb.ne']
      ring

private lemma stop_shift {D U h W J : ℝ} {H₁ : ℝ}
    (hD : 0 < D) (hW : 0 < W) (hJ : 0 < J) (hU : 0 ≤ U)
    (hh : h = J * (D / W)) (hH : H₁ ≤ J - 2) (hWD : W ≤ 4 * D) :
    (D + U) * H₁ / h - 4 * U ≤ W - 2 * W / J := by
  subst h
  have he : (D + U) * H₁ / (J * (D / W)) =
      W * H₁ / J + U * (W / D * (H₁ / J)) := by
    field_simp [hD.ne', hW.ne', hJ.ne'] <;> ring
  have hcore : W * H₁ / J ≤ W * (J - 2) / J :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH hW.le) hJ.le
  have hcorrect : W * (J - 2) / J = W - 2 * W / J := by
    field_simp [hJ.ne'] <;> ring
  have hscale : W / D * (H₁ / J) ≤ 4 := calc
    _ ≤ W / D * 1 := mul_le_mul_of_nonneg_left ((div_le_one hJ).mpr (by linarith)) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact (div_le_iff₀ hD).mpr hWD
  have hoff := mul_le_mul_of_nonneg_left hscale hU
  rw [he]
  rw [hcorrect] at hcore
  linarith

private lemma floor_shell_cost {θ ρ W s A : ℝ}
    (hW : 0 < W) (hs : 0 < s) (hρ : 0 ≤ ρ) (hθρ : θ * ρ = 2)
    (hA : 0 ≤ A) (hsmall : A ≤ Real.exp (-(ρ * s)))
    (hstop : ρ * s ≤ Real.log W) :
    Real.exp (2 * W) * A ^ ⌊θ * W / s⌋₊ ≤ W := by
  let m := ⌊θ * W / s⌋₊
  have hm : θ * W / s - 1 ≤ (m : ℝ) := (Nat.sub_one_lt_floor _).le
  have hp := mul_le_mul_of_nonneg_right hm (mul_nonneg hρ hs.le)
  have he : θ * W / s * (ρ * s) = 2 * W := by
    calc
      _ = (θ * ρ) * W := by field_simp [hs.ne'] <;> ring
      _ = _ := by rw [hθρ]
  rw [sub_mul, he, one_mul] at hp
  change Real.exp (2 * W) * A ^ m ≤ W
  calc
    _ ≤ Real.exp (2 * W) * (Real.exp (-(ρ * s))) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hsmall m) (Real.exp_nonneg _)
    _ = Real.exp (2 * W + (m : ℝ) * (-(ρ * s))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (Real.log W) := by apply Real.exp_le_exp.mpr; linarith
    _ = W := Real.exp_log hW

noncomputable def windowCut (W : ℝ) (J j : ℕ) : ℝ :=
  W / (4 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)

noncomputable def windowBlock {q : ℕ} (χ : DirichletCharacter ℂ q)
    (η h w t : ℝ) (j : ℕ) : ℂ :=
  ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
    ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)

noncomputable def windowCoef (η h : ℝ) (p : ℕ) : ℂ :=
  ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ)

noncomputable def windowSigma (η h w : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖windowCoef η h p‖ ^ 2

private lemma window_coef_norm {η h : ℝ} {p : ℕ} (hη : 0 < η) (hp : p.Prime)
    (hph : Real.log (p : ℝ) ≤ h) :
    ‖windowCoef η h p‖ = gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [windowCoef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (gwWeight_nonneg hlog hph hη) (Real.sqrt_nonneg _))]

lemma window_variance_zero {η w : ℝ} {J : ℕ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hw : 1 / 4 ≤ w) (hJ : 4 ≤ J)
    (hH : H (η * ((J : ℝ) * w)) ≤ (J : ℝ)) :
    windowSigma η ((J : ℝ) * w) w 0 ≤ 128 * Real.log (1 / η) + 5000 := by
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hpos : 0 ≤ w := by linarith
  have hh : w ≤ (J : ℝ) * w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpos
  unfold windowSigma
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
  apply le_trans _ (block0_var_untilt hη hη4 hw hJ hH)
  apply Finset.sum_le_sum
  intro p hp
  rw [window_coef_norm hη (mem_primeIoc.mp hp).1 ((mem_primeIoc.mp hp).2.2.trans hh)]

lemma window_variance_pos {η w : ℝ} {J j : ℕ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hw : 1 / 4 ≤ w) (hJ : 4 ≤ J) (hj : 1 ≤ j) (hjJ : j < J)
    (hH : H (η * ((J : ℝ) * w)) ≤ (J : ℝ)) :
    windowSigma η ((J : ℝ) * w) w j ≤ 25000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) := by
  refine (block_var_j hη hη4 hw hJ hj hjJ hH (windowCoef η ((J : ℝ) * w)) ?_).1
  intro p hp
  obtain ⟨hp', hlow, hhigh⟩ := mem_primeIoc.mp hp
  have hw0 : 0 < w := by linarith
  have hle : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ
  have hph := hhigh.trans (mul_le_mul_of_nonneg_right hle hw0.le)
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hweight := gwWeight_bound (mul_pos hJ0 hw0) hlog hph hη (by linarith : η ≤ 2)
  have hexp : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le hlog.le))
  rw [window_coef_norm hη hp' hph]
  exact div_le_div_of_nonneg_right (by linarith only [hweight, hexp]) (Real.sqrt_nonneg _)

lemma window_block_eq_poly {q : ℕ} (χ : DirichletCharacter ℂ q) (η h w t : ℝ) (j : ℕ) :
    windowBlock χ η h w t j =
      ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), windowCoef η h p * hybridTwist χ t p := by
  apply Finset.sum_congr rfl
  intro p _
  change _ = _ * (χ (p : ZMod q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))))
  rw [show -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) by ring]
  dsimp [windowCoef]
  ring


private lemma window_ratio_large {W σ2 ρ : ℝ} {m J j : ℕ} (hW_pos : 0 < W)
    (hσ : 0 ≤ σ2) (hρ : 1 ≤ ρ) (hjJ : j < J)
    (hm_le_2W : (m : ℝ) ≤ 2 * W / ((j + 1 : ℕ) : ℝ))
    (hσ2_le : σ2 ≤ 25000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)))
    (hSWA_W : Real.log 800000 + (7 * (Real.log 7 + 1) + 1) ≤ Real.log W - ρ * (J : ℝ)) :
    (m : ℝ) * σ2 / (windowCut W J j) ^ 2 ≤ Real.exp (-(ρ * ((j + 1 : ℕ) : ℝ))) := by
  let cut := windowCut W J
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let u : ℝ := ((J - j : ℕ) : ℝ)
  have hu1 : 1 ≤ u := by dsimp only [u]; exact_mod_cast (show 1 ≤ J - j by omega)
  have hu_eq : u = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ.le
  have hJ_le_prod : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * u := by
    have hnat : J ≤ (j + 1) * (J - j) := by
      have : (j + 1) * (J - j) = J + j * (J - j - 1) := by
        zify [hjJ.le, show 1 ≤ J - j by omega]; ring
      omega
    dsimp only [u]; exact_mod_cast hnat
  have hratio_le_poly : (m : ℝ) * σ2 / (cut j) ^ 2 ≤ 800000 * u ^ 7 / (W : ℝ) := by
    have h1 : (m : ℝ) * σ2 / (cut j) ^ 2 ≤
        (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
          ((W : ℝ) / (4 * (J : ℝ) * u ^ 2)) ^ 2 := by
      dsimp only [cut, windowCut, u]; gcongr
    have h2 : (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
        ((W : ℝ) / (4 * (J : ℝ) * u ^ 2)) ^ 2 =
        800000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := by
      field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity, show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      ring
    have h3 : (J : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u := (div_le_iff₀ (by positivity)).mpr (by linarith only [hJ_le_prod])
    calc (m : ℝ) * σ2 / (cut j) ^ 2
        ≤ 800000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := h1.trans_eq h2
      _ ≤ 800000 * u * u ^ 6 / (W : ℝ) := by gcongr
      _ = 800000 * u ^ 7 / (W : ℝ) := by ring
  refine hratio_le_poly.trans ?_
  have hpos : 0 < 800000 * u ^ 7 / W := by positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have helem := elem_k_sub_seven_log (k := 1) zero_lt_one hu1
  norm_num only [div_one, one_mul, Nat.cast_ofNat] at helem ⊢
  have hdiff := mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hu1)
  have hj_eq : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - u + 1 := by push_cast; linarith only [hu_eq]
  rw [hj_eq]
  linarith only [helem, hSWA_W, hdiff]

private lemma window_ratio_zero {W σ2 : ℝ} {m J : ℕ} (hW : 0 < W) (hJ : 0 < J)
    (hσ : 0 ≤ σ2) (hσ' : σ2 ≤ 3 * Real.sqrt W) (hm : (m : ℝ) ≤ 2 * W)
    (hsmall : 96 * (J : ℝ) ^ 6 / Real.sqrt W ≤ Real.exp (-2)) :
    (m : ℝ) * σ2 / (windowCut W J 0) ^ 2 ≤ Real.exp (-2) := by
  have hcut : windowCut W J 0 = W / (4 * (J : ℝ) ^ 3) := by
    dsimp [windowCut]
    simp [pow_succ] <;> ring
  rw [hcut]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul hm hσ' hσ (by positivity)) (sq_nonneg _)) ?_
  have he : 2 * W * (3 * Real.sqrt W) / (W / (4 * (J : ℝ) ^ 3)) ^ 2 =
      96 * (J : ℝ) ^ 6 / Real.sqrt W := by
    have hsq := Real.mul_self_sqrt hW.le
    field_simp [hW.ne', (Real.sqrt_pos.mpr hW).ne']
    <;> nlinarith only [hsq]
  exact he.le.trans hsmall


noncomputable def windowDegree (θ W : ℝ) (j : ℕ) : ℕ := ⌊θ * W / ((j + 1 : ℕ) : ℝ)⌋₊

private lemma window_degree_length {D W θ : ℝ} {j : ℕ}
    (hD : 0 < D) (hW : 0 < W) (hθ : 0 ≤ θ) :
    (Real.exp (((j + 1 : ℕ) : ℝ) * (D / W))) ^ (windowDegree θ W j) ≤ Real.exp (θ * D) := by
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hf : (windowDegree θ W j : ℝ) ≤ θ * W / ((j + 1 : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  calc (windowDegree θ W j : ℝ) * (((j + 1 : ℕ) : ℝ) * (D / W))
      ≤ (θ * W / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (D / W)) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by field_simp [hj.ne', hW.ne'] <;> ring

private lemma window_shell_scalar {η D W θ ρ : ℝ} {J j : ℕ}
    (hD : 0 < D) (hW : 0 < W) (hWD : W ≤ 4 * D) (hθ : 0 < θ) (hθ2 : θ ≤ 2)
    (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (hθρ : θ * ρ = 2)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hJ : 4 ≤ J) (hjJ : j < J)
    (hH : H (η * ((J : ℝ) * (D / W))) ≤ (J : ℝ))
    (hσ0 : 128 * Real.log (1 / η) + 5000 ≤ 3 * Real.sqrt W)
    (hsmall : 96 * (J : ℝ) ^ 6 / Real.sqrt W ≤ Real.exp (-2))
    (hSWA : Real.log 800000 + (7 * (Real.log 7 + 1) + 1) ≤ Real.log W - ρ * (J : ℝ)) :
    let m := windowDegree θ W j
    let v := windowSigma η ((J : ℝ) * (D / W)) (D / W) j
    Real.exp (2 * W) * (((m : ℝ) * v / (windowCut W J j) ^ 2) ^ m) ≤ W := by
  let m := windowDegree θ W j
  let w := D / W
  let h := (J : ℝ) * w
  let v := windowSigma η h w j
  have hJ0 : 0 < J := by omega
  have hw : 1 / 4 ≤ w := (le_div_iff₀ hW).mpr (by linarith)
  have hj0 : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : (m : ℝ) ≤ 2 * W / ((j+1 : ℕ) : ℝ) :=
    (Nat.floor_le (show 0 ≤ θ * W / ((j+1 : ℕ) : ℝ) by positivity)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ2 hW.le) hj0.le)
  have hr : (m : ℝ) * v / (windowCut W J j) ^ 2 ≤ Real.exp (-(ρ * ((j+1 : ℕ) : ℝ))) := by
    by_cases hz : j = 0
    · subst j
      have hm0 : (m : ℝ) ≤ 2 * W := by simpa using hm
      have hv0 : v ≤ 3 * Real.sqrt W :=
        (window_variance_zero hη hη4 hw hJ hH).trans hσ0
      refine (window_ratio_zero hW hJ0 hv hv0 hm0 hsmall).trans ?_
      apply Real.exp_le_exp.mpr
      simpa using neg_le_neg hρ2
    · exact window_ratio_large hW hv hρ hjJ hm
        (window_variance_pos hη hη4 hw hJ (Nat.one_le_iff_ne_zero.mpr hz) hjJ hH) hSWA
  have hconst : 0 ≤ Real.log 800000 + (7 * (Real.log 7 + 1) + 1) := by
    have hx := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 800000)
    have hy := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7)
    linarith
  have hjle : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ
  have hlast : ρ * ((j + 1 : ℕ) : ℝ) ≤ Real.log W :=
    (mul_le_mul_of_nonneg_left hjle (by linarith)).trans (by linarith)
  exact floor_shell_cost hW hj0 (by linarith) hθρ
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) (sq_nonneg _)) hr hlast


def WindowPrimeEnvelope (C : ℝ) : Prop :=
  ∀ {D η h t : ℝ}, 0 < η → η ≤ 1 / 4 → 1 ≤ h →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive →
    Real.log ((q : ℝ) * (2 + |t|)) ≤ D →
    Yval q χ η t ≤ D * H (η * h) / h +
      (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re +
      64 * Real.log (1 / η) + (200 + 2 * C) + (250 + 2 * C) * H (η * h)

lemma window_prime_envelope (hGRH : DirichletGRH) : ∃ C : ℝ, 0 < C ∧ WindowPrimeEnvelope C := by
  obtain ⟨C, hC, hgw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  refine ⟨C, hC, ?_⟩
  intro D η h t hη hη4 hh q hq0 χ hq hχ hD
  exact window_gw_primes hC hgw hη hη4 hh χ hq hχ hD

lemma window_deterministic_cap {Cgw c : ℝ} (hCgw : 0 < Cgw) (hc : 0 < c)
    (hgw : WindowPrimeEnvelope Cgw) :
    ∀ᶠ D : ℝ in Filter.atTop, ∀ (η U t : ℝ), c / D ≤ η → η ≤ 1 / 4 → 0 ≤ U →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive →
        Real.log ((q : ℝ) * (2 + |t|)) ≤ D + U → Yval q χ η t - 4 * U ≤ 4 * D := by
  have ht2 : Filter.Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hlog.comp Real.tendsto_sqrt_atTop
    have hsc := hcomp.const_mul 2
    rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
    rw [Real.log_sqrt hD.le]; ring
  have ht3 : Filter.Tendsto (fun D : ℝ => (Real.log (1 + 1 / c) + 2) / Real.log D) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have ht4 : Filter.Tendsto (fun D : ℝ => (64 * Real.log (D / c) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * (Real.log D + Real.log (1 + 1 / c) + 1)) / D)
      Filter.atTop (nhds 0) := by
    have hld : Filter.Tendsto (fun D : ℝ => Real.log D / D) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hconst : ∀ A : ℝ, Filter.Tendsto (fun D : ℝ => A / D) Filter.atTop (nhds 0) :=
      fun A => tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hcomb := (((hld.const_mul (64 + 250 + 2 * Cgw)).add
      (hconst (64 * (-Real.log c) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * (Real.log (1 + 1 / c) + 1)))))
    rw [mul_zero, add_zero] at hcomb
    refine Filter.Tendsto.congr' ?_ hcomb
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    rw [Real.log_div hD.ne' hc.ne']
    ring
  have ht5 : Filter.Tendsto (fun D : ℝ => (8 + 36 * (Real.log D + Real.log (1 + 1 / c) + 1)) / Real.sqrt D)
      Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun D : ℝ => (1 : ℝ) / Real.sqrt D) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have hcomb := (ht2.const_mul 36).add (hs.const_mul (8 + 36 * (Real.log (1 + 1 / c) + 1)))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine Filter.Tendsto.congr' ?_ hcomb
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D _
    ring
  filter_upwards [ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    ht5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop (Real.exp 10)] with D h3 h4 h5 hD10
  intro η U t hηc hη4 hU q _ χ hq hχ hDt
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 10) hD10
  have hlogD_ge10 : 10 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos 10) hD10; rwa [Real.log_exp] at this
  have hh1 : 1 ≤ Real.log D := by linarith
  have hη : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hηc
  have hη1 : η ≤ 1 := by linarith
  have hgw' := hgw hη hη4 hh1 χ hq hχ hDt
  have hH_bnd : H (η * Real.log D) ≤ Real.log D + Real.log (1 + 1 / c) + 1 := by
    have hx_le : c / D ≤ η * Real.log D := by
      have : c / D * 1 ≤ η * Real.log D := mul_le_mul hηc hh1 zero_le_one hη.le
      linarith
    have hH1 := H_anti (div_pos hc hD_pos) hx_le
    have hH2 := H_le_log_one_add_inv (div_pos hc hD_pos)
    have h1 : 1 + 1 / (c / D) ≤ D * (1 + 1 / c) := by
      have hD1 : 1 ≤ D := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hrew1 : 1 + 1 / (c / D) = 1 + D / c := by field_simp [hc.ne', hD_pos.ne']
      have hrew2 : D * (1 + 1 / c) = D + D / c := by ring
      rw [hrew1, hrew2]; linarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hD_pos.ne' (by positivity)] at hlog
    linarith
  have hH_div_logD : H (η * Real.log D) / Real.log D ≤ 5 / 4 := by
    have hlogD_pos : 0 < Real.log D := by linarith
    rw [div_le_iff₀ hlogD_pos]
    have h3' := (div_lt_iff₀ hlogD_pos).mp h3
    linarith
  have hterm1 : (D + U) * H (η * Real.log D) / Real.log D ≤ 2 * D + 4 * U := by
    rw [show (D + U) * H (η * Real.log D) / Real.log D =
      (D + U) * (H (η * Real.log D) / Real.log D) by ring]
    have hh := mul_le_mul_of_nonneg_left hH_div_logD (add_nonneg hD_pos.le hU)
    linarith only [hh, hD_pos, hU]
  have hsum_inv_sqrt : ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt D := by
    have hsub : primeIoc 0 (Real.log D) ⊆ Finset.Icc 1 ⌊D⌋₊ := by
      intro p hp
      have hmem := mem_primeIoc.mp hp
      have hp_le : (p : ℝ) ≤ D := by
        have := (Real.log_le_iff_le_exp (by exact_mod_cast hmem.1.pos)).mp hmem.2.2
        rwa [Real.exp_log hD_pos] at this
      exact Finset.mem_Icc.mpr ⟨hmem.1.one_le, (Nat.le_floor_iff hD_pos.le).mpr hp_le⟩
    have htele : ∀ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) ≤
        2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hs1 : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
      have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
      rw [div_le_iff₀ hsn]
      nlinarith
    calc ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) :=
          Finset.sum_le_sum htele
      _ = 2 * Real.sqrt (⌊D⌋₊ : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          have hIco : Finset.Icc 1 ⌊D⌋₊ = Finset.Ico 1 (⌊D⌋₊ + 1) := by ext n; simp
          rw [hIco]
          have h1le : 1 ≤ ⌊D⌋₊ + 1 := by omega
          have h := Finset.sum_Ico_sub (f := fun n : ℕ => Real.sqrt ((n : ℝ) - 1)) h1le
          have heq : ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) =
              ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (((n + 1 : ℕ) : ℝ) - 1) - Real.sqrt ((n : ℝ) - 1)) := by
            apply Finset.sum_congr rfl; intro n _
            have hn' : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
            rw [hn']
          rw [heq, h]
          have h0 : Real.sqrt ((1 : ℝ) - 1) = 0 := by norm_num
          have htop : (((⌊D⌋₊ + 1 : ℕ) : ℝ) - 1) = (⌊D⌋₊ : ℝ) := by push_cast; ring
          rw [htop]; push_cast; rw [h0]; ring
      _ ≤ 2 * Real.sqrt D := by
          gcongr; exact Nat.floor_le hD_pos.le
  have hprime_term :
      (-(∑ p ∈ primeIoc 0 (Real.log D),
        ((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤ D / 2 := by
    have hH_nn : 0 ≤ H (η * Real.log D) := (H_pos (by positivity)).le
    have hsum_le :
        (-(∑ p ∈ primeIoc 0 (Real.log D),
          ((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤
        (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) := by
      rw [Complex.neg_re, Complex.re_sum]
      let g : ℕ → ℝ := fun p =>
        (((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)).re
      calc -(∑ p ∈ primeIoc 0 (Real.log D), g p)
          ≤ |∑ p ∈ primeIoc 0 (Real.log D), g p| := neg_le_abs _
        _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), |g p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), (4 + 18 * H (η * Real.log D)) * (1 / Real.sqrt (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            have hmem := mem_primeIoc.mp hp
            dsimp only [g]
            apply (Complex.abs_re_le_norm _).trans
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hphase : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmem.1.ne_zero), ← Complex.ofReal_natCast,
                ← Complex.ofReal_log (by exact_mod_cast hmem.1.pos.le)]
              have : ((Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hphase, mul_one]
            have hwnn : 0 ≤ gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) :=
              div_nonneg (gwWeight_nonneg hmem.2.1.le hmem.2.2 hη) (Real.sqrt_nonneg _)
            rw [abs_of_nonneg hwnn]
            apply (mul_le_of_le_one_right hwnn (χ.norm_le_one _)).trans
            have hwb := gwWeight_bound (by linarith) hmem.2.1 hmem.2.2 hη (by linarith)
            have hexp1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith only [hη, hmem.2.1])
            have hv0 : 0 ≤ Real.log (p : ℝ) / Real.log D := div_nonneg hmem.2.1.le (by linarith)
            have hv1 : Real.log (p : ℝ) / Real.log D ≤ 1 := (div_le_one (by linarith)).mpr hmem.2.2
            have hprod1 : (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) ≤ 1 := by
              nlinarith only [hv0, hv1]
            have hwb' : gwWeight η (Real.log D) (Real.log (p : ℝ)) ≤ 4 + 18 * H (η * Real.log D) := by
              have hre : 18 * (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) * H (η * Real.log D) =
                  18 * ((Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D)) * H (η * Real.log D) := by ring
              rw [hre] at hwb
              nlinarith only [hwb, hexp1, hprod1, hH_nn]
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hwb' (Real.sqrt_nonneg _)
        _ = (4 + 18 * H (η * Real.log D)) * ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hsum_inv_sqrt (by linarith only [hH_nn])
    have h5' := (div_lt_iff₀ (Real.sqrt_pos.mpr hD_pos)).mp h5
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    have h1 : (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) ≤
        (8 + 36 * (Real.log D + Real.log (1 + 1 / c) + 1)) * Real.sqrt D := by
      have hre : (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) = (8 + 36 * H (η * Real.log D)) * Real.sqrt D := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (by linarith only [hH_bnd]) (Real.sqrt_nonneg D)
    have h2 := mul_le_mul_of_nonneg_right h5'.le (Real.sqrt_nonneg D)
    have h3 : 1 / 2 * Real.sqrt D * Real.sqrt D = D / 2 := by rw [mul_assoc, hsq]; ring
    linarith only [hsum_le, h1, h2, h3]
  have herr_term : 64 * Real.log (1 / η) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * H (η * Real.log D) ≤ D / 2 := by
    have hlog_inv : Real.log (1 / η) ≤ Real.log (D / c) := by
      apply Real.log_le_log (by positivity)
      have : 1 / η ≤ D / c := by
        rw [div_le_div_iff₀ hη hc]
        have := (div_le_iff₀ hD_pos).mp hηc; linarith
      exact this
    have h4' := (div_lt_iff₀ hD_pos).mp h4
    nlinarith only [h4', hlog_inv, hH_bnd, hCgw]
  linarith only [hgw', hterm1, hprime_term, herr_term, hD_pos]


lemma window_block_cover {C D U η t W : ℝ} {J q : ℕ} [NeZero q]
    (hgw : WindowPrimeEnvelope C) (hD : 0 < D) (hU : 0 ≤ U) (hW : 0 < W) (hWD : W ≤ 4 * D)
    (hJ : 4 ≤ J) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hχ : χ.IsPrimitive)
    (hDt : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + U)
    (hstop : H (η * ((J : ℝ) * (D / W))) ≤ (J : ℝ) - 2)
    (herr : 64 * Real.log (1 / η) + (200 + 2 * C) +
      (250 + 2 * C) * H (η * ((J : ℝ) * (D / W))) ≤ W / (J : ℝ))
    (hY : W ≤ Yval q χ η t - 4 * U) :
    ∃ j ∈ Finset.range J, windowCut W J j <
      ‖windowBlock χ η ((J : ℝ) * (D / W)) (D / W) t j‖ := by
  classical
  let w := D / W
  let h := (J : ℝ) * w
  have hw0 : 0 < w := div_pos hD hW
  have hJ' : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hw : 1 / 4 ≤ w := (le_div_iff₀ hW).mpr (by linarith)
  have hh1 : 1 ≤ h := by dsimp [h]; nlinarith only [hw, hJ', mul_nonneg (sub_nonneg.mpr hJ') hw0.le]
  have hgw' := hgw hη hη4 hh1 χ hq hχ hDt
  have hDt_part := stop_shift hD hW hJ0 hU (h := h) rfl hstop hWD
  by_contra hall
  push Not at hall
  let cut : ℕ → ℝ := windowCut W J
  have hsum_cut : ∑ j ∈ Finset.range J, cut j ≤ W / (2 * (J : ℝ)) := by
    have hbij : ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 =
        ∑ u ∈ Finset.Icc 1 J, (1 : ℝ) / (u : ℝ) ^ 2 := by
      apply Finset.sum_bij (fun j _ => J - j)
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro u hu; rw [Finset.mem_Icc] at hu; exact ⟨J - u, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hrew : ∑ j ∈ Finset.range J, cut j =
        (W / (4 * (J : ℝ))) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [cut, windowCut]; ring
    rw [hrew, hbij]
    have h2 := sum_inv_sq_Icc J
    have hnn : 0 ≤ W / (4 * (J : ℝ)) := by positivity
    nlinarith only [h2, hnn, show W / (4 * (J : ℝ)) * 2 = W / (2 * (J : ℝ)) by ring]
  have hprime_le : (-(∑ p ∈ primeIoc 0 h,
      ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤ W / (2 * (J : ℝ)) := by
    rw [sum_primeIoc_split hw0 J]
    apply (Complex.re_le_norm _).trans
    rw [norm_neg]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hall j hj).trans hsum_cut)
  have hWJ : 0 < W / (J : ℝ) := div_pos hW hJ0
  change 64 * Real.log (1 / η) + (200 + 2 * C) + (250 + 2 * C) * H (η * h) ≤ W / (J : ℝ) at herr
  linarith only [hgw', hY, hDt_part, hprime_le, hWJ, herr,
    show W / (2 * (J : ℝ)) = (1 / 2) * (W / (J : ℝ)) by ring,
    show 2 * W / (J : ℝ) = 2 * (W / (J : ℝ)) by ring]

private lemma shell_majorant {y cap : ℝ} {V : ℕ} (hcap : y ≤ cap)
    (J : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℝ)
    (hcover : ∀ W ∈ Finset.Icc V ⌊cap⌋₊, (W : ℝ) ≤ y →
      ∃ j ∈ Finset.range (J W), 1 ≤ A W j) :
    Real.exp (2 * y) ≤ Real.exp (2 * ((V : ℝ) + 1)) +
      ∑ W ∈ Finset.Icc V ⌊cap⌋₊, Real.exp (2 * ((W : ℝ) + 1)) *
        ∑ j ∈ Finset.range (J W), (A W j) ^ (2 * m W j) := by
  have hnn (W : ℕ) (j : ℕ) : 0 ≤ (A W j) ^ (2 * m W j) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hterm (W : ℕ) : 0 ≤ Real.exp (2 * ((W : ℝ) + 1)) *
      ∑ j ∈ Finset.range (J W), (A W j) ^ (2 * m W j) :=
    mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ => hnn W j)
  by_cases hy : y ≤ (V : ℝ) + 1
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun W _ => hterm W))
  · let W := ⌊y⌋₊
    have hy0 : 0 ≤ y := by linarith [show (0 : ℝ) ≤ V from Nat.cast_nonneg V]
    have hWl : V ≤ W := (Nat.le_floor_iff hy0).mpr (by linarith)
    have hWr : W ≤ ⌊cap⌋₊ := Nat.floor_mono hcap
    have hW := Finset.mem_Icc.mpr ⟨hWl, hWr⟩
    have hWy : (W : ℝ) ≤ y := Nat.floor_le hy0
    obtain ⟨j, hj, hA⟩ := hcover W hW hWy
    have hj1 : 1 ≤ ∑ k ∈ Finset.range (J W), (A W k) ^ (2 * m W k) :=
      (one_le_pow₀ hA).trans (Finset.single_le_sum (fun k _ => hnn W k) hj)
    have hyW : y < (W : ℝ) + 1 := Nat.lt_floor_add_one y
    calc Real.exp (2 * y) ≤ Real.exp (2 * ((W : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (2 * ((W : ℝ) + 1)) *
          ∑ k ∈ Finset.range (J W), (A W k) ^ (2 * m W k) :=
        le_mul_of_one_le_right (Real.exp_nonneg _) hj1
      _ ≤ _ := (Finset.single_le_sum (fun W' _ => hterm W') hW).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))

noncomputable def windowAverage (R T b : ℝ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ) :=
  familyMean R (fun q χ => ∫ t in T..T+b, F q χ t)

private lemma window_avg_scale (R T b c : ℝ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ) :
    windowAverage R T b (fun q χ t => c * F q χ t) = c * windowAverage R T b F := by
  unfold windowAverage familyMean
  simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum, mul_left_comm
    (_ / (_ : ℝ)) c, ← Finset.mul_sum]
  ring

private lemma continuous_window_block {q : ℕ} (χ : DirichletCharacter ℂ q) (η h w : ℝ) (j : ℕ) :
    Continuous (fun t : ℝ => windowBlock χ η h w t j) := by
  apply continuous_finsetSum
  intro p hp
  have hp' := (mem_primeIoc.mp hp).1
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn)


private lemma window_avg_mono {R T b : ℝ} (hb : 0 ≤ b)
    {F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ}
    (hF : ∀ q χ, Continuous (F q χ)) (hG : ∀ q χ, Continuous (G q χ))
    (h : ∀ q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ∀ χ ∈ prims q, ∀ t ∈ Set.Icc T (T + b),
      F q χ t ≤ G q χ t) : windowAverage R T b F ≤ windowAverage R T b G := by
  unfold windowAverage familyMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun χ hχ => ?_
  exact intervalIntegral.integral_mono_on (le_add_of_nonneg_right hb)
    ((hF q χ).intervalIntegrable _ _) ((hG q χ).intervalIntegrable _ _) (h q hq χ hχ)

private lemma window_avg_add (R T b : ℝ) {F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ}
    (hF : ∀ q χ, Continuous (F q χ)) (hG : ∀ q χ, Continuous (G q χ)) :
    windowAverage R T b (fun q χ t => F q χ t + G q χ t) =
      windowAverage R T b F + windowAverage R T b G := by
  unfold windowAverage familyMean
  simp_rw [intervalIntegral.integral_add ((hF _ _).intervalIntegrable _ _) ((hG _ _).intervalIntegrable _ _),
    Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]

private lemma window_avg_sum {ι : Type*} (R T b : ℝ) (S : Finset ι)
    (F : ι → (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ)
    (hF : ∀ i ∈ S, ∀ q χ, Continuous (F i q χ)) :
    windowAverage R T b (fun q χ t => ∑ i ∈ S, F i q χ t) = ∑ i ∈ S, windowAverage R T b (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [windowAverage, familyMean]
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    rw [window_avg_add R T b (hF x (Finset.mem_insert_self x S))
      (fun q χ => continuous_finsetSum S fun i hi => hF i (Finset.mem_insert_of_mem hi) q χ)]
    rw [ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

noncomputable def reciprocalWindow (η U : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    Real.exp (2 * (Yval q χ η t - 4 * U))

private lemma continuous_reciprocalWindow (hG : DirichletGRH) {η U : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (reciprocalWindow η U q χ) := by
  by_cases hq : q = 0
  · change Continuous (fun t : ℝ => reciprocalWindow η U q χ t)
    simp only [reciprocalWindow, dite_eq_left hq]
    exact continuous_const
  letI : NeZero q := ⟨hq⟩
  have hs : Continuous (fun t : ℝ => ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hL : Continuous (fun t : ℝ => DirichletCharacter.LFunction χ
      (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl ?_)).continuousAt hs.continuousAt
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  have hlog := hL.norm.log (fun t => norm_ne_zero_iff.mpr (LFunction_ne_zero_of_GRH hG χ hη hη4 (t := t)))
  change Continuous (fun t : ℝ => reciprocalWindow η U q χ t)
  simp only [reciprocalWindow, dite_eq_right hq, Yval]
  exact Real.continuous_exp.comp (continuous_const.mul (hlog.neg.sub continuous_const))


private lemma weighted_window_block {R T b D θ η W : ℝ} {J j : ℕ}
    (hR : 0 < R) (hb : 0 < b) (hD : 0 < D) (hθ : 0 < θ) (hW : 0 < W)
    (hjJ : j < J) (hbudget : Real.exp (θ * D) ≤ R ^ 2 * b)
    (sieve : ∀ (N : ℕ) (a : ℕ → ℂ),
      familyMean R (fun _ χ => ∫ t in T..T+b,
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) ≤
        Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (hscalar : let m := windowDegree θ W j
      let v := windowSigma η ((J : ℝ) * (D / W)) (D / W) j
      Real.exp (2 * W) * (((m : ℝ) * v / (windowCut W J j) ^ 2) ^ m) ≤ W) :
    windowAverage R T b (fun _ χ t =>
      Real.exp (2 * W) * (‖windowBlock χ η ((J : ℝ) * (D / W)) (D / W) t j‖ /
        windowCut W J j) ^ (2 * windowDegree θ W j)) ≤ 2 * Real.pi ^ 3 * b * W := by
  let m := windowDegree θ W j
  let w := D / W
  let h := (J : ℝ) * w
  let S := primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w)
  let c := windowCoef η h
  let v := windowSigma η h w j
  let K := windowCut W J j
  let N := ⌊R ^ 2 * b⌋₊
  have hK : 0 < K := by
    have hJpos : 0 < J := by omega
    have hjpos : 0 < J - j := by omega
    dsimp [K, windowCut]
    positivity
  have hfac : 0 ≤ Real.exp (2 * W) / K ^ (2 * m) := by positivity
  have hmass := hybrid_block_moment (sieve N) (by positivity : 0 < R ^ 2 * b)
    (Nat.floor_le (by positivity)) S
    (X := Real.exp (((j + 1 : ℕ) : ℝ) * w))
    (fun p hp => ⟨(mem_primeIoc.mp hp).1, (Real.log_le_iff_le_exp
      (by exact_mod_cast (mem_primeIoc.mp hp).1.pos)).mp (mem_primeIoc.mp hp).2.2⟩)
    c m (Nat.floor_mono ((window_degree_length (j := j) hD hW hθ.le).trans hbudget))
  have hmoment : windowAverage R T b (fun _ χ t => ‖windowBlock χ η h w t j‖ ^ (2 * m)) ≤
      2 * Real.pi ^ 3 * b * ((m.factorial : ℝ) * v ^ m) := by
    simpa only [windowAverage, window_block_eq_poly, S, c, v, windowSigma] using hmass
  have hrewrite : windowAverage R T b (fun _ χ t =>
      Real.exp (2 * W) * (‖windowBlock χ η h w t j‖ / K) ^ (2 * m)) =
      (Real.exp (2 * W) / K ^ (2 * m)) *
        windowAverage R T b (fun _ χ t => ‖windowBlock χ η h w t j‖ ^ (2 * m)) := by
    rw [← window_avg_scale]
    congr 1
    funext q χ t
    rw [div_pow]
    ring
  change windowAverage R T b (fun _ χ t =>
    Real.exp (2 * W) * (‖windowBlock χ η h w t j‖ / K) ^ (2 * m)) ≤ _
  rw [hrewrite]
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfac' := mul_le_mul_of_nonneg_right (fact_le_pow m) (pow_nonneg hv m)
  have hpre := mul_le_mul_of_nonneg_left hfac' (show 0 ≤ 2 * Real.pi ^ 3 * b by positivity)
  refine (mul_le_mul_of_nonneg_left (hmoment.trans hpre) hfac).trans ?_
  calc _ = 2 * Real.pi ^ 3 * b * (Real.exp (2 * W) * (((m : ℝ) * v / K ^ 2) ^ m)) := by
            rw [div_pow, mul_pow, ← pow_mul]
            ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hscalar (by positivity)


private lemma window_avg_constant (R T b c : ℝ) :
    windowAverage R T b (fun _ _ _ => c) = (b * c) * familyMean R (fun _ _ => 1) := by
  unfold windowAverage familyMean
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  simp_rw [show ∀ (q : ℕ) (d : ℝ), (q : ℝ) / q.totient * (d * (b*c)) =
      (b*c) * ((q : ℝ) / q.totient * d) by intros; ring]
  rw [← Finset.mul_sum]
  ring

lemma translated_moment_of_shells {R T b D η θ ρ C U : ℝ} {V : ℕ}
    (hG : DirichletGRH) (hgw : WindowPrimeEnvelope C)
    (hR : 0 < R) (hb : 0 < b) (hD : 0 < D) (hU : 0 ≤ U)
    (hθ : 0 < θ) (hθ2 : θ ≤ 2) (hρ : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (hθρ : θ * ρ = 2)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hbudget : Real.exp (θ * D) ≤ R ^ 2 * b)
    (hmass : familyMean R (fun _ _ => 1) ≤ 1)
    (hcond : ∀ q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ∀ t ∈ Set.Icc T (T+b),
      3 ≤ q ∧ Real.log ((q : ℝ) * (2 + |t|)) ≤ D + U)
    (hcap : ∀ q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ t ∈ Set.Icc T (T+b), Yval q χ η t - 4*U ≤ 4*D)
    (sieve : ∀ (N : ℕ) (a : ℕ → ℂ),
      familyMean R (fun _ χ => ∫ t in T..T+b,
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) ≤
        Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (J : ℕ → ℕ)
    (hstop : ∀ W ∈ Finset.Icc V ⌊4*D⌋₊, let k := J W
      let w := D / (W : ℝ)
      0 < W ∧ 4 ≤ k ∧ (k : ℝ) ≤ W ∧ H (η * ((k : ℝ) * w)) ≤ (k : ℝ) - 2 ∧
      64 * Real.log (1 / η) + (200 + 2 * C) + (250 + 2 * C) * H (η * ((k : ℝ) * w)) ≤ (W : ℝ) / k ∧
      128 * Real.log (1 / η) + 5000 ≤ 3 * Real.sqrt (W : ℝ) ∧
      96 * (k : ℝ) ^ 6 / Real.sqrt (W : ℝ) ≤ Real.exp (-2) ∧
      Real.log 800000 + (7 * (Real.log 7 + 1) + 1) ≤ Real.log (W : ℝ) - ρ * (k : ℝ)) :
    windowAverage R T b (reciprocalWindow η U) ≤
      b * Real.exp (2 * ((V : ℝ) + 1)) + Real.exp 2 * (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3 := by
  classical
  let I := Finset.Icc V ⌊4 * D⌋₊
  let S (W j q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
    ‖windowBlock χ η ((J W : ℝ) * (D / (W : ℝ))) (D / (W : ℝ)) t j‖ / windowCut W (J W) j
  let A (W j q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
    Real.exp (2 * (W : ℝ)) * (S W j q χ t) ^ (2 * windowDegree θ W j)
  have hcA (W j q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (A W j q χ) :=
    continuous_const.mul (((continuous_window_block χ _ _ _ _).norm.div_const _).pow _)
  let Z (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
    Real.exp (2 * ((V : ℝ) + 1)) + Real.exp 2 * ∑ W ∈ I, ∑ j ∈ Finset.range (J W), A W j q χ t
  have hcSum (q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (fun t : ℝ =>
      ∑ W ∈ I, ∑ j ∈ Finset.range (J W), A W j q χ t) :=
    continuous_finsetSum I fun W _ => continuous_finsetSum _ fun j _ => hcA W j q χ
  have hpt (q : ℕ) (hq : q ∈ Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prims q)
      (t : ℝ) (ht : t ∈ Set.Icc T (T+b)) : reciprocalWindow η U q χ t ≤ Z q χ t := by
    obtain ⟨hq3, hDt⟩ := hcond q hq t ht
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hprim := (Finset.mem_filter.mp hχ).2
    have hc := hcap q hq χ hprim t ht
    have hcov (W : ℕ) (hW : W ∈ I) (hWy : (W : ℝ) ≤ Yval q χ η t - 4 * U) :
        ∃ j ∈ Finset.range (J W), 1 ≤ S W j q χ t := by
      obtain ⟨hp, hk, _, hH, herr, _⟩ := hstop W hW
      have hWD : (W : ℝ) ≤ 4*D := (Nat.cast_le.mpr (Finset.mem_Icc.mp hW).2).trans (Nat.floor_le (by positivity))
      obtain ⟨j, hj, hlt⟩ := window_block_cover hgw hD hU (by exact_mod_cast hp) hWD hk hη hη4 χ hq3 hprim hDt hH herr hWy
      have hjlt := Finset.mem_range.mp hj
      have hcut : 0 < windowCut W (J W) j := by
        have : 0 < J W - j := by omega
        have : 0 < J W := by omega
        unfold windowCut
        positivity
      exact ⟨j, hj, (one_le_div hcut).mpr hlt.le⟩
    have hh := shell_majorant hc J (fun W j => windowDegree θ W j) (fun W j => S W j q χ t) hcov
    simp only [reciprocalWindow, hq0, ↓reduceDIte, Z]
    apply hh.trans_eq
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      dsimp only [A]
      rw [show (2:ℝ) * ((W : ℝ) + 1) = 2 + 2 * W by ring, Real.exp_add]
      ring)
  refine (window_avg_mono (G := Z) hb.le (continuous_reciprocalWindow hG hη hη4)
    (fun q χ => continuous_const.add (continuous_const.mul (hcSum q χ))) hpt).trans ?_
  have hsum : windowAverage R T b Z =
      (b * Real.exp (2 * ((V : ℝ) + 1))) * familyMean R (fun _ _ => 1) +
        Real.exp 2 * ∑ W ∈ I, ∑ j ∈ Finset.range (J W), windowAverage R T b (A W j) := by
    unfold Z
    rw [window_avg_add R T b (F := fun _ _ _ => Real.exp (2 * ((V : ℝ) + 1)))
      (G := fun q χ t => Real.exp 2 * ∑ W ∈ I, ∑ j ∈ Finset.range (J W), A W j q χ t)
      (fun _ _ => continuous_const) (fun q χ => continuous_const.mul (hcSum q χ)),
      window_avg_constant, window_avg_scale, window_avg_sum _ _ _ I _
        (fun W _ q χ => continuous_finsetSum _ fun j _ => hcA W j q χ)]
    simp_rw [window_avg_sum _ _ _ _ _ (fun j _ q χ => hcA _ j q χ)]
  rw [hsum]
  have hlow := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ b * Real.exp (2 * ((V : ℝ) + 1)) by positivity)
  rw [mul_one] at hlow
  refine add_le_add hlow ?_
  have hP : 0 ≤ 2 * Real.pi ^ 3 * b := by positivity
  have hterm (W : ℕ) (hW : W ∈ I) (j : ℕ) (hj : j ∈ Finset.range (J W)) :
      windowAverage R T b (A W j) ≤ 2 * Real.pi ^ 3 * b * (W : ℝ) := by
    obtain ⟨hp, hk, _, hH, _, hs, hsmall, hSWA⟩ := hstop W hW
    have hW0 : 0 < (W : ℝ) := by exact_mod_cast hp
    have hWD : (W : ℝ) ≤ 4*D := (Nat.cast_le.mpr (Finset.mem_Icc.mp hW).2).trans (Nat.floor_le (by positivity))
    have hjlt := Finset.mem_range.mp hj
    exact weighted_window_block hR hb hD hθ hW0 hjlt hbudget sieve
      (window_shell_scalar hD hW0 hWD hθ hθ2 hρ hρ2 hθρ hη hη4 hk hjlt (by linarith only [hH]) hs hsmall hSWA)
  have hrow (W : ℕ) (hW : W ∈ I) :
      (∑ j ∈ Finset.range (J W), windowAverage R T b (A W j)) ≤ (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 2 := by
    have hk := (hstop W hW).2.2.1
    have hWD : (W : ℝ) ≤ 4*D := (Nat.cast_le.mpr (Finset.mem_Icc.mp hW).2).trans (Nat.floor_le (by positivity))
    calc _ ≤ ∑ _j ∈ Finset.range (J W), 2 * Real.pi ^ 3 * b * (W : ℝ) := Finset.sum_le_sum (hterm W hW)
      _ = (2 * Real.pi ^ 3 * b) * ((J W : ℝ) * W) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity)) hP
  have hcard : (I.card : ℝ) ≤ 4 * D + 1 := by
    have hc : I.card ≤ ⌊4 * D⌋₊ + 1 := by simp [I, Nat.card_Icc] <;> omega
    have hf := Nat.floor_le (show 0 ≤ 4 * D by positivity)
    have hn : (I.card : ℝ) ≤ (⌊4 * D⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have htotal : (∑ W ∈ I, ∑ j ∈ Finset.range (J W), windowAverage R T b (A W j)) ≤
      (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3 := by
    calc _ ≤ ∑ _W ∈ I, (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 2 := Finset.sum_le_sum hrow
      _ = (I.card : ℝ) * ((2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 2) := by simp
      _ ≤ (4 * D + 1) * ((2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  calc _ ≤ Real.exp 2 * ((2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left htotal (Real.exp_nonneg _)
       _ = _ := by ring


lemma uniform_stop_transfer {ρ₀ ρ V L C K : ℝ} {J : ℕ}
    (hρ₀ : 1 ≤ ρ₀) (hdiff : ρ - ρ₀ ≤ K / L) (hL : 0 < L)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hV : Real.log V ≤ L)
    (hstop : C + K ≤ Real.log V - ρ₀ * (J : ℝ)) :
    C ≤ Real.log V - ρ * (J : ℝ) := by
  have hJ : (J : ℝ) ≤ L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ₀) (Nat.cast_nonneg J)]
  have he : (ρ - ρ₀) * (J : ℝ) ≤ K := calc
    _ ≤ (K / L) * (J : ℝ) := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _)
    _ ≤ (K / L) * L := mul_le_mul_of_nonneg_left hJ (div_nonneg hK hL.le)
    _ = _ := div_mul_cancel₀ K hL.ne'
  linarith

private lemma thresholds_for_shell (C : ℝ) (hC : 0 < C) :
    ∀ᶠ W : ℝ in Filter.atTop,
      ∀ (η : ℝ) (J : ℕ), 0 < η → η ≤ 1 / 4 → (J : ℝ) ≤ Real.log W → 0 < J →
      (5200 + 2 * C + 128 * Real.log (1 / η)) ^ 2 ≤ W →
      (96 * (J : ℝ) ^ 6 / Real.sqrt W ≤ Real.exp (-2)) ∧
      (128 * Real.log (1 / η) + 5000 ≤ 3 * Real.sqrt W) ∧
      (64 * Real.log (1 / η) + (200 + 2 * C) + (250 + 2 * C) * (J : ℝ) ≤ W / (J : ℝ)) := by
  have h6 : Filter.Tendsto (fun W : ℝ => (Real.log W) ^ 6 / Real.sqrt W) Filter.atTop (nhds 0) := by
    have hh := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
    have hcomp := hh.comp Real.tendsto_sqrt_atTop
    have hs := hcomp.const_mul (2 ^ 6)
    rw [mul_zero] at hs
    refine Filter.Tendsto.congr' ?_ hs
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with W hW
    simp only [Function.comp_apply, one_mul, add_zero]
    rw [Real.log_sqrt hW.le]
    ring
  have h1 : Filter.Tendsto (fun W : ℝ => Real.log W / Real.sqrt W) Filter.atTop (nhds 0) := by
    have hh := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hh.comp Real.tendsto_sqrt_atTop
    have hs := hcomp.const_mul 2
    rw [mul_zero] at hs
    refine Filter.Tendsto.congr' ?_ hs
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with W hW
    simp only [Function.comp_apply, one_mul, add_zero, pow_one]
    rw [Real.log_sqrt hW.le]
    ring
  have hA : 0 < 250 + 2 * C := by linarith
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    h6.eventually (gt_mem_nhds (show 0 < Real.exp (-2) / 96 by positivity)),
    h1.eventually (gt_mem_nhds (show 0 < (1 : ℝ) / (250 + 2 * C) by positivity))]
    with W hW h6W h1W
  intro η J hη hη4 hJ hJpos hlarge
  have hW0 : 0 < W := zero_lt_one.trans hW
  have hsqrt : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr (by linarith))
  have hlow := Real.sqrt_le_sqrt hlarge
  rw [Real.sqrt_sq (by linarith : 0 ≤ 5200 + 2 * C + 128 * Real.log (1 / η))] at hlow
  have hlogJ : (250 + 2 * C) * (J : ℝ) ≤ Real.sqrt W := by
    have hL := (div_lt_div_iff₀ hsqrt hA).mp h1W
    have hmul := mul_le_mul_of_nonneg_right hJ hA.le
    linarith
  have h2J : 2 * (J : ℝ) ≤ Real.sqrt W := by
    nlinarith only [hlogJ, hC, hJ0, mul_nonneg hC.le hJ0.le]
  refine ⟨?_, by linarith, ?_⟩
  · have hm := div_le_div_of_nonneg_right (pow_le_pow_left₀ hJ0.le hJ 6) hsqrt.le
    have hc := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 96)).mp h6W
    linarith only [hm, hc, show 96 * (J : ℝ) ^ 6 / Real.sqrt W = 96 * ((J : ℝ) ^ 6 / Real.sqrt W) by ring]
  · have he : 2 * Real.sqrt W ≤ W / (J : ℝ) := by
      rw [le_div_iff₀ hJ0]
      have hh := mul_le_mul_of_nonneg_left h2J hsqrt.le
      nlinarith only [hh, Real.mul_self_sqrt hW0.le]
    linarith only [hlogJ, hlow, he, hC, hlogη]


lemma window_uniform_stopping {ρ₀ K₁ C₁ : ℝ}
    (hρ₀ : 1 < ρ₀) (hK₁ : 0 ≤ K₁) (hC₁ : 0 ≤ C₁) :
    ∃ K D₀ V₀ : ℝ, 1 ≤ K ∧ Real.exp 2 ≤ D₀ ∧ 1 ≤ V₀ ∧
      ∀ D η W ρ : ℝ, D₀ ≤ D → 0 < η → K * D ^ (-1 / ρ₀) / Real.log D ≤ η →
      η ≤ 1 / 4 → V₀ ≤ W → W ≤ 4 * D → ρ - ρ₀ ≤ K₁ / Real.log (4 * D) →
      ∃ J : ℕ, 4 ≤ J ∧ H (η * ((J : ℝ) * (D / W))) ≤ (J : ℝ) - 2 ∧
        C₁ ≤ Real.log W - ρ * (J : ℝ) := by
  have hρ₀' : 0 < ρ₀ := zero_lt_one.trans hρ₀
  have hst := (Conjectures.NegMoments.ShortWindowStoppingAlgebra).2 ρ₀ 1 1 (C₁ + K₁)
    hρ₀' zero_lt_one le_rfl zero_lt_one
  obtain ⟨K, D₀, V₀, hK, hD₀, hV₀, hspec⟩ := hst.2 (by simpa using hρ₀)
  refine ⟨K, D₀, V₀, hK, hD₀, hV₀, ?_⟩
  intro D η W ρ hDη hη hKη hη4 hWV hWD hρ
  have hD : 0 < D := (Real.exp_pos 2).trans_le (hD₀.trans hDη)
  have hW : 0 < W := zero_lt_one.trans_le (hV₀.trans hWV)
  let J := minJ (η * D) W (mul_pos hη hD) hW
  have hJ := minJ_spec (mul_pos hη hD) hW
  have hm : ∀ j < J, ¬ stopCrit (η * D) W j :=
    fun j hj => minJ_min (mul_pos hη hD) hW hj
  have hs := hspec D η W J hDη (by simpa only [div_one] using hKη) hη4 hWV hWD hJ hm
  simp only [div_one] at hs
  have hL : 0 < Real.log (4 * D) := Real.log_pos (by
    have hD1 : (1 : ℝ) ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans (hD₀.trans hDη)
    linarith)
  have hcrit : stopCrit (η * D) W J := hJ
  refine ⟨J, hcrit.1, ?_, uniform_stop_transfer hρ₀.le hρ hL hK₁ hC₁
    (Real.log_le_log hW hWD) hs⟩
  have he : η * ((J : ℝ) * (D / W)) = (η * D) * (J : ℝ) / W := by ring
  rw [he]
  linarith only [hcrit.2]

lemma window_stopping_ratio {δ Δ D X K : ℝ} (hΔ : 0 ≤ Δ) (hδ : Δ ≤ δ)
    (hX : 2 ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X / 2) (hK : 0 ≤ K)
    (hclose : δ - Δ ≤ K / Real.log X) :
    2 / (1 + 2 * Δ) - 2 / (1 + 2 * δ) ≤ (8 * K) / Real.log (4 * D) := by
  have hp : 0 < 1 + 2*Δ := by linarith
  have hp' : 0 < 1 + 2*δ := by linarith
  have hc : 0 ≤ δ - Δ := sub_nonneg.mpr hδ
  have hid : 2 / (1 + 2 * Δ) - 2 / (1 + 2 * δ) =
      4 * (δ - Δ) / ((1 + 2*Δ) * (1 + 2*δ)) := by
    field_simp [hp.ne', hp'.ne'] <;> ring
  have hden : 1 ≤ (1+2*Δ) * (1+2*δ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hL : 0 < Real.log (4*D) := Real.log_pos (by linarith)
  have hX' : 0 < Real.log X := Real.log_pos (by linarith)
  have hLX : Real.log (4*D) ≤ 2 * Real.log X := calc
    _ ≤ Real.log (X^2) := Real.log_le_log (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0 ≤ X by linarith)])
    _ = _ := by rw [Real.log_pow]; norm_num
  rw [hid]
  calc _ ≤ 4 * (δ - Δ) := div_le_self (by linarith) hden
    _ ≤ 4 * (K / Real.log X) := mul_le_mul_of_nonneg_left hclose (by norm_num)
    _ ≤ _ := by
      rw [show 4 * (K / Real.log X) = (4 * K) / Real.log X by ring]
      apply (div_le_div_iff₀ hX' hL).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hLX hK]


lemma window_eta_threshold {X D c a K : ℝ} (hX : 1 < X) (hc : 0 < c) (ha : 0 ≤ a)
    (hK : 0 ≤ K) (hcD : c * X ≤ D) (hsD : Real.sqrt X ≤ D) :
    K * D ^ (-a) / Real.log D ≤ (2 * K * c ^ (-a)) * X ^ (-a) / Real.log X := by
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hD0 : 0 < D := (mul_pos hc hX0).trans_le hcD
  have hLX := Real.log_pos hX
  have hLL := Real.log_le_log (Real.sqrt_pos.mpr hX0) hsD
  rw [Real.log_sqrt hX0.le] at hLL
  have hLD : 0 < Real.log D := by linarith
  have hpow : D ^ (-a) ≤ c ^ (-a) * X ^ (-a) := by
    rw [← Real.mul_rpow hc.le hX0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hX0) hcD (neg_nonpos.mpr ha)
  have hcoeff := mul_le_mul_of_nonneg_left hpow hK
  have ht : 0 ≤ K * (c ^ (-a) * X ^ (-a)) := by positivity
  calc _ ≤ (K * (c ^ (-a) * X ^ (-a))) / Real.log D :=
          div_le_div_of_nonneg_right hcoeff hLD.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ hLD hLX).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (show Real.log X ≤ 2 * Real.log D by linarith) ht]


set_option maxHeartbeats 1000000 in
lemma window_bound_absorb (C V : ℝ) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ A : ℝ, 0 < A ∧ ∀ D η b : ℝ, 2 ≤ D → 1/D ≤ η → η ≤ 1/4 → 0 ≤ b →
      b * Real.exp (2 * (max V ((5200 + 2*C + 128*Real.log (1/η)) ^ 2) + 2)) +
        Real.exp 2 * (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3 ≤
      b * Real.exp (A * (1 + Real.log D) ^ 2) := by
  let M := 5328 + 2 * C
  let A₁ := 2 * (V + M ^ 2 + 2)
  let c := 250 * Real.pi ^ 3 * Real.exp 2
  let A₂ := max 0 (Real.log c) + 3
  let A := max A₁ A₂
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hA : 0 < A := hA₁.trans_le (le_max_left _ _)
  refine ⟨A + 1, by positivity, ?_⟩
  intro D η b hD hη hη4 hb
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hη0 : 0 < η := (one_div_pos.mpr hD0).trans_le hη
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr (by linarith))
  have hLη : Real.log (1/η) ≤ Real.log D := Real.log_le_log (by positivity)
    ((div_le_iff₀ hη0).mpr (by have hh := (div_le_iff₀ hD0).mp hη; linarith))
  let x := 1 + Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxx : x ≤ x ^ 2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hxsq : 1 ≤ x ^ 2 := hx1.trans hxx
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hMx : 5200 + 2*C + 128*Real.log (1/η) ≤ M*x := by
    dsimp [M, x]
    nlinarith only [hLη, hlogD, mul_nonneg hC hlogD]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 5200+2*C+128*Real.log (1/η) by positivity) hMx 2
  rw [mul_pow] at hpow
  have hmax : max V ((5200+2*C+128*Real.log (1/η))^2) + 2 ≤ (V + M^2 + 2) * x ^ 2 := by
    have hvx := mul_le_mul_of_nonneg_left hxsq hV
    rw [mul_one] at hvx
    apply add_le_of_le_sub_right
    apply max_le
    · nlinarith only [hvx, hxsq, mul_nonneg (sq_nonneg M) (sq_nonneg x)]
    · nlinarith only [hpow, hxsq, mul_nonneg hV (sq_nonneg x)]
  have hbound1 : Real.exp (2 * (max V ((5200+2*C+128*Real.log (1/η)) ^ 2) + 2)) ≤ Real.exp (A*x^2) := by
    apply Real.exp_le_exp.mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (sq_nonneg x))
    dsimp [A₁]
    linarith only [hmax]
  have hc : 0 < c := by dsimp [c]; positivity
  have hbound2 : Real.exp 2 * (2 * Real.pi ^ 3) * (4*D+1)^3 ≤ Real.exp (A*x^2) := by
    calc _ ≤ Real.exp 2 * (2 * Real.pi ^ 3) * (5*D)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)
      _ = c * D ^ 3 := by dsimp [c]; ring
      _ = Real.exp (Real.log c + 3*Real.log D) := by
        have hlog : (3 : ℝ) * Real.log D = Real.log (D ^ 3) := by rw [Real.log_pow]; norm_num
        rw [Real.exp_add, Real.exp_log hc, hlog, Real.exp_log (pow_pos hD0 _)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (sq_nonneg x))
        have ht := mul_le_mul_of_nonneg_left hxsq (le_max_left 0 (Real.log c))
        rw [mul_one] at ht
        dsimp [A₂]
        have hl := le_max_right 0 (Real.log c)
        have hlogx : Real.log D ≤ x := by dsimp [x]; linarith
        linarith only [ht, hl, hlogx, hxx]
  have htwo : (2 : ℝ) ≤ Real.exp (x^2) :=
    (show (2 : ℝ) ≤ 1 + x ^2 by linarith only [hxsq]).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (x ^ 2))
  calc _ ≤ b * (Real.exp (A*x^2) + Real.exp (A*x^2)) := by
          have hterm : Real.exp 2 * (2 * Real.pi ^ 3 * b) * (4*D+1)^3 ≤ b * Real.exp (A*x^2) := by
            calc _ = b * (Real.exp 2 * (2 * Real.pi ^ 3) * (4*D+1)^3) := by ring
                 _ ≤ _ := mul_le_mul_of_nonneg_left hbound2 hb
          exact (add_le_add (mul_le_mul_of_nonneg_left hbound1 hb) hterm).trans_eq (mul_add _ _ _).symm
    _ ≤ b * Real.exp ((A+1)*x^2) := by
      apply mul_le_mul_of_nonneg_left _ hb
      rw [add_mul, one_mul, Real.exp_add]
      nlinarith only [mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg (A*x^2))]


lemma translated_supercritical_moment (hG : DirichletGRH) {ρ₀ K₁ : ℝ}
    (hρ₀ : 1 < ρ₀) (hK₁ : 0 ≤ K₁) :
    ∃ K C D₀ V₀ : ℝ, 1 ≤ K ∧ 0 < C ∧ Real.exp 2 ≤ D₀ ∧ 1 ≤ V₀ ∧
      ∀ (D η θ ρ R T b U : ℝ),
      D₀ ≤ D → 1 / D ≤ η → K * D ^ (-1 / ρ₀) / Real.log D ≤ η → η ≤ 1/4 →
      0 < θ → θ ≤ 2 → 1 ≤ ρ → ρ ≤ 2 → θ * ρ = 2 →
      ρ - ρ₀ ≤ K₁ / Real.log (4 * D) → 0 < R → 0 < b → 0 ≤ U →
      Real.exp (θ * D) ≤ R ^ 2 * b →
      familyMean R (fun _ _ => 1) ≤ 1 →
      (∀ q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ∀ t ∈ Set.Icc T (T+b),
        3 ≤ q ∧ Real.log ((q : ℝ) * (2 + |t|)) ≤ D + U) →
      (∀ (N : ℕ) (a : ℕ → ℂ), familyMean R (fun _ χ => ∫ t in T..T+b,
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) ≤
        Real.pi ^ 3 * (b + (N : ℝ) / R ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) →
      windowAverage R T b (reciprocalWindow η U) ≤
        b * Real.exp (2 * (max V₀ ((5200 + 2 * C + 128 * Real.log (1 / η)) ^ 2) + 2)) +
          Real.exp 2 * (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3 := by
  classical
  obtain ⟨C, hC, hgw⟩ := window_prime_envelope hG
  let C₁ := Real.log 800000 + (7 * (Real.log 7 + 1) + 1)
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 800000), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7)]
  obtain ⟨K, Dₛ, Vₛ, hK, hDₛ, hVₛ, hS⟩ := window_uniform_stopping hρ₀ hK₁ hC₁
  obtain ⟨Wₜ, hWt⟩ := Filter.eventually_atTop.mp (thresholds_for_shell C hC)
  obtain ⟨Dₜ, hDt⟩ := Filter.eventually_atTop.mp (window_deterministic_cap (c := 1) hC zero_lt_one hgw)
  let V₀ := max Vₛ Wₜ
  refine ⟨K, C, max Dₛ Dₜ, V₀, hK, hC, hDₛ.trans (le_max_left _ _),
    hVₛ.trans (le_max_left _ _), ?_⟩
  intro D η θ ρ R T b U hD hηlow hKη hη4 hθ hθ2 hρ hρ2 hθρ hρdiff hR hb hU hbudget hmass hcond hsieve
  have hDs := (le_max_left _ _).trans hD
  have hD0 := (Real.exp_pos 2).trans_le (hDₛ.trans hDs)
  have hη : 0 < η := (one_div_pos.mpr hD0).trans_le hηlow
  let A := max V₀ ((5200 + 2 * C + 128 * Real.log (1 / η)) ^ 2)
  let V := ⌈A⌉₊
  let I := Finset.Icc V ⌊4 * D⌋₊
  have hA : 0 ≤ A := (sq_nonneg _).trans (le_max_right _ _)
  have hWlo (W : ℕ) (hW : W ∈ I) : A ≤ (W : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hW).1)
  have hWhi (W : ℕ) (hW : W ∈ I) : (W : ℝ) ≤ 4*D :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hW).2).trans (Nat.floor_le (by positivity))
  have hstop (W : ℕ) (hW : W ∈ I) : ∃ k : ℕ,
      4 ≤ k ∧ H (η * ((k : ℝ) * (D / W))) ≤ (k : ℝ) - 2 ∧
      C₁ ≤ Real.log (W : ℝ) - ρ * (k : ℝ) :=
    hS D η W ρ hDs hη hKη hη4
      ((le_max_left Vₛ Wₜ).trans ((le_max_left _ _).trans (hWlo W hW))) (hWhi W hW) hρdiff
  let J (W : ℕ) := if h : W ∈ I then (hstop W h).choose else 0
  have hc (q) (hq : q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (t : ℝ) (ht : t ∈ Set.Icc T (T+b)) :
      Yval q χ η t - 4 * U ≤ 4 * D :=
    hDt D ((le_max_right _ _).trans hD) η U t hηlow hη4 hU q χ (hcond q hq t ht).1 hχ (hcond q hq t ht).2
  have hbnd := translated_moment_of_shells (V := V) hG hgw hR hb hD0 hU hθ hθ2 hρ hρ2 hθρ
    hη hη4 hbudget hmass hcond hc hsieve J
  have hbnd' : windowAverage R T b (reciprocalWindow η U) ≤ b * Real.exp (2 * ((V : ℝ) + 1)) +
      Real.exp 2 * (2 * Real.pi ^ 3 * b) * (4 * D + 1) ^ 3 := by
    apply hbnd
    intro W hW
    have hspec := (hstop W hW).choose_spec
    have hwI : W ∈ I := hW
    have heJ : J W = (hstop W hwI).choose := dite_eq_left hwI
    rw [← heJ] at hspec
    obtain ⟨h4, hH, hgap⟩ := hspec
    have hW1 : (1 : ℝ) ≤ W := hVₛ.trans ((le_max_left Vₛ Wₜ).trans ((le_max_left _ _).trans (hWlo W hW)))
    have hWpos : 0 < W := by exact_mod_cast zero_lt_one.trans_le hW1
    have hk0 : 0 < J W := by omega
    have hJlog : (J W : ℝ) ≤ Real.log (W : ℝ) := by
      nlinarith only [hgap, hC₁, mul_nonneg (sub_nonneg.mpr hρ) (Nat.cast_nonneg (J W))]
    obtain ⟨hsmall, hσ0, herr⟩ := hWt W ((le_max_right Vₛ Wₜ).trans ((le_max_left _ _).trans (hWlo W hW)))
      η (J W) hη hη4 hJlog hk0 ((le_max_right _ _).trans (hWlo W hW))
    refine ⟨hWpos, h4, hJlog.trans (Real.log_le_self (le_trans zero_le_one hW1)), hH, ?_, hσ0, hsmall, hgap⟩
    have hm := mul_le_mul_of_nonneg_left (show H (η * ((J W : ℝ) * (D / (W : ℝ)))) ≤ (J W : ℝ) by linarith only [hH])
      (show 0 ≤ 250 + 2 * C by linarith)
    linarith only [herr, hm]
  refine hbnd'.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb.le) le_rfl)
  have hceil : (V : ℝ) < A + 1 := Nat.ceil_lt_add_one hA
  linarith




end


section

open MeasureTheory Filter

private lemma window_shift_eventually {a c E : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c) (hE : 0 < E) :
    ∀ᶠ X : ℝ in atTop, 1 / (c * X) ≤ E * X ^ (-a) / Real.log X ∧
      E * X ^ (-a) / Real.log X ≤ 1 / 4 := by
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr ha1)).bound (mul_pos hc hE)
  have hsmall : Tendsto (fun X : ℝ => E * X ^ (-a) / Real.log X) atTop (nhds 0) := by
    exact ((tendsto_const_nhds (x := E)).mul (tendsto_rpow_neg_atTop ha)).div_atTop Real.tendsto_log_atTop
  filter_upwards [hlog, eventually_gt_atTop (1 : ℝ),
    hsmall.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with X hlo hX hhi
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hLX := Real.log_pos hX
  simp only [Real.norm_eq_abs, abs_of_pos hLX, abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hlo
  refine ⟨(div_le_div_iff₀ (mul_pos hc hX0) hLX).mpr ?_, hhi⟩
  have he : X ^ (1-a) = X * X ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  rw [he] at hlo
  linarith only [hlo, show c * E * (X * X ^ (-a)) = E * X ^ (-a) * (c*X) by ring]

lemma reciprocalWindow_zero_shift (hG : DirichletGRH) {η U : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖(DirichletCharacter.LFunction χ (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ^ 2 =
      Real.exp (8 * U) * reciprocalWindow η U q χ t := by
  have hL := CriticalEndpointDirichletMoment_aux.LFunction_ne_zero_of_GRH hG χ hη hη4 (t := t)
  rw [reciprocalWindow, dite_eq_right (NeZero.ne q), ← Real.exp_add]
  rw [show 8*U + 2*(CriticalEndpointDirichletMoment_aux.Yval q χ η t - 4*U) =
    2 * CriticalEndpointDirichletMoment_aux.Yval q χ η t by ring]
  rw [two_mul, Real.exp_add, CriticalEndpointDirichletMoment_aux.Yval, Real.exp_neg,
    Real.exp_log (norm_pos_iff.mpr hL), norm_inv, sq] <;> norm_num

private lemma window_geometry {X Δ b R : ℝ} (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hb : 1 ≤ b)
    (hR : R = Real.exp (Δ * X)) (hwidth : b ≤ Real.exp ((1/2-Δ) * X)) :
    Δ * X ≤ Real.log (R*b) ∧ Real.log (R*b) ≤ X/2 ∧
      Real.exp ((1+2*Δ) * Real.log (R*b)) ≤ R^2 * b := by
  have hR0 : 0 < R := hR ▸ Real.exp_pos _
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hLR : Real.log R = Δ * X := by rw [hR, Real.log_exp]
  have hLb := Real.log_nonneg hb
  have hLbhi := (Real.log_le_iff_le_exp hb0).mpr hwidth
  have hD : Real.log (R*b) ≤ X/2 := by rw [Real.log_mul hR0.ne' hb0.ne', hLR]; linarith
  refine ⟨by rw [Real.log_mul hR0.ne' hb0.ne', hLR]; linarith, hD, ?_⟩
  apply (Real.le_log_iff_exp_le (mul_pos (pow_pos hR0 _) hb0)).mp
  have h := mul_le_mul_of_nonneg_left hD hΔ
  rw [Real.log_mul (pow_ne_zero _ hR0.ne') hb0.ne', Real.log_pow, hLR]
  rw [Real.log_mul hR0.ne' hb0.ne', hLR] at h ⊢
  push_cast
  nlinarith only [h]

noncomputable def windowInverseSquare (η : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ‖(DirichletCharacter.LFunction χ (((1/2+η : ℝ) : ℂ) + (t : ℂ)*Complex.I))⁻¹‖^2

lemma windowInverseSquare_eq (hG : DirichletGRH) {η U : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    windowInverseSquare η q χ t = Real.exp (8*U) * reciprocalWindow η U q χ t := by
  by_cases hq : q = 0
  · simp [windowInverseSquare, reciprocalWindow, hq]
  letI : NeZero q := ⟨hq⟩
  simpa only [windowInverseSquare, dite_eq_right hq] using
    (reciprocalWindow_zero_shift (U := U) hG hη hη4 q χ t)

lemma moment_on_conductor_window (hG : DirichletGRH) {δ k : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hk : 0 ≤ k) :
    ∃ E A : ℝ, 0 < E ∧ 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (Δ R T B : ℝ), δ/2 ≤ Δ → Δ ≤ δ → (δ-Δ)*Real.log X ≤ k →
      R = Real.exp (Δ*X) → 1 ≤ B → (∀ t ∈ Set.Icc T (T+B), |t| ≤ 2*B) →
      familyMean R (fun _ _ => 1) ≤ 1 →
      windowAverage R T B (windowInverseSquare (E * X ^ (-(1/2 + δ)) / Real.log X)) ≤
        B * Real.exp (A * (1+Real.log X)^2) * (4 * max 1 (B / Real.exp ((1/2-Δ)*X)))^8 := by
  let ρ₀ := 2 / (1+2*δ)
  let a := 1/2+δ
  let c := δ/2
  have hc : 0 < c := half_pos hδ
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hdpos : 0 < 1+2*δ := by linarith
  have hρ₀ : 1 < ρ₀ := (lt_div_iff₀ hdpos).mpr (by linarith)
  obtain ⟨K,C,D₀,V,hK,hC,hD₀,hV,hS⟩ := translated_supercritical_moment hG hρ₀
    (show 0 ≤ 8*k from mul_nonneg (by norm_num) hk)
  obtain ⟨A,hA,habs⟩ := window_bound_absorb C V hC.le (zero_le_one.trans hV)
  let E := 2*K*c ^ (-a)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,A,hE,hA,?_⟩
  have hcX : Tendsto (fun X : ℝ => c*X) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
  have hcs : Tendsto (fun X : ℝ => c^2*X) atTop atTop := Tendsto.const_mul_atTop (pow_pos hc _) tendsto_id
  filter_upwards [window_shift_eventually ha ha1 hc hE, eventually_ge_atTop (2:ℝ),
    hcX.eventually_ge_atTop D₀, hcX.eventually_ge_atTop (Real.log 8),
    hcs.eventually_ge_atTop 1] with X hη hX hD₀X h8 hsqrt
  intro Δ R T B hΔlo hΔhi hkX heR hB ht hmass
  let H := Real.exp ((1/2-Δ)*X)
  let b := min B H
  let D := Real.log (R*b)
  have hX0 : 0 < X := by linarith
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg (by linarith) hX0.le)
  have hb : 1 ≤ b := le_min hB hH
  have hbB : b ≤ B := min_le_left _ _
  have hbH : b ≤ H := min_le_right _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hΔ : 0 ≤ Δ := hc.le.trans hΔlo
  have hR : 0 < R := heR ▸ Real.exp_pos _
  obtain ⟨hDlow,hDhi,hbudget⟩ := window_geometry hX0.le hΔ hb heR hbH
  have hcl : c*X ≤ D := (mul_le_mul_of_nonneg_right hΔlo hX0.le).trans hDlow
  have hD : D₀ ≤ D := hD₀X.trans hcl
  have hD2 : (2 : ℝ) ≤ D :=
    (show (2 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)]).trans (hD₀.trans hD)
  have hs : Real.sqrt X ≤ D := by
    refine le_trans ((Real.sqrt_le_left (mul_nonneg hc.le hX0.le)).mpr ?_) hcl
    change 1 ≤ c^2*X at hsqrt
    nlinarith only [mul_le_mul_of_nonneg_right hsqrt hX0.le]
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hDη := (one_div_le_one_div_of_le (mul_pos hc hX0) hcl).trans hη.1
  have hthresh := window_eta_threshold (by linarith : 1 < X) hc ha.le hK0.le hcl hs
  have hao : -1 / ρ₀ = -a := by dsimp [ρ₀,a]; field_simp [hdpos.ne'] <;> ring
  have hηth : K * D ^ (-1 / ρ₀) / Real.log D ≤ E * X ^ (-a) / Real.log X := by
    rw [hao]
    exact hthresh
  have hθ : 0 < 1+2*Δ := by linarith
  have hθ2 : 1+2*Δ ≤ 2 := by linarith
  have hρ : 1 ≤ 2/(1+2*Δ) := (one_le_div hθ).mpr hθ2
  have hρ2 : 2/(1+2*Δ) ≤ 2 := (div_le_iff₀ hθ).mpr (by linarith)
  have hdiff := window_stopping_ratio hΔ hΔhi hX (by linarith : 1 ≤ D) hDhi hk
    ((le_div_iff₀ hLX).mpr hkX)
  have hU : 0 ≤ Real.log (B/b) + Real.log 4 := add_nonneg
    (Real.log_nonneg ((one_le_div hb0).mpr hbB)) (Real.log_nonneg (by norm_num))
  have hcond (q : ℕ) (hq : q ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊) (t : ℝ) (htt : t ∈ Set.Icc T (T+B)) :
      3 ≤ q ∧ Real.log ((q : ℝ) * (2+|t|)) ≤ D + (Real.log (B/b) + Real.log 4) := by
    have h8R : (8:ℝ) ≤ R := by
      rw [heR]
      exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<8)).mp
        (h8.trans (mul_le_mul_of_nonneg_right hΔlo hX0.le))
    have hf : 3 ≤ ⌊R / 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
    have hq' := Finset.mem_Ioc.mp hq
    have hq3 : 3 ≤ q := by omega
    refine ⟨hq3, ?_⟩
    have hqR : (q : ℝ) ≤ R := (Nat.cast_le.mpr hq'.2).trans (Nat.floor_le hR.le)
    exact (conductor_on_window (by exact_mod_cast (by omega : 0 < q)) hqR (hb.trans hbB)
      hb0 (ht t htt)).trans_eq (add_assoc _ _ _)
  have hraw := hS D _ (1+2*Δ) _ R T B _ hD hDη hηth hη.2 hθ hθ2 hρ hρ2
    (by field_simp [hθ.ne']) hdiff hR hB0 hU (hbudget.trans (mul_le_mul_of_nonneg_left hbB (sq_nonneg R)))
    hmass hcond (translated_family_sieve hR hB0 T)
  have hL := Real.log_le_log (by linarith : 0 < D) (by linarith : D ≤ X)
  have h0 : 0 ≤ 1 + Real.log D := by linarith [Real.log_nonneg (by linarith : 1 ≤ D)]
  have hupper := (hraw.trans (habs D _ B hD2 hDη hη.2 hB0.le)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith : 1+Real.log D ≤ 1+Real.log X) 2)
        hA.le)) hB0.le)
  let U := Real.log (B/b) + Real.log 4
  have hratio : B/b = max 1 (B/H) := by
    by_cases hBH : B ≤ H
    · rw [show b = B from min_eq_left hBH, div_self hB0.ne',
        max_eq_left ((div_le_one (Real.exp_pos _)).mpr hBH)]
    · have hHB : H ≤ B := le_of_not_ge hBH
      rw [show b = H from min_eq_right hHB, max_eq_right ((one_le_div (Real.exp_pos _)).mpr hHB)]
  have hpow : Real.exp (8*U) = (4 * max 1 (B/H))^8 := by
    have he : Real.exp U = 4 * max 1 (B/H) := by
      dsimp only [U]
      rw [Real.exp_add, Real.exp_log (div_pos hB0 hb0), Real.exp_log (by norm_num : (0:ℝ)<4),
        hratio, mul_comm]
    exact (by simpa using Real.exp_nat_mul U 8 : Real.exp (8*U) = (Real.exp U)^8).trans (congrArg (·^8) he)
  have hηpos := (one_div_pos.mpr (mul_pos hc hX0)).trans_le hη.1
  have hefun : windowInverseSquare (E * X ^ (-a) / Real.log X) =
      fun q χ t => Real.exp (8*U) * reciprocalWindow (E * X ^ (-a) / Real.log X) U q χ t := by
    funext q χ t
    exact windowInverseSquare_eq hG hηpos hη.2 q χ t
  change windowAverage R T B (windowInverseSquare (E * X ^ (-a) / Real.log X)) ≤ _
  rw [hefun, window_avg_scale]
  refine (mul_le_mul_of_nonneg_left hupper (Real.exp_nonneg _)).trans_eq ?_
  rw [hpow, mul_comm]

private lemma sum_window_tail (k n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i-k) ≤ (k : ℝ) + 2 := by
  have hhead (m : ℕ) (hm : m ≤ k) :
      (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i-k)) = m := by
    calc _ = ∑ _i ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => by
              rw [Nat.sub_eq_zero_of_le ((Finset.mem_range.mp hi).le.trans hm), pow_zero]
      _ = _ := by simp
  by_cases hn : n ≤ k
  · rw [hhead n hn]
    linarith [show (n : ℝ) ≤ k by exact_mod_cast hn]
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    rw [Finset.sum_range_add, hhead k le_rfl]
    apply add_le_add le_rfl
    simp only [Nat.add_sub_cancel_left]
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range v) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    norm_num at h
    exact h

lemma integral_from_window_shells {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ t, 0 ≤ f t)
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (hcentral : (∫ t in (-1 : ℝ)..1, f t) ≤ M)
    (hshell : ∀ j : ℕ,
      (∫ t in (-(2 : ℝ)^(j+1))..(-(2 : ℝ)^j), f t) +
        (∫ t in (2 : ℝ)^j..(2 : ℝ)^(j+1), f t) ≤ M * (1/2 : ℝ)^(j-k)) :
    Integrable f ∧ (∫ t : ℝ, f t) ≤ M * ((k : ℝ)+3) := by
  have hpartial (n : ℕ) : (∫ t in (-(2 : ℝ)^n)..((2 : ℝ)^n), f t) ≤
      M + M * ∑ j ∈ Finset.range n, (1/2 : ℝ)^(j-k) := by
    induction n with
    | zero => simpa using hcentral
    | succ n ih =>
      have hsplit : (∫ t in (-(2 : ℝ)^(n+1))..((2 : ℝ)^(n+1)), f t) =
          (∫ t in (-(2 : ℝ)^(n+1))..(-(2 : ℝ)^n), f t) +
          (∫ t in (-(2 : ℝ)^n)..((2 : ℝ)^n), f t) +
          (∫ t in (2 : ℝ)^n..((2 : ℝ)^(n+1)), f t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      rw [hsplit, Finset.sum_range_succ]
      linarith only [ih, hshell n]
  have hpartial' (n : ℕ) : (∫ t in (-(2 : ℝ)^n)..((2 : ℝ)^n), f t) ≤ M * ((k : ℝ)+3) :=
    (hpartial n).trans (by linarith only [mul_le_mul_of_nonneg_left (sum_window_tail k n) hM])
  have htop : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbot : Tendsto (fun n : ℕ => -(2 : ℝ)^n) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  have hi : Integrable f := integrable_of_intervalIntegral_norm_bounded (M * ((k : ℝ)+3))
    (fun n => hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hbot htop
    (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hpartial' n)
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral hi hbot htop)
    (Eventually.of_forall hpartial')⟩

lemma kernel_shell_majorant (k j : ℕ) {t d u C : ℝ}
    (hd : (20 * (2 : ℝ)^k)⁻¹ ≤ d) (hu : 0 ≤ u)
    (hC : u*(1+|t|)*(1+d*|t|)^10 ≤ C) (ht : (2 : ℝ)^j ≤ |t|) :
    u ≤ C * 20^9 / ((2 : ℝ)^j * ((2 : ℝ)^(j-k))^9) := by
  let r := (2 : ℝ)^(j-k)
  let z := 1+d*|t|
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hz : 1 ≤ z := le_add_of_nonneg_right (mul_nonneg hd0 (abs_nonneg _))
  have hr : r ≤ 20*z := by
    by_cases h : j ≤ k
    · simp only [r, Nat.sub_eq_zero_of_le h, pow_zero]
      linarith
    · have he : (2 : ℝ)^j = r * (2 : ℝ)^k := by
        dsimp only [r]
        rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ j)]
      have hp : r ≤ (20 * (2 : ℝ)^k)⁻¹ * |t| * 20 := by
        rw [he] at ht
        calc r = (20 * (2 : ℝ)^k)⁻¹ * (r * (2 : ℝ)^k) * 20 := by field_simp
          _ ≤ _ := by gcongr
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (abs_nonneg t))
        (by norm_num : (0 : ℝ) ≤ 20)
      dsimp [z]
      linarith only [hp, hh]
  apply (le_div_iff₀ (by positivity)).mpr
  change u * ((2 : ℝ)^j * r^9) ≤ C * 20^9
  have ht' : (2 : ℝ)^j ≤ 1+|t| := by linarith
  have h9 : z^9 ≤ z^10 := pow_le_pow_right₀ hz (by decide)
  calc _ ≤ u * ((1+|t|) * (20*z)^9) := by gcongr
    _ = 20^9 * ((u*(1+|t|))*z^9) := by ring
    _ ≤ 20^9 * ((u*(1+|t|))*z^10) := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ 20^9)).trans_eq (mul_comm _ _)

lemma integrate_kernel_from_dyadic_energy (k : ℕ) {d C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hd : (20*(2 : ℝ)^k)⁻¹ ≤ d) (w f : ℝ → ℝ) (hw : Continuous w) (hf : Continuous f)
    (hw0 : ∀ t, 0 ≤ w t) (hf0 : ∀ t, 0 ≤ f t)
    (hwdec : ∀ t, w t*(1+|t|)*(1+d*|t|)^10 ≤ C)
    (hmain : (∫ t in (-1 : ℝ)..1, f t) ≤ P)
    (hshell : ∀ j : ℕ, let B := (2 : ℝ)^j; let r := (2 : ℝ)^(j-k);
      (∫ t in (-2*B)..(-B), f t) + (∫ t in B..2*B, f t) ≤ B*P*r^8) :
    Integrable (fun t => w t*f t) ∧ (∫ t : ℝ, w t*f t) ≤ (C*20^9*P)*((k : ℝ)+3) := by
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hloc {a b W : ℝ} (hab : a ≤ b) (hW : ∀ t ∈ Set.Icc a b, w t ≤ W) :
      (∫ t in a..b, w t*f t) ≤ W*(∫ t in a..b, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((hw.mul hf).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_right (hW t ht) (hf0 t))
  apply integral_from_window_shells (hw.mul hf) (fun t => mul_nonneg (hw0 t) (hf0 t)) (by positivity) k
  · have hW (t : ℝ) (_ : t ∈ Set.Icc (-1 : ℝ) 1) : w t ≤ C := by
      have h1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg _)
      have h2 : 1 ≤ (1+d*|t|)^10 := one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hd0 (abs_nonneg _)))
      exact (le_mul_of_one_le_right (hw0 _) h1).trans
        ((le_mul_of_one_le_right (mul_nonneg (hw0 _) (zero_le_one.trans h1)) h2).trans (hwdec t))
    exact (hloc (by norm_num) hW).trans ((mul_le_mul_of_nonneg_left hmain hC).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (by norm_num)) hP))
  · intro j
    let B := (2 : ℝ)^j
    let r := (2 : ℝ)^(j-k)
    let W := C*20^9/(B*r^9)
    have hb0 : 0 < B := by dsimp [B]; positivity
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hwlt (t : ℝ) (ht : B ≤ |t|) : w t ≤ W :=
      kernel_shell_majorant k j hd (hw0 t) (hwdec t) ht
    have hneg := hloc (show -2*B ≤ -B by linarith) (fun t ht =>
      hwlt t ((le_neg.mp (by linarith only [ht.2] : t ≤ -B)).trans (neg_le_abs t)))
    have hpos := hloc (show B ≤ 2*B by linarith) (fun t ht => hwlt t (ht.1.trans (le_abs_self _)))
    have hjoin := add_le_add hneg hpos
    rw [← mul_add] at hjoin
    have hW0 : 0 ≤ W := by dsimp [W]; positivity
    have h := hjoin.trans (mul_le_mul_of_nonneg_left (hshell j) hW0)
    have hB : (2 : ℝ)^(j+1) = 2*B := by rw [pow_succ, mul_comm]
    rw [hB, ← neg_mul]
    change _ ≤ C*20^9*P*(1/2:ℝ)^(j-k)
    refine h.trans_eq ?_
    rw [one_div, inv_pow]
    change (C*20^9/(B*r^9)) * (B*P*r^8) = C*20^9*P*r⁻¹
    field_simp [hb0.ne', hr0.ne'] <;> ring

noncomputable def windowEnergy (R η t : ℝ) :=
  familyMean R (fun q χ => windowInverseSquare η q χ t)

lemma continuous_window_inverse (hG : DirichletGRH) {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4)
    (q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (windowInverseSquare η q χ) := by
  have he (t : ℝ) : windowInverseSquare η q χ t = reciprocalWindow η 0 q χ t := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using (windowInverseSquare_eq (U := 0) hG hη hη4 q χ t)
  rw [show windowInverseSquare η q χ = reciprocalWindow η 0 q χ from funext he]
  exact continuous_reciprocalWindow hG hη hη4 q χ

lemma continuous_window_energy (hG : DirichletGRH) {R η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) :
    Continuous (windowEnergy R η) := by
  let P (q : ℕ) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  have hrow (q : ℕ) : Continuous (fun t : ℝ => ∑ χ ∈ P q, windowInverseSquare η q χ t) :=
    continuous_finsetSum (P q) fun χ _ => continuous_window_inverse hG hη hη4 q χ
  have hsum : Continuous (fun t : ℝ => ∑ q ∈ Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊,
      ((q : ℝ) / q.totient) * ∑ χ ∈ P q, windowInverseSquare η q χ t) :=
    continuous_finsetSum _ fun q _ => (hrow q).const_mul ((q : ℝ) / q.totient)
  exact hsum.const_mul (1 / R^2)

lemma integral_window_energy (hG : DirichletGRH) {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4)
    (R T B : ℝ) : (∫ t in T..T+B, windowEnergy R η t) = windowAverage R T B (windowInverseSquare η) := by
  unfold windowEnergy windowAverage familyMean
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    exact fun χ _ => (continuous_window_inverse hG hη hη4 q χ).intervalIntegrable _ _
  · intro q _
    exact (continuous_const.mul (continuous_finsetSum _ fun χ _ =>
      continuous_window_inverse hG hη hη4 q χ)).intervalIntegrable _ _

lemma kernel_weighted_window_moment (hG : DirichletGRH) {η R H P d C : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1/4) (hP : 0 ≤ P) (k : ℕ) (hk : (2:ℝ)^k ≤ H)
    (hd : (20*(2:ℝ)^k)⁻¹ ≤ d) (hC : 0 ≤ C) (w : ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ t, 0 ≤ w t) (hwdec : ∀ t, w t*(1+|t|)*(1+d*|t|)^10 ≤ C)
    (hmoment : ∀ T B : ℝ, 1 ≤ B → (∀ t ∈ Set.Icc T (T+B), |t| ≤ 2*B) →
      windowAverage R T B (windowInverseSquare η) ≤ B*P*(4*max 1 (B/H))^8) :
    Integrable (fun t => w t * windowEnergy R η t) ∧
      (∫ t : ℝ, w t * windowEnergy R η t) ≤ (C*20^9*(2*4^8*P))*((k : ℝ)+3) := by
  have hH : 1 ≤ H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hk
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hf := continuous_window_energy (R := R) hG hη hη4
  have hf0 (t : ℝ) : 0 ≤ windowEnergy R η t := by
    unfold windowEnergy familyMean
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro χ _
    change 0 ≤ windowInverseSquare η q χ t
    by_cases hq : q = 0
    · simp [windowInverseSquare, hq]
    · simp only [windowInverseSquare, dite_eq_right hq]
      exact sq_nonneg _
  have hloc (T B : ℝ) (hB : 1 ≤ B) (ht : ∀ t ∈ Set.Icc T (T+B), |t| ≤ 2*B) :
      (∫ t in T..T+B, windowEnergy R η t) ≤ B*P*(4*max 1 (B/H))^8 := by
    rw [integral_window_energy hG hη hη4]
    exact hmoment T B hB ht
  apply integrate_kernel_from_dyadic_energy k hC (by positivity) hd w _ hw hf hw0 hf0 hwdec
  · have hleft := hloc (-1) 1 le_rfl (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hright := hloc 0 1 le_rfl (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hratio := max_eq_left ((div_le_one hH0).mpr hH : (1 : ℝ)/H ≤ 1)
    rw [hratio] at hleft hright
    norm_num only [neg_add_cancel, zero_add, one_mul, mul_one] at hleft hright
    have hsum := add_le_add hleft hright
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)] at hsum
    exact hsum.trans_eq (by ring)
  · intro j
    let B := (2:ℝ)^j
    let r := (2:ℝ)^(j-k)
    have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
    have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
    have hrel : B ≤ r * H := by
      calc B ≤ (2:ℝ)^((j-k)+k) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = r * (2:ℝ)^k := pow_add _ _ _
        _ ≤ r * H := mul_le_mul_of_nonneg_left hk (by positivity)
    have hratio := max_le hr ((div_le_iff₀ hH0).mpr hrel)
    have hbound := pow_le_pow_left₀ (by positivity : 0 ≤ 4*max 1 (B/H))
      (mul_le_mul_of_nonneg_left hratio (by norm_num : (0:ℝ)≤4)) 8
    have hleft := hloc (-2*B) B hB (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hright := hloc B B hB (fun t ht => abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [show -2*B+B = -B by ring] at hleft
    rw [show B+B = 2*B by ring] at hright
    have hc := mul_le_mul_of_nonneg_left hbound (mul_nonneg (zero_le_one.trans hB) hP)
    exact (add_le_add (hleft.trans hc) (hright.trans hc)).trans_eq (by dsimp only [B, r]; ring)

noncomputable def boxKernelNorm (d η t : ℝ) :=
  ‖boxMellin d 10 (((1/2+η:ℝ):ℂ) + (t:ℂ)*Complex.I)‖

lemma boxKernelNorm_bounds {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) :
    Continuous (boxKernelNorm d η) ∧ ∀ t, boxKernelNorm d η t*(1+|t|)*(1+d*|t|)^10 ≤ 3*3^10 := by
  let s (t : ℝ) : ℂ := ((1/2+η:ℝ):ℂ)+(t:ℂ)*Complex.I
  have hs (t : ℝ) : 1/2 ≤ (s t).re := by simpa [s] using hη
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hn : s t ≠ 0 := by intro h; have he := hs t; rw [h] at he; norm_num at he
    have hsc : Continuous s := by unfold s; fun_prop
    exact ((boxMellin_differentiableAt hd _ hn).continuousAt.comp hsc.continuousAt).norm
  · intro t
    simpa [s, boxKernelNorm] using boxMellin_vertical_decay hd 10 (hs t)

lemma boxKernelNorm_integral {η d : ℝ} (hη : 0 ≤ η) (k : ℕ) (hd : (20*(2:ℝ)^k)⁻¹ ≤ d) :
    Integrable (boxKernelNorm d η) ∧ (∫ t : ℝ, boxKernelNorm d η t) ≤
      (3*3^10*20^9*2)*((k:ℝ)+3) := by
  have hd0 : 0 < d := (by positivity : 0 < (20*(2:ℝ)^k)⁻¹).trans_le hd
  obtain ⟨hw,hdec⟩ := boxKernelNorm_bounds hd0 hη
  have h := integrate_kernel_from_dyadic_energy k (C := 3*3^10) (P := 2) (by norm_num)
    (by norm_num) hd (boxKernelNorm d η) (fun _ => 1) hw continuous_const (fun _ => norm_nonneg _)
    (fun _ => zero_le_one) hdec (by norm_num) (by
      intro j
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hpow : (1:ℝ) ≤ ((2:ℝ)^(j-k))^8 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2:ℝ)^j)])
  simpa only [mul_one] using h

lemma box_inverse_family_moment (hG : DirichletGRH) {δ v : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hv : 0 ≤ v) :
    ∃ E A : ℝ, 0 < E ∧ 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (Δ R : ℝ), δ/2 ≤ Δ → Δ ≤ δ → (δ-Δ)*Real.log X ≤ v → R = Real.exp (Δ*X) →
      familyMean R (fun _ _ => 1) ≤ 1 → ∀ (k : ℕ) (d : ℝ),
      (2:ℝ)^k ≤ Real.exp ((1/2-Δ)*X) → (20*(2:ℝ)^k)⁻¹ ≤ d →
      let η := E*X^(-(1/2+δ))/Real.log X
      (0 < η ∧ η ≤ 1/4) ∧ Integrable (fun t => boxKernelNorm d η t * windowEnergy R η t) ∧
        (∫ t : ℝ, boxKernelNorm d η t * windowEnergy R η t) ≤
          (3*3^10*20^9*(2*4^8*Real.exp (A*(1+Real.log X)^2)))*((k:ℝ)+3) := by
  obtain ⟨E,A,hE,hA,hw⟩ := moment_on_conductor_window hG hδ hδ' hv
  refine ⟨E,A,hE,hA,?_⟩
  filter_upwards [hw, window_shift_eventually (a := 1/2+δ) (c := 1) (by linarith) (by linarith)
    zero_lt_one hE, eventually_gt_atTop (0:ℝ)] with X hwin hshift hX
  intro Δ R hΔlo hΔhi hgap hR hmass k d hk hd
  have hη := (one_div_pos.mpr (mul_pos zero_lt_one hX)).trans_le hshift.1
  have hd0 : 0 < d := (by positivity : 0 < (20*(2:ℝ)^k)⁻¹).trans_le hd
  obtain ⟨hc, hdec⟩ := boxKernelNorm_bounds hd0 hη.le
  exact ⟨⟨hη,hshift.2⟩, kernel_weighted_window_moment hG hη hshift.2 (Real.exp_nonneg _)
    k hk hd (by norm_num) _ hc (fun _ => norm_nonneg _) hdec
    (fun T B hB ht => hwin Δ R T B hΔlo hΔhi hgap hR hB ht hmass)⟩

end

-- Individual bounds

section

open CriticalEndpointDirichletMoment_aux

lemma individual_prime_line {C D η t : ℝ} (hgw : WindowPrimeEnvelope C)
    (hD_pos : 0 < D) (hh : 1 ≤ Real.log D) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hχ : χ.IsPrimitive) :
    Yval q χ η t ≤ Real.log ((q : ℝ) * (2 + |t|)) * H (η * Real.log D) / Real.log D +
      (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) +
      64 * Real.log (1 / η) + (200 + 2 * C) + (250 + 2 * C) * H (η * Real.log D) := by
  have hgw' := hgw hη hη4 hh χ hq hχ (le_refl (Real.log ((q : ℝ) * (2 + |t|))))
  have hsum_inv_sqrt : ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt D := by
    have hsub : primeIoc 0 (Real.log D) ⊆ Finset.Icc 1 ⌊D⌋₊ := by
      intro p hp
      have hmem := mem_primeIoc.mp hp
      have hp_le : (p : ℝ) ≤ D := by
        have := (Real.log_le_iff_le_exp (by exact_mod_cast hmem.1.pos)).mp hmem.2.2
        rwa [Real.exp_log hD_pos] at this
      exact Finset.mem_Icc.mpr ⟨hmem.1.one_le, (Nat.le_floor_iff hD_pos.le).mpr hp_le⟩
    have htele : ∀ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) ≤
        2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hs1 : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
      have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
      rw [div_le_iff₀ hsn]
      nlinarith
    calc ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) :=
          Finset.sum_le_sum htele
      _ = 2 * Real.sqrt (⌊D⌋₊ : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          have hIco : Finset.Icc 1 ⌊D⌋₊ = Finset.Ico 1 (⌊D⌋₊ + 1) := by ext n; simp
          rw [hIco]
          have h1le : 1 ≤ ⌊D⌋₊ + 1 := by omega
          have h := Finset.sum_Ico_sub (f := fun n : ℕ => Real.sqrt ((n : ℝ) - 1)) h1le
          have heq : ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) =
              ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (((n + 1 : ℕ) : ℝ) - 1) - Real.sqrt ((n : ℝ) - 1)) := by
            apply Finset.sum_congr rfl; intro n _
            have hn' : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
            rw [hn']
          rw [heq, h]
          have h0 : Real.sqrt ((1 : ℝ) - 1) = 0 := by norm_num
          have htop : (((⌊D⌋₊ + 1 : ℕ) : ℝ) - 1) = (⌊D⌋₊ : ℝ) := by push_cast; ring
          rw [htop]; push_cast; rw [h0]; ring
      _ ≤ 2 * Real.sqrt D := by
          gcongr; exact Nat.floor_le hD_pos.le
  have hH_nn : 0 ≤ H (η * Real.log D) := (H_pos (by positivity)).le
  have hsum_le :
      (-(∑ p ∈ primeIoc 0 (Real.log D),
        ((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤
      (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) := by
    rw [Complex.neg_re, Complex.re_sum]
    let g : ℕ → ℝ := fun p =>
      (((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)).re
    calc -(∑ p ∈ primeIoc 0 (Real.log D), g p)
        ≤ |∑ p ∈ primeIoc 0 (Real.log D), g p| := neg_le_abs _
      _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), |g p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), (4 + 18 * H (η * Real.log D)) * (1 / Real.sqrt (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          dsimp only [g]
          apply (Complex.abs_re_le_norm _).trans
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hphase : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmem.1.ne_zero), ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by exact_mod_cast hmem.1.pos.le)]
            have : ((Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hphase, mul_one]
          have hwnn : 0 ≤ gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) :=
            div_nonneg (gwWeight_nonneg hmem.2.1.le hmem.2.2 hη) (Real.sqrt_nonneg _)
          rw [abs_of_nonneg hwnn]
          apply (mul_le_of_le_one_right hwnn (χ.norm_le_one _)).trans
          have hwb := gwWeight_bound (by linarith) hmem.2.1 hmem.2.2 hη (by linarith)
          have hexp1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hη, hmem.2.1])
          have hv0 : 0 ≤ Real.log (p : ℝ) / Real.log D := div_nonneg hmem.2.1.le (by linarith)
          have hv1 : Real.log (p : ℝ) / Real.log D ≤ 1 := (div_le_one (by linarith)).mpr hmem.2.2
          have hprod1 : (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) ≤ 1 := by
            nlinarith only [hv0, hv1]
          have hwb' : gwWeight η (Real.log D) (Real.log (p : ℝ)) ≤ 4 + 18 * H (η * Real.log D) := by
            have hre : 18 * (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) * H (η * Real.log D) =
                18 * ((Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D)) * H (η * Real.log D) := by ring
            rw [hre] at hwb
            nlinarith only [hwb, hexp1, hprod1, hH_nn]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hwb' (Real.sqrt_nonneg _)
      _ = (4 + 18 * H (η * Real.log D)) * ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) :=
          mul_le_mul_of_nonneg_left hsum_inv_sqrt (by linarith only [hH_nn])
  linarith only [hgw', hsum_le]

lemma individual_line_fixed_bandwidth {C X t : ℝ} (hgw : WindowPrimeEnvelope C)
    (hX : 0 < X) (hlog : 4 ≤ Real.log X) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hχ : χ.IsPrimitive) :
    Yval q χ (1 / Real.log X) t ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H 1 / Real.log X +
      (4 + 18 * H 1) * (2 * Real.sqrt X) + 64 * Real.log (Real.log X) +
      (200 + 2 * C) + (250 + 2 * C) * H 1 := by
  have hp : 0 < Real.log X := by linarith
  have he := individual_prime_line hgw hX (by linarith : 1 ≤ Real.log X)
    (one_div_pos.mpr hp) ((div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)).mpr (by linarith))
    (t := t) χ hq hχ
  simpa only [one_div_mul_cancel hp.ne', one_div_one_div] using he

end

section
open ArithmeticFunction Complex
open scoped ArithmeticFunction.zeta
open private NegMomentClosure.squares NegMomentClosure.square_value from
  Conjectures.NegMoments.MertensLiouvilleRhClosure

lemma moebius_twisted_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ)) s =
      (χ.LFunction s)⁻¹ := by
  rw [χ.LFunction_eq_LSeries hs]
  exact eq_inv_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)

private lemma liouville_conv_zeta :
    LSeries.convolution (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) (1 : ℕ → ℂ) =
      fun n : ℕ => (NegMomentClosure.squares n : ℂ) := by
  funext n
  rw [LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.liouville p.1 : ℂ) * 1) =
    (((ArithmeticFunction.liouville * (ζ : ArithmeticFunction ℤ)) n : ℤ) : ℂ)
  rw [ArithmeticFunction.mul_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hn := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]

private lemma squares_twisted_LSeries {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (NegMomentClosure.squares n : ℂ)) s =
      LSeries (fun n : ℕ => (χ ^ 2) (n : ZMod q)) (2 * s) := by
  classical
  let f (n : ℕ) := LSeries.term
    (fun n : ℕ => χ (n : ZMod q) * (NegMomentClosure.squares n : ℂ)) s n
  have hinj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro a b h
    exact congrArg Nat.sqrt h |> fun h' => by simpa only [Nat.sqrt_eq'] using h'
  have hsupport : Function.support f ⊆ Set.range (fun k : ℕ => k ^ 2) := by
    intro n hn
    by_contra h
    have hn0 : n ≠ 0 := by rintro rfl; exact h ⟨0, by norm_num⟩
    have hnsq : ¬IsSquare n := by
      rintro ⟨k, rfl⟩
      exact h ⟨k, pow_two _⟩
    exact hn (by simp [f, LSeries.term_of_ne_zero hn0, NegMomentClosure.square_value hn0, hnsq])
  change (∑' n : ℕ, f n) = _
  rw [← hinj.tsum_eq hsupport]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk, f]
  have hks : IsSquare (k ^ 2) := ⟨k, pow_two k⟩
  have hpow : (k : ℂ) ^ ((2 : ℂ) * s) = ((k : ℂ) ^ 2) ^ s := by
    exact Complex.natCast_cpow_natCast_mul k 2 s
  simp [f, LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero (pow_ne_zero 2 hk),
    NegMomentClosure.square_value (pow_ne_zero 2 hk), hks, MulChar.pow_apply' _ (by decide : 2 ≠ 0),
    hpow]

lemma liouville_twisted_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.liouville n : ℂ)) s =
      (χ ^ 2).LFunction (2 * s) / χ.LFunction s := by
  let lam (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)
  let ch (n : ℕ) : ℂ := χ (n : ZMod q)
  have hla : LSeriesSummable lam s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n hn
    simp [lam, ArithmeticFunction.liouville_apply hn, norm_pow]
  have hchi := χ.LSeriesSummable_of_one_lt_re hs
  have htl := χ.LSeriesSummable_mul hla
  have hprod : LSeries (ch * lam) s * LSeries ch s =
      LSeries (fun n : ℕ => (χ ^ 2) (n : ZMod q)) (2 * s) := by
    rw [← LSeries_convolution' htl hchi]
    have ht := DirichletCharacter.mul_convolution_distrib χ lam (1 : ℕ → ℂ)
    have hc : LSeries.convolution (ch * lam) ch =
        ch * (fun n : ℕ => (NegMomentClosure.squares n : ℂ)) := by
      change LSeries.convolution (ch * lam) ch = _
      simpa only [mul_one, lam, liouville_conv_zeta] using ht
    rw [hc]
    exact squares_twisted_LSeries χ s
  have hs2 : 1 < (2 * s).re := by
    rw [Complex.mul_re]
    norm_num
    linarith only [hs]
  rw [(χ ^ 2).LFunction_eq_LSeries hs2, χ.LFunction_eq_LSeries hs]
  exact (eq_div_iff (χ.LSeries_ne_zero_of_one_lt_re hs)).mpr hprod

lemma LFunction_ne_zero_on_half_plane (h : DirichletGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  by_cases hR : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hR
  · intro hz
    exact (ne_of_gt hs) (h q χ s (by linarith) (lt_of_not_ge hR) hz)

end

-- Conductor summation

noncomputable def eulerWeight (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹

lemma familyMean_le_of_bounded {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ)
    (hF : ∀ l ∈ Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊, ∀ χ : DirichletCharacter ℂ l,
      χ.IsPrimitive → F l χ ≤ B) : familyMean R F ≤ B := by
  classical
  let D := Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊
  have hcD : (D.card : ℝ) ≤ R := by
    refine le_trans (b := (⌊R⌋₊ : ℝ)) ?_ (Nat.floor_le hR.le)
    exact_mod_cast (show D.card ≤ ⌊R⌋₊ by simp [D, Nat.sub_le])
  have hl (l : ℕ) (hl : l ∈ D) :
      ((l : ℝ) / l.totient) *
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F l χ) ≤ R * B := by
    have hll := Finset.mem_Ioc.mp hl
    haveI : NeZero l := ⟨by omega⟩
    have hφ : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos l)
    let P := (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive)
    have hc : (P.card : ℝ) ≤ l.totient := by
      exact_mod_cast (Finset.card_le_univ P).trans_eq
        (CriticalEndpointDirichletMoment_aux.card_dirichletCharacter_eq_totient l)
    have hs : (∑ χ ∈ P, F l χ) ≤ (l.totient : ℝ) * B := by
      calc
        _ ≤ ∑ _χ ∈ P, B :=
          Finset.sum_le_sum fun χ hχ => hF l hl χ (Finset.mem_filter.mp hχ).2
        _ = (P.card : ℝ) * B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hB
    calc
      _ ≤ ((l : ℝ) / l.totient) * ((l.totient : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (l : ℝ) * B := by field_simp [hφ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hll.2).trans (Nat.floor_le hR.le)) hB
  unfold familyMean
  calc
    _ ≤ (1 / R ^ 2) * (∑ _l ∈ D, R * B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) (by positivity)
    _ = (1 / R ^ 2) * (D.card * (R * B)) := by simp
    _ ≤ (1 / R ^ 2) * (R * (R * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcD (mul_nonneg hR.le hB)) (by positivity)
    _ = B := by field_simp [hR.ne'] <;> ring

lemma inducedMean_le_of_twist_sq (g : ℕ → ℝ) (x : ℝ) {Q B : ℝ} {m : ℕ}
    (hQ : 0 < Q) (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hb : ∀ q : ℕ, 1 ≤ q → q ≤ ⌊Q⌋₊ → ∀ χ : DirichletCharacter ℂ q,
      ‖twist g x χ‖ ^ 2 ≤ B) : inducedMean g x Q m ≤ B := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  apply familyMean_le_of_bounded (div_pos hQ hmr) hB
  intro l hl χ _
  have hbnd := Finset.mem_Ioc.mp hl
  have hlr : (l : ℝ) ≤ Q / m :=
    (Nat.cast_le.mpr hbnd.2).trans (Nat.floor_le (div_pos hQ hmr).le)
  have hq : l * m ≤ ⌊Q⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul]
    exact (le_div_iff₀ hmr).mp hlr)
  rw [inducedEnergy, dif_pos (dvd_mul_right l m)]
  exact hb _ (Nat.mul_pos (by omega) hm) hq _

lemma variance_from_induced_means :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : ℕ → ℝ) (x Q S T : ℝ) (M : ℕ),
      2 ≤ Q → 0 ≤ S → 0 ≤ T → 1 ≤ M → M ≤ ⌊Q⌋₊ →
      (∀ m ∈ Finset.Icc 1 M, inducedMean g x Q m ≤ S * (eulerWeight m) ^ 2) →
      (∀ m ∈ Finset.Ioc M ⌊Q⌋₊, inducedMean g x Q m ≤ T * (M : ℝ)) →
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, classEnergy g x q) ≤
        K * Q * (S + T) := by
  classical
  obtain ⟨Ca, hCa⟩ := BdhSmoothShortRegrouping.2.1
  obtain ⟨Ct, hCt⟩ := BdhSmoothShortRegrouping.2.2
  let C := max 1 (max Ca Ct)
  have hC : 1 ≤ C := le_max_left _ _
  have haC : Ca ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have htC : Ct ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * C, by linarith, ?_⟩
  intro g x Q S T M hQ hS hT hM hMQ hs ht
  let w : ℕ → ℝ := fun m => ((m : ℝ) / m.totient) / (m : ℝ) ^ 2
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsmallWeight :
      (∑ m ∈ Finset.Icc 1 M,
        (eulerWeight m) ^ 2 * ((m : ℝ) / m.totient) / (m : ℝ) ^ 2) ≤ C :=
    (hCa M).trans haC
  have hsmall :
      (∑ m ∈ Finset.Icc 1 M, w m * inducedMean g x Q m) ≤ S * C := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            S * ((eulerWeight m) ^ 2 * ((m : ℝ) / m.totient) / (m : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m hm => ?_
        calc
          _ ≤ w m * (S * (eulerWeight m) ^ 2) :=
            mul_le_mul_of_nonneg_left (hs m hm) (hw m)
          _ = _ := by dsimp only [w]; ring
      _ = S * ∑ m ∈ Finset.Icc 1 M,
          (eulerWeight m) ^ 2 * ((m : ℝ) / m.totient) / (m : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ S * C := mul_le_mul_of_nonneg_left hsmallWeight hS
  have htailWeight : (∑ m ∈ Finset.Ioc M ⌊Q⌋₊, w m) ≤ C / (M : ℝ) := by
    by_cases hlt : M < ⌊Q⌋₊
    · exact (hCt M ⌊Q⌋₊ hM hlt).trans (div_le_div_of_nonneg_right htC hMr.le)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_gt hlt), Finset.sum_empty]
      exact div_nonneg (by linarith) hMr.le
  have htail :
      (∑ m ∈ Finset.Ioc M ⌊Q⌋₊, w m * inducedMean g x Q m) ≤ T * C := by
    calc
      _ ≤ ∑ m ∈ Finset.Ioc M ⌊Q⌋₊, (T * (M : ℝ)) * w m := by
        refine Finset.sum_le_sum fun m hm => ?_
        exact (mul_le_mul_of_nonneg_left (ht m hm) (hw m)).trans_eq (mul_comm _ _)
      _ = (T * (M : ℝ)) * ∑ m ∈ Finset.Ioc M ⌊Q⌋₊, w m :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (T * (M : ℝ)) * (C / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left htailWeight (mul_nonneg hT hMr.le)
      _ = T * C := by field_simp [hMr.ne'] <;> ring
  have hpartition : Finset.Icc 1 ⌊Q⌋₊ = Finset.Icc 1 M ∪ Finset.Ioc M ⌊Q⌋₊ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.Icc 1 M) (Finset.Ioc M ⌊Q⌋₊) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
  calc
    _ ≤ _ := variance_regroup g x Q hQ
    _ = 2 * Q * ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, w m * inducedMean g x Q m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by dsimp only [w]; ring
    _ ≤ 2 * Q * (S * C + T * C) := by
      rw [hpartition, Finset.sum_union hdis]
      exact mul_le_mul_of_nonneg_left (add_le_add hsmall htail) (by linarith)
    _ = (2 * C) * Q * (S + T) := by ring

def varianceCoefficient (g : ℕ → ℝ) : Prop :=
  g = (fun n => (ArithmeticFunction.moebius n : ℝ)) ∨
  g = (fun n => (ArithmeticFunction.liouville n : ℝ))

noncomputable def varianceScale (δ C x : ℝ) : ℝ :=
  Real.exp (C * (Real.log x) ^ (1 / 2 - δ) / Real.log (Real.log x))

def IndividualVarianceInput : Prop :=
  ∃ b A X0 : ℝ, 0 < b ∧ 0 < A ∧ ∀ x : ℝ, X0 ≤ x → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ x → ∀ g : ℕ → ℝ, varianceCoefficient g →
      ∀ χ : DirichletCharacter ℂ q, ‖twist g x χ‖ ^ 2 ≤
        A * x * Real.exp (b * Real.log x / Real.log (Real.log x))

def WindowVarianceInput (δ : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ C B X0 : ℝ, 0 < C ∧ 0 < B ∧ ∀ x : ℝ, X0 ≤ x → ∀ m : ℕ, 1 ≤ m →
    let Δ := δ - Real.log m / Real.log x
    δ / 2 ≤ Δ → Δ ≤ δ → (δ - Δ) * Real.log (Real.log x) ≤ k →
    ∀ g : ℕ → ℝ, varianceCoefficient g →
      inducedMean g x (x ^ δ) m ≤ (B * x * varianceScale Δ C x) * (eulerWeight m) ^ 2

section
open Complex MeasureTheory

open private NegMomentClosure.zone_nonzero from Conjectures.NegMoments.MertensLiouvilleRhClosure
open Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux

noncomputable def primitiveInverse {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (s : ℂ) : ℂ := if χ = 1 then (s - 1) * (riemannZeta₁ s)⁻¹ else (χ.LFunction s)⁻¹

noncomputable def removedFactors (q : ℕ) {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s))⁻¹

private lemma eulerPrimeFactor_gt_one {p : ℕ} (hp : p.Prime) : 1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have hs : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact_mod_cast hp.one_lt
  have hpos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (zero_lt_one.trans hs)
  apply (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs))).mpr
  linarith

lemma eulerWeight_individual {q : ℕ} (hq : 0 < q) {X : ℝ} (hX : 1 < X)
    (hqX : Real.log q ≤ X) : eulerWeight q ≤ Real.exp ((4 * Real.log 4) * X / Real.log X) := by
  classical
  have hlog := Real.log_pos hX
  have hrt := Real.sqrt_pos.mpr (zero_lt_one.trans hX)
  have hlogrt := Real.log_le_sub_one_of_pos hrt
  rw [Real.log_sqrt (zero_lt_one.trans hX).le] at hlogrt
  let S : Finset ℕ := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
  let T : Finset ℕ := q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt X)
  have hsm : (S.card : ℝ) ≤ Real.sqrt X := by
    have hsub : S ⊆ Finset.Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro p hp
      have hpair : p ∈ q.primeFactors ∧ (p : ℝ) ≤ Real.sqrt X := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpair.1).one_le,
        (Nat.le_floor_iff hrt.le).mpr hpair.2⟩
    have hcard : S.card ≤ ⌊Real.sqrt X⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (show (S.card : ℝ) ≤ ⌊Real.sqrt X⌋₊ by exact_mod_cast hcard).trans (Nat.floor_le hrt.le)
  have htotal : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    have hpos (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
    apply Real.log_le_log (Finset.prod_pos hpos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlg : (T.card : ℝ) * (Real.log X / 2) ≤ X := by
    calc
      _ = ∑ _p ∈ T, Real.log X / 2 := by simp
      _ ≤ ∑ p ∈ T, Real.log p := Finset.sum_le_sum fun p hp => by
        rw [← Real.log_sqrt (zero_lt_one.trans hX).le]
        have hpair : p ∈ q.primeFactors ∧ ¬ (p : ℝ) ≤ Real.sqrt X := Finset.mem_filter.mp hp
        exact Real.log_le_log hrt (le_of_not_ge hpair.2)
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p hp _ => Real.log_nonneg (by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      _ ≤ X := htotal.trans hqX
  have hcards : S.card + T.card = q.primeFactors.card := Finset.card_filter_add_card_filter_not _
  have hsmall := mul_le_mul_of_nonneg_right hsm hlog.le
  have hroot := mul_le_mul_of_nonneg_left hlogrt hrt.le
  have hc : (q.primeFactors.card : ℝ) * Real.log X ≤ 4 * X := by
    rw [← hcards, Nat.cast_add]
    nlinarith only [hsmall, hlg, hroot, hrt.le, Real.sq_sqrt
      (zero_lt_one.trans hX).le]
  have hW : eulerWeight q ≤ (4 : ℝ) ^ q.primeFactors.card := by
    calc
      _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => (eulerPrimeFactor_gt_one
          (Nat.prime_of_mem_primeFactors hp)).le.trans' zero_le_one) ?_
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hle : (4 : ℝ)/3 ≤ Real.sqrt (p : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith
        have hi : (Real.sqrt (p : ℝ))⁻¹ ≤ 3/4 := by
          rw [inv_eq_one_div, div_le_iff₀ hpos]
          linarith
        rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹)]
        linarith
      _ = _ := by simp
  refine hW.trans ?_
  calc
    _ = Real.exp ((q.primeFactors.card : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    _ ≤ _ := ?_
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

noncomputable def continuedTwist (liouv : Bool) {q l : ℕ} [NeZero q] [NeZero l]
    (h : l ∣ q) (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  (if liouv then ((χ.changeLevel h) ^ 2).LFunction (2 * s) else 1) *
    (primitiveInverse χ s * removedFactors q χ s)

lemma localEuler_norm {l p : ℕ} (χ : DirichletCharacter ℂ l) (hp : p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖χ (p : ZMod l) * (p : ℂ) ^ (-s)‖ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (Nat.cast_nonneg p)]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (χ.norm_le_one _)).trans (Real.rpow_le_rpow_of_exponent_le hpR (neg_le_neg hs))

lemma localEuler_ne_zero {l p : ℕ} (χ : DirichletCharacter ℂ l) (hp : p.Prime)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 - χ (p : ZMod l) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have hlt := (localEuler_norm χ hp hs).trans_lt (inv_lt_one_of_one_lt₀ hp1)
  intro hz
  rw [← sub_eq_zero.mp hz, norm_one] at hlt
  exact lt_irrefl _ hlt

lemma removedFactors_norm {l m : ℕ} (hl : l ≠ 0) (hm : m ≠ 0)
    (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖removedFactors (l * m) χ s‖ ≤ eulerWeight m := by
  classical
  let S := (l * m).primeFactors.filter fun p => ¬ p ∣ l
  let f (p : ℕ) := (1 - χ (p : ZMod l) * (p : ℂ) ^ (-s))⁻¹
  have he : removedFactors (l * m) χ s = ∏ p ∈ S, f p := by
    apply (Finset.prod_subset (Finset.filter_subset _ _) ?_).symm
    intro p hp hp'
    have hpl : p ∣ l := by by_contra h; exact hp' (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hnu : ¬ IsUnit (p : ZMod l) := by
      rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
      exact not_not.mpr hpl
    simp [f, χ.map_nonunit hnu]
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpm, hpl⟩ := Finset.mem_filter.mp hp
    rw [Nat.primeFactors_mul hl hm] at hpm
    rcases Finset.mem_union.mp hpm with hp | hp
    · exact False.elim (hpl (Nat.dvd_of_mem_primeFactors hp))
    · exact hp
  rw [he, norm_prod]
  calc
    _ ≤ ∏ p ∈ S, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hprim := Nat.prime_of_mem_primeFactors (hsub hp)
      have hpp : (1 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        simpa using (show (1 : ℝ) < p by exact_mod_cast hprim.one_lt)
      dsimp only [f]
      rw [norm_inv]
      apply inv_anti₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hpp))
      have he' := norm_sub_norm_le (1 : ℂ) (χ (p : ZMod l) * (p : ℂ) ^ (-s))
      rw [norm_one] at he'
      linarith only [he', localEuler_norm χ hprim hs]
    _ ≤ eulerWeight m := Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (eulerPrimeFactor_gt_one (Nat.prime_of_mem_primeFactors (hsub hp))).le)
      (fun p hp _ => (eulerPrimeFactor_gt_one (Nat.prime_of_mem_primeFactors hp)).le)

lemma primitiveInverse_eq {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l}
    (hp : χ.IsPrimitive) {s : ℂ} (hs : s ≠ 1) : primitiveInverse χ s = (χ.LFunction s)⁻¹ := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hl : l = 1 := by
      change (1 : DirichletCharacter ℂ l).conductor = l at hp
      simpa only [DirichletCharacter.conductor_one] using hp.symm
    subst l
    simp [primitiveInverse, DirichletCharacter.LFunction_modOne_eq,
      inv_riemannZeta_eq_sub_mul_of_ne_one hs]
  · simp [primitiveInverse, hχ]

lemma continuedTwist_eq {q l : ℕ} [NeZero q] [NeZero l] (h : l ∣ q)
    (χ : DirichletCharacter ℂ l) (hp : χ.IsPrimitive) (liouv : Bool) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (χ.changeLevel h) (n : ZMod q) *
      (if liouv then (ArithmeticFunction.liouville n : ℂ) else (ArithmeticFunction.moebius n : ℂ))) s =
      continuedTwist liouv h χ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simpa using hs
  have he : ((χ.changeLevel h).LFunction s)⁻¹ = primitiveInverse χ s * removedFactors q χ s := by
    rw [primitiveInverse_eq hp hs1, DirichletCharacter.LFunction_changeLevel h χ (.inr hs1), mul_inv]
    simp [removedFactors, Finset.prod_inv_distrib]
  cases liouv
  · simpa only [Bool.false_eq_true, if_false, continuedTwist, one_mul, he] using
      (moebius_twisted_LSeries (χ.changeLevel h) hs)
  · simpa only [if_true, continuedTwist, div_eq_mul_inv, he] using
      (liouville_twisted_LSeries (χ.changeLevel h) hs)

lemma norm_LSeries_of_one_lt_re (a : ℕ → ℂ) (ha : ∀ n ≠ 0, ‖a n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries a s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum := LSeriesSummable_of_bounded_of_one_lt_re ha hs
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  rw [← hsum.norm.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    LSeries.term_zero, norm_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero]
  simp only [Nat.cast_one, one_cpow, div_one]
  apply add_le_add (ha 1 one_ne_zero)
  have hinj : Function.Injective (fun n : ℕ => n + 2) :=
    fun a b hab => Nat.add_right_cancel hab
  have hb := (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).comp_injective hinj
  have hd (k : ℕ) : ‖LSeries.term a s (k + 2)‖ ≤ ((k + 2 : ℕ) : ℝ) ^ (-s.re) := by
    rw [LSeries.norm_term_eq, if_neg (by omega : k + 2 ≠ 0), Real.rpow_neg (by positivity),
      ← one_div]
    exact div_le_div_of_nonneg_right (ha _ (by omega)) (by positivity)
  refine (Summable.tsum_le_tsum hd (hsum.comp_injective hinj).norm hb).trans ?_
  let f (t : ℝ) := t ^ (-s.re)
  have ha : AntitoneOn f (Set.Ici (1 : ℝ)) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by linarith)
  have hbound := AntitoneOn.tsum_comp_add_le_integral 1 ha
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one)
    (fun t ht => Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have ht : (∑' n : ℕ, ((n+2:ℕ):ℝ)^(-s.re)) ≤ ∫ t : ℝ in Set.Ioi 1, t^(-s.re) := by
    simpa only [f, Nat.cast_one, Nat.add_assoc, Nat.reduceAdd] using hbound
  refine ht.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) (zero_lt_one : (0:ℝ) < 1), Real.one_rpow]
  show -(1:ℝ) / (-s.re + 1) = 1 / (s.re - 1)
  field_simp [show -s.re + 1 ≠ 0 by linarith, show s.re - 1 ≠ 0 by linarith] <;> ring

lemma norm_LFunction_of_one_lt_re {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖ψ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [ψ.LFunction_eq_LSeries hs]
  exact norm_LSeries_of_one_lt_re _ (fun n _ => ψ.norm_le_one _) hs

lemma primitiveInverse_right_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖primitiveInverse χ s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  have hne : s ≠ 1 := by rintro rfl; simpa using hs1
  rw [primitiveInverse_eq hp hne, ← moebius_twisted_LSeries χ hs1]
  refine (norm_LSeries_of_one_lt_re _ (fun n _ => ?_) hs1).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_one₀ (χ.norm_le_one _) (by positivity) (by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
  · have hi : 1 / (s.re - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

lemma primitiveInverse_strip_growth (hGRH : DirichletGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, σ ≤ s.re → ‖primitiveInverse χ s‖ ≤ B * (1 + |s.im|) := by
  obtain ⟨C, hC, hgw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  let h := max (max 1 (H 1)) (1 / (σ - 1 / 2))
  have hh1 : 1 ≤ h := (le_max_left _ _).trans (le_max_left _ _)
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hhH : H 1 ≤ h := (le_max_right _ _).trans (le_max_left _ _)
  have hbase : 1 ≤ (σ - 1 / 2) * h := by
    have hz := (div_le_iff₀ (sub_pos.mpr hσ)).mp (le_max_right (max 1 (H 1)) (1 / (σ-1/2)))
    simpa only [mul_comm, h] using hz
  let P := Finset.Icc 2 ⌊Real.exp h⌋₊
  let k (n : ℕ) : ℝ := (4 + 18 * H 1) * ArithmeticFunction.vonMangoldt n /
    (Real.log n * Real.sqrt n)
  let A := (∑ n ∈ P, k n) + C * (2 + 2 * H 1)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let B : ℝ := max 3 (2 * (q : ℝ) * Real.exp A)
  have hB : 3 ≤ B := le_max_left _ _
  refine ⟨B, by linarith, fun s hs => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have hmul : B ≤ B * (1 + |s.im|) :=
    le_mul_of_one_le_right hB0 (by linarith only [abs_nonneg s.im])
  by_cases hrs : 3 / 2 ≤ s.re
  · exact (primitiveInverse_right_bound χ hp hrs).trans (hB.trans hmul)
  let η := s.re - 1 / 2
  have hη : 0 < η := sub_pos.mpr (hσ.trans_le hs)
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith only [lt_of_not_ge hrs]
  have hηh : 1 ≤ η*h := hbase.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hs _) hh.le)
  have hH := H_anti zero_lt_one hηh
  have hH0 := (H_pos (mul_pos hη hh)).le
  have hHdiv : H (η*h)/h ≤ 1 := (div_le_one hh).mpr (hH.trans hhH)
  let Dt := Real.log ((q : ℝ)*(2+|s.im|))
  have hDt : 0 ≤ Dt := Real.log_nonneg (by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    exact one_le_mul_of_one_le_of_one_le hqr (by linarith only [abs_nonneg s.im]))
  let f (n : ℕ) : ℂ := ((gwWeight η h (Real.log n) * ArithmeticFunction.vonMangoldt n /
    (Real.log n * Real.sqrt n) : ℝ) : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(s.im : ℂ)*I)
  have hmem (n : ℕ) (hn : n ∈ P) : 0 < Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ h := by
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hp' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact ⟨Real.log_pos hp', (Real.log_le_iff_le_exp (by linarith)).mpr
      (Nat.le_floor_iff (Real.exp_nonneg h) |>.mp hnH)⟩
  have hf (n : ℕ) (hn : n ∈ P) : ‖f n‖ ≤ k n := by
    obtain ⟨hy, hyh⟩ := hmem n hn
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hW := gwWeight_bound hh hy hyh hη (by linarith)
    have hW0 := gwWeight_nonneg hy.le hyh hη
    have he : Real.exp (-(η * Real.log n)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hη.le hy.le))
    have hv0 : 0 ≤ Real.log n / h := div_nonneg hy.le hh.le
    have hv1 : Real.log n / h ≤ 1 := (div_le_one hh).mpr hyh
    have hprod : (Real.log n / h) * (1 - Real.log n / h) ≤ 1 :=
      mul_le_one₀ hv1 (by linarith) (by linarith)
    have hW' : gwWeight η h (Real.log n) ≤ 4 + 18 * H 1 := by
      nlinarith only [hW, he, hH, mul_le_mul_of_nonneg_right hprod hH0]
    have hf0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hnum : 0 ≤ gwWeight η h (Real.log n) * ArithmeticFunction.vonMangoldt n /
        (Real.log n * Real.sqrt n) := by positivity
    have hphase : ‖(n : ℂ) ^ (-(s.im : ℂ)*I)‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn0]; simp
    dsimp only [f]
    rw [norm_mul, hphase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnum]
    apply (mul_le_of_le_one_right hnum (χ.norm_le_one _)).trans
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW' hf0)
    exact mul_nonneg hy.le (Real.sqrt_nonneg _)
  have hsum : -(∑ n ∈ P, f n).re ≤ ∑ n ∈ P, k n :=
    (neg_le_abs _).trans ((abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum hf)))
  have hraw := hgw q χ η h s.im hq hp hη hη1 hh
  dsimp only at hraw
  have hline : ((1/2 + η : ℝ) : ℂ) + (s.im : ℂ)*I = s := by
    apply Complex.ext <;> simp [η] <;> ring
  rw [hline] at hraw
  have hrew : -Real.log ‖χ.LFunction s‖ ≤ Dt * H (η*h) / h - (∑ n ∈ P, f n).re +
      C * (1 + H (η*h)/h + (1 + H (η*h))/h^2) := by
    have heq : (∑ n ∈ P, (((if |Real.log (n : ℝ)| ≤ h then Real.log n *
        ∫ u in Set.Icc η 2, Real.sinh ((h - |Real.log n|)*u)/(Real.cosh (h*u)-1)
        else 0) * ArithmeticFunction.vonMangoldt n / (Real.log n * Real.sqrt n) : ℝ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ)^(-(s.im : ℂ)*I)) = ∑ n ∈ P, f n := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hy, hyh⟩ := hmem n hn
      simp only [f, gwWeight, abs_of_pos hy, if_pos hyh]
    rw [← heq]
    exact hraw
  have hco : Dt * H (η*h) / h ≤ Dt := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hDt hHdiv
  have herr : (1 + H (η*h))/h^2 ≤ 1 + H 1 :=
    (div_le_self (by linarith) (by nlinarith [sq_nonneg (h-1)])).trans (by linarith)
  have hdivide : H (η*h)/h ≤ H 1 := (div_le_self hH0 hh1).trans hH
  have hY : -Real.log ‖χ.LFunction s‖ ≤ Dt + A := by
    dsimp only [A]
    nlinarith only [hrew, hco, hsum, mul_le_mul_of_nonneg_left herr hC.le,
      mul_le_mul_of_nonneg_left hdivide hC.le]
  have hnon : χ ≠ 1 := by
    rintro rfl
    have he : 1 = q := by
      change (1 : DirichletCharacter ℂ q).conductor = q at hp
      rw [DirichletCharacter.conductor_one] at hp
      exact hp
    omega
  have hne := norm_pos_iff.mpr (LFunction_ne_zero_on_half_plane hGRH χ hnon (hσ.trans_le hs))
  have hpow := Real.exp_le_exp.mpr hY
  dsimp only [Dt] at hpow
  rw [Real.exp_neg, Real.exp_log hne, Real.exp_add, Real.exp_log (show 0 < (q : ℝ)*(2+|s.im|) by positivity)] at hpow
  simp only [primitiveInverse, hnon, if_false, norm_inv]
  refine hpow.trans ?_
  have hB' : 2 * (q : ℝ) * Real.exp A ≤ B := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_right hB' (show 0 ≤ 1+|s.im| by positivity),
    mul_nonneg (mul_nonneg hqR.le (Real.exp_nonneg A)) (abs_nonneg s.im)]

lemma continuedTwist_norm {l m : ℕ} [NeZero l] [NeZero (l*m)] (hm : m ≠ 0)
    (liouv : Bool) (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖continuedTwist liouv (dvd_mul_right l m) χ s‖ ≤
      (1 + 1 / (2 * s.re - 1)) * (‖primitiveInverse χ s‖ * eulerWeight m) := by
  have hnum : ‖(if liouv then ((χ.changeLevel (dvd_mul_right l m)) ^ 2).LFunction (2*s)
        else 1 : ℂ)‖ ≤ 1 + 1 / (2 * s.re - 1) := by
    have hre : (2*s).re = 2*s.re := by simp [Complex.mul_re]
    cases liouv
    · simp only [Bool.false_eq_true, if_false, norm_one]
      linarith only [show 0 ≤ 1 / (2 * s.re - 1) from by
        apply div_nonneg zero_le_one; linarith]
    · simpa only [if_true, hre] using norm_LFunction_of_one_lt_re
        ((χ.changeLevel (dvd_mul_right l m)) ^ 2) (show 1 < (2*s).re by rw [hre]; linarith)
  simp only [continuedTwist, norm_mul]
  apply mul_le_mul hnum (mul_le_mul_of_nonneg_left
    (removedFactors_norm (NeZero.ne l) hm χ hs.le) (norm_nonneg _)) (by positivity)
  apply add_nonneg zero_le_one
  apply div_nonneg zero_le_one
  linarith

lemma continuedTwist_sq_le_window {l m : ℕ} [NeZero l] [NeZero (l*m)] (hm : m ≠ 0)
    (χ : DirichletCharacter ℂ l) (hp : χ.IsPrimitive) (liouv : Bool) {η : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1/4) (t : ℝ) :
    let s : ℂ := ((1/2+η : ℝ) : ℂ) + (t : ℂ)*I
    ‖continuedTwist liouv (dvd_mul_right l m) χ s‖^2 ≤
      ((1+1/(2*η)) * eulerWeight m)^2 * windowInverseSquare η l χ t := by
  let s : ℂ := ((1/2+η : ℝ) : ℂ) + (t : ℂ)*I
  have hre : s.re = 1/2+η := by simp [s]
  have hs1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    linarith
  have hsσ : 1/2 < s.re := by rw [hre]; linarith
  have he := continuedTwist_norm hm liouv χ hsσ
  rw [primitiveInverse_eq hp hs1, show 2*s.re-1=2*η by rw [hre]; ring] at he
  change ‖continuedTwist liouv _ χ s‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  simp only [windowInverseSquare, dite_eq_right (NeZero.ne l)]
  change (_ * (‖(χ.LFunction s)⁻¹‖ * eulerWeight m))^2 =
    (_ * eulerWeight m)^2 * ‖(χ.LFunction s)⁻¹‖^2
  ring

lemma continuedTwist_diff (hGRH : DirichletGRH) {q l : ℕ} [NeZero q] [NeZero l]
    (h : l ∣ q) (χ : DirichletCharacter ℂ l) (liouv : Bool) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (continuedTwist liouv h χ) s := by
  classical
  have hrec : DifferentiableAt ℂ (primitiveInverse χ) s := by
    change DifferentiableAt ℂ (fun z : ℂ => if χ = 1 then (z-1)*(riemannZeta₁ z)⁻¹
        else (χ.LFunction z)⁻¹) s
    by_cases hχ : χ = 1
    · simp only [if_pos hχ]
      have hl : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
      exact hl.fun_mul ((differentiable_riemannZeta₁ s).fun_inv
        (NegMomentClosure.zone_nonzero (rh_of_grh hGRH) hs))
    · simp only [if_neg hχ]
      exact (DirichletCharacter.differentiable_LFunction hχ s).fun_inv
        (LFunction_ne_zero_on_half_plane hGRH χ hχ hs)
  have hprod : DifferentiableAt ℂ (removedFactors q χ) s := by
    unfold removedFactors
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hc : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ)^(-z)) s :=
      (differentiableAt_id.neg).const_cpow (.inl hpn)
    have hlin : DifferentiableAt ℂ (fun z : ℂ => 1 - χ (p : ZMod l)*(p : ℂ)^(-z)) s :=
      (differentiableAt_const (1 : ℂ)).sub (hc.const_mul (χ (p : ZMod l)))
    exact hlin.fun_inv (localEuler_ne_zero χ hpr hs.le)
  have hne : 2 * s ≠ 1 := by
    intro he
    have hre := congrArg Complex.re he
    norm_num [Complex.mul_re] at hre
    linarith only [hs, hre]
  cases liouv
  · change DifferentiableAt ℂ (fun z : ℂ => 1 * (primitiveInverse χ z * removedFactors q χ z)) s
    simp only [one_mul]
    exact hrec.fun_mul hprod
  · have hnum := (DirichletCharacter.differentiableAt_LFunction
        ((χ.changeLevel h) ^ 2) (2 * s) (.inl hne)).comp s (differentiableAt_id.const_mul 2)
    exact hnum.mul (hrec.mul hprod)

lemma continuedTwist_smooth_shift (hGRH : DirichletGRH) {q l : ℕ} [NeZero q] [NeZero l]
    (h : l ∣ q) (χ : DirichletCharacter ℂ l) (hp : χ.IsPrimitive) (liouv : Bool)
    {d x σ B : ℝ} (hd : 0 < d) (hx : 0 < x) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) (j : ℕ)
    (hbound : ∀ s : ℂ, s.re ∈ Set.Icc σ 2 →
      ‖continuedTwist liouv h χ s * ((x : ℂ) ^ s * boxMellin d (j + 1) s)‖ ≤
        B * (1 + |s.im|) ^ (-(3 / 2 : ℝ))) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((χ.changeLevel h) (n : ZMod q) * (if liouv then (ArithmeticFunction.liouville n : ℂ)
          else (ArithmeticFunction.moebius n : ℂ))) * (boxCutoff d (j + 1) (n / x) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        continuedTwist liouv h χ s * ((x : ℂ) ^ s * boxMellin d (j + 1) s) := by
  apply boxCutoff_shift_from_majorant hd hx (by linarith) hσ2 j _ _ _
    (fun s hs => continuedTwist_diff hGRH h χ liouv (hσ.trans_le hs.1)) hbound
  · cases liouv <;> simp
  · apply (χ.changeLevel h).LSeriesSummable_mul
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ (by norm_num)
    intro n hn
    cases liouv
    · simp only [Bool.false_eq_true, if_false, Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    · simp [ArithmeticFunction.liouville_apply hn, norm_pow]
  · intro t
    exact continuedTwist_eq h χ hp liouv (by simp)

lemma continuedTwist_strip_growth (hGRH : DirichletGRH) {l m : ℕ} [NeZero l]
    [NeZero (l*m)] (hm : m ≠ 0) (χ : DirichletCharacter ℂ l) (hl : 3 ≤ l)
    (hp : χ.IsPrimitive) (liouv : Bool) {σ : ℝ} (hσ : 1/2 < σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, σ ≤ s.re →
      ‖continuedTwist liouv (dvd_mul_right l m) χ s‖ ≤ B * (1 + |s.im|) := by
  obtain ⟨B, hB, hstrip⟩ := primitiveInverse_strip_growth hGRH χ hl hp hσ
  have hw : 0 ≤ eulerWeight m := Finset.prod_nonneg fun p hp =>
    (eulerPrimeFactor_gt_one
      (Nat.prime_of_mem_primeFactors hp)).le.trans' zero_le_one
  have hσ0 : 0 < 2*σ-1 := by linarith
  refine ⟨(1 + 1/(2*σ-1)) * (B * eulerWeight m), by positivity, ?_⟩
  intro s hs
  have hden : 1/(2*s.re-1) ≤ 1/(2*σ-1) :=
    one_div_le_one_div_of_le hσ0 (by linarith)
  refine (continuedTwist_norm hm liouv χ (hσ.trans_le hs)).trans ?_
  calc
    _ ≤ (1 + 1/(2*σ-1)) * ((B*(1+|s.im|)) * eulerWeight m) := by
      apply mul_le_mul (add_le_add le_rfl hden)
        (mul_le_mul_of_nonneg_right (hstrip s hs) hw) (by positivity) (by positivity)
    _ = _ := by ring

lemma continuedTwist_strip_majorant (hGRH : DirichletGRH) {l m : ℕ} [NeZero l]
    [NeZero (l*m)] (hm : m ≠ 0) (χ : DirichletCharacter ℂ l) (hl : 3 ≤ l)
    (hp : χ.IsPrimitive) (liouv : Bool) {d x σ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hσ : 1 / 2 < σ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc σ 2 →
      ‖continuedTwist liouv (dvd_mul_right l m) χ s *
        ((x : ℂ) ^ s * boxMellin d (j + 1) s)‖ ≤ C*(1+|s.im|)^(-(3/2:ℝ)) := by
  obtain ⟨B, hB, hg⟩ := continuedTwist_strip_growth hGRH hm χ hl hp liouv hσ
  let C := B * x^2 * (3 * 3^(j+1)) / d^2
  refine ⟨C, ?_⟩
  intro s hs
  let v := 1 + |s.im|
  let w := 1 + d * |s.im|
  have hv : 1 ≤ v := by dsimp [v]; linarith only [abs_nonneg s.im]
  have hw : 1 ≤ w := by dsimp [w]; linarith only [mul_nonneg hd.le (abs_nonneg s.im)]
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hp2 : (d*v)^2 ≤ w^(j+1) := calc
    _ ≤ w^2 := by
      apply pow_le_pow_left₀ (mul_nonneg hd.le hv0.le)
      dsimp only [v,w]; nlinarith only [hd1]
    _ ≤ _ := pow_le_pow_right₀ hw (by omega)
  have hM := (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (norm_nonneg (boxMellin d (j+1) s)) hv0.le)).trans
    (boxMellin_vertical_decay hd (j+1) (hσ.le.trans hs.1))
  have hXp : ‖(x : ℂ)^s‖ ≤ x^2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx hs.2
  have hM' : (B*v) * (x^2 * ‖boxMellin d (j+1) s‖) ≤ C * v^(-2 : ℝ) := by
    rw [Real.rpow_neg hv0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hv0)]
    dsimp only [C]
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    exact (show (B*v * (x^2*‖boxMellin d (j+1) s‖) * v^2) * d^2 =
      B*x^2 * (‖boxMellin d (j+1) s‖ * v * (d*v)^2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (B*v) * (x^2 * ‖boxMellin d (j+1) s‖) := mul_le_mul (hg s hs.1)
      (mul_le_mul_of_nonneg_right hXp (norm_nonneg _)) (by positivity) (by positivity)
    _ ≤ C*v^(-2 : ℝ) := hM'
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by dsimp only [C]; positivity)

lemma continuedTwist_smooth_inversion (hGRH : DirichletGRH) {l m : ℕ} [NeZero l]
    [NeZero (l*m)] (hm : m ≠ 0) (χ : DirichletCharacter ℂ l) (hl : 3 ≤ l)
    (hp : χ.IsPrimitive) (liouv : Bool) {d x σ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) {j : ℕ} (hj : 1 ≤ j) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((χ.changeLevel (dvd_mul_right l m)) (n : ZMod (l*m)) *
          (if liouv then (ArithmeticFunction.liouville n : ℂ) else (ArithmeticFunction.moebius n : ℂ))) *
          (boxCutoff d (j + 1) (n / x) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        continuedTwist liouv (dvd_mul_right l m) χ s * ((x : ℂ) ^ s * boxMellin d (j + 1) s) := by
  obtain ⟨B, hB⟩ := continuedTwist_strip_majorant hGRH hm χ hl hp liouv hd hd1 hx hσ hj
  exact continuedTwist_smooth_shift hGRH _ χ hp liouv hd (zero_lt_one.trans_le hx) hσ hσ2 j hB

lemma integrable_of_familyMean {R : ℝ} (hR : 0 < R)
    (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ → ℝ)
    (hF : ∀ l χ, AEStronglyMeasurable (F l χ) volume)
    (hF0 : ∀ l χ t, 0 ≤ F l χ t)
    (hint : Integrable (fun t => familyMean R fun l χ => F l χ t))
    {l : ℕ} (hl : l ∈ Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊) (χ : DirichletCharacter ℂ l)
    (hp : χ.IsPrimitive) : Integrable (F l χ) := by
  classical
  let D := Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊
  let P (q : ℕ) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  let u (q : ℕ) := (q : ℝ)/q.totient
  have hl0 : 0 < l := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hl).1
  have hφ : (0 : ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.mpr hl0
  have hu : 0 < u l := div_pos (Nat.cast_pos.mpr hl0) hφ
  apply (hint.const_mul (R^2 / u l)).mono' (hF l χ)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hF0 l χ t)]
  have hsingle : F l χ t ≤ ∑ ψ ∈ P l, F l ψ t := Finset.single_le_sum (fun ψ _ => hF0 l ψ t)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hsingle' : u l * ∑ ψ ∈ P l, F l ψ t ≤
      ∑ q ∈ D, u q * ∑ ψ ∈ P q, F q ψ t := Finset.single_le_sum
    (fun q _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun ψ _ => hF0 q ψ t)) hl
  have hle := (mul_le_mul_of_nonneg_left hsingle hu.le).trans hsingle'
  change F l χ t ≤ (R^2 / u l) * ((1 / R^2) * ∑ q ∈ D, u q * ∑ ψ ∈ P q, F q ψ t)
  rw [show (R^2 / u l) * ((1 / R^2) * ∑ q ∈ D, u q * ∑ ψ ∈ P q, F q ψ t) =
      (∑ q ∈ D, u q * ∑ ψ ∈ P q, F q ψ t) / u l by field_simp [hR.ne', hu.ne'] <;> ring]
  exact (le_div_iff₀ hu).mpr ((mul_comm (F l χ t) (u l)).le.trans hle)

lemma familyMean_integral_eq {R : ℝ} (hR : 0 < R)
    (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ → ℝ)
    (hF : ∀ l χ, AEStronglyMeasurable (F l χ) volume)
    (hF0 : ∀ l χ t, 0 ≤ F l χ t)
    (hint : Integrable (fun t => familyMean R fun l χ => F l χ t)) :
    familyMean R (fun l χ => ∫ t : ℝ, F l χ t) = ∫ t : ℝ, familyMean R (fun l χ => F l χ t) := by
  classical
  have hi {l : ℕ} (hl : l ∈ Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊) (χ : DirichletCharacter ℂ l)
      (hp : χ.IsPrimitive) := integrable_of_familyMean hR F hF hF0 hint hl χ hp
  unfold familyMean
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [integral_const_mul, integral_finsetSum]
    intro χ hχ
    exact hi hl χ (Finset.mem_filter.mp hχ).2
  · intro l hl
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro χ hχ
    exact hi hl χ (Finset.mem_filter.mp hχ).2

lemma weighted_integral_square {w f : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ t, 0 ≤ w t)
    (hf : Integrable (fun t => w t * f t)) (hf2 : Integrable (fun t => w t * (f t)^2)) :
    (∫ t : ℝ, w t * f t)^2 ≤ (∫ t : ℝ, w t) * ∫ t : ℝ, w t * (f t)^2 := by
  let a := ∫ t : ℝ, w t
  let b := ∫ t : ℝ, w t*f t
  let c := ∫ t : ℝ, w t*(f t)^2
  have hq (u : ℝ) : 0 ≤ a * (u*u) + (-2*b)*u + c := by
    have hnn := integral_nonneg (μ := volume) (fun t : ℝ => mul_nonneg (hw0 t) (sq_nonneg (u-f t)))
    have heq (t : ℝ) : w t*(u-f t)^2 = (u*u)*w t + (-2*u)*(w t*f t) + w t*(f t)^2 := by ring
    simp_rw [heq] at hnn
    have h₁ : Integrable (fun t => (u*u)*w t) := hw.const_mul _
    have h₂ : Integrable (fun t => (-2*u)*(w t*f t)) := hf.const_mul _
    have h₁₂ : Integrable (fun t => (u*u)*w t + (-2*u)*(w t*f t)) := h₁.add h₂
    rw [integral_add h₁₂ hf2, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ (u*u)*a + (-2*u)*b + c at hnn
    convert hnn using 1 <;> ring
  have hd := discrim_le_zero hq
  dsimp only [discrim] at hd
  change b^2 ≤ a*c
  nlinarith only [hd]

lemma weighted_norm_integral_square {Q : ℝ → ℂ} {w L : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw : Integrable w) (hw0 : ∀ t, 0 ≤ w t) (hL : Continuous L) (hL0 : ∀ t, 0 ≤ L t)
    (hE : Integrable (fun t => w t * L t))
    (hpt : ∀ t, ‖Q t‖^2 ≤ ((K*w t)^2) * L t) :
    ‖∫ t : ℝ, Q t‖^2 ≤ K^2 * ((∫ t : ℝ, w t) * ∫ t : ℝ, w t * L t) := by
  let f := fun t => Real.sqrt (L t)
  have hf0 (t) : 0 ≤ f t := Real.sqrt_nonneg _
  have hs (t) : (f t)^2 = L t := Real.sq_sqrt (hL0 t)
  have hf : Integrable (fun t => w t * f t) := by
    apply (hw.add hE).mono' (hw.aestronglyMeasurable.mul hL.sqrt.aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun t => ?_
    change ‖w t*f t‖ ≤ w t + w t*L t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 t) (hf0 t))]
    have h1 : f t ≤ 1 + L t := by nlinarith only [sq_nonneg (f t-1), hs t, hL0 t]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h1 (hw0 t)
  have hfsq : Integrable (fun t => w t * (f t)^2) := by simpa only [hs] using hE
  have hft := weighted_integral_square hw hw0 hf hfsq
  simp only [hs] at hft
  have hpoint (t : ℝ) : ‖Q t‖ ≤ K*(w t*f t) := by
    apply le_of_sq_le_sq _ (mul_nonneg hK (mul_nonneg (hw0 t) (hf0 t)))
    simpa only [mul_pow, hs, mul_assoc] using hpt t
  have hnorm : ‖∫ t : ℝ, Q t‖ ≤ K*∫ t : ℝ, w t*f t := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hf.const_mul K) (Filter.Eventually.of_forall hpoint)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hft (sq_nonneg _)

lemma familyMean_const_mul (R c : ℝ) (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ) :
    familyMean R (fun l χ => c * F l χ) = c * familyMean R F := by
  unfold familyMean
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun χ hχ => ?_
  ring

lemma boxSmoothed_family_bound (hG : DirichletGRH) (R x d η : ℝ) {m : ℕ}
    (hm : m ≠ 0) (hR : 6 ≤ R) (hx : 1 ≤ x) (hd : 0 < d) (hd1 : d ≤ 1)
    (hη : 0 < η) (hη4 : η ≤ 1/4) {g : ℕ → ℝ} (hg : varianceCoefficient g)
    (hw : Integrable (boxKernelNorm d η))
    (hE : Integrable (fun t => boxKernelNorm d η t * windowEnergy R η t)) :
    familyMean R (fun l χ => ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (g n : ℂ) * χ.changeLevel (dvd_mul_right l m) (n : ZMod (l*m)) *
      (boxCutoff d 10 (n/x) : ℂ)‖^2) ≤
      (((1+1/(2*η)) * eulerWeight m) * x^(1/2+η))^2 *
        ((∫ t : ℝ, boxKernelNorm d η t) * ∫ t : ℝ, boxKernelNorm d η t * windowEnergy R η t) := by
  classical
  let w := boxKernelNorm d η
  let F (l : ℕ) (χ : DirichletCharacter ℂ l) (t : ℝ) := w t * windowInverseSquare η l χ t
  let σ := 1/2+η
  let s := fun t : ℝ => (σ : ℂ) + (t : ℂ)*I
  let K := ((1+1/(2*η)) * eulerWeight m) * x^σ
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs (t : ℝ) : (s t).re = σ := by simp [s]
  have hw0 (t : ℝ) : 0 ≤ w t := norm_nonneg _
  have hL0 (l : ℕ) (χ : DirichletCharacter ℂ l) (t : ℝ) : 0 ≤ windowInverseSquare η l χ t := by
    unfold windowInverseSquare
    split <;> positivity
  have hF0 (l : ℕ) (χ : DirichletCharacter ℂ l) (t : ℝ) : 0 ≤ F l χ t := mul_nonneg (hw0 t) (hL0 ..)
  have hFm (l : ℕ) (χ : DirichletCharacter ℂ l) : AEStronglyMeasurable (F l χ) volume :=
    ((boxKernelNorm_bounds hd hη.le).1.mul (continuous_window_inverse hG hη hη4 l χ)).aestronglyMeasurable
  have ha (t : ℝ) : familyMean R (fun l χ => F l χ t) = w t * windowEnergy R η t :=
    familyMean_const_mul R (w t) _
  have hi : Integrable (fun t => familyMean R fun l χ => F l χ t) := by simpa only [ha] using hE
  have heuler : 0 ≤ eulerWeight m := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (eulerPrimeFactor_gt_one (Nat.prime_of_mem_primeFactors hp)).le
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨flag, hflag⟩ : ∃ flag : Bool, ∀ n, (g n : ℂ) =
      if flag then (ArithmeticFunction.liouville n : ℂ) else (ArithmeticFunction.moebius n : ℂ) := by
    rcases hg with rfl | rfl
    · exact ⟨false, fun n => by simp⟩
    · exact ⟨true, fun n => by simp⟩
  let S (l : ℕ) (χ : DirichletCharacter ℂ l) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (g n : ℂ) * χ.changeLevel (dvd_mul_right l m) (n : ZMod (l*m)) *
      (boxCutoff d 10 (n/x) : ℂ)
  have hpoint (l : ℕ) (hl : l ∈ Finset.Ioc ⌊R/2⌋₊ ⌊R⌋₊) (χ : DirichletCharacter ℂ l)
      (hp : χ.IsPrimitive) : ‖S l χ‖^2 ≤ (K^2 * ∫ t : ℝ, w t) * ∫ t : ℝ, F l χ t := by
    have hl3 : 3 ≤ l := by
      have hfloor : 3 ≤ ⌊R/2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
      exact hfloor.trans (Finset.mem_Ioc.mp hl).1.le
    letI : NeZero l := ⟨by omega⟩
    letI : NeZero (l*m) := ⟨Nat.mul_ne_zero (NeZero.ne l) hm⟩
    let Q (t : ℝ) := continuedTwist flag (dvd_mul_right l m) χ (s t) *
      ((x : ℂ)^(s t) * boxMellin d 10 (s t))
    have hQ (t : ℝ) : ‖Q t‖^2 ≤ (K*w t)^2 * windowInverseSquare η l χ t := by
      have hf := continuedTwist_sq_le_window hm χ hp flag hη hη4 t
      have hN : ‖(x : ℂ)^(s t)‖ = x^σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx), hs]
      dsimp only [Q]
      rw [norm_mul, norm_mul, hN, mul_pow]
      change ‖continuedTwist flag _ χ (s t)‖^2 * (x^σ * w t)^2 ≤ _
      refine (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans_eq ?_
      dsimp only [K]
      ring
    have hfi := integrable_of_familyMean (by linarith : 0 < R) F hFm hF0 hi hl χ hp
    have hcs := weighted_norm_integral_square hK hw hw0 (continuous_window_inverse hG hη hη4 l χ)
      (hL0 l χ) hfi hQ
    have hS : S l χ = (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, Q t := by
      have hh := continuedTwist_smooth_inversion hG hm χ hl3 hp flag hd hd1 hx
        (show 1/2 < σ by dsimp only [σ]; linarith)
        (show σ ≤ 2 by dsimp only [σ]; linarith) (j := 9) (by decide)
      refine Eq.trans ?_ hh
      apply Finset.sum_congr rfl
      intro n hn
      simp only [hflag]
      ac_rfl
    rw [hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : 1/(2*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    refine (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hfac) 2).trans ?_
    exact hcs.trans_eq (by dsimp only [F]; ring)
  have hfamily : familyMean R (fun l χ => ‖S l χ‖^2) ≤ familyMean R
      (fun l χ => (K^2*∫ t : ℝ, w t) * ∫ t : ℝ, F l χ t) := by
    unfold familyMean
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun χ hχ => hpoint l hl χ (Finset.mem_filter.mp hχ).2) (by positivity)
  refine hfamily.trans_eq ?_
  rw [familyMean_const_mul, familyMean_integral_eq (by linarith : 0 < R) F hFm hF0 hi]
  simp_rw [ha]
  change (K^2 * ∫ t : ℝ, w t) * (∫ t : ℝ, w t * windowEnergy R η t) = _
  dsimp only [K, σ, w]
  ring

lemma continuedTwist_integrable (hGRH : DirichletGRH) {l m : ℕ} [NeZero l]
    [NeZero (l*m)] (hm : m ≠ 0) (χ : DirichletCharacter ℂ l) (hl : 3 ≤ l)
    (hp : χ.IsPrimitive) (liouv : Bool) {d x σ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun t : ℝ =>
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      continuedTwist liouv (dvd_mul_right l m) χ s * ((x : ℂ)^s * boxMellin d (j+1) s)) := by
  obtain ⟨B, hB⟩ := continuedTwist_strip_majorant hGRH hm χ hl hp liouv hd hd1 hx hσ hj
  let line (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hre (t : ℝ) : (line t).re = σ := by simp [line]
  have him (t : ℝ) : (line t).im = t := by simp [line]
  have henv : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num))
  apply (henv.const_mul B).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : line t ≠ 0 := by
      intro he
      have hz := hre t
      rw [he, Complex.zero_re] at hz
      linarith
    have hx0 := zero_lt_one.trans_le hx
    have hxp : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ)^z) (line t) :=
      differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    have hF := continuedTwist_diff hGRH (dvd_mul_right l m) χ liouv
      (show 1/2 < (line t).re by rwa [hre])
    have hline : Continuous line := by unfold line; fun_prop
    exact (hF.mul (hxp.mul (boxMellin_differentiableAt hd _ hn))).continuousAt.comp
      (f := line) hline.continuousAt
  · exact Filter.Eventually.of_forall fun t => by
      simpa only [him] using hB (line t) (by rw [hre]; exact ⟨le_rfl, hσ2⟩)

end

def VarianceAnalyticBounds (δ : ℝ) : Prop :=
  ∃ C B x0 : ℝ, 0 < C ∧ 0 < B ∧ Real.exp 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → let Q := x ^ δ
      2 ≤ Q ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ ⌊Q⌋₊ ∧ ∀ g : ℕ → ℝ, varianceCoefficient g →
        (∀ m ∈ Finset.Icc 1 M,
          inducedMean g x Q m ≤ (B * x * varianceScale δ C x) * (eulerWeight m) ^ 2) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ ⌊Q⌋₊ → ∀ χ : DirichletCharacter ℂ q,
          ‖twist g x χ‖ ^ 2 ≤ (B * x) * (M : ℝ))

section

open MeasureTheory Filter Set
open scoped Topology

private lemma integral_height_weight {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, (1 + |t|) ^ (-(1 + a))) = 2 / a := by
  have hi : Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + a))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + a) (by simpa using ha))
  have hh : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(1 + a))) (Ioi 0) :=
    hi.integrableOn.congr_fun (fun t ht => by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt
      (fun y : ℝ => (1 + y) ^ (-a) / (-a)) ((1 + t) ^ (-(1 + a))) t := by
    have ht' : 0 < 1 + t := by linarith only [ht.out]
    have h := (((hasDerivAt_id t).const_add 1).rpow_const (p := -a) (Or.inl ht'.ne')).div_const (-a)
    convert h using 1 <;> simp [show -a - 1 = -(1 + a) by ring, ha.ne', mul_comm]
  have ht : Tendsto (fun y : ℝ => (1 + y) ^ (-a) / (-a)) atTop (𝓝 (0 / (-a))) := by
    apply Tendsto.div_const
    exact (tendsto_rpow_neg_atTop ha).comp (tendsto_const_nhds.add_atTop tendsto_id)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hh ht
  rw [integral_comp_abs (f := fun t : ℝ => (1 + t) ^ (-(1 + a))), h]
  simp [div_eq_mul_inv]

private lemma box_height_majorant {d a ε : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (hε : 0 < ε) (J : ℕ) (hJ : a + ε ≤ (J : ℝ)) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) :
    ‖boxMellin d J s‖ * (1 + |s.im|) ^ a ≤
      (3 * 3 ^ J / d ^ (a + ε)) * (1 + |s.im|) ^ (-(1 + ε)) := by
  let v : ℝ := 1 + |s.im|
  let w : ℝ := 1 + d * |s.im|
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 1 ≤ w := by dsimp [w]; linarith only [mul_nonneg hd.le (abs_nonneg s.im)]
  have hpow : (d * v) ^ (a + ε) ≤ w ^ J := by
    calc (d * v) ^ (a + ε) ≤ w ^ (a + ε) := Real.rpow_le_rpow (mul_nonneg hd.le hv.le)
            (by dsimp [v,w]; linarith only [hd1]) (add_nonneg ha hε.le)
      _ ≤ w ^ (J : ℝ) := Real.rpow_le_rpow_of_exponent_le hw hJ
      _ = _ := Real.rpow_natCast _ _
  have hdec : ‖boxMellin d J s‖ * v * ((d * v) ^ (a + ε)) ≤ 3 * 3 ^ J :=
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) hv.le)).trans (boxMellin_vertical_decay hd J hs)
  rw [Real.mul_rpow hd.le hv.le] at hdec
  change ‖boxMellin d J s‖ * v ^ a ≤ 3 * 3 ^ J / d ^ (a + ε) * v ^ (-(1 + ε))
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hv _),
    le_div_iff₀ (Real.rpow_pos_of_pos hd _)]
  calc _ = ‖boxMellin d J s‖ * v * (d ^ (a + ε) * v ^ (a + ε)) := by
          rw [Real.rpow_add hv, Real.rpow_one, Real.rpow_add hv]
          ring
    _ ≤ _ := hdec

private lemma individual_integral_kernel {d a ε K : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (hε : 0 < ε) (hK : 0 ≤ K) (J : ℕ) (hJ : a + ε ≤ (J : ℝ))
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (F : ℝ → ℂ)
    (hF : ∀ t : ℝ, ‖F t‖ ≤ K * (1 + |t|) ^ a) :
    ‖∫ t : ℝ, F t * boxMellin d J ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K * (3 * 3 ^ J / d ^ (a + ε)) * (2 / ε) := by
  let A := K * (3 * 3 ^ J / d ^ (a + ε))
  have hKern (t : ℝ) : ‖F t * boxMellin d J ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      A * (1 + |t|) ^ (-(1 + ε)) := by
    let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hz : z.im = t := by simp [z]
    have he := box_height_majorant hd hd1 ha hε J hJ (s := z) (by simpa [z] using hσ)
    rw [hz] at he
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hF t) (norm_nonneg _)).trans (by
      calc (K * (1 + |t|) ^ a) * ‖boxMellin d J z‖ = K * (‖boxMellin d J z‖ * (1 + |t|) ^ a) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left he hK).trans_eq (by dsimp only [A]; ring))
  have hi : Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + ε))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + ε) (by simpa using hε))
  have hmaj := hi.const_mul A
  calc _ ≤ ∫ t : ℝ, A * (1 + |t|) ^ (-(1 + ε)) :=
      norm_integral_le_of_norm_le hmaj (Eventually.of_forall hKern)
    _ = _ := by rw [integral_const_mul, integral_height_weight hε]

end

section

open MeasureTheory Set

private lemma individual_sharp_from_strip (hGRH : DirichletGRH) {q l : ℕ}
    [NeZero q] [NeZero l] (h : l ∣ q) (χ : DirichletCharacter ℂ l) (hp : χ.IsPrimitive)
    (flag : Bool) (k : ℕ) (hk : 1 ≤ k) {σ a ε K : ℝ} (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hε : 0 < ε) (haε : a + ε ≤ 3) (hK : 0 ≤ K)
    (hF : ∀ s : ℂ, s.re ∈ Icc σ 2 → ‖continuedTwist flag h χ s‖ ≤ K * (1 + |s.im|) ^ a) :
    let z : ℝ := k + 1 / 2
    let d : ℝ := 1 / (3 * (4 * z))
    ‖twist (fun n => if flag then (ArithmeticFunction.liouville n : ℝ)
        else (ArithmeticFunction.moebius n : ℝ)) k (χ.changeLevel h)‖ ≤
      (K * z ^ σ) * (3 * 3 ^ (3 : ℕ) / d ^ (a + ε)) * (2 / ε) := by
  intro z d
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hz1 : 1 ≤ z := by dsimp [z]; linarith
  have hz : 0 < z := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by dsimp [d]; rw [div_le_one (by positivity)]; linarith
  have hstrip (s : ℂ) (hs : s.re ∈ Icc σ 2) :
      ‖continuedTwist flag h χ s * ((z : ℂ) ^ s * boxMellin d 3 s)‖ ≤
        ((K * z ^ (2 : ℝ)) * (3 * 3 ^ (3 : ℕ) / d ^ (a + 1/2))) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    have hb := box_height_majorant hd hd1 ha (by norm_num : (0 : ℝ) < 1/2) 3
      (by norm_num; linarith : a + 1/2 ≤ ((3 : ℕ) : ℝ)) (hσ.le.trans hs.1)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz]
    calc _ ≤ (K * (1 + |s.im|) ^ a) * (z ^ (2 : ℝ) * ‖boxMellin d 3 s‖) :=
            mul_le_mul (hF s hs) (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hz1 hs.2) (norm_nonneg _))
              (mul_nonneg (Real.rpow_nonneg hz.le _) (norm_nonneg _)) (by positivity)
      _ = (K * z ^ (2 : ℝ)) * (‖boxMellin d 3 s‖ * (1 + |s.im|) ^ a) := by ring
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hb (mul_nonneg hK (Real.rpow_nonneg hz.le (2 : ℝ)))
        simpa only [show 1 + 1 / 2 = (3 / 2 : ℝ) by norm_num, mul_assoc] using he
  have he := continuedTwist_smooth_shift hGRH h χ hp flag hd hz hσ hσ2 2 hstrip
  have hfl : ⌊z⌋₊ = k := Nat.floor_eq_iff (by positivity : 0 ≤ z) |>.mpr (by dsimp [z]; constructor <;> linarith)
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
        ((χ.changeLevel h) (n : ZMod q) * (if flag then (ArithmeticFunction.liouville n : ℂ)
          else (ArithmeticFunction.moebius n : ℂ))) * (boxCutoff d 3 (n / z) : ℂ)) =
        twist (fun n => if flag then (ArithmeticFunction.liouville n : ℝ)
          else (ArithmeticFunction.moebius n : ℝ)) k (χ.changeLevel h) := by
    rw [hfl, twist, Nat.floor_natCast]
    apply Finset.sum_congr rfl
    intro n hn
    have hv := boxCutoff_half_nat (by decide : 0 < 3) k n
    change boxCutoff d 3 (n / z) = _ at hv
    rw [if_pos (Finset.mem_Icc.mp hn).2] at hv
    cases flag <;> simp [hv, mul_comm]
  rw [hsum] at he
  let s (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let F (t : ℝ) := continuedTwist flag h χ (s t) * (z : ℂ) ^ s t
  have hsr (t : ℝ) : (s t).re = σ := by simp [s]
  have hsi (t : ℝ) : (s t).im = t := by simp [s]
  have hh (t : ℝ) : ‖F t‖ ≤ (K * z ^ σ) * (1 + |t|) ^ a := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz, hsr]
    have hf := hF (s t) (by rw [hsr]; exact ⟨le_rfl, hσ2⟩)
    rw [hsi] at hf
    exact (mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hz.le _)).trans_eq (by ring)
  have hi := individual_integral_kernel hd hd1 ha hε (mul_nonneg hK (Real.rpow_nonneg hz.le _)) 3 haε hσ.le F hh
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp_rw [← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith only [Real.pi_gt_three]))).trans hi

end

section

open MeasureTheory Set Real CriticalEndpointDirichletMoment_aux

private noncomputable def individualGwTerm (η h : ℝ) (n : ℕ) : ℝ :=
  let y := Real.log (n : ℝ)
  (if |y| ≤ h then y * ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) /
      (Real.cosh (h * u) - 1) else 0) * ArithmeticFunction.vonMangoldt n / (y * Real.sqrt n)

private lemma individual_gw_poly (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ ≤ 1)
    {η h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hh : 1 ≤ h) (hηh : 1 ≤ η * h) (t : ℝ) :
    -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, (individualGwTerm η h n : ℂ) * v n *
      (n : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤ Real.exp h * (4 + 18 * H 1) := by
  let B := 4 + 18 * H 1
  have hh0 : 0 < h := by linarith
  have hH := (H_pos (mul_pos hη hh0)).le
  have hH1 := H_anti (by norm_num : (0 : ℝ) < 1) hηh
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hH,hH1]
  apply ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, B := by
            apply Finset.sum_le_sum
            intro n hn
            obtain ⟨hn2,hnH⟩ := Finset.mem_Icc.mp hn
            have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
            have hn0 : (0 : ℝ) < n := by linarith
            let y := Real.log (n : ℝ)
            have hy : 0 < y := Real.log_pos hn1
            have hyh : y ≤ h := (Real.log_le_iff_le_exp hn0).mpr
              ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
            have hwb := gwWeight_bound hh0 hy hyh hη (by linarith)
            have he : Real.exp (-(η*y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
            have hc := mul_le_mul_of_nonneg_right
              (by nlinarith [sq_nonneg (y/h-1/2)] : y/h*(1-y/h) ≤ 1) hH
            have hb : gwWeight η h y ≤ B := by
              dsimp only [B]
              linear_combination hwb + 4*he + 18*hc + 18*hH1
            have hw := gwWeight_nonneg hy.le hyh hη
            have hterm : individualGwTerm η h n = gwWeight η h y * ArithmeticFunction.vonMangoldt n /
                (y * Real.sqrt n) := by
              dsimp only [individualGwTerm, gwWeight, y]
              simp only [abs_of_pos (Real.log_pos hn1), if_pos (show Real.log (n : ℝ) ≤ h from hyh)]
            have ht0 : 0 ≤ individualGwTerm η h n := by
              rw [hterm]
              exact div_nonneg (mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (Real.sqrt_nonneg _))
            have htb : individualGwTerm η h n ≤ B := by
              rw [hterm, div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr hn0))]
              exact (mul_le_mul hb ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg hB).trans
                (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le (Real.one_le_sqrt.mpr hn1.le)) hB)
            have hp : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]; simp
            rw [norm_mul, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
            exact (mul_le_of_le_one_right ht0 (hv n)).trans htb
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      apply le_trans _ (Nat.floor_le (Real.exp_pos h).le)
      exact_mod_cast (show (Finset.Icc 2 ⌊Real.exp h⌋₊).card ≤ ⌊Real.exp h⌋₊ by simp [Nat.card_Icc])

private lemma individual_gw_error {η h : ℝ} (hh : 1 ≤ h) (hη : 0 < η) (hhη : 1 ≤ η*h) :
    1 + H (η*h)/h + (1+H (η*h))/h^2 ≤ 2 + 2*H 1 := by
  have hp : 0 < h := by linarith
  have hpos := (H_pos (mul_pos hη hp)).le
  have hle := H_anti zero_lt_one hhη
  have h1 := div_le_self hpos hh
  have h2 := div_le_self (show 0 ≤ 1 + H (η*h) by linarith) (one_le_pow₀ hh (n := 2))
  linarith only [h1,h2,hle]

private lemma individual_inverse_exp {z : ℂ} {b : ℝ} (h : -Real.log ‖z‖ ≤ b) :
    ‖z⁻¹‖ ≤ Real.exp b := by
  rw [norm_inv]
  rcases eq_or_ne z 0 with rfl|hz
  · simp [Real.exp_nonneg]
  · rw [← Real.exp_log (norm_pos_iff.mpr hz), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr h

open private NegMomentClosure.compact_lower from Conjectures.NegMoments.MertensLiouvilleRhClosure
open scoped ComplexOrder
open Complex

private lemma individual_principal_compact (hG : DirichletGRH) :
    ∃ A : ℝ, 0 < A ∧ ∀ (h : ℝ) (s : ℂ), 1 ≤ h → 1 ≤ (s.re-1/2)*h → s.re ≤ 3/2 →
      |s.im| ≤ 10 → ‖primitiveInverse (1 : DirichletCharacter ℂ 1) s‖ ≤ Real.exp (A*Real.exp h) := by
  let S := Icc (1/2 : ℝ) (3/2) ×ℂ Icc (-10 : ℝ) 10
  obtain ⟨k,C,hC,Hk⟩ := NegMomentClosure.compact_lower (rh_of_grh hG) (S := S)
    (isCompact_Icc.reProdIm isCompact_Icc) (fun _ hz => hz.1.1)
  refine ⟨20*C + k + 1, by positivity, ?_⟩
  intro h s hh hηh hs ht
  have hh0 : 0 < h := by linarith
  have hη : 0 < s.re - 1/2 := pos_of_mul_pos_left (by linarith only [hηh]) hh0.le
  have hzS : s ∈ S := ⟨⟨by linarith,hs⟩,abs_le.mp ht⟩
  have hr := Hk s hzS (by linarith) hs
  have hz : 0 < ‖riemannZeta₁ s‖ := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hC.le hn
    linarith only [hr,this,pow_pos hη k]
  have hlarge : 1 ≤ (s.re - 1/2)^k * h^k := by rw [← mul_pow]; exact one_le_pow₀ hηh
  have hinv : ‖riemannZeta₁ s‖⁻¹ ≤ C * h^k := by
    rw [inv_le_iff_one_le_mul₀ hz]
    exact (hlarge.trans (mul_le_mul_of_nonneg_right hr (pow_nonneg hh0.le _))).trans_eq (by ring)
  have hnorm : ‖s-1‖ ≤ 20 := by
    calc _ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le ..
      _ ≤ |s.re| + |s.im| + 1 := by simpa using Complex.norm_le_abs_re_add_abs_im s
      _ ≤ _ := by rw [abs_of_pos (by linarith : 0 < s.re)]; linarith
  simp only [primitiveInverse, if_pos rfl, ↓reduceIte, norm_mul, norm_inv]
  have heh : h ≤ Real.exp h := by linarith only [Real.add_one_le_exp h]
  have h1e : 1 ≤ Real.exp h := Real.one_le_exp hh0.le
  calc _ ≤ 20 * (C*h^k) := mul_le_mul hnorm hinv (by positivity) (by norm_num)
    _ ≤ Real.exp (20*C) * (Real.exp h)^k := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith only [Real.add_one_le_exp (20*C)])
        (pow_le_pow_left₀ hh0.le heh k) (by positivity) (by positivity)
    _ = Real.exp (20*C+(k : ℝ)*h) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ Real.exp ((20*C+(k : ℝ)+1)*Real.exp h) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left h1e (by positivity : 0 ≤ 20*C),
        mul_le_mul_of_nonneg_left heh (Nat.cast_nonneg (α := ℝ) k), h1e])

private lemma individual_gw_strip (hG : DirichletGRH) : ∃ A : ℝ, 0 < A ∧
    ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l), χ.IsPrimitive → ∀ (h : ℝ) (s : ℂ),
    1 ≤ h → 1 ≤ (s.re - 1/2)*h → ‖primitiveInverse χ s‖ ≤
      Real.exp (A*Real.exp h + Real.log ((l : ℝ)*(2+|s.im|)) * (H 1 / h)) := by
  obtain ⟨D,hD,Hd⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hG
  obtain ⟨C,hC,Hz⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality (rh_of_grh hG)
  obtain ⟨P,hP,Hp⟩ := individual_principal_compact hG
  let B := 4 + 18*H 1
  let E := 2 + 2*H 1
  let A := 3 + B + D*E + C*(E + 3 + 2*H 1) + P
  have hH := H_pos (by norm_num : (0 : ℝ) < 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hc0 : 0 ≤ C*(E+3+2*H 1) := by positivity
  have hd0 := mul_nonneg hD.le hE.le
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro l _ χ hp h s hh hηh
  let η := s.re - 1/2
  have hh0 : 0 < h := by linarith
  have hη : 0 < η := pos_of_mul_pos_left (show 0 < (s.re - 1/2) * h from zero_lt_one.trans_le hηh) hh0.le
  have h1e : 1 ≤ Real.exp h := Real.one_le_exp hh0.le
  have he := Real.exp_pos h
  have hl0 : 0 < l := NeZero.pos l
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  let L := Real.log ((l : ℝ)*(2+|s.im|))
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hlr (by linarith only [abs_nonneg s.im]))
  have hLL := mul_nonneg hL (div_nonneg hH.le hh0.le)
  rcases le_total (3/2 : ℝ) s.re with hright|hs
  · apply (primitiveInverse_right_bound χ hp hright).trans
    have ha3 : 3 ≤ A := by dsimp only [A]; linarith only [hB,hd0,hc0,hP]
    have ha := le_mul_of_one_le_right hA.le h1e
    linarith only [Real.add_one_le_exp (A*Real.exp h + L*(H 1/h)), ha, ha3, hLL]
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  have herr := individual_gw_error hh hη hηh
  have hHle := H_anti zero_lt_one hηh
  have hLL' : L * H (η*h) / h ≤ L * (H 1 / h) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHle hh0.le) hL
  have hzline : ((1/2+η : ℝ):ℂ) + (s.im:ℂ)*Complex.I = s := by
    apply Complex.ext <;> simp [η] <;> ring
  by_cases hχ : χ = 1
  · subst χ
    have hl : l = 1 := by
      change (1 : DirichletCharacter ℂ l).conductor = l at hp
      simpa only [DirichletCharacter.conductor_one] using hp.symm
    subst l
    rcases le_total |s.im| 10 with ht|ht
    · apply (Hp h s hh hηh hs ht).trans
      apply Real.exp_le_exp.mpr
      have hpA : P ≤ A := by dsimp only [A]; linarith only [hB,hc0,hd0]
      exact (mul_le_mul_of_nonneg_right hpA he.le).trans (le_add_of_nonneg_right hLL)
    have hne : s ≠ 1 := by rintro rfl; norm_num at ht
    rw [primitiveInverse_eq hp hne, DirichletCharacter.LFunction_modOne_eq]
    apply individual_inverse_exp
    have hg := Hz η h s.im hη hη1 hh0 ht
    dsimp only at hg
    rw [hzline] at hg
    have hpoly := individual_gw_poly (fun _ => (1:ℂ)) (by simp) hη hη1 hh hηh s.im
    simp only [mul_one] at hpoly
    have htp : 0 < |s.im| := by linarith
    have ht2 : |s.im| ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have hHη := (H_pos (mul_pos hη hh0)).le
    have hdiv := div_le_self (show 0 ≤ (1+Real.exp (h/2))*(1+H (η*h)) by positivity) (one_le_pow₀ hh (n := 2))
    have hfactor : 1 + Real.exp (h/2) ≤ 2*Real.exp h := by
      linarith only [Real.exp_le_exp.mpr (by linarith : h/2 ≤ h),h1e]
    have htErr : |s.im| ^ (-2 : ℤ) * (1 + (1+Real.exp (h/2))*(1+H (η*h))/h^2) ≤
        Real.exp h * (3+2*H 1) := by
      have hm := mul_le_mul hfactor (add_le_add_right hHle 1) (by positivity) (by positivity)
      have hs1 := mul_le_of_le_one_left (show 0 ≤ 1 + (1+Real.exp (h/2))*(1+H (η*h))/h^2 by positivity) ht2
      nlinarith only [hm, hs1, hdiv,h1e]
    change -Real.log ‖riemannZeta s‖ ≤ Real.log (2+|s.im|) * H (η*h)/h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, (individualGwTerm η h n : ℂ) *
        (n:ℂ)^(-(s.im:ℂ)*Complex.I)).re + C * ((1+H (η*h)/h+(1+H (η*h))/h^2) +
        |s.im|^(-2:ℤ)*(1+(1+Real.exp (h/2))*(1+H (η*h))/h^2)) at hg
    change -_ ≤ Real.exp h * B at hpoly
    change _ ≤ E at herr
    change Real.log ((1:ℕ)*(2+|s.im|)) * H (η*h)/h ≤ _ at hLL'
    simp only [Nat.cast_one,one_mul] at hLL'
    change _ ≤ A * Real.exp h + L * (H 1/h)
    have hrest := mul_le_mul_of_nonneg_left (add_le_add (herr.trans (le_mul_of_one_le_right hE.le h1e)) htErr) hC.le
    have ha' : B + C*(E+3+2*H 1) ≤ A := by dsimp only [A]; linarith only [hd0,hP]
    nlinarith only [hg,hpoly,hLL',hrest,mul_le_mul_of_nonneg_right ha' he.le]
  · have hl3 : 3 ≤ l := by
      by_contra! hlt
      have hl12 : l = 1 ∨ l = 2 := by omega
      have hc : Fintype.card (DirichletCharacter ℂ l) ≤ 1 := by
        rw [card_dirichletCharacter_eq_totient]; rcases hl12 with rfl|rfl <;> decide
      letI := Fintype.card_le_one_iff_subsingleton.mp hc
      exact hχ (Subsingleton.elim _ _)
    simp only [primitiveInverse, if_neg hχ]
    apply individual_inverse_exp
    have hg := Hd l χ η h s.im hl3 hp hη hη1 hh0
    dsimp only at hg
    rw [hzline] at hg
    have hpoly := individual_gw_poly (fun n => χ (n : ZMod l)) (fun n => χ.norm_le_one _) hη hη1 hh hηh s.im
    change -Real.log ‖χ.LFunction s‖ ≤ L * H (η*h)/h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, (individualGwTerm η h n : ℂ) * χ (n : ZMod l) *
        (n:ℂ)^(-(s.im:ℂ)*Complex.I)).re + D*(1+H (η*h)/h+(1+H (η*h))/h^2) at hg
    change -_ ≤ Real.exp h * B at hpoly
    change _ ≤ E at herr
    change _ ≤ A*Real.exp h + L*(H 1/h)
    have ha' : B + D*E ≤ A := by dsimp only [A]; linarith only [hc0,hP]
    have he' := mul_le_mul_of_nonneg_left (herr.trans (le_mul_of_one_le_right hE.le h1e)) hD.le
    nlinarith only [hg,hpoly,hLL',he',mul_le_mul_of_nonneg_right ha' he.le]

end

section
open Set Real CriticalEndpointDirichletMoment_aux

private lemma individual_strip_normalized {A : ℝ} (hA : 0 < A) {x X h : ℝ}
    (hx : 1 ≤ x) (hX : X = Real.log x) (hX1 : 1 < X) (hh : 1 ≤ h) (hhX : h+h = Real.log X)
    {l m : ℕ} [NeZero l] [NeZero (l*m)] (hm : 0 < m) (hlmx : ((l*m : ℕ) : ℝ) ≤ x)
    (flag : Bool) (χ : DirichletCharacter ℂ l)
    (Hχ : ∀ s : ℂ, 1 ≤ (s.re-1/2)*h → ‖primitiveInverse χ s‖ ≤
        Real.exp (A*Real.exp h + Real.log ((l:ℝ)*(2+|s.im|))*(H 1/h)))
    (s : ℂ) (hs : 1/2 + 1/h ≤ s.re) :
    ‖continuedTwist flag (dvd_mul_right l m) χ s‖ ≤
      Real.exp ((A+2*H 1+4*Real.log 4+2)*(X/h)) * (1+|s.im|)^(H 1/h) := by
  let U := X/h
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hH := H_pos (by norm_num : (0:ℝ)<1)
  have hl : 0 < l := NeZero.pos l
  have hml : (m:ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hl hm) (dvd_mul_left m l))).trans hlmx
  have hll : (l:ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hl hm) (dvd_mul_right l m))).trans hlmx
  have hex : Real.exp h * Real.exp h = X := by rw [← Real.exp_add,hhX,Real.exp_log hX0]
  have hhe : h ≤ Real.exp h := by linarith only [Real.add_one_le_exp h]
  have heU : Real.exp h ≤ U := (le_div_iff₀ hh0).mpr (by nlinarith only [hex,mul_le_mul_of_nonneg_right hhe (Real.exp_pos h).le])
  have hhU := hhe.trans heU
  have hη : 1 ≤ (s.re-1/2)*h := (div_le_iff₀ hh0).mp (by linarith only [hs])
  let v : ℝ := 1+|s.im|
  have hv : 0 < v := by dsimp [v]; positivity
  have hlog : Real.log ((l:ℝ)*(2+|s.im|)) ≤ 2*X + Real.log v := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have hlx := Real.log_le_log (Nat.cast_pos.mpr hl) hll
    have ht := Real.log_le_log (by positivity : 0<2+|s.im|) (show 2+|s.im| ≤ 2*v by dsimp [v]; linarith only [abs_nonneg s.im])
    rw [Real.log_mul (by norm_num) hv.ne'] at ht
    linarith only [hlx,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hX,hX1]
  have hp := Hχ s hη
  have heuler := eulerWeight_individual hm hX1 ((Real.log_le_log (Nat.cast_pos.mpr hm) hml).trans_eq hX.symm)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hE : eulerWeight m ≤ Real.exp ((4*Real.log 4)*U) := by
    apply heuler.trans (Real.exp_le_exp.mpr _)
    rw [← hhX, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX0.le hh0 (by linarith)) (by positivity)
  have hpr : ‖primitiveInverse χ s‖ ≤ Real.exp ((A+2*H 1)*U)*v^(H 1/h) := by
    apply hp.trans
    rw [Real.rpow_def_of_pos hv, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hv' := mul_le_mul_of_nonneg_right hlog (div_nonneg hH.le hh0.le)
    calc _ ≤ A*U + (2*X+Real.log v)*(H 1/h) := add_le_add (mul_le_mul_of_nonneg_left heU hA.le) hv'
      _ = _ := by dsimp only [U]; ring
  have hden : 0 < 2*s.re-1 := by nlinarith only [hs,one_div_pos.mpr hh0]
  have hnum : 1+1/(2*s.re-1) ≤ Real.exp (2*U) := by
    have hu : 1/(2*s.re-1) ≤ h := (div_le_iff₀ hden).mpr (by nlinarith only [hη])
    linarith only [hu,hh,hhU,Real.add_one_le_exp (2*U)]
  apply (continuedTwist_norm hm.ne' flag χ (by linarith only [hs,one_div_pos.mpr hh0])).trans
  have hEn : 0 ≤ eulerWeight m := by
    unfold eulerWeight
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (eulerPrimeFactor_gt_one (Nat.prime_of_mem_primeFactors hp)).le
  calc _ ≤ Real.exp (2*U) * ((Real.exp ((A+2*H 1)*U)*v^(H 1/h))*Real.exp ((4*Real.log 4)*U)) :=
          mul_le_mul hnum (mul_le_mul hpr hE hEn (by positivity)) (mul_nonneg (norm_nonneg _) hEn) (by positivity)
    _ = _ := by
      change _ = Real.exp ((A+2*H 1+4*Real.log 4+2)*U)*v^(H 1/h)
      rw [show (A+2*H 1+4*Real.log 4+2)*U = 2*U + (A+2*H 1)*U + (4*Real.log 4)*U by ring, Real.exp_add, Real.exp_add]
      ring

end

section
open Set Real CriticalEndpointDirichletMoment_aux

lemma individual_variance_input (hG : DirichletGRH) : IndividualVarianceInput := by
  obtain ⟨A,hA,HA⟩ := individual_gw_strip hG
  let V := H 1
  have hV : 0 < V := H_pos (by norm_num)
  let D := A + 2*V + 4*Real.log 4 + 2
  let E := D + 2 + 24*(V+1) + 1
  have hD : 0 < D := by dsimp only [D]; have := Real.log_pos (by norm_num : (1:ℝ)<4); positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨4*E,324^2,Real.exp (Real.exp (2*(V+4))),by positivity,by norm_num,?_⟩
  intro x hx q hq hqx g hg ψ
  let X := Real.log x
  let h := Real.log X / 2
  let U := X/h
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hXX : Real.exp (2*(V+4)) ≤ X := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hX : 1 < X := (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*(V+4))).trans_le hXX
  have hx1 : 1 ≤ x := Real.one_le_exp (show 0 ≤ X by linarith) |>.trans_eq (Real.exp_log hx0)
  have hx2 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx1
  have hhV : V+4 ≤ h := by
    have ht := Real.log_le_log (Real.exp_pos _) hXX
    rw [Real.log_exp] at ht
    dsimp only [h]; linarith
  have hh : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhX : h+h = Real.log X := by dsimp only [h]; ring
  have heX : Real.exp h * Real.exp h = X := by rw [← Real.exp_add,hhX,Real.exp_log (by linarith)]
  have hhe : h ≤ Real.exp h := by linarith only [Real.add_one_le_exp h]
  have heU : Real.exp h ≤ U := (le_div_iff₀ hh0).mpr (by nlinarith only [heX,mul_le_mul_of_nonneg_right hhe (Real.exp_pos h).le])
  have hhU := hhe.trans heU
  let z : ℝ := (⌊x⌋₊:ℝ)+1/2
  let d : ℝ := 1/(3*(4*z))
  have hz1 : 1 ≤ z := by dsimp only [z]; linarith only [show (1:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hx2]
  have hz : 0 < z := by linarith
  have hzx : z ≤ 2*x := by dsimp only [z]; linarith only [Nat.floor_le hx0.le,hx1]
  have hzlog : Real.log z ≤ 2*X := by
    have ht := Real.log_le_log hz hzx
    rw [Real.log_mul (by norm_num) hx0.ne'] at ht
    linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hX]
  let σ := 1/2 + 1/h
  let a := V/h
  let ε := 1/h
  have hε : 0 < ε := one_div_pos.mpr hh0
  have ha : 0 ≤ a := div_nonneg hV.le hh0.le
  have ha2 : a ≤ 2 := (div_le_iff₀ hh0).mpr (by linarith)
  have haε : a+ε ≤ 3 := by dsimp only [a,ε]; rw [← add_div,div_le_iff₀ hh0]; linarith
  have hσ : 1/2 < σ := by dsimp only [σ]; linarith only [one_div_pos.mpr hh0]
  have hσ2 : σ ≤ 2 := by dsimp only [σ]; linarith only [one_div_le_one_div_of_le zero_lt_one hh]
  have hzσ : z^σ ≤ 2*Real.sqrt x * Real.exp (2*U) := by
    rw [show σ = 1/2 + 1/h by rfl,Real.rpow_add hz,← Real.sqrt_eq_rpow,Real.rpow_def_of_pos hz]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow,Real.sq_sqrt hx0.le]; linarith only [hzx,hx0]
    · apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right hzlog hε.le).trans_eq (by dsimp only [U]; ring)
  have hdis : 1 / d^(a+ε) ≤ Real.exp (24*(V+1)*U) := by
    have hlog : Real.log (3*(4*z)) ≤ 24*X := by
      rw [show 3*(4*z)=12*z by ring,Real.log_mul (by norm_num) hz.ne']
      linarith only [hzlog,hX,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) <12)]
    rw [show d = (3*(4*z))⁻¹ by simp [d,one_div],Real.inv_rpow (by positivity),one_div,inv_inv,
      Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hlog (add_nonneg ha hε.le)).trans_eq (by dsimp only [a,ε,U]; ring)
  have hεU : 2/ε ≤ 2*Real.exp U := by
    have hUe : U ≤ Real.exp U := by linarith only [Real.add_one_le_exp U]
    dsimp only [ε]; rw [div_div_eq_mul_div,div_one]; linarith
  letI : NeZero q := ⟨by omega⟩
  have induced {q l : ℕ} [NeZero q] (hd : l ∣ q) (hqx' : (q:ℝ) ≤ x)
      (χ : DirichletCharacter ℂ l) (hp : χ.IsPrimitive) (flag : Bool) :
      ‖twist (fun n => if flag then (ArithmeticFunction.liouville n : ℝ)
        else (ArithmeticFunction.moebius n : ℝ)) x (χ.changeLevel hd)‖ ≤ 324 * Real.sqrt x * Real.exp (E*U) := by
    obtain ⟨m,rfl⟩ := hd
    have hlm : 0 < l*m := NeZero.pos _
    have hl : 0 < l := Nat.pos_of_ne_zero (fun he => by simp [he] at hlm)
    have hm : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hlm)
    letI : NeZero l := ⟨hl.ne'⟩
    have hf := individual_strip_normalized hA hx1 rfl hX hh hhX hm hqx' flag χ
      (fun s hsh => HA l χ hp h s hh hsh)
    have hi := individual_sharp_from_strip hG (dvd_mul_right l m) χ hp flag ⌊x⌋₊ hx2 hσ hσ2 ha ha2 hε haε
      (Real.exp_pos (D*U)).le (fun s hs => hf s hs.1)
    change ‖twist _ (⌊x⌋₊:ℝ) _‖ ≤ Real.exp (D*U)*z^σ*(3*3^(3:ℕ)/d^(a+ε))*(2/ε) at hi
    have heq : twist (fun n => if flag then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ))
        (⌊x⌋₊:ℝ) (χ.changeLevel (dvd_mul_right l m)) = twist
          (fun n => if flag then (ArithmeticFunction.liouville n : ℝ) else (ArithmeticFunction.moebius n : ℝ))
          x (χ.changeLevel (dvd_mul_right l m)) := by simp only [twist,Nat.floor_natCast]
    rw [heq] at hi
    apply hi.trans
    have hdB : 3*3^(3:ℕ)/d^(a+ε) ≤ 81*Real.exp (24*(V+1)*U) := by calc
      _ = 81*(1/d^(a+ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdis (by norm_num)
    calc _ ≤ (Real.exp (D*U)*(2*Real.sqrt x*Real.exp (2*U)))*(81*Real.exp (24*(V+1)*U))*(2*Real.exp U) := by
            gcongr
      _ = _ := by
        rw [show E*U = D*U + 2*U + 24*(V+1)*U + U by dsimp only [E]; ring]
        simp only [Real.exp_add]; ring
  have hhg : ‖twist g x ψ‖ ≤ 324*Real.sqrt x*Real.exp (E*U) := by
    rcases hg with rfl|rfl
    · simpa only [Bool.false_eq_true, if_false,ψ.changeLevel_primitiveCharacter] using
        induced ψ.conductor_dvd_level hqx ψ.primitiveCharacter ψ.primitiveCharacter_isPrimitive false
    · simpa only [if_true,ψ.changeLevel_primitiveCharacter] using
        induced ψ.conductor_dvd_level hqx ψ.primitiveCharacter ψ.primitiveCharacter_isPrimitive true
  calc _ ≤ (324*Real.sqrt x*Real.exp (E*U))^2 := pow_le_pow_left₀ (norm_nonneg _) hhg 2
    _ = _ := by
      have heq : (2:ℝ)*(E*U) = 4*E*Real.log x/Real.log (Real.log x) := by
        change 2*(E*(X/(Real.log X/2))) = 4*E*X/Real.log X
        rw [div_div_eq_mul_div]; ring
      rw [mul_pow,mul_pow,Real.sq_sqrt hx0.le,← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [heq]

end

lemma variance_parameters {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hi : IndividualVarianceInput) (hs : WindowVarianceInput δ) : VarianceAnalyticBounds δ := by
  obtain ⟨b, A, Xi, hb, hA, hind⟩ := hi
  let k := b + 1
  have hk : 0 < k := by dsimp [k]; linarith
  obtain ⟨c, B, Xs, hc, hB, hwin⟩ := hs k hk
  refine ⟨c * Real.exp k, max A B,
    max (Real.exp 2) (max (max Xi Xs) (max (Real.exp (2 / δ)) (Real.exp (Real.exp (2 * k / δ))))),
    mul_pos hc (Real.exp_pos _), hA.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro x hx
  simp only [max_le_iff] at hx
  obtain ⟨hex2, ⟨hxi, hxs⟩, heδ, heD⟩ := hx
  have hx0 := (Real.exp_pos 2).trans_le hex2
  let X := Real.log x
  let D := Real.log X
  have hX2 : 2 ≤ X := (Real.le_log_iff_exp_le hx0).mpr hex2
  have hX : 0 < X := by linarith
  have hD : 0 < D := Real.log_pos (by linarith)
  have hδX : 2 ≤ X * δ := (div_le_iff₀ hδ).mp ((Real.le_log_iff_exp_le hx0).mpr heδ)
  have hkD : 2 * k ≤ D * δ := (div_le_iff₀ hδ).mp
    ((Real.le_log_iff_exp_le hX).mpr ((Real.le_log_iff_exp_le hx0).mpr heD))
  have hQexp : x ^ δ = Real.exp (X * δ) := Real.rpow_def_of_pos hx0 _
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hQ : 2 ≤ x ^ δ := by
    rw [hQexp]
    exact he1.trans (Real.exp_le_exp.mpr (by linarith))
  have hx1 : 1 ≤ x := (by linarith [Real.add_one_le_exp (2 : ℝ)] : 1 ≤ Real.exp 2).trans hex2
  have hQx : x ^ δ ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show δ ≤ 1 by linarith)
  let U := Real.exp (b * X / D)
  let M := ⌊2 * U⌋₊
  have hU : 1 ≤ U := Real.one_le_exp (by positivity)
  have hUM : U ≤ (M : ℝ) := by
    have hh := Nat.lt_floor_add_one (2 * U)
    change U ≤ (⌊2 * U⌋₊ : ℝ)
    linarith
  have hM : 1 ≤ M := by exact_mod_cast (hU.trans hUM : (1 : ℝ) ≤ M)
  have hexX : 2 ≤ Real.exp (X / D) :=
    he1.trans (Real.exp_le_exp.mpr ((one_le_div hD).mpr (Real.log_le_self hX.le)))
  have hcut : (M : ℝ) ≤ Real.exp (k * X / D) := by
    calc
      _ ≤ 2 * U := Nat.floor_le (by positivity)
      _ ≤ Real.exp (X / D) * U := mul_le_mul_of_nonneg_right hexX (Real.exp_pos _).le
      _ = _ := by dsimp only [U, k]; rw [← Real.exp_add]; congr 1 <;> ring
  have hslope : k / D ≤ δ := (div_le_iff₀ hD).mpr (by nlinarith only [hkD, hk])
  have hMQ : M ≤ ⌊x ^ δ⌋₊ := Nat.le_floor (hcut.trans (by
    rw [hQexp, Real.exp_le_exp]
    convert mul_le_mul_of_nonneg_left hslope hX.le using 1 <;> ring))
  refine ⟨hQ, M, hM, hMQ, ?_⟩
  intro g hg
  constructor
  · intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hml : Real.log (m : ℝ) ≤ k * X / D :=
      (Real.log_le_iff_le_exp (by linarith)).mpr ((Nat.cast_le.mpr hmM).trans hcut)
    let Δ := δ - Real.log m / X
    have hΔ : Δ ≤ δ := sub_le_self _ (div_nonneg (Real.log_nonneg hmr) hX.le)
    have hbudget : (δ - Δ) * D ≤ k := by
      simp only [Δ, sub_sub_cancel, div_mul_eq_mul_div]
      exact (div_le_iff₀ hX).mpr ((le_div_iff₀ hD).mp hml)
    have hΔlo : δ / 2 ≤ Δ := by
      by_contra! hh
      have hh' := mul_lt_mul_of_pos_right (show δ / 2 < δ - Δ by linarith) hD
      nlinarith only [hh', hbudget, hkD]
    have hpow : X ^ (1 / 2 - Δ) ≤ Real.exp k * X ^ (1 / 2 - δ) := by
      rw [show 1 / 2 - Δ = (δ - Δ) + (1 / 2 - δ) by ring, Real.rpow_add hX]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX.le _)
      rw [Real.rpow_def_of_pos hX, Real.exp_le_exp]
      simpa only [D, mul_comm] using hbudget
    have hscale : varianceScale Δ c x ≤ varianceScale δ (c * Real.exp k) x := by
      unfold varianceScale
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hD.le
      exact (mul_le_mul_of_nonneg_left hpow hc.le).trans_eq (mul_assoc _ _ _).symm
    exact (hwin x hxs m hm1 hΔlo hΔ hbudget g hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right A B) hx0.le) hscale
        (Real.exp_pos _).le (mul_nonneg (hA.trans_le (le_max_left _ _)).le hx0.le))
        (sq_nonneg _))
  · intro q hq1 hq χ
    have hqx := ((Nat.cast_le.mpr hq).trans (Nat.floor_le (le_trans (by norm_num) hQ))).trans hQx
    exact (hind x hxi q hq1 hqx g hg χ).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left A B) hx0.le) hUM (Real.exp_pos _).le
      (mul_nonneg (hA.trans_le (le_max_left _ _)).le hx0.le))

lemma closure_from_analytic_bounds (δ : ℝ) (h : VarianceAnalyticBounds δ) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      let Q := x ^ δ
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        classEnergy (fun n => (ArithmeticFunction.moebius n : ℝ)) x q) ≤
        K * Q * x * varianceScale δ C x ∧
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        classEnergy (fun n => (ArithmeticFunction.liouville n : ℝ)) x q) ≤
        K * Q * x * varianceScale δ C x := by
  obtain ⟨C, B, x0, hC, hB, hx0, hbound⟩ := h
  obtain ⟨K, hK, hsum⟩ := variance_from_induced_means
  refine ⟨C, 2 * K * B, x0, hC, by positivity, hx0, ?_⟩
  intro x hx
  let Q := x ^ δ
  obtain ⟨hQ, M, hM, hMQ, hparts⟩ := hbound x hx
  have hxpos : 0 < x := (Real.exp_pos 2).trans_le (hx0.trans hx)
  have hlog : 2 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hxpos]
    exact hx0.trans hx
  have hscale : 1 ≤ varianceScale δ C x := by
    apply Real.one_le_exp
    exact div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
      (Real.log_nonneg (by linarith))
  have hbx : 0 ≤ B * x := mul_nonneg hB.le hxpos.le
  have hsmall : 0 ≤ B * x * varianceScale δ C x :=
    mul_nonneg hbx (zero_le_one.trans hscale)
  have hle : B * x ≤ B * x * varianceScale δ C x :=
    le_mul_of_one_le_right hbx hscale
  have hboth (g : ℕ → ℝ) (hg : varianceCoefficient g) :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, classEnergy g x q) ≤
        (2 * K * B) * Q * x * varianceScale δ C x := by
    obtain ⟨hs, ht⟩ := hparts g hg
    have hb := hsum g x Q _ _ M hQ hsmall hbx hM hMQ hs
      (fun m hm => inducedMean_le_of_twist_sq g x (by dsimp only [Q]; linarith)
        (le_trans hM (Finset.mem_Ioc.mp hm).1.le) (mul_nonneg hbx (Nat.cast_nonneg M)) ht)
    calc
      _ ≤ _ := hb
      _ ≤ K * Q * (B * x * varianceScale δ C x + B * x * varianceScale δ C x) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hle)
          (mul_nonneg hK.le (by dsimp only [Q]; linarith))
      _ = _ := by ring
  exact ⟨hboth _ (Or.inl rfl), hboth _ (Or.inr rfl)⟩

lemma boundary_family_sieve (R : ℝ) (hR : 0 ≤ R) (M L : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Ico M (M + L), ‖a n‖ ≤ 1) :
    familyMean R (fun l χ => ‖∑ n ∈ Finset.Ico M (M + L), a n * χ (n : ZMod l)‖ ^ 2) ≤
      (1 / R ^ 2) * (((L : ℝ) + R ^ 2) * (L : ℝ)) := by
  classical
  have hsub : Finset.Ioc ⌊R / 2⌋₊ ⌊R⌋₊ ⊆ Finset.Icc 1 ⌊R⌋₊ := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hmass : (∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2) ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Finset.Ico M (M + L), (1 : ℝ) := Finset.sum_le_sum fun n hn =>
        (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2).trans_eq (one_pow _)
      _ = _ := by simp
  have hfloor : (⌊R⌋₊ : ℝ) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR) 2
  unfold familyMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ => sq_nonneg _))
    _ ≤ _ := Conjectures.Goldbach.SharpMultiplicativeLargeSieve M L ⌊R⌋₊ a
    _ ≤ _ := mul_le_mul (add_le_add le_rfl hfloor) hmass
      (Finset.sum_nonneg fun n _ => sq_nonneg _) (by positivity)

lemma varianceCoefficient_abs {g : ℕ → ℝ} (hg : varianceCoefficient g) (n : ℕ) : |g n| ≤ 1 := by
  rcases hg with rfl | rfl
  · change |(ArithmeticFunction.moebius n : ℝ)| ≤ 1
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · by_cases hn : n = 0
    · simp [hn]
    · simp [ArithmeticFunction.liouville_apply hn, abs_pow]

noncomputable def boundaryCoeff (g : ℕ → ℝ) (x d : ℝ) (j m n : ℕ) : ℂ :=
  if 1 ≤ n ∧ n.Coprime m then
    ((g n * (1 - boxCutoff d j ((n : ℝ) / x)) : ℝ) : ℂ) else 0

lemma boundaryCoeff_norm {g : ℕ → ℝ} (hg : varianceCoefficient g) (x d : ℝ) (j m n : ℕ) :
    ‖boundaryCoeff g x d j m n‖ ≤ 1 := by
  unfold boundaryCoeff
  split
  · obtain ⟨h0, h1⟩ := boxCutoff_mem d j ((n : ℝ) / x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (mul_le_mul_of_nonneg_right (varianceCoefficient_abs hg n) (sub_nonneg.mpr h1)).trans
      (by linarith)
  · simp

lemma box_boundary_mean {g : ℕ → ℝ} (hg : varianceCoefficient g) {R x d : ℝ} (j m : ℕ)
    (hx : 1 ≤ x) (hR : 1 ≤ R) (hRx : R ≤ Real.sqrt x) (hd : 0 ≤ d)
    (hwidth : x * (d * (j : ℝ)) ≤ R * Real.sqrt x) :
    familyMean R (fun l χ => ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        boundaryCoeff g x d j m n * χ (n : ZMod l)‖ ^ 2) ≤ 12 * x := by
  classical
  let B := ⌊x * Real.exp (-(d * (j : ℝ)))⌋₊
  let N := ⌊x⌋₊
  let L := N + 1 - B
  have hx0 : 0 < x := by linarith
  have hR0 : 0 < R := by linarith
  have hbN : B ≤ N := Nat.floor_le_floor (by
    calc
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hd (Nat.cast_nonneg j)))) hx0.le
      _ = _ := mul_one _)
  have hBL : B + L = N + 1 := by dsimp only [L]; omega
  have hS (l : ℕ) (χ : DirichletCharacter ℂ l) :
      (∑ n ∈ Finset.Icc 1 N, boundaryCoeff g x d j m n * χ (n : ZMod l)) =
      ∑ n ∈ Finset.Ico B (B + L), boundaryCoeff g x d j m n * χ (n : ZMod l) := by
    rw [hBL]
    let f (n : ℕ) := boundaryCoeff g x d j m n * χ (n : ZMod l)
    change (∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.Ico B (N + 1), f n
    trans ∑ n ∈ Finset.range (N + 1), f n
    · apply Finset.sum_subset
      · exact fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
      · intro n hn hnot
        simp only [Finset.mem_range, Finset.mem_Icc] at hn hnot
        have hz : n = 0 := by omega
        simp [f, boundaryCoeff, hz]
    · symm
      apply Finset.sum_subset
      · exact fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
      · intro n hn hnot
        simp only [Finset.mem_range, Finset.mem_Ico] at hn hnot
        have hnB : n < B := by omega
        have hnr : (n : ℝ) < x * Real.exp (-(d * (j : ℝ))) :=
          (Nat.cast_lt.mpr hnB).trans_le (Nat.floor_le (by positivity))
        have hv : (n : ℝ) / x < Real.exp (-(d * (j : ℝ))) :=
          (div_lt_iff₀ hx0).mpr (by simpa only [mul_comm] using hnr)
        have hcut := boxCutoff_one hd j hv
        simp [f, boundaryCoeff, hcut]
  have hL : (L : ℝ) ≤ R * Real.sqrt x + 2 := by
    have hb := Nat.lt_floor_add_one (x * Real.exp (-(d * (j : ℝ))))
    change x * Real.exp (-(d * (j : ℝ))) < (B : ℝ) + 1 at hb
    have hn : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d * (j : ℝ)))) hx0.le
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hBL
    push_cast at hcast
    nlinarith only [hn, hb, he, hwidth, hcast]
  have hXY : 1 ≤ R * Real.sqrt x := one_le_mul_of_one_le_of_one_le hR (Real.one_le_sqrt.mpr hx)
  have hL' : (L : ℝ) ≤ 3 * R * Real.sqrt x := by nlinarith only [hL,hXY]
  have hnorm := boundary_family_sieve R hR0.le B L (boundaryCoeff g x d j m)
    (fun n _ => boundaryCoeff_norm hg x d j m n)
  change familyMean R (fun l χ => ‖∑ n ∈ Finset.Icc 1 N,
    boundaryCoeff g x d j m n * χ (n : ZMod l)‖ ^ 2) ≤ _
  simp_rw [hS]
  refine hnorm.trans ?_
  calc
    _ ≤ (1 / R ^ 2) * ((3 * R * Real.sqrt x + R ^ 2) * (3 * R * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add hL' le_rfl) hL'
        (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 9 * (Real.sqrt x) ^ 2 + 3 * R * Real.sqrt x := by field_simp [hR0.ne'] <;> ring
    _ ≤ 12 * x := by
      have hh := mul_le_mul_of_nonneg_right hRx (Real.sqrt_nonneg x)
      nlinarith only [hh, Real.sq_sqrt hx0.le]

lemma induced_char_apply (l m n : ℕ) (χ : DirichletCharacter ℂ l) :
    DirichletCharacter.changeLevel (dvd_mul_right l m) χ (n : ZMod (l * m)) =
      if n.Coprime m then χ (n : ZMod l) else 0 := by
  by_cases hn : n.Coprime (l * m)
  · rw [if_pos (Nat.coprime_mul_iff_right.mp hn).2]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right l m) hn.isCoprime
  · rw [MulChar.map_nonunit _ (fun hu => hn ((ZMod.isUnit_iff_coprime _ _).mp hu))]
    split_ifs with hm
    · symm
      exact χ.map_nonunit (fun hu => hn (Nat.coprime_mul_iff_right.mpr
        ⟨(ZMod.isUnit_iff_coprime _ _).mp hu, hm⟩))
    · rfl

noncomputable def smoothedTwist (g : ℕ → ℝ) (x d : ℝ) (j m : ℕ) {l : ℕ}
    (χ : DirichletCharacter ℂ l) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (g n : ℂ) * DirichletCharacter.changeLevel (dvd_mul_right l m) χ (n : ZMod (l * m)) *
      (boxCutoff d j ((n : ℝ) / x) : ℂ)

lemma twist_split_boundary (g : ℕ → ℝ) (x d : ℝ) (j m l : ℕ)
    (χ : DirichletCharacter ℂ l) :
    twist g x (DirichletCharacter.changeLevel (dvd_mul_right l m) χ) =
      smoothedTwist g x d j m χ + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, boundaryCoeff g x d j m n * χ (n : ZMod l) := by
  unfold twist smoothedTwist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [induced_char_apply]
  by_cases hm : n.Coprime m
  · have hc : 1 ≤ n ∧ n.Coprime m := ⟨(Finset.mem_Icc.mp hn).1, hm⟩
    simp only [if_pos hm, boundaryCoeff, if_pos hc,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · simp [hm, boundaryCoeff]

lemma inducedMean_le_smooth_boundary {g : ℕ → ℝ} (hg : varianceCoefficient g)
    {x Q d : ℝ} (j m : ℕ) (hx : 1 ≤ x) (hR : 1 ≤ Q / m)
    (hRx : Q / m ≤ Real.sqrt x) (hd : 0 ≤ d)
    (hwidth : x * (d * (j : ℝ)) ≤ (Q / m) * Real.sqrt x) :
    inducedMean g x Q m ≤
      2 * familyMean (Q / m) (fun _ χ => ‖smoothedTwist g x d j m χ‖ ^ 2) + 24 * x := by
  classical
  let F (l : ℕ) (χ : DirichletCharacter ℂ l) := ‖smoothedTwist g x d j m χ‖ ^ 2
  let G (l : ℕ) (χ : DirichletCharacter ℂ l) :=
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, boundaryCoeff g x d j m n * χ (n : ZMod l)‖ ^ 2
  have hle (l : ℕ) (χ : DirichletCharacter ℂ l) :
      inducedEnergy g x (l * m) l χ ≤ 2 * F l χ + 2 * G l χ := by
    rw [inducedEnergy, dif_pos (dvd_mul_right l m), twist_split_boundary g x d j]
    dsimp only [F, G]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith only [sq_nonneg
      (‖smoothedTwist g x d j m χ‖ - ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, boundaryCoeff g x d j m n * χ (n : ZMod l)‖)]
  have hlinear : familyMean (Q / m) (fun l χ => 2 * F l χ + 2 * G l χ) =
      2 * familyMean (Q / m) F + 2 * familyMean (Q / m) G := by
    simp only [familyMean, two_mul, Finset.sum_add_distrib, mul_add]
  have hb : familyMean (Q / m) G ≤ 12 * x := box_boundary_mean hg j m hx hR hRx hd hwidth
  calc
    _ ≤ familyMean (Q / m) (fun l χ => 2 * F l χ + 2 * G l χ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun χ _ => hle l χ
    _ = _ := hlinear
    _ ≤ _ := by change 2 * familyMean (Q / m) F + 2 * familyMean (Q / m) G ≤ _; dsimp only [F] at *; linarith

section

open MeasureTheory

private lemma interval_square_mean {T b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (T + b))
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume T (T + b)) :
    (∫ t in T..T+b, f t) ^ 2 ≤ b * ∫ t in T..T+b, (f t) ^ 2 := by
  let u := ∫ t in T..T+b, f t
  have hv := intervalIntegral.integral_nonneg_of_forall (a := T) (b := T+b) (μ := volume) (le_add_of_nonneg_right hb.le)
    (fun t : ℝ => sq_nonneg (b * f t - u))
  have hex (t : ℝ) : (b * f t - u) ^ 2 = b ^ 2 * f t ^ 2 - (2 * b * u) * f t + u ^ 2 := by ring
  simp_rw [hex] at hv
  rw [intervalIntegral.integral_add ((hf2.const_mul _).sub (hf.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (hf2.const_mul _) (hf.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hv
  change u ^ 2 ≤ _
  change 0 ≤ b ^ 2 * (∫ t in T..T+b, f t ^ 2) - 2 * b * u * u + b * u ^ 2 at hv
  by_contra! h
  have hp := mul_pos hb (sub_pos.mpr h)
  nlinarith only [hv,hp]

lemma family_window_kernel_bound (R T b K : ℝ) (hb : 0 < b)
    (F : (l : ℕ) → DirichletCharacter ℂ l → ℝ → ℂ) (w : ℝ → ℂ)
    (hFw : ∀ l χ, IntervalIntegrable (fun t => ‖w t * F l χ t‖) volume T (T + b))
    (hF : ∀ l χ, IntervalIntegrable (fun t => ‖F l χ t‖) volume T (T + b))
    (hF2 : ∀ l χ, IntervalIntegrable (fun t => ‖F l χ t‖ ^ 2) volume T (T + b))
    (hw : ∀ t ∈ Set.Icc T (T+b), ‖w t‖ ≤ K) :
    familyMean R (fun l χ => ‖∫ t in T..T+b, w t * F l χ t‖ ^ 2) ≤
      (b * K ^ 2) * familyMean R (fun l χ => ∫ t in T..T+b, ‖F l χ t‖ ^ 2) := by
  classical
  have hab : T ≤ T + b := le_add_of_nonneg_right hb.le
  have hpt (l : ℕ) (χ : DirichletCharacter ℂ l) :
      ‖∫ t in T..T+b, w t * F l χ t‖ ^ 2 ≤ (b * K ^ 2) * ∫ t in T..T+b, ‖F l χ t‖ ^ 2 := by
    have h₁ := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun t => w t * F l χ t) hab
    have h₂ := intervalIntegral.integral_mono_on hab (hFw l χ) ((hF l χ).const_mul K)
      (fun t ht => (norm_mul (w t) (F l χ t)).le.trans
        (mul_le_mul_of_nonneg_right (hw t ht) (norm_nonneg _)))
    rw [intervalIntegral.integral_const_mul] at h₂
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2
    rw [mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left (interval_square_mean hb (hF l χ) (hF2 l χ))
      (sq_nonneg K)).trans_eq (by ring))
  let Z := b * K ^ 2
  have hlin : familyMean R (fun l χ => Z * ∫ t in T..T+b, ‖F l χ t‖ ^ 2) =
      Z * familyMean R (fun l χ => ∫ t in T..T+b, ‖F l χ t‖ ^ 2) := by
    simp only [familyMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun χ _ => ?_
    ring
  apply le_trans _ hlin.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hpt l χ)
    (by positivity)

end

section

open Filter MeasureTheory

private lemma one_le_eulerWeight (m : ℕ) : 1 ≤ eulerWeight m := by
  apply Finset.one_le_prod₀
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hr : 1 < Real.sqrt (p : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hi := inv_lt_one_of_one_lt₀ hr
  exact ((one_lt_inv₀ (by linarith : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹)).mpr
    (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hr)))).le

private lemma choose_window_index {X Δ : ℝ} (hX : 0 < X) (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1/2) :
    ∃ j : ℕ, (2 : ℝ)^j ≤ Real.exp ((1/2-Δ)*X) ∧
      Real.exp ((1/2-Δ)*X) ≤ 2*(2 : ℝ)^j ∧ (j : ℝ) ≤ X := by
  let y := (1/2-Δ)*X
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hΔ') hX.le
  have hc : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc0 : 0 < Real.log 2 := by linarith
  let j := ⌊y / Real.log 2⌋₊
  have hlo : (j : ℝ) * Real.log 2 ≤ y :=
    (le_div_iff₀ hc0).mp (Nat.floor_le (div_nonneg hy hc0.le))
  have hhi : y ≤ ((j : ℝ)+1)*Real.log 2 :=
    ((div_lt_iff₀ hc0).mp (Nat.lt_floor_add_one (y / Real.log 2))).le
  have hpow : Real.exp ((j : ℝ)*Real.log 2) = (2 : ℝ)^j := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨j, hpow ▸ (Real.exp_le_exp.mpr hlo), ?_, ?_⟩
  · calc Real.exp y ≤ Real.exp (((j : ℝ)+1)*Real.log 2) := Real.exp_le_exp.mpr hhi
      _ = 2*(2 : ℝ)^j := by rw [add_mul, one_mul, Real.exp_add, hpow, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  · dsimp [y] at hlo
    nlinarith only [hlo, mul_nonneg hΔ hX.le,
      mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (sub_nonneg.mpr hc.le)]

-- The polylogarithmic losses in the moment are absorbed at every fixed exponent below one half.
private lemma log_cube_budget {δ : ℝ} (hδ : δ < 1/2) : ∀ᶠ X : ℝ in atTop,
    (Real.log X)^3 ≤ X^(1/2-δ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (sub_pos.mpr hδ)).bound zero_lt_one
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hX hx
  have hX0 := zero_lt_one.trans hx
  simpa only [← Real.rpow_natCast (Real.log X) 3, Nat.cast_ofNat] using
    (show (Real.log X) ^ (3 : ℝ) ≤ X ^ (1/2-δ) by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Real.log_pos hx) _),
        abs_of_pos (Real.rpow_pos_of_pos hX0 _), one_mul] using hX)

private lemma window_final_scale {X x δ Δ E A η : ℝ} (hx : 0 < x) (hX : X = Real.log x)
    (hL : 1 ≤ Real.log X) (hX1 : 1 ≤ X) (hΔ : Δ ≤ δ) (hE : 0 < E) (hA : 0 < A)
    (hη : η = E*X^(-(1/2+δ))/Real.log X) (hcube : (Real.log X)^3 ≤ X^(1/2-δ)) :
    (x^(1/2+η))^2 * (X^4 * Real.exp (A*(1+Real.log X)^2)) ≤
      x * varianceScale Δ (2*E+4+4*A) x := by
  let L := Real.log X
  let V := X^(1/2-Δ)/L
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hpow := Real.rpow_le_rpow_of_exponent_le hX1 (show 1/2-δ ≤ 1/2-Δ by linarith)
  have hL2 : L^2 ≤ V := (le_div_iff₀ hL0).mpr (by
    calc L^2 * L = L^3 := by ring
      _ ≤ _ := hcube.trans hpow)
  have hL1 : L ≤ V := (show L ≤ L^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hL0.le]).trans hL2
  have hsh : X * η ≤ E * V := by
    rw [hη]
    have hxp : X * X ^ (-(1/2+δ)) = X ^ (1/2-δ) := by
      rw [show (1/2-δ : ℝ) = 1 + (-(1/2+δ)) by ring, Real.rpow_add hX0, Real.rpow_one]
    calc _ = E*(X*X^(-(1/2+δ)))/L := by dsimp only [L]; ring
      _ ≤ E*V := by rw [hxp]; exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hE.le) hL0.le).trans_eq (by dsimp only [V]; ring)
  have hsq : (1+L)^2 ≤ 4*V := by
    have hh : 1+L ≤ 2*L := by linarith only [hL]
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+L by linarith) hh 2, hL2]
  have hfour : X^4 = Real.exp (4*L) := by
    change X^4 = Real.exp (((4 : ℕ) : ℝ) * Real.log X)
    rw [Real.exp_nat_mul, Real.exp_log hX0]
  have hxscale : (x^(1/2+η))^2 = x * Real.exp (2*(X*η)) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_nat_mul, ← Real.exp_log hx, ← Real.exp_add]
    congr 1
    rw [hX, Real.log_exp]
    ring
  rw [hxscale, hfour, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hx.le
  unfold varianceScale
  apply Real.exp_le_exp.mpr
  rw [← hX]
  change 2*(X*η)+(4*L+A*(1+L)^2) ≤ _
  calc _ ≤ (2*E+4+4*A)*V := by nlinarith only [hsh,hL1,mul_le_mul_of_nonneg_left hsq hA.le]
    _ = _ := by dsimp only [V,L]; ring

set_option maxHeartbeats 850000 in
lemma window_variance_input (hG : DirichletGRH) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    WindowVarianceInput δ := by
  intro v hv
  obtain ⟨E,A,hE,hA,hmoment⟩ := box_inverse_family_moment hG hδ hδ' hv.le
  have hshift := window_shift_eventually (a := 1/2+δ) (c := 1) (by linarith) (by linarith) zero_lt_one hE
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hmoment.and (hshift.and (log_cube_budget hδ')))
  let U := (3*3^10*20^9*2 : ℝ)
  let V := (3*3^10*20^9*(2*4^8) : ℝ)
  let M := 64*U*V
  let C := 2*E+4+4*A
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let Z := max Y (max (Real.exp 1) (2*Real.log 6/δ))
  refine ⟨C,2*M+24,Real.exp Z,hC,by positivity,?_⟩
  intro x hx m hm
  let X := Real.log x
  let Δ := δ-Real.log (m : ℝ)/X
  let R := x^δ/(m:ℝ)
  let H := Real.exp ((1/2-Δ)*X)
  let d := (10*H)⁻¹
  let η := E*X^(-(1/2+δ))/Real.log X
  let P := Real.exp (A*(1+Real.log X)^2)
  change δ/2 ≤ Δ → Δ ≤ δ → (δ-Δ)*Real.log X ≤ v → _
  intro hΔlo hΔhi hgap g hg
  have hx0 := (Real.exp_pos Z).trans_le hx
  have hZX : Z ≤ X := (Real.le_log_iff_exp_le hx0).mpr hx
  have hX₀ := (le_max_left Y _).trans hZX
  have hX' := (le_max_right Y _).trans hZX
  have he1 := (le_max_left _ _).trans hX'
  have h6 := (le_max_right _ _).trans hX'
  have hX1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans he1
  have hX : 0 < X := zero_lt_one.trans_le hX1
  have hlog : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX).mpr he1
  have hx1 := (Real.one_le_exp hX.le).trans_eq (Real.exp_log hx0)
  have hmr : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hΔ : 0 ≤ Δ := (half_pos hδ).le.trans hΔlo
  have hR : R = Real.exp (Δ*X) := by
    calc R = Real.exp (X*δ)/Real.exp (Real.log (m:ℝ)) := by
              rw [Real.exp_log hmr]; dsimp only [R,X]; rw [Real.rpow_def_of_pos hx0]
      _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp only [Δ]; field_simp [hX.ne']
  have hR6 : 6 ≤ R := by
    rw [hR, ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<6)]
    have hh := (div_le_iff₀ hδ).mp h6
    nlinarith only [hh, mul_le_mul_of_nonneg_right hΔlo hX.le]
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hH0 : 0 < H := Real.exp_pos _
  have hH1 : 1 ≤ H := Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (hΔhi.trans hδ'.le)) hX.le)
  have hprod : R*H = Real.sqrt x := by
    rw [hR, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    dsimp only [H]; rw [← Real.exp_add]; congr 1; change _ = X*(1/2); ring
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (show 1 ≤ 10*H by linarith only [hH1])
  have hRx : R ≤ Real.sqrt x := hprod ▸ le_mul_of_one_le_right hR0.le hH1
  obtain ⟨k,hk,hkH,hkX⟩ := choose_window_index hX hΔ (hΔhi.trans hδ'.le)
  have hdk : (20*(2:ℝ)^k)⁻¹ ≤ d := by
    apply inv_anti₀ (by positivity : 0 < 10*H)
    linarith only [hkH]
  have hwidth : x*(d*(10:ℝ)) ≤ R*Real.sqrt x := by
    apply le_of_eq
    calc x*(d*10) = (Real.sqrt x)^2/H := by rw [Real.sq_sqrt hx0.le]; dsimp only [d]; field_simp
      _ = R*Real.sqrt x := by rw [← hprod]; field_simp [hH0.ne']
  have hmass := familyMean_le_of_bounded hR0 zero_le_one (fun _ _ => 1) (fun _ _ _ _ => le_rfl)
  obtain ⟨hwin,hmic,hcube⟩ := hY X hX₀
  obtain ⟨⟨hη,hη4⟩,hInt,hIntBd⟩ := hwin Δ R hΔlo hΔhi hgap hR hmass k d hk hdk
  obtain ⟨hw,hwBd⟩ := boxKernelNorm_integral hη.le k hdk
  have hew := one_le_eulerWeight m
  have hew0 : 0 ≤ eulerWeight m := zero_le_one.trans hew
  have hPP : 0 ≤ P := (Real.exp_pos _).le
  have hηX : 1 / X ≤ η := by simpa only [one_mul] using hmic.1
  have hnum : 1+1/(2*η) ≤ 2*X := by
    have h1 : 1 / η ≤ X := (div_le_iff₀ hη).mpr (by
      have h := (div_le_iff₀ hX).mp hηX; linarith only [h, mul_comm X η])
    have h2 : 1/(2*η) ≤ 1/η := one_div_le_one_div_of_le hη (show η ≤ 2*η by linarith)
    linarith only [h1,h2,hX1]
  have hj : (k:ℝ)+3 ≤ 4*X := by linarith only [hkX,hX1]
  have hiw : 0 ≤ ∫ t : ℝ, boxKernelNorm d η t := integral_nonneg (fun t => norm_nonneg _)
  have hw' : (∫ t : ℝ, boxKernelNorm d η t) ≤ U*(4*X) :=
    hwBd.trans (mul_le_mul_of_nonneg_left hj hU.le)
  have hInt' : (∫ t : ℝ, boxKernelNorm d η t * windowEnergy R η t) ≤ V*P*(4*X) := by
    calc _ ≤ (3*3^10*20^9*(2*4^8*P))*((k:ℝ)+3) := hIntBd
      _ = V*P*((k:ℝ)+3) := by dsimp only [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (mul_nonneg hV.le hPP)
  have hmult := (mul_le_mul_of_nonneg_left hInt' hiw).trans
    (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ V*P*(4*X)))
  have hxpow : 0 ≤ x^(1/2+η) := Real.rpow_nonneg hx0.le _
  have hK := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+1/(2*η)) hew0) hxpow)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hew0) hxpow) 2
  have hraw := boxSmoothed_family_bound hG R x d η (Nat.one_le_iff_ne_zero.mp hm) hR6 hx1 hd hd1 hη hη4 hg hw hInt
  have hs : familyMean R (fun _ χ => ‖smoothedTwist g x d 10 m χ‖^2) ≤
      M*(eulerWeight m)^2*(x*varianceScale Δ C x) := by
    calc _ ≤ _ := hraw
      _ ≤ ((2*X*eulerWeight m)*x^(1/2+η))^2 * ((U*(4*X))*(V*P*(4*X))) :=
        (mul_le_mul_of_nonneg_left hmult (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hK (by positivity))
      _ = M*(eulerWeight m)^2*((x^(1/2+η))^2*(X^4*P)) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (window_final_scale hx0 rfl hlog hX1 hΔhi hE hA (η := η) rfl hcube) (by positivity)
  have hscale : 1 ≤ varianceScale Δ C x := by
    apply Real.one_le_exp
    exact div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hX.le _)) (zero_le_one.trans hlog)
  have hrest : x ≤ (x*varianceScale Δ C x)*(eulerWeight m)^2 :=
    (le_mul_of_one_le_right hx0.le hscale).trans (le_mul_of_one_le_right
      (mul_nonneg hx0.le (zero_le_one.trans hscale)) (one_le_pow₀ hew))
  have hb := inducedMean_le_smooth_boundary hg 10 m hx1 hR1 hRx hd.le hwidth
  change inducedMean g x (x^δ) m ≤ ((2*M+24)*x*varianceScale Δ C x)*(eulerWeight m)^2
  refine hb.trans ?_
  change 2*familyMean R (fun _ χ => ‖smoothedTwist g x d 10 m χ‖^2)+24*x ≤ _
  nlinarith only [hs,hrest]

end

end Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux

theorem Conjectures.NegMoments.BdhUncenteredVarianceClosure : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → let Q : ℝ := x ^ δ; (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.moebius n : ℝ)) ^ 2) ≤ K * Q * x * Real.exp (C * (Real.log x) ^ (1 / 2 - δ) / Real.log (Real.log x)) ∧ (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.liouville n : ℝ)) ^ 2) ≤ K * Q * x * Real.exp (C * (Real.log x) ^ (1 / 2 - δ) / Real.log (Real.log x))) := by
  intro hGRH δ hδ hδ'
  apply Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.closure_from_analytic_bounds δ
  apply Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.variance_parameters hδ hδ'
  · exact Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.individual_variance_input hGRH
  · exact Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.window_variance_input hGRH hδ hδ'
