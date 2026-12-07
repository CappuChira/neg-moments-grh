import Mathlib
import Conjectures.NegMoments.BeurlingSelbergMajorant

open Complex MeasureTheory Set Filter
open scoped Topology

namespace NegMomentsDirichletGW

/-! ### Section 1: Beurling-Selberg Majorant Complex Analytic Extension & Shifted Fourier Transform -/

private noncomputable def sc := dslope Complex.sinh 0

private lemma sc_diff : Differentiable ℂ sc :=
  fun z => ((Complex.differentiable_sinh.analyticAt z).dslope 0).differentiableAt

private lemma mul_sc (w : ℂ) : w * sc w = Complex.sinh w := by
  simpa [sc] using sub_smul_dslope Complex.sinh 0 w

private lemma sc_conj (z : ℂ) : sc (starRingEnd ℂ z) = starRingEnd ℂ (sc z) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : sc 0 = 1 := by
      rw [sc, dslope_same, (Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero]
    simp [h0]
  · have hzc : starRingEnd ℂ z ≠ 0 := by
      intro h
      exact hz (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    rw [sc, dslope_of_ne _ hzc, dslope_of_ne _ hz, slope_def_field, slope_def_field]
    simp [Complex.sinh_conj, map_div₀]

private noncomputable def w (h u : ℝ) (z : ℂ) := (h : ℂ) / 2 * (u + z * I)
private noncomputable def c (h u : ℝ) : ℂ :=
  ((u * h ^ 2 / (Real.cosh (h * u) - 1) : ℝ) : ℂ)
private noncomputable def kernel (h u : ℝ) (z : ℂ) :=
  c h u * sc (w h u z) * sc (w h u (-z))
private noncomputable def majorant (a h : ℝ) (z : ℂ) :=
  ∫ u in Icc a 2, kernel h u z

private lemma kernel_id (h u : ℝ) (z : ℂ) :
    ((u : ℂ) ^ 2 + z ^ 2) * kernel h u z =
      2 * (u : ℂ) * (Complex.cosh (h * u) - Complex.cos (h * z)) / (Real.cosh (h * u) - 1 : ℝ) := by
  let p := w h u z
  let q := w h u (-z)
  have e : 4 * p * q = (h : ℂ) ^ 2 * ((u : ℂ) ^ 2 + z ^ 2) := by
    dsimp [p, q, w]
    linear_combination (norm := ring_nf) -((h : ℂ) ^ 2 * z ^ 2) * Complex.I_sq
  have ep : p + q = (h * u : ℂ) := by dsimp [p, q, w]; ring
  have eq : p - q = (h * z : ℂ) * I := by dsimp [p, q, w]; ring
  have hs : 2 * (Complex.sinh p * Complex.sinh q) =
      Complex.cosh (h * u) - Complex.cos (h * z) := by
    rw [← ep, ← Complex.cosh_mul_I, ← eq, Complex.cosh_add, Complex.cosh_sub]
    ring
  unfold kernel c
  push_cast
  change _ * (_ * sc p * sc q) = _
  rw [← hs, ← mul_sc p, ← mul_sc q]
  linear_combination (norm := ring) -(u : ℂ) * sc p * sc q / (Complex.cosh ((h : ℂ) * u) - 1) * e

private lemma kernel_real {u : ℝ} (hu : 0 < u) (h v : ℝ) :
    kernel h u v = ((2 * (u / (u ^ 2 + v ^ 2)) *
      ((Real.cosh (h * u) - Real.cos (h * v)) / (Real.cosh (h * u) - 1)) : ℝ) : ℂ) := by
  have hn : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < u ^ 2 + v ^ 2))
  apply mul_left_cancel₀ hn
  rw [kernel_id]
  push_cast
  field_simp [hn]

private lemma majorant_real {a : ℝ} (ha : 0 < a) (h v : ℝ) :
    majorant a h v = ((2 * ∫ u in Icc a 2, (u / (u ^ 2 + v ^ 2)) *
      ((Real.cosh (h * u) - Real.cos (h * v)) / (Real.cosh (h * u) - 1)) : ℝ) : ℂ) := by
  unfold majorant
  rw [← integral_const_mul, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simpa only [mul_assoc] using kernel_real (ha.trans_le hu.1) h v

private lemma kernel_conj (h u : ℝ) (z : ℂ) :
    kernel h u (starRingEnd ℂ z) = starRingEnd ℂ (kernel h u z) := by
  have hw1 : w h u (starRingEnd ℂ z) = starRingEnd ℂ (w h u (-z)) := by
    unfold w
    simp [map_mul, map_add, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hw2 : w h u (-(starRingEnd ℂ z)) = starRingEnd ℂ (w h u z) := by
    unfold w
    simp [map_mul, map_add, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  unfold kernel
  rw [hw1, hw2, sc_conj, sc_conj, map_mul, map_mul]
  simp only [c, Complex.conj_ofReal]
  ring

private lemma majorant_conj (a h : ℝ) (z : ℂ) :
    majorant a h (starRingEnd ℂ z) = starRingEnd ℂ (majorant a h z) := by
  unfold majorant
  simp_rw [kernel_conj]
  exact integral_conj

private noncomputable def dk (h u : ℝ) (z : ℂ) :=
  c h u * (deriv sc (w h u z) * ((h : ℂ) / 2 * I)) * sc (w h u (-z)) +
    c h u * sc (w h u z) * (deriv sc (w h u (-z)) * (-((h : ℂ) / 2 * I)))

private lemma kernel_deriv (h u : ℝ) (z : ℂ) :
    HasDerivAt (kernel h u) (dk h u z) z := by
  have hw (x : ℂ) : HasDerivAt (w h u) ((h : ℂ) / 2 * I) x := by
    unfold w
    simpa using ((((hasDerivAt_id' x).mul_const I).const_add (u : ℂ)).const_mul ((h : ℂ) / 2))
  have hp := hw z
  have hm : HasDerivAt (fun y => w h u (-y)) (-((h : ℂ) / 2 * I)) z := by
    simpa [Function.comp_def] using (hw (-z)).comp z (hasDerivAt_neg z)
  exact (((sc_diff _).hasDerivAt.comp z hp).const_mul _).mul ((sc_diff _).hasDerivAt.comp z hm)

private lemma c_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (c h) (Icc a 2) := by
  unfold c
  exact Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div
    (f := fun u : ℝ => u * h ^ 2) (g := fun u => Real.cosh (h * u) - 1) (by fun_prop)
    (by fun_prop) (fun u hu => (sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh (ha.trans_le hu.1)).ne')).ne'))

private lemma majorant_entire {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Differentiable ℂ (majorant a h) := by
  intro z
  let S := Metric.closedBall z 1
  let T := Icc a 2
  have c₀ := c_cont ha hh
  have hc : Continuous sc := sc_diff.continuous
  have hc' : Continuous (deriv sc) := sc_diff.deriv.continuous
  have kcont (x : ℂ) : ContinuousOn (fun u => kernel h u x) T := by
    unfold kernel w
    fun_prop
  have dcont (x : ℂ) : ContinuousOn (fun u => dk h u x) T := by
    unfold dk w
    fun_prop
  have c₁ : ContinuousOn (fun p : ℂ × ℝ => c h p.2) (S ×ˢ T) :=
    c₀.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have dcont' : ContinuousOn (fun p : ℂ × ℝ => dk h p.2 p.1) (S ×ˢ T) := by
    unfold dk w
    fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z 1).prod isCompact_Icc).exists_bound_of_continuousOn dcont'
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x u => kernel h u x)
    (F' := fun x u => dk h u x) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun x => (kcont x).aestronglyMeasurable measurableSet_Icc)
    ((kcont z).integrableOn_compact isCompact_Icc)
    ((dcont z).aestronglyMeasurable measurableSet_Icc) ?_
    (integrableOn_const isCompact_Icc.measure_ne_top) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu x hx
    exact hB (x, u) ⟨hx, hu⟩
  · exact .of_forall fun u x _ => kernel_deriv h u x

private noncomputable def D (h u : ℝ) := Real.cosh (h * u) - 1
private noncomputable def E (h u : ℝ) := Real.exp (-(u * h))
private noncomputable def R (h u : ℝ) := E h u / (1 - E h u)
private noncomputable def L (h u : ℝ) := Real.log (1 - E h u)

private lemma dp {h u : ℝ} (hh : 0 < h) (hu : 0 < u) : 0 < D h u :=
  sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh hu).ne')

private lemma ep (h u : ℝ) : 0 < E h u := Real.exp_pos _
private lemma elt {h u : ℝ} (hh : 0 < h) (hu : 0 < u) : E h u < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu hh))

private lemma ld {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt (L h) (h * R h u) u := by
  have he : HasDerivAt (E h) (-h * E h u) u := by
    unfold E
    convert (((hasDerivAt_id u).mul_const h).neg.exp) using 1 <;> simp; ring
  convert ((he.const_sub 1).log (sub_pos.mpr (elt hh hu)).ne') using 1 <;>
    first | rfl | simp [R, mul_div_assoc]

private lemma rc {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (R h) (Icc a 2) := by
  unfold R E
  refine ContinuousOn.div (f := fun u : ℝ => Real.exp (-(u * h)))
    (g := fun u => 1 - Real.exp (-(u * h))) (by fun_prop) (by fun_prop) ?_
  exact fun u hu => (sub_pos.mpr (elt hh (ha.trans_le hu.1))).ne'

private lemma rint {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) :
    h * (∫ u in Icc a 2, R h u) = L h 2 - L h a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha2,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [uIcc_of_le ha2] at hu
    exact ld hh (ha.trans_le hu.1)
  · exact (continuousOn_const.mul (rc ha hh)).intervalIntegrable_of_Icc ha2

private lemma dform {h u : ℝ} : D h u = (1 - E h u) ^ 2 / (2 * E h u) := by
  have eqn : Real.exp (h * u) = (E h u)⁻¹ := by simp [E, Real.exp_neg, mul_comm]
  unfold D
  rw [Real.cosh_eq, eqn, show Real.exp (-(h * u)) = E h u by simp [E, mul_comm]]
  field_simp [(ep h u).ne']
  ring

private lemma sinh_div_D_eq {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    Real.sinh (h * u) / (Real.cosh (h * u) - 1) = 1 + 2 * R h u := by
  have eqn : Real.exp (h * u) = (E h u)⁻¹ := by simp [E, Real.exp_neg, mul_comm]
  change Real.sinh (h * u) / D h u = 1 + 2 * R h u
  rw [Real.sinh_eq, eqn, show Real.exp (-(h * u)) = E h u by simp [E, mul_comm], dform]
  unfold R
  field_simp [(ep h u).ne', (sub_pos.mpr (elt hh hu)).ne']
  ring

private noncomputable def T (h u : ℝ) := u / D h u
private lemma tc {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (T h) (Icc a 2) := by
  unfold T D
  exact continuousOn_id.div (g := fun u => Real.cosh (h * u) - 1) (by fun_prop)
    fun u hu => (dp hh (ha.trans_le hu.1)).ne'

private lemma tint {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) :
    h ^ 2 / 2 * (∫ u in Icc a 2, T h u) ≤ 1 - L h a := by
  let F := fun u => L h u - h * u * R h u
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt F (h ^ 2 / 2 * T h u) u := by
    have he : HasDerivAt (E h) (-h * E h u) u := by
      unfold E
      convert (((hasDerivAt_id u).mul_const h).neg.exp) using 1 <;> simp; ring
    have hn := (sub_pos.mpr (elt hh hu)).ne'
    have hr := he.div (he.const_sub 1) hn
    convert (ld hh hu).sub ((((hasDerivAt_id u).const_mul h)).mul hr) using 1
    · rfl
    unfold T R
    rw [dform]
    dsimp
    field_simp [(ep h u).ne', hn]; ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := 2)
    (fun u hu => hd u (ha.trans_le ((uIcc_of_le ha2) ▸ hu).1))
    ((continuousOn_const.mul (tc ha hh)).intervalIntegrable_of_Icc ha2)
  rw [intervalIntegral.integral_of_le ha2, ← integral_Icc_eq_integral_Ioc, integral_const_mul] at eqn
  have hlog : L h 2 ≤ 0 := Real.log_nonpos (sub_pos.mpr (elt hh (by norm_num))).le
    (sub_le_self _ (ep h 2).le)
  have hr : 0 ≤ R h 2 := div_nonneg (ep h 2).le (sub_pos.mpr (elt hh (by norm_num))).le
  have hx := Real.add_one_le_exp (a * h)
  have invq : Real.exp (a * h) = (E h a)⁻¹ := by simp [E, Real.exp_neg]
  rw [invq, ← one_div, le_div_iff₀ (ep h a)] at hx
  have hr1 : h * a * R h a ≤ 1 := by
    unfold R
    rw [← mul_div_assoc, div_le_one (sub_pos.mpr (elt hh ha))]
    nlinarith
  dsimp [F] at eqn
  linarith [mul_nonneg (mul_nonneg hh.le (by norm_num : (0 : ℝ) ≤ 2)) hr]

private lemma cos_bound (v : ℂ) : ‖Complex.cos v‖ ≤ Real.exp |v.im| := by
  have he := norm_add_le (Complex.exp (v * I)) (Complex.exp (-v * I))
  rw [← Complex.two_cos, norm_mul, Complex.norm_ofNat, Complex.norm_exp_mul_I,
    Complex.norm_exp_mul_I, Complex.neg_im, neg_neg] at he
  linarith [Real.exp_le_exp.mpr (le_abs_self v.im),
    Real.exp_le_exp.mpr (neg_le_abs v.im)]

private lemma den_bound (u : ℝ) (z : ℂ) : z.re ^ 2 ≤ ‖(u : ℂ) ^ 2 + z ^ 2‖ := by
  have e : (u : ℂ) ^ 2 + z ^ 2 = (u + z * I) * (u - z * I) := by
    linear_combination (norm := ring_nf) z ^ 2 * Complex.I_sq
  have hp := Complex.abs_im_le_norm ((u : ℂ) + z * I)
  have hm := Complex.abs_im_le_norm ((u : ℂ) - z * I)
  simp at hp hm
  rw [e, norm_mul, ← sq_abs z.re, sq]
  exact mul_le_mul hp hm (abs_nonneg _) (norm_nonneg _)

private lemma kernel_tail {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (z : ℂ) :
    z.re ^ 2 * ‖kernel h u z‖ ≤ 2 * u + (2 * (1 + Real.exp (h * |z.im|))) * T h u := by
  let d := D h u
  have hd : 0 < d := dp hh hu
  let v := Complex.cos (h * z)
  have hv : ‖v‖ ≤ Real.exp (h * |z.im|) := by
    simpa [v, abs_mul, abs_of_pos hh] using cos_bound (h * z)
  have hn : ‖((Real.cosh (h * u) : ℝ) : ℂ) - v‖ ≤ d + (1 + Real.exp (h * |z.im|)) := by
    have e : ((Real.cosh (h * u) : ℝ) : ℂ) - v = (d : ℂ) + (1 - v) := by
      dsimp [d, D]; push_cast; ring
    rw [e]
    have h1 := norm_add_le (d : ℂ) (1 - v)
    have h2 := norm_sub_le (1 : ℂ) v
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, norm_one] at h1 h2
    linarith
  calc
    _ ≤ ‖((u : ℂ) ^ 2 + z ^ 2) * kernel h u z‖ := by
      rw [norm_mul]; gcongr; exact den_bound u z
    _ = 2 * u * ‖((Real.cosh (h * u) : ℝ) : ℂ) - v‖ / d := by
      rw [kernel_id, norm_div, norm_mul, norm_mul]
      change _ / ‖(d : ℂ)‖ = _
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, abs_of_pos hu,
        Complex.norm_ofNat, v, Complex.ofReal_cosh, Complex.ofReal_mul]
    _ ≤ 2 * u * (d + (1 + Real.exp (h * |z.im|))) / d := by gcongr
    _ = _ := by change _ = 2 * u + _ * (u / d); field_simp

private lemma majorant_tail {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) (z : ℂ) :
    z.re ^ 2 * ‖majorant a h z‖ ≤ 8 + 4 * (1 + Real.exp (h * |z.im|)) * (1 - L h a) / h ^ 2 := by
  let b := 2 * (1 + Real.exp (h * |z.im|))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc := c_cont ha hh
  have hsc := sc_diff.continuous
  have hk : ContinuousOn (fun u => kernel h u z) (Icc a 2) := by
    unfold kernel w
    fun_prop
  have ht := (tc ha hh).integrableOn_compact (μ := volume) isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Icc a 2) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have have_int : (∫ u in Icc a 2, z.re ^ 2 * ‖kernel h u z‖) ≤
      ∫ u in Icc a 2, 4 + b * T h u := by
    apply setIntegral_mono_on ((hk.norm.integrableOn_compact isCompact_Icc).const_mul _)
      (hconst.add (ht.const_mul b)) measurableSet_Icc
    intro u hu
    exact (kernel_tail (ha.trans_le hu.1) hh z).trans (by dsimp [b]; linarith [hu.2])
  rw [integral_const_mul, integral_add hconst (ht.const_mul b), integral_const_mul] at have_int
  have e : (∫ _u in Icc a 2, (4 : ℝ)) = (2 - a) * 4 := by
    simp [Real.volume_real_Icc_of_le ha2]
  rw [e] at have_int
  have hti : (∫ u in Icc a 2, T h u) ≤ 2 * (1 - L h a) / h ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hh)]
    linarith only [tint ha ha2 hh]
  calc
    _ ≤ z.re ^ 2 * ∫ u in Icc a 2, ‖kernel h u z‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg _)
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hti hb
      dsimp [b] at H have_int
      simp only [div_eq_mul_inv] at H ⊢
      linarith only [H, have_int, ha]

private lemma L_nonpos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : L h a ≤ 0 :=
  Real.log_nonpos (sub_pos.mpr (elt hh ha)).le (sub_le_self _ (ep h a).le)

private lemma majorant_strip {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h)
    (s : ℝ) : ∃ B : ℝ, ∀ x v : ℝ, |v| ≤ |s| →
      ‖majorant a h (x + v * I)‖ ≤ B * (1 + x ^ 2)⁻¹ := by
  let M := 8 + 4 * (1 + Real.exp (h * |s|)) * (1 - L h a) / h ^ 2
  let f := fun p : ℝ × ℝ => majorant a h (p.1 + p.2 * I)
  have hc := (majorant_entire ha hh).continuous
  have hc' : Continuous f := by unfold f; fun_prop
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Icc (-1 : ℝ) 1) ×ˢ (Icc (-|s|) |s|)) hc'.continuousOn
  refine ⟨max A M + M, fun x v hv => ?_⟩
  have hL := L_nonpos ha hh
  have hm : x ^ 2 * ‖majorant a h (x + v * I)‖ ≤ M := by
    have ht := majorant_tail ha ha2 hh ((x : ℂ) + (v : ℂ) * I)
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
      zero_add] at ht
    apply ht.trans
    dsimp [M]
    gcongr; linarith
  have hn : ‖majorant a h (x + v * I)‖ ≤ max A M := by
    by_cases hx : |x| ≤ 1
    · exact le_max_of_le_left (hA (x, v) ⟨abs_le.mp hx, abs_le.mp hv⟩)
    · apply le_max_of_le_right
      exact (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_abs x] : 1 ≤ x ^ 2)).trans hm
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

private lemma shift {F : ℂ → ℂ} (hf : Differentiable ℂ F) {s B : ℝ}
    (hb : ∀ x v : ℝ, |v| ≤ |s| → ‖F (x + v * I)‖ ≤ B * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, F (x + s * I)) = ∫ x : ℝ, F x := by
  have lineint (v : ℝ) (hv : |v| ≤ |s|) : Integrable (fun x : ℝ => F (x + v * I)) := by
    have hc := hf.continuous
    exact (integrable_inv_one_add_sq.const_mul B).mono'
      (show Continuous (fun x : ℝ => F (x + v * I)) by fun_prop).aestronglyMeasurable
      (.of_forall fun x => hb x v hv)
  have hlow : Integrable (fun x : ℝ => F x) := by simpa using lineint 0 (by simp)
  let V := fun x : ℝ => ∫ v in (0 : ℝ)..s, F (x + v * I)
  have bound (x : ℝ) : ‖V x‖ ≤ B * (1 + x ^ 2)⁻¹ * |s| := by
    unfold V
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (fun v hv => hb x v (by
        rcases le_total 0 s with hs | hs
        · rw [uIoc_of_le hs] at hv
          simpa [abs_of_nonneg hs, abs_of_nonneg hv.1.le] using hv.2
        · rw [uIoc_of_ge hs] at hv
          simpa [abs_of_nonpos hs, abs_of_nonpos hv.2] using neg_le_neg hv.1.le))
  have hvlim : Tendsto (fun x : ℝ => B * (1 + x ^ 2)⁻¹ * |s|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hsq)).const_mul B).mul_const |s|
  have vr : Tendsto V atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) bound hvlim)
  have vl : Tendsto (fun x => V (-x)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun x => by simpa using bound (-x)) hvlim)
  have hl := intervalIntegral_tendsto_integral hlow tendsto_neg_atTop_atBot tendsto_id
  have hr := intervalIntegral_tendsto_integral (lineint s le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hl.sub hr).add (vr.const_smul I)).sub (vl.const_smul I))
  have he (x : ℝ) := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨-x, 0⟩ ⟨x, s⟩ hf.differentiableOn
  have hzero : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 ((∫ x : ℝ, F x) - (∫ x : ℝ, F (x + s * I)))) := by
    apply Tendsto.congr (fun x => ?_) (by simpa using hlim)
    simpa [V] using he x
  exact (sub_eq_zero.mp (tendsto_nhds_unique hzero tendsto_const_nhds)).symm

private noncomputable def phase (y : ℝ) (z : ℂ) := Complex.exp (-I * y * z)
private noncomputable def spectrum (a h y : ℝ) :=
  if |y| ≤ h then 2 * Real.pi * ∫ u in Icc a 2,
    Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0

private lemma phase_line (x v y : ℝ) :
    phase y (x + v * I) = (Real.exp (y * v) : ℂ) * phase y x := by
  unfold phase
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (norm := ring_nf) -((y : ℂ) * v) * Complex.I_sq

private lemma phase_real (y x : ℝ) : ‖phase y x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private lemma shifted_fourier {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h)
    (s y : ℝ) :
    (∫ x : ℝ, majorant a h (x + s * I) * phase y x) =
      (Real.exp (-(y * s)) : ℂ) * (spectrum a h y : ℂ) := by
  let F := fun z => majorant a h z * phase y z
  have hf : Differentiable ℂ F := by
    have hm := majorant_entire ha hh
    unfold F phase
    fun_prop
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh s
  have hshift := shift hf (s := s) (B := Real.exp (|y| * |s|) * B) (by
    intro x v hv
    rw [show F (x + v * I) = majorant a h (x + v * I) * phase y (x + v * I) from rfl,
      norm_mul, phase_line, norm_mul, phase_real, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm _ (Real.exp _), mul_assoc]
    apply mul_le_mul _ (hB x v hv) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (y * v)).trans ((abs_mul y v) ▸ mul_le_mul_of_nonneg_left hv (abs_nonneg y)))
  have hFT := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨_, _, _, _, _, _, H⟩ := hFT
  have H' := (H a h ha ha1 hh).2.2.1 y
  have Hreal : (∫ x : ℝ, F x) = (spectrum a h y : ℂ) := by
    simpa only [F, majorant_real ha, phase, spectrum] using H'
  have Hline : (∫ x : ℝ, F (x + s * I)) =
      (Real.exp (y * s) : ℂ) * ∫ x : ℝ, majorant a h (x + s * I) * phase y x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall (fun x => by dsimp [F]; rw [phase_line]; ring))
  rw [Hline, Hreal] at hshift
  rw [← hshift, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

private theorem majorant_mass {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) :
    (∫ x : ℝ, (majorant a h x).re) / (4 * Real.pi) =
      (2 - a) / 2 + (L h 2 - L h a) / h := by
  have ha2 : a ≤ 2 := by linarith
  have ft := congrArg Complex.re (shifted_fourier ha ha1 hh 0 0)
  have hc := (majorant_entire ha hh).continuous
  obtain ⟨B, hB⟩ := majorant_strip ha ha2 hh 0
  have hi : Integrable (fun x : ℝ => majorant a h x) :=
    (integrable_inv_one_add_sq.const_mul B).mono'
      (hc.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall fun x => by simpa using hB x 0 le_rfl)
  simp only [ofReal_zero, zero_mul, add_zero, phase, mul_zero, neg_zero, Complex.exp_zero,
    mul_one, Real.exp_zero, ofReal_one, one_mul, ofReal_re] at ft
  have hr : h * (∫ u in Icc a 2, R h u) = L h 2 - L h a := rint ha ha2 hh
  have hcR : IntegrableOn (R h) (Icc a 2) volume := (rc ha hh).integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a 2) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have heq (u : ℝ) (hu : u ∈ Icc a 2) :
      Real.sinh (h * u) / (Real.cosh (h * u) - 1) = 1 + 2 * R h u :=
    sinh_div_D_eq hh (ha.trans_le hu.1)
  have mass_re : (∫ x : ℝ, (majorant a h x).re) = spectrum a h 0 := (integral_re hi).trans ft
  rw [mass_re]
  simp only [spectrum, abs_zero, ite_eq_left hh.le, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Icc heq, integral_add hconst (hcR.const_mul 2),
    integral_const_mul]
  simp only [setIntegral_const, Real.volume_real_Icc_of_le ha2, smul_eq_mul, mul_one]
  rw [← hr]
  field_simp [hh.ne', Real.pi_ne_zero]
  ring

private noncomputable def Q (a h t : ℝ) (s : ℂ) :=
  majorant a h ((t : ℂ) + I * (s - 1 / 2))

private lemma Q_entire {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (t : ℝ) :
    Differentiable ℂ (Q a h t) := (majorant_entire ha hh).comp (by fun_prop)

private lemma Q_line (a h t x y : ℝ) :
    Q a h t ((x : ℂ) + (y : ℂ) * I) = majorant a h (((t - y : ℝ) : ℂ) + ((x - 1 / 2 : ℝ) : ℂ) * I) := by
  unfold Q
  congr 1
  push_cast
  linear_combination (y : ℂ) * Complex.I_sq

private lemma Q_conj_refl (a h t : ℝ) (s : ℂ) :
    Q a h t (1 - starRingEnd ℂ s) = starRingEnd ℂ (Q a h t s) := by
  unfold Q
  rw [← majorant_conj]
  congr 1
  simp only [map_add, map_mul, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-! ### Section 2: Gauss Series and Uniform Logarithmic Bound for Digamma -/

section Digamma

open Metric

private noncomputable def gaussTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹

private noncomputable def gaussDigamma (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gaussTerm k z

private lemma gaussTerm_eq_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    gaussTerm k z = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
  unfold gaussTerm
  have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hzk : z + (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hk1, hzk]
  push_cast; ring

private lemma norm_gaussTerm_le_of_pos_re {z : ℂ} (hz : 0 < z.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖gaussTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := by
  rw [gaussTerm_eq_div hz, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ≤ z.re + (k : ℝ) := by linarith
      _ = (z + (k : ℂ)).re := by simp
      _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
  have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := mul_le_mul h1 h2 hk_pos.le (by positivity)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hk_pos 2) hprod

private lemma summable_gaussTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => gaussTerm k z) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹)
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simpa [div_eq_mul_inv] using norm_gaussTerm_le_of_pos_re hz hk

private lemma differentiableOn_gaussDigamma :
    DifferentiableOn ℂ gaussDigamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum_unif : SummableLocallyUniformlyOn gaussTerm {z : ℂ | 0 < z.re} := by
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hopen fun K hK hKc => ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := |R| + 1
    refine ⟨fun k : ℕ => C * ((k : ℝ) ^ 2)⁻¹,
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C, ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk z hzK
    have hz_re : 0 < z.re := hK hzK
    have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hzK
    have hz1 : ‖z - 1‖ ≤ C := by
      have htri := norm_sub_le z (1 : ℂ)
      rw [norm_one] at htri
      dsimp [C]
      linarith [le_abs_self R]
    calc ‖gaussTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := norm_gaussTerm_le_of_pos_re hz_re hk
      _ ≤ C / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hz1 (sq_nonneg _)
      _ = C * ((k : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hd_tsum : DifferentiableOn ℂ (fun z => ∑' k : ℕ, gaussTerm k z) {z : ℂ | 0 < z.re} := by
    refine hsum_unif.differentiableOn hopen fun k z hz => ?_
    have hz' : 0 < z.re := hz
    have hzk : z + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold gaussTerm
    exact (differentiableAt_const _).sub ((differentiableAt_id.add_const _).inv hzk)
  exact (differentiableOn_const _).add hd_tsum

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableOn_digamma_rightHalf :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (Complex.differentiableAt_Gamma z (not_neg_nat_of_re_pos hz)).differentiableWithinAt
  have hanG : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hdG.analyticOnNhd hopen
  intro z hz
  rw [Complex.digamma_def]
  have ha := hanG z hz
  have hd : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.differentiableAt.fun_div ha.differentiableAt
      (Complex.Gamma_ne_zero (not_neg_nat_of_re_pos hz))
  exact hd.differentiableWithinAt

private lemma digamma_ofReal_eq_deriv_log_Gamma {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((deriv (Real.log ∘ Real.Gamma) t : ℝ) : ℂ) := by
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  have hdC : DifferentiableAt ℂ Complex.Gamma (t : ℂ) :=
    Complex.differentiableAt_Gamma (t : ℂ) (not_neg_nat_of_re_pos ht_re)
  have hdR : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcompC : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (t : ℂ)) t :=
    hdC.hasDerivAt.comp_ofReal
  have hcompR : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma t : ℝ) : ℂ) t :=
    hdR.hasDerivAt.ofReal_comp
  have hfun : (fun x : ℝ => Complex.Gamma (x : ℂ)) = fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  have hder_eq : deriv Complex.Gamma (t : ℂ) = ((deriv Real.Gamma t : ℝ) : ℂ) :=
    hcompC.unique (hfun ▸ hcompR)
  have hlog_der : deriv (Real.log ∘ Real.Gamma) t = deriv Real.Gamma t / Real.Gamma t := by
    rw [Function.comp_def, deriv.log hdR (Real.Gamma_pos_of_pos ht).ne']
  rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hlog_der,
    Complex.ofReal_div]

private lemma digamma_eq_gaussDigamma_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    Complex.digamma (x : ℂ) = gaussDigamma (x : ℂ) := by
  rcases hx with ⟨hx1, hx2⟩
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec : ∀ t : ℝ, 0 < t → f (t + 1) = f t + Real.log t := fun t ht => by
    simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
      Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    (Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])).log
      (Real.Gamma_pos_of_pos ht).ne'
  have hder_rec : ∀ t : ℝ, 0 < t → deriv f (t + 1) = deriv f t + 1 / t := fun t ht => by
    rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
      ← deriv_add (hder t ht) (Real.differentiableAt_log ht.ne')]
    apply EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds ht] with u hu using h_rec u hu
  have hmono : ∀ a b : ℝ, 0 < a → a < b → deriv f a ≤ deriv f b := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    exact (hc.deriv_le_slope ha hb hab (hder a ha)).trans
      (hc.slope_le_deriv ha hb hab (hder b hb))
  have hfin : ∀ n : ℕ,
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ) =
        ((deriv f ((n : ℝ) + 1) - deriv f (x + (n : ℝ)) : ℝ) : ℂ) := by
    intro n
    have h1 := Complex.digamma_apply_add_nat (not_neg_nat_of_re_pos hx_re) n
    have h2 := Complex.digamma_nat_add_one n
    have hharm : ((harmonic n : ℚ) : ℂ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
      unfold harmonic
      push_cast; rfl
    rw [hharm] at h2
    have hsum_split : ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ) =
        (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) -
          ∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹ := by
      unfold gaussTerm
      exact Finset.sum_sub_distrib _ _
    have hn1_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hxn_eq : ((x : ℂ) + (n : ℂ)) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hd_n1 := digamma_ofReal_eq_deriv_log_Gamma (show 0 < (n : ℝ) + 1 by positivity)
    have hd_xn := digamma_ofReal_eq_deriv_log_Gamma (show 0 < x + (n : ℝ) by positivity)
    rw [← hn1_eq] at hd_n1
    rw [← hxn_eq] at hd_xn
    rw [hsum_split, Complex.ofReal_sub, ← hd_n1, ← hd_xn]
    linear_combination h1 - h2
  have htend_diff : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [hfin n, Complex.norm_real, Real.norm_eq_abs]
    have hlo : deriv f ((n : ℝ) + 1) ≤ deriv f (x + (n : ℝ)) :=
      hmono ((n : ℝ) + 1) (x + (n : ℝ)) (by positivity) (by linarith)
    have hhi : deriv f (x + (n : ℝ)) ≤ deriv f (((n : ℝ) + 1) + 1) :=
      hmono (x + (n : ℝ)) (((n : ℝ) + 1) + 1) (by positivity) (by linarith)
    rw [hder_rec ((n : ℝ) + 1) (by positivity)] at hhi
    rw [abs_le]; constructor <;> linarith
  have htend_lhs : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 (gaussDigamma (x : ℂ) - Complex.digamma (x : ℂ))) :=
    ((tendsto_const_nhds.add (summable_gaussTerm hx_re).hasSum.tendsto_sum_nat).sub
      tendsto_const_nhds)
  have hsub0 := tendsto_nhds_unique htend_lhs htend_diff
  exact (sub_eq_zero.mp hsub0).symm

private theorem digamma_eq_gaussDigamma {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = gaussDigamma z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han1 : AnalyticOnNhd ℂ Complex.digamma U :=
    differentiableOn_digamma_rightHalf.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ gaussDigamma U :=
    differentiableOn_gaussDigamma.analyticOnNhd hopen
  have hz0 : (3 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (3 / 2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (3 / 2 : ℂ), Complex.digamma w = gaussDigamma w := by
    let seq : ℕ → ℂ := fun m => ((3 / 2 + 1 / ((m + 3 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (3 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (3 / 2 : ℝ) + 1 / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        have hc : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
        simpa [seq, Function.comp_def, hc] using (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hr
      · intro heq
        have h := congrArg Complex.re heq
        dsimp only [seq] at h
        rw [Complex.ofReal_re] at h
        have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
        rw [h32] at h
        have hpos : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
        linarith
    intro hnot
    obtain ⟨m, hm⟩ := (hseq_tend.eventually hnot).exists
    apply hm
    refine digamma_eq_gaussDigamma_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by lia : 3 ≤ m + 3))
      linarith
  exact han1.eqOn_of_preconnected_of_frequently_eq han2
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hfreq hz

private lemma digamma_log_bound {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z - (Real.log (1 + ‖z‖) : ℂ)‖ ≤ 10 := by
  have hr : 0 < z.re := by linarith
  have hn : 1 / 4 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
  have hp : 0 < ‖z‖ := by linarith
  let N := ⌊1 + ‖z‖⌋₊
  have hN : ‖z‖ ≤ (N : ℝ) := by have := Nat.lt_floor_add_one (1 + ‖z‖); dsimp [N]; linarith
  have hN' : (N : ℝ) ≤ 1 + ‖z‖ := Nat.floor_le (by positivity)
  have hN0 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun e => by rw [e, Nat.cast_zero] at hN; linarith)
  have replus (k : ℕ) : (k : ℝ) ≤ ‖z + k‖ := by
    have e := Complex.re_le_norm (z + k)
    simpa using (le_trans (show (k : ℝ) ≤ (z + k).re by simp; linarith) e)
  have nplus (k : ℕ) : ‖z‖ ≤ ‖z + k‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, add_re, add_im, natCast_re, natCast_im, add_zero]
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) k), sq_nonneg (k : ℝ)]
  have head : ‖∑ k ∈ Finset.range N, (z + k)⁻¹‖ ≤ 5 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range N, ‖z‖⁻¹ :=
        Finset.sum_le_sum (fun k _ => by rw [norm_inv]; gcongr; exact nplus k)
      _ ≤ 5 := by simp; rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
  have summ := (summable_nat_add_iff N).mpr (summable_gaussTerm hr)
  have tail : ‖∑' k : ℕ, gaussTerm (k + N) z‖ ≤ 2 := by
    apply (norm_tsum_le_tsum_norm summ.norm).trans
    apply summ.norm.tsum_le_of_sum_range_le
    intro n
    let g := fun k : ℕ => ‖z - 1‖ / ((k + N : ℕ) : ℝ)
    have est (j : ℕ) : ‖gaussTerm (j + N) z‖ ≤ g j - g (j + 1) := by
      let k := j + N
      have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < j + N by omega)
      have hb : 0 < ‖z + (k : ℂ)‖ := hk.trans_le (replus _)
      rw [gaussTerm_eq_div hr, norm_div, norm_mul, Complex.norm_natCast]
      change ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * ‖z + k‖) ≤ _
      calc
        _ ≤ ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) := by gcongr; exact replus _
        _ = g j - g (j + 1) := by
          have e : j + 1 + N = k + 1 := by dsimp [k]; omega
          dsimp only [g]; rw [e]
          change _ = ‖z - 1‖ / (k : ℝ) - _
          push_cast; field_simp; ring
    refine (Finset.sum_le_sum (fun j _ => est j)).trans ?_
    rw [Finset.sum_range_sub']
    have hnp : 0 < (N : ℝ) := hp.trans_le hN
    have hb : g 0 ≤ 2 := by
      simp only [g, zero_add, div_le_iff₀ hnp]
      have tri := norm_sub_le z (1 : ℂ)
      rw [norm_one] at tri
      have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN0
      linarith
    have hg : 0 ≤ g n := by dsimp [g]; positivity
    linarith
  have hH : (∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℂ))⁻¹) = (harmonic N : ℂ) := by
    unfold harmonic; push_cast; rfl
  have hgauss := digamma_eq_gaussDigamma hr
  unfold gaussDigamma at hgauss
  rw [← (summable_gaussTerm hr).sum_add_tsum_nat_add N] at hgauss
  simp only [gaussTerm, Finset.sum_sub_distrib, hH] at hgauss
  let rest := ∑' k : ℕ, gaussTerm (k + N) z
  have e : Complex.digamma z - (Real.log (1 + ‖z‖) : ℂ) =
      ((((harmonic N : ℝ) - Real.log (1 + ‖z‖) - Real.eulerMascheroniConstant : ℝ) : ℂ) -
      (∑ k ∈ Finset.range N, (z + k)⁻¹)) + rest := by
    rw [hgauss]
    dsimp only [rest, gaussTerm]; push_cast; ring
  rw [e]
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlo := log_le_harmonic_floor (1 + ‖z‖) (by positivity)
  have hhi := harmonic_floor_le_one_add_log (1 + ‖z‖) (by linarith)
  have hmain : ‖((((harmonic N : ℝ) - Real.log (1 + ‖z‖) - Real.eulerMascheroniConstant : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [N]; constructor <;> linarith
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  linarith only [hmain, head, show ‖rest‖ ≤ 2 from tail]

end Digamma

/-! ### Section 3: Twisted Prime Sum Integral on Re s = 2 -/

private noncomputable def rightLine (t x : ℝ) : ℂ := 2 + ((t - x : ℝ) : ℂ) * I
private noncomputable def W (a h x : ℝ) := majorant a h ((x : ℂ) + (3 / 2 : ℝ) * I)
private noncomputable def coefChi {l : ℕ} (χ : DirichletCharacter ℂ l) (n : ℕ) : ℂ :=
  χ (n : ZMod l) * (ArithmeticFunction.vonMangoldt n : ℝ)
private noncomputable def weight (a h y : ℝ) :=
  if |y| ≤ h then y * ∫ u in Icc a 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0

private lemma eval_term_chi {l : ℕ} (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h)
    (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x : ℝ, W a h x * LSeries.term (coefChi χ) (rightLine t x) n) =
      ((spectrum a h (Real.log n) : ℂ) * coefChi χ n / (Real.sqrt n : ℝ)) *
        ((n : ℂ) ^ (-(t : ℂ) * I)) := by
  let y := Real.log (n : ℝ)
  have hr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Complex.log (n : ℂ) = (y : ℂ) := by simp [y, natCast_log]
  let scale := coefChi χ n * (n : ℂ) ^ (-(t : ℂ) * I) * (Real.exp (-2 * y) : ℂ)
  have term (x : ℝ) : LSeries.term (coefChi χ) (rightLine t x) n = scale * phase (-y) x := by
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hc, hlog]
    unfold rightLine scale phase
    rw [Complex.cpow_def_of_ne_zero hc, hlog, Complex.ofReal_exp]
    push_cast
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have hshift := shifted_fourier ha ha1 hh (3 / 2) (-y)
  have e : spectrum a h (-y) = spectrum a h y := by simp [spectrum]
  have he : (∫ x : ℝ, W a h x * LSeries.term (coefChi χ) (rightLine t x) n) =
      scale * ∫ x : ℝ, W a h x * phase (-y) x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [term]; ring)
  change (∫ x : ℝ, W a h x * phase (-y) x) = _ at hshift
  rw [he, hshift, e]
  have ex : Real.exp (-2 * y) * Real.exp (-(-y * (3 / 2))) = (Real.sqrt n)⁻¹ := by
    rw [← Real.exp_add, show -2 * y + -(-y * (3 / 2)) = -(y / 2) by ring, Real.exp_neg]
    congr 1
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hr, Real.sq_sqrt hr.le]
  dsimp only [scale]
  have ec := congrArg Complex.ofReal ex
  simp only [Complex.ofReal_mul, Complex.ofReal_inv] at ec
  change _ = (spectrum a h y : ℂ) * coefChi χ n / _ * _
  linear_combination (norm := ring) (spectrum a h y : ℂ) * coefChi χ n * ((n : ℂ) ^ (-(t : ℂ) * I)) * ec

private theorem prime_integral_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (∫ x : ℝ, W a h x * (deriv (DirichletCharacter.LFunction χ) (rightLine t x) /
        DirichletCharacter.LFunction χ (rightLine t x))) =
      -(2 * (Real.pi : ℂ)) * ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
        ((weight a h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
        ((n : ℂ) ^ (-(t : ℂ) * I)) := by
  let F := fun n x => W a h x * LSeries.term (coefChi χ) (rightLine t x) n
  have hw := (majorant_entire ha hh).continuous
  have wc : Continuous (W a h) := by unfold W; fun_prop
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh (3 / 2)
  have wi : Integrable (W a h) := (integrable_inv_one_add_sq.const_mul B).mono'
    wc.aestronglyMeasurable (.of_forall fun x => hB x _ le_rfl)
  have hcoef_eq : coefChi χ = (fun n : ℕ => χ (n : ZMod l)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    ext n; rfl
  have hs : LSeriesSummable (coefChi χ) 2 := by
    rw [hcoef_eq]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have hn (n : ℕ) (x : ℝ) :
      ‖LSeries.term (coefChi χ) (rightLine t x) n‖ = ‖LSeries.term (coefChi χ) 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    simp only [LSeries.term_of_ne_zero h0, norm_div]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp [rightLine]
  have fi (n : ℕ) : Integrable (F n) := by
    refine (wi.norm.mul_const ‖LSeries.term (coefChi χ) 2 n‖).mono' ?_
      (.of_forall fun x => by simp [F, hn])
    apply Continuous.aestronglyMeasurable
    unfold F
    apply wc.mul
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [LSeries.term_zero]; exact continuous_const
    simp only [LSeries.term_of_ne_zero hn']
    have hcx : Continuous (rightLine t) := by unfold rightLine; fun_prop
    exact continuous_const.div (hcx.const_cpow (.inl (Nat.cast_ne_zero.mpr hn')))
      (fun _ => by simp [Complex.cpow_eq_zero_iff, hn'])
  have sn : Summable (fun n => ∫ x : ℝ, ‖F n x‖) := by
    simpa only [F, norm_mul, hn, integral_mul_const] using hs.norm.mul_left (∫ x : ℝ, ‖W a h x‖)
  have ls (x : ℝ) : (∑' n, F n x) =
      -(W a h x * (deriv (DirichletCharacter.LFunction χ) (rightLine t x) /
        DirichletCharacter.LFunction χ (rightLine t x))) := by
    unfold F
    rw [tsum_mul_left]
    change W a h x * LSeries (coefChi χ) (rightLine t x) = _
    have hre : 1 < (rightLine t x).re := by simp [rightLine]
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hre,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre] at hL
    rw [hcoef_eq, hL]
    ring
  have eqn := integral_tsum_of_summable_integral_norm fi sn
  simp_rw [ls] at eqn
  rw [integral_neg] at eqn
  have hterm (n : ℕ) (hn' : 0 < n) := eval_term_chi χ ha ha1 hh t hn'
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  have support (n : ℕ) (hnot : n ∉ S) : (∫ x, F n x) = 0 := by
    rcases n with _ | n
    · simp [F]
    cases n with
    | zero => simp [F, LSeries.term_of_ne_zero, coefChi]
    | succ n =>
      rw [show (∫ x, F (n + 2) x) = _ from hterm _ (by omega)]
      have hout : ⌊Real.exp h⌋₊ < n + 2 := by
        by_contra! hin; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
      have hl : h < Real.log ((n + 2 : ℕ) : ℝ) := by
        apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
        exact lt_of_not_ge (fun he => hout.not_ge ((Nat.le_floor_iff (Real.exp_pos _).le).mpr he))
      rw [spectrum, ite_eq_right (show ¬ |Real.log ((n + 2 : ℕ) : ℝ)| ≤ h by
        linarith [le_abs_self (Real.log ((n + 2 : ℕ) : ℝ))])]
      simp
  rw [tsum_eq_sum (s := S) support] at eqn
  rw [← neg_inj, ← eqn, neg_mul, neg_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn'
  have hn2 := (Finset.mem_Icc.mp hn').1
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [show (∫ x, F n x) = _ from hterm n (by omega)]
  unfold spectrum weight coefChi
  have hc : Complex.log (n : ℂ) ≠ 0 := by
    simpa only [← Complex.natCast_log] using (Complex.ofReal_ne_zero.mpr hl.ne')
  split_ifs <;> push_cast <;> field_simp [hc]; ring

/-! ### Section 4: Cauchy Rectangle Residue Theorem for Simple Poles -/

section RectResidue

private theorem logDeriv_eq_order_div_add_analytic
    (f : ℂ → ℂ) (p : ℂ) (hf : AnalyticAt ℂ f p) (hne : ¬ ∀ᶠ s in 𝓝 p, f s = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, f s ≠ 0 ∧
      deriv f s / f s = ((analyticOrderNatAt f p : ℕ) : ℂ) / (s - p) + g s := by
  have htop : analyticOrderAt f p ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact hne
  let n : ℕ := analyticOrderNatAt f p
  have hord : analyticOrderAt f p = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt htop).symm
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  have heq : f =ᶠ[𝓝[≠] p] fun s => (s - p) ^ n * g s := by
    filter_upwards [nhdsWithin_le_nhds hfg] with s hs
    simpa only [smul_eq_mul] using hs
  refine ⟨fun s => deriv g s / g s, hg.deriv.div hg hg0, ?_⟩
  filter_upwards [heq, logDeriv_congr_nhdsNE heq, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
    nhdsWithin_le_nhds hg.eventually_analyticAt] with s hs hlog hsp hgne hga
  have hsub : s - p ≠ 0 := sub_ne_zero.mpr hsp
  refine ⟨by rw [hs]; exact mul_ne_zero (pow_ne_zero n hsub) hgne, ?_⟩
  change logDeriv f s = _
  rw [hlog, logDeriv_fun_mul (f := fun z : ℂ => (z - p) ^ n) (g := g) s
      (pow_ne_zero n hsub) hgne ((differentiableAt_id.sub_const p).pow n) hga.differentiableAt,
    logDeriv_fun_pow (f := fun z : ℂ => z - p) (differentiableAt_id.sub_const p) n]
  simp [n, logDeriv_apply, div_eq_mul_inv]

private theorem pos_mul_eq_residue_div_add_analytic
    {φ g Wf : ℂ → ℂ} {p k : ℂ}
    (hg : AnalyticAt ℂ g p) (hW : AnalyticAt ℂ Wf p)
    (hφ : ∀ᶠ s in 𝓝[≠] p, φ s = k / (s - p) + g s) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧
      ∀ᶠ s in 𝓝[≠] p, φ s * Wf s = (k * Wf p) / (s - p) + G s := by
  refine ⟨fun s => k * dslope Wf p s + g s * Wf s,
    (analyticAt_const.mul (hW.dslope p)).add (hg.mul hW), ?_⟩
  filter_upwards [hφ, self_mem_nhdsWithin] with s hs hsp
  rw [hs, dslope_of_ne _ hsp, slope_def_field]
  field_simp [sub_ne_zero.mpr hsp]
  ring

private noncomputable def rectBdInt (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I))
    + I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private def RectSidesIn (a b c d : ℝ) (B : Set ℂ) : Prop :=
  (∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) ∧
  (∀ x ∈ Set.uIcc a b, (x : ℂ) + d * I ∈ B) ∧
  (∀ y ∈ Set.uIcc c d, (b : ℂ) + y * I ∈ B) ∧
  (∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B)

private lemma rect_int_hor {f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B) {a b c : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b :=
  (hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn h).intervalIntegrable

private lemma rect_int_ver {f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B) {a c d : ℝ}
    (h : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B) :
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d :=
  (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn h).intervalIntegrable

private lemma rectBdInt_add {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B) {f g : ℂ → ℂ}
    (hf : ContinuousOn f B) (hg : ContinuousOn g B) :
    rectBdInt a b c d (fun s => f s + g s) = rectBdInt a b c d f + rectBdInt a b c d g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [rectBdInt]
  rw [intervalIntegral.integral_add (rect_int_hor hf h1) (rect_int_hor hg h1),
    intervalIntegral.integral_add (rect_int_hor hf h2) (rect_int_hor hg h2),
    intervalIntegral.integral_add (rect_int_ver hf h3) (rect_int_ver hg h3),
    intervalIntegral.integral_add (rect_int_ver hf h4) (rect_int_ver hg h4)]
  ring

private lemma rectBdInt_sum {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B)
    {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, ContinuousOn (f i) B) :
    rectBdInt a b c d (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, rectBdInt a b c d (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectBdInt]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rectBdInt_add h (hf i (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma rectBdInt_congr {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B) {f g : ℂ → ℂ}
    (hfg : ∀ s ∈ B, f s = g s) : rectBdInt a b c d f = rectBdInt a b c d g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [rectBdInt]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => g (x + c * I)) fun x hx => hfg _ (h1 x hx),
    intervalIntegral.integral_congr (g := fun x : ℝ => g (x + d * I)) fun x hx => hfg _ (h2 x hx),
    intervalIntegral.integral_congr (g := fun y : ℝ => g (b + y * I)) fun y hy => hfg _ (h3 y hy),
    intervalIntegral.integral_congr (g := fun y : ℝ => g (a + y * I)) fun y hy => hfg _ (h4 y hy)]

private lemma rect_ftc_hor {F f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B)
    (hF : ∀ s ∈ B, HasDerivAt F (f s) s) {a b c : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) :
    ∫ x : ℝ in a..b, f (x + c * I) = F (b + c * I) - F (a + c * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + c * I))
    (fun x hx => ?_) (rect_int_hor hf h)
  exact (HasDerivAt.comp_add_const (x : ℂ) (c * I) (hF _ (h x hx))).comp_ofReal

private lemma rect_ftc_ver {F f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B)
    (hF : ∀ s ∈ B, HasDerivAt F (f s) s) {a c d : ℝ}
    (h : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B) :
    I * ∫ y : ℝ in c..d, f (a + y * I) = F (a + d * I) - F (a + c * I) := by
  rw [mul_comm, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (a + y * I))
    (fun y hy => ?_) ((rect_int_ver hf h).mul_const I)
  have h0 : HasDerivAt (fun t : ℂ => (a : ℂ) + t * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
  exact (HasDerivAt.comp (y : ℂ) (hF _ (h y hy)) h0).comp_ofReal

private lemma rectBdInt_inv {a b c d : ℝ} {p : ℂ}
    (h1 : a < p.re) (h2 : p.re < b) (h3 : c < p.im) (h4 : p.im < d) (k : ℂ) :
    rectBdInt a b c d (fun s => k / (s - p)) = 2 * Real.pi * I * k := by
  have hc : ∀ B : Set ℂ, (∀ s ∈ B, s - p ≠ 0) → ContinuousOn (fun s => k / (s - p)) B :=
    fun B hB => ContinuousOn.div₀ continuousOn_const (continuousOn_id.sub continuousOn_const) hB
  have hc1 := hc {s | s - p ∈ slitPlane} fun _ hs => slitPlane_ne_zero hs
  have hc2 := hc {s | -(s - p) ∈ slitPlane} fun _ hs => neg_ne_zero.1 (slitPlane_ne_zero hs)
  have hd1 : ∀ s ∈ {s | s - p ∈ slitPlane},
      HasDerivAt (fun s => k * log (s - p)) (k / (s - p)) s := fun s hs => by
    have hs' : s - p ∈ slitPlane := hs
    have hsub : HasDerivAt (fun z : ℂ => z - p) 1 s := by
      simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s p)
    have hlog : HasDerivAt (fun z : ℂ => log (z - p)) (1 / (s - p)) s := hsub.clog hs'
    exact (hlog.const_mul k).congr_deriv (by ring)
  have hd2 : ∀ s ∈ {s | -(s - p) ∈ slitPlane},
      HasDerivAt (fun s => k * log (-(s - p))) (k / (s - p)) s := fun s hs => by
    have hs' : -(s - p) ∈ slitPlane := hs
    have hsub : HasDerivAt (fun z : ℂ => -(z - p)) (-1) s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s p)).fun_neg
    have hlog : HasDerivAt (fun z : ℂ => log (-(z - p))) ((-1) / -(s - p)) s := hsub.clog hs'
    refine (hlog.const_mul k).congr_deriv ?_
    rw [neg_div_neg_eq]
    ring
  have hs_c : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ {s | s - p ∈ slitPlane} := by
    intro x _; change ((x : ℂ) + c * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inr (by simp; linarith)
  have hs_d : ∀ x ∈ Set.uIcc a b, (x : ℂ) + d * I ∈ {s | s - p ∈ slitPlane} := by
    intro x _; change ((x : ℂ) + d * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inr (by simp; linarith)
  have hs_b : ∀ y ∈ Set.uIcc c d, (b : ℂ) + y * I ∈ {s | s - p ∈ slitPlane} := by
    intro y _; change ((b : ℂ) + y * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inl (by simp; linarith)
  have hs_a : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ {s | -(s - p) ∈ slitPlane} := by
    intro y _; change (-((a : ℂ) + y * I - p)) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inl (by simp; linarith)
  simp only [rectBdInt]
  rw [rect_ftc_hor hc1 hd1 hs_c, rect_ftc_hor hc1 hd1 hs_d,
    rect_ftc_ver hc1 hd1 hs_b, rect_ftc_ver hc2 hd2 hs_a]
  let z_ad : ℂ := (a : ℂ) + (d : ℂ) * I - p
  let z_ac : ℂ := (a : ℂ) + (c : ℂ) * I - p
  have him_d : 0 < z_ad.im := by simp [z_ad]; linarith
  have him_c : z_ac.im < 0 := by simp [z_ac]; linarith
  have e1 : log (-z_ad) = log z_ad - (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos him_d]
    push_cast; ring
  have e2 : log (-z_ac) = log z_ac + (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg him_c]
    push_cast; ring
  change (k * log ((b : ℂ) + (c : ℂ) * I - p) - k * log z_ac) -
      (k * log ((b : ℂ) + (d : ℂ) * I - p) - k * log z_ad) +
      (k * log ((b : ℂ) + (d : ℂ) * I - p) - k * log ((b : ℂ) + (c : ℂ) * I - p)) -
      (k * log (-z_ad) - k * log (-z_ac)) = 2 * (Real.pi : ℂ) * I * k
  rw [e1, e2]
  ring

private theorem residue_rectangle_simple_poles
    (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hx : x0 < x1) (hy : y0 < y1)
    (hS : ∀ p ∈ S, x0 < p.re ∧ p.re < x1 ∧ y0 < p.im ∧ p.im < y1)
    (hf : DifferentiableOn ℂ f ((Set.Icc x0 x1 ×ℂ Set.Icc y0 y1) \ S))
    (hp : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = r p / (s - p) + g s) :
    rectBdInt x0 x1 y0 y1 f = 2 * Real.pi * I * ∑ p ∈ S, r p := by
  classical
  choose! g hg hfg using hp
  set R : Set ℂ := Set.Icc x0 x1 ×ℂ Set.Icc y0 y1 with hR
  let P : ℂ → ℂ → ℂ := fun p s => r p / (s - p)
  have hP : ∀ p s, s ≠ p → DifferentiableAt ℂ (P p) s := fun p s hs =>
    (((hasDerivAt_const s (r p)).fun_div
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s p)) (sub_ne_zero.mpr hs)).differentiableAt)
  let h : ℂ → ℂ := fun s =>
    if s ∈ S then g s s - ∑ q ∈ S.erase s, P q s else f s - ∑ q ∈ S, P q s
  have hopen : ∀ T : Finset ℂ, ∀ s ∉ T, ∀ᶠ t in 𝓝 s, t ∉ T := fun T s hs =>
    T.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
  have hh : DifferentiableOn ℂ h R := by
    intro s hs
    by_cases hsS : s ∈ S
    · have hd : DifferentiableAt ℂ (fun t => g s t - ∑ q ∈ S.erase s, P q t) s :=
        (hg s hsS).differentiableAt.fun_sub
          (DifferentiableAt.fun_sum fun q hq => hP q s (Finset.ne_of_mem_erase hq).symm)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      have e1 := eventually_nhdsWithin_iff.1 (hfg s hsS)
      filter_upwards [e1, hopen (S.erase s) s (Finset.notMem_erase s S)] with t ht1 ht2
      by_cases hts : t = s
      · subst hts; simp only [h, hsS, ↓reduceIte]
      · have htS : t ∉ S := fun ht => ht2 (Finset.mem_erase.mpr ⟨hts, ht⟩)
        simp only [h, htS, ↓reduceIte, P]
        rw [ht1 hts, ← Finset.add_sum_erase S _ hsS]
        ring
    · have hd : DifferentiableWithinAt ℂ (fun t => f t - ∑ q ∈ S, P q t) R s := by
        refine DifferentiableWithinAt.fun_sub ?_
          (DifferentiableAt.fun_sum fun q hq => hP q s fun e => hsS (e ▸ hq)).differentiableWithinAt
        exact (hf s ⟨hs, hsS⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin R (hopen S s hsS))
      refine hd.congr_of_eventuallyEq ?_ (by simp only [h, hsS, ↓reduceIte])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen S s hsS)] with t ht
      have ht' : t ∉ S := ht
      simp only [h, ht', ↓reduceIte]
  have hB : RectSidesIn x0 x1 y0 y1 (R \ S) := by
    rw [RectSidesIn, Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le]
    refine ⟨fun x hxm => ⟨?_, fun hm => ?_⟩, fun x hxm => ⟨?_, fun hm => ?_⟩,
      fun y hym => ⟨?_, fun hm => ?_⟩, fun y hym => ⟨?_, fun hm => ?_⟩⟩
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨hxm, ⟨le_rfl, hy.le⟩⟩
    · have hpS := (hS _ hm).2.2.1
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨hxm, ⟨hy.le, le_rfl⟩⟩
    · have hpS := (hS _ hm).2.2.2
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨⟨hx.le, le_rfl⟩, hym⟩
    · have hpS := (hS _ hm).2.1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨⟨le_rfl, hx.le⟩, hym⟩
    · have hpS := (hS _ hm).1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hpS
      linarith
  have hPc : ∀ p ∈ S, ContinuousOn (P p) (R \ S) := fun p hp s hs =>
    (hP p s fun e => hs.2 (e ▸ hp)).continuousAt.continuousWithinAt
  have hR_eq : Set.uIcc (⟨x0, y0⟩ : ℂ).re (⟨x1, y1⟩ : ℂ).re ×ℂ
      Set.uIcc (⟨x0, y0⟩ : ℂ).im (⟨x1, y1⟩ : ℂ).im = R := by
    change Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1 = Set.Icc x0 x1 ×ℂ Set.Icc y0 y1
    rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le]
  have h0 : rectBdInt x0 x1 y0 y1 h = 0 := by
    have hh' : DifferentiableOn ℂ h
        (Set.uIcc (⟨x0, y0⟩ : ℂ).re (⟨x1, y1⟩ : ℂ).re ×ℂ
          Set.uIcc (⟨x0, y0⟩ : ℂ).im (⟨x1, y1⟩ : ℂ).im) := hR_eq.symm ▸ hh
    have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h ⟨x0, y0⟩ ⟨x1, y1⟩ hh'
    dsimp only [rectBdInt]
    simpa only [smul_eq_mul] using hz
  rw [rectBdInt_congr hB (g := fun s => h s + ∑ q ∈ S, P q s) (fun s hs => by
      have ht' : s ∉ S := hs.2
      simp only [h, ht', ↓reduceIte]
      exact (sub_add_cancel _ _).symm),
    rectBdInt_add hB (hh.continuousOn.mono Set.sdiff_subset) (continuousOn_finsetSum _ hPc),
    h0, zero_add, rectBdInt_sum hB S hPc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hS p hp
  exact rectBdInt_inv h1 h2 h3 h4 (r p)

end RectResidue

/-! ### Section 5: Blaschke-Landau Disk Bounds and Good Shift Heights for LFunction -/

section LandauLFunction

open Metric
open scoped Classical

private lemma exists_factorization_of_sum_order (z₀ : ℂ) (R r₁ : ℝ) (hr : r₁ < R) :
    ∀ N : ℕ, ∀ (f : ℂ → ℂ) (Z : Finset ℂ), DifferentiableOn ℂ f (closedBall z₀ R) →
      (∀ ρ ∈ Z, ρ ∈ closedBall z₀ r₁) →
      (∀ z ∈ closedBall z₀ r₁, f z = 0 → z ∈ Z) →
      (∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) →
      ∑ ρ ∈ Z, analyticOrderNatAt f ρ = N →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (closedBall z₀ R) ∧
        (∀ z ∈ closedBall z₀ r₁, h z ≠ 0) ∧
        ∀ z ∈ closedBall z₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
  classical
  intro N
  induction N with
  | zero =>
    intro f Z hf _ hzero htop hsum
    have h0 : ∀ ρ ∈ Z, analyticOrderNatAt f ρ = 0 := Finset.sum_eq_zero_iff.mp hsum
    refine ⟨f, hf, fun z hz hfz => ?_, fun z _ => by
      rw [Finset.prod_eq_one fun ρ hρ => by rw [h0 ρ hρ, pow_zero], one_mul]⟩
    have hzZ := hzero z hz hfz
    have hord : analyticOrderAt f z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt (htop z hzZ)]; simp [h0 z hzZ]
    have hball := closedBall_mem_nhds_of_mem (closedBall_subset_ball hr hz)
    exact ((hf.analyticAt hball).analyticOrderAt_eq_zero.mp hord) hfz
  | succ n ih =>
    intro f Z hf hZ hzero htop hsum
    obtain ⟨ρ₀, hρ₀Z, hρ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum]; exact Nat.succ_ne_zero n)
    have hρ₀B := hZ ρ₀ hρ₀Z
    have hρ₀N := closedBall_mem_nhds_of_mem (closedBall_subset_ball hr hρ₀B)
    have hfρ₀ : f ρ₀ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ₀
    let g : ℂ → ℂ := dslope f ρ₀
    have hfg : ∀ z, f z = (z - ρ₀) * g z := fun z => by
      have h := sub_smul_dslope f ρ₀ z
      rw [hfρ₀, sub_zero, smul_eq_mul] at h
      exact h.symm
    have hgd : DifferentiableOn ℂ g (closedBall z₀ R) :=
      (Complex.differentiableOn_dslope hρ₀N).mpr hf
    have keyN : ∀ ρ ∈ Z,
        analyticOrderNatAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ ∧
          analyticOrderAt g ρ ≠ ⊤ := fun ρ hρ => by
      have hga := hgd.analyticAt (closedBall_mem_nhds_of_mem (closedBall_subset_ball hr (hZ ρ hρ)))
      have hla : AnalyticAt ℂ (fun z : ℂ => z - ρ₀) ρ := analyticAt_id.sub analyticAt_const
      have hk : analyticOrderAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderAt g ρ := by
        rw [show f = (fun z : ℂ => z - ρ₀) * g from funext hfg, analyticOrderAt_mul hla hga]
        congr 1
        split_ifs with hρρ₀
        · subst hρρ₀; exact analyticOrderAt_id_sub_const_self
        · exact analyticOrderAt_id_sub_const_of_ne hρρ₀
      have ht := htop ρ hρ
      have hgt : analyticOrderAt g ρ ≠ ⊤ := fun h => ht (by rw [hk, h]; simp)
      refine ⟨?_, hgt⟩
      have h1 : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) =
          (((if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ : ℕ) : ℕ∞) := by
        rw [Nat.cast_analyticOrderNatAt ht, hk, Nat.cast_add, Nat.cast_analyticOrderNatAt hgt]
        split_ifs <;> simp
      exact_mod_cast h1
    have hsumg : ∑ ρ ∈ Z, analyticOrderNatAt g ρ = n := by
      have hs := Finset.sum_congr rfl fun ρ hρ => (keyN ρ hρ).1
      rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
      simp only [hρ₀Z, ↓reduceIte] at hsum
      lia
    obtain ⟨h, hhd, hh0, hhf⟩ := ih g Z hgd hZ
      (fun z hz h0 => hzero z hz (by rw [hfg z, h0, mul_zero]))
      (fun ρ hρ => (keyN ρ hρ).2) hsumg
    refine ⟨h, hhd, hh0, fun z hz => ?_⟩
    have hone : ∏ ρ ∈ Z, (z - ρ) ^ (if ρ = ρ₀ then 1 else 0) = z - ρ₀ := by
      rw [Finset.prod_eq_single ρ₀ (fun _ _ hb => by simp [hb]) (fun h => absurd hρ₀Z h)]
      simp
    have hprod : ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ =
        (z - ρ₀) * ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt g ρ := by
      rw [← hone, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ρ hρ => by rw [(keyN ρ hρ).1, pow_add]
    rw [hfg z, hhf z hz, hprod, mul_assoc]

private theorem zeroFactorization_on_ball (f : ℂ → ℂ) (z₀ : ℂ) (R r₁ : ℝ)
    (hr₁ : 0 < r₁) (hr : r₁ < R)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ (Z : Finset ℂ) (h : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt f ρ) ∧
      DifferentiableOn ℂ h (closedBall z₀ R) ∧
      (∀ z ∈ closedBall z₀ r₁, h z ≠ 0) ∧
      ∀ z ∈ closedBall z₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
  classical
  have hU : AnalyticOnNhd ℂ f (ball z₀ R) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hnotzero : ∀ x ∈ ball z₀ R, ¬ (∀ᶠ w in 𝓝 x, f w = 0) := fun x hx hev =>
    hf0 (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball z₀ R).isPreconnected hx hev
      (mem_ball_self (hr₁.trans hr)))
  have hisol : ∀ x ∈ ball z₀ R, ∀ᶠ w in 𝓝[≠] x, f w ≠ 0 := fun x hx =>
    (hU x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hnotzero x hx)
  have htop : ∀ x ∈ ball z₀ R, analyticOrderAt f x ≠ ⊤ := fun x hx h =>
    hnotzero x hx (analyticOrderAt_eq_top.mp h)
  have hScpt : IsCompact (closedBall z₀ r₁ ∩ f ⁻¹' {0}) :=
    (isCompact_closedBall z₀ r₁).of_isClosed_subset
      ((hf.continuousOn.mono (closedBall_subset_closedBall hr.le)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_singleton) Set.inter_subset_left
  have hSdisc : DiscreteTopology (closedBall z₀ r₁ ∩ f ⁻¹' {0} : Set ℂ) :=
    discreteTopology_subtype_iff.mpr fun x hx => Filter.inf_principal_eq_bot.mpr <| by
      filter_upwards [hisol x (closedBall_subset_ball hr hx.1)] with w hw hwS using hw hwS.2
  have hfin : (closedBall z₀ r₁ ∩ f ⁻¹' {0}).Finite := hScpt.finite ⟨hSdisc⟩
  have hmem : ∀ ρ : ℂ, ρ ∈ hfin.toFinset ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0) := fun ρ =>
    Set.Finite.mem_toFinset hfin
  obtain ⟨h, hhd, hh0, hhf⟩ := exists_factorization_of_sum_order z₀ R r₁ hr _ f hfin.toFinset hf
    (fun ρ hρ => ((hmem ρ).mp hρ).1) (fun z hz hfz => (hmem z).mpr ⟨hz, hfz⟩)
    (fun ρ hρ => htop ρ (closedBall_subset_ball hr ((hmem ρ).mp hρ).1)) rfl
  refine ⟨hfin.toFinset, h, hmem, fun ρ hρ => ?_, hhd, hh0, hhf⟩
  obtain ⟨hB, hfρ⟩ := (hmem ρ).mp hρ
  have hball := closedBall_subset_ball hr hB
  exact Nat.one_le_iff_ne_zero.mpr fun h0 =>
    ((hU ρ hball).analyticOrderAt_eq_zero.mp
      (by rw [← Nat.cast_analyticOrderNatAt (htop ρ hball)]; simp [h0])) hfρ

private lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {z₀ : ℂ} {r₁ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ r₁)) (hne : ∀ z ∈ ball z₀ r₁, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g z₀ = 0 ∧ (∀ z ∈ ball z₀ r₁, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ ball z₀ r₁, f z = f z₀ * Complex.exp (g z) := by
  obtain ⟨g, hg₀, hg⟩ := ((hf.deriv isOpen_ball).div hf hne).isExactOn_ball.with_val_at z₀ 0
  refine ⟨g, hg₀, hg, ?_⟩
  have hd : DifferentiableOn ℂ g (ball z₀ r₁) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hf hd.cexp isOpen_ball isPreconnected_ball
    (fun _ _ => Complex.exp_ne_zero _) hne).mp fun z hz => by
      simp [logDeriv_apply, (hg z hz).cexp.deriv]
  intro z hz
  have hcenter := hc (mem_ball_self (pos_of_mem_ball hz))
  have hfc : f z₀ = c := by simpa [hg₀] using hcenter
  simpa [hfc] using hc hz

private theorem borelCaratheodory_logDeriv_on_subball (h : ℂ → ℂ) (z₀ : ℂ) (r₁ r_eval M : ℝ)
    (hr_eval_nn : 0 ≤ r_eval) (hlt : r_eval < r₁) (hM : 1 ≤ M)
    (hh : DifferentiableOn ℂ h (closedBall z₀ r₁))
    (hne : ∀ z ∈ closedBall z₀ r₁, h z ≠ 0)
    (hbd : ∀ z ∈ closedBall z₀ r₁, ‖h z‖ ≤ M * ‖h z₀‖) :
    ∀ z ∈ closedBall z₀ r_eval,
      ‖deriv h z / h z‖ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * Real.log M := by
  have hr₁ : 0 < r₁ := lt_of_le_of_lt hr_eval_nn hlt
  intro z hz
  obtain ⟨g, hg0, hgd, hgf⟩ := exists_holomorphic_log_on_ball (hh.mono ball_subset_closedBall)
    fun w hw => hne w (ball_subset_closedBall hw)
  have hh0_pos : 0 < ‖h z₀‖ := norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hr₁.le))
  have hre : ∀ w ∈ ball z₀ r₁, (g w).re ≤ Real.log M := fun w hw => by
    have h1 := hbd w (ball_subset_closedBall hw)
    rw [hgf w hw, norm_mul, Complex.norm_exp] at h1
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hM)).mpr
      ((mul_le_mul_iff_right₀ hh0_pos).mp (by simpa only [mul_comm M] using h1))
  have hshift : ∀ v ∈ ball (0 : ℂ) r₁, z₀ + v ∈ ball z₀ r₁ := fun v hv => by
    simpa [mem_ball, dist_eq_norm] using hv
  set r_mid : ℝ := (r_eval + r₁) / 2
  set δ : ℝ := (r₁ - r_eval) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hmain : ∀ A : ℝ, Real.log M < A →
      ‖deriv h z / h z‖ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * A := fun A hA => by
    have hA0 : 0 < A := (Real.log_nonneg hM).trans_lt hA
    have hhd : DifferentiableOn ℂ (fun v => g (z₀ + v)) (ball 0 r₁) := fun v hv =>
      ((hgd _ (hshift v hv)).differentiableAt.comp v
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hhm : Set.MapsTo (fun v => g (z₀ + v)) (ball 0 r₁) {w | w.re ≤ A} :=
      fun v hv => (hre _ (hshift v hv)).trans hA.le
    have hbc : ∀ w ∈ closedBall z₀ r_mid, ‖g w‖ ≤ (2 * r_mid / (r₁ - r_mid)) * A := fun w hw => by
      obtain ⟨u, rfl⟩ : ∃ u, w = z₀ + u := ⟨w - z₀, by ring⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw
      have hB := Complex.borelCaratheodory_zero hA0 hhd hhm hr₁
        (mem_ball_zero_iff.mpr (by dsimp [r_mid] at hw ⊢; linarith)) (by simpa using hg0)
      have hsub_pos : 0 < r₁ - ‖u‖ := by dsimp [r_mid] at hw; linarith
      have hrmid_pos : 0 < r₁ - r_mid := by dsimp [r_mid]; linarith
      refine hB.trans ?_
      rw [div_le_iff₀ hsub_pos]
      have h1 : 2 * ‖u‖ * A ≤ (2 * r_mid / (r₁ - r_mid) * A) * (r₁ - ‖u‖) := by
        have h2 : 2 * ‖u‖ * A * (r₁ - r_mid) ≤ 2 * r_mid * A * (r₁ - ‖u‖) := by
          nlinarith [norm_nonneg u, mul_nonneg hA0.le (sub_nonneg.mpr hw)]
        have h3 := (le_div_iff₀ hrmid_pos).mpr h2
        calc 2 * ‖u‖ * A ≤ (2 * r_mid * A * (r₁ - ‖u‖)) / (r₁ - r_mid) := h3
          _ = (2 * r_mid / (r₁ - r_mid) * A) * (r₁ - ‖u‖) := by ring
      linarith
    have hsub : closedBall z δ ⊆ ball z₀ r₁ := fun w hw => by
      have hd_wz : dist w z ≤ δ := mem_closedBall.mp hw
      have hd_zz0 : dist z z₀ ≤ r_eval := mem_closedBall.mp hz
      have htri := dist_triangle w z z₀
      rw [mem_ball]
      dsimp [δ] at hd_wz
      linarith
    have hdiff : DiffContOnCl ℂ g (ball z δ) := DifferentiableOn.diffContOnCl <| by
      rw [closure_ball z hδ.ne']
      exact fun w hw => (hgd w (hsub hw)).differentiableAt.differentiableWithinAt
    have hC : ∀ w ∈ sphere z δ, ‖g w‖ ≤ (2 * r_mid / (r₁ - r_mid)) * A := fun w hw => by
      refine hbc w ?_
      rw [mem_closedBall]
      have hd_wz : dist w z = δ := mem_sphere.mp hw
      have hd_zz0 : dist z z₀ ≤ r_eval := mem_closedBall.mp hz
      have htri := dist_triangle w z z₀
      dsimp [r_mid, δ] at hd_wz ⊢
      linarith
    have hder := norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff hC
    rw [(hgd z (hsub (mem_closedBall_self hδ.le))).deriv] at hder
    refine hder.trans_eq ?_
    dsimp [r_mid, δ]
    have hrm1 : r₁ - (r_eval + r₁) / 2 = (r₁ - r_eval) / 2 := by ring
    have hne_sub : r₁ - r_eval ≠ 0 := by linarith
    rw [hrm1]
    field_simp [hne_sub]
    ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h := hmain (Real.log M + ε / K) (lt_add_of_pos_right _ (div_pos hε hK))
  refine h.trans_eq ?_
  field_simp [hK.ne']

private noncomputable def blaschkeDenom (z₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - z₀) * (z - z₀)

private lemma norm_blaschkeDenom_on_sphere {z₀ ρ w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ sphere z₀ R) :
    ‖blaschkeDenom z₀ R ρ w / (R : ℂ)‖ = ‖w - ρ‖ := by
  set u : ℂ := w - z₀
  set a : ℂ := ρ - z₀
  have hu : ‖u‖ = R := by simpa [u, mem_sphere, dist_eq_norm] using hw
  have hu_conj : u * starRingEnd ℂ u = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj', ← hu]
  have hnum : ‖blaschkeDenom z₀ R ρ w‖ = R * ‖w - ρ‖ := by
    unfold blaschkeDenom
    change ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖ = R * ‖w - ρ‖
    have hwa : u - a = w - ρ := by dsimp [u, a]; ring
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖
        = ‖u * starRingEnd ℂ u - starRingEnd ℂ a * u‖ := by rw [hu_conj]
      _ = ‖u * starRingEnd ℂ (u - a)‖ := by congr 1; rw [map_sub (starRingEnd ℂ) u a]; ring
      _ = ‖u‖ * ‖starRingEnd ℂ (u - a)‖ := norm_mul _ _
      _ = R * ‖w - ρ‖ := by rw [hu, Complex.norm_conj, hwa]
  rw [norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg hR.le,
    mul_div_cancel_left₀ _ hR.ne']

private lemma norm_blaschkeDenom_ge {z₀ ρ z : ℂ} {R r₁ r_lim : ℝ}
    (hρ : ρ ∈ closedBall z₀ r₁) (hz : z ∈ closedBall z₀ r_lim)
    (hr₁_nn : 0 ≤ r₁) :
    R ^ 2 - r₁ * r_lim ≤ ‖blaschkeDenom z₀ R ρ z‖ := by
  have h1 : ‖starRingEnd ℂ (ρ - z₀) * (z - z₀)‖ ≤ r₁ * r_lim := by
    rw [norm_mul, Complex.norm_conj]
    have ha : ‖ρ - z₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hρ
    have hb : ‖z - z₀‖ ≤ r_lim := by simpa [mem_closedBall, dist_eq_norm] using hz
    exact mul_le_mul ha hb (norm_nonneg _) hr₁_nn
  have h2 : ‖(R : ℂ) ^ 2‖ - ‖starRingEnd ℂ (ρ - z₀) * (z - z₀)‖ ≤ ‖blaschkeDenom z₀ R ρ z‖ :=
    norm_sub_norm_le _ _
  have hR2 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ)
    (hd : ∀ i ∈ S, DifferentiableAt ℂ (g i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ S, g i w) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hfun : (fun w => ∏ i ∈ insert a S, g i w) = fun w => g a w * ∏ i ∈ S, g i w :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun]
    exact (hd a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

private lemma one_le_prod_real {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 1 ≤ g i) : 1 ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma logDeriv_finset_prod_pow {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ) (m : ι → ℕ)
    (z : ℂ) (hd : ∀ i ∈ S, DifferentiableAt ℂ (g i) z) (hne : ∀ i ∈ S, g i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ S, g i w ^ m i) z =
      ∑ i ∈ S, (m i : ℂ) * logDeriv (g i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_mem : a ∈ insert a S := Finset.mem_insert_self a S
    have hS_sub : ∀ i ∈ S, i ∈ insert a S := fun i hi => Finset.mem_insert_of_mem hi
    have hp1 : g a z ^ m a ≠ 0 := pow_ne_zero _ (hne a ha_mem)
    have hp2 : (∏ i ∈ S, g i z ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hne i (hS_sub i hi))
    have hd1 : DifferentiableAt ℂ (fun w => g a w ^ m a) z := (hd a ha_mem).pow (m a)
    have hd2 : DifferentiableAt ℂ (fun w => ∏ i ∈ S, g i w ^ m i) z :=
      differentiableAt_finset_prod S _ z fun i hi => (hd i (hS_sub i hi)).pow (m i)
    have hfun : (fun w => ∏ i ∈ insert a S, g i w ^ m i) =
        fun w => g a w ^ m a * ∏ i ∈ S, g i w ^ m i :=
      funext fun w => Finset.prod_insert ha
    rw [hfun, logDeriv_fun_mul z hp1 hp2 hd1 hd2,
      logDeriv_fun_pow (hd a ha_mem) (m a),
      ih (fun i hi => hd i (hS_sub i hi)) (fun i hi => hne i (hS_sub i hi)),
      Finset.sum_insert ha]

private theorem blaschke_borel_disk (f : ℂ → ℂ) (z₀ : ℂ) (R r₁ r₀ r_eval M : ℝ)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₁R : r₁ < R)
    (hr_eval_nn : 0 ≤ r_eval) (hr_eval₁ : r_eval < r₁) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R)) (hfz₀ : f z₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ M * ‖f z₀‖) :
    ∃ Z₁ : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z₁ ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z₁, 1 ≤ analyticOrderNatAt f ρ) ∧
      (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀), (analyticOrderNatAt f ρ : ℝ)) *
        Real.log (R / r₀) ≤ Real.log M ∧
      (∑ ρ ∈ Z₁, (analyticOrderNatAt f ρ : ℝ)) * Real.log (R / r₁) ≤ Real.log M ∧
      ∀ s ∈ closedBall z₀ r_eval, f s ≠ 0 →
        ‖deriv f s / f s - ∑ ρ ∈ Z₁, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
          (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2 +
            (r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by
  classical
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₀ hr₀₁
  have hR : 0 < R := lt_trans hr₁ hr₁R
  obtain ⟨Z₁, h, hZ₁, hm_pos, hhd, hh0, hfac⟩ :=
    zeroFactorization_on_ball f z₀ R r₁ hr₁ hr₁R hf hfz₀
  let m : ℂ → ℕ := analyticOrderNatAt f
  let qFactor : ℂ → ℂ → ℂ := fun ρ z => blaschkeDenom z₀ R ρ z / (R : ℂ)
  let hB : ℂ → ℂ := fun z => (∏ ρ ∈ Z₁, qFactor ρ z ^ m ρ) * h z
  have hq_diff : ∀ ρ : ℂ, Differentiable ℂ (qFactor ρ) := fun ρ => by
    unfold qFactor blaschkeDenom
    fun_prop
  have hhB_diff : DifferentiableOn ℂ hB (closedBall z₀ R) := by
    refine DifferentiableOn.mul ?_ hhd
    intro z _
    exact (differentiableAt_finset_prod Z₁ _ z fun ρ _ => ((hq_diff ρ) z).pow (m ρ)).differentiableWithinAt
  have hq_ne_r1 : ∀ ρ ∈ Z₁, ∀ z ∈ closedBall z₀ r₁, qFactor ρ z ≠ 0 := by
    intro ρ hρ z hz h0
    have hden0 : blaschkeDenom z₀ R ρ z = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (ofReal_ne_zero.mpr hR.ne')
    have hge := norm_blaschkeDenom_ge (R := R) ((hZ₁ ρ).mp hρ).1 hz hr₁.le
    rw [hden0, norm_zero] at hge
    nlinarith
  have hhB_ne_r1 : ∀ z ∈ closedBall z₀ r₁, hB z ≠ 0 := fun z hz =>
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hq_ne_r1 ρ hρ z hz)) (hh0 z hz)
  have hρ_ne_z0 : ∀ ρ ∈ Z₁, 0 < ‖z₀ - ρ‖ := fun ρ hρ => by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hfz₀ (heq ▸ ((hZ₁ ρ).mp hρ).2)
  have hhB_z0 : ‖hB z₀‖ = (∏ ρ ∈ Z₁, R ^ m ρ) * ‖h z₀‖ := by
    dsimp only [hB, qFactor, blaschkeDenom]
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [sub_self, mul_zero, sub_zero, norm_pow, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
    congr 1
    field_simp [hR.ne']
  have hf_z0 : ‖f z₀‖ = (∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * ‖h z₀‖ := by
    rw [hfac z₀ (mem_closedBall_self hR.le), norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun ρ _ => norm_pow _ _
  have hRprod_pos : 0 < ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ :=
    Finset.prod_pos fun ρ hρ => pow_pos (div_pos hR (hρ_ne_z0 ρ hρ)) _
  have hcl : closure (ball z₀ R) = closedBall z₀ R := closure_ball z₀ hR.ne'
  have hfr : frontier (ball z₀ R) = sphere z₀ R := frontier_ball z₀ hR.ne'
  have hmax : ∀ z ∈ closedBall z₀ R,
      ‖hB z‖ * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ M * ‖hB z₀‖ := by
    have hd : DiffContOnCl ℂ hB (ball z₀ R) :=
      DifferentiableOn.diffContOnCl (by rw [hcl]; exact hhB_diff)
    intro z hz
    have hc : ‖hB z‖ ≤ (M * ‖hB z₀‖) / (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ (by rw [hcl]; exact hz)
      intro w hw
      rw [hfr] at hw
      have hwc : w ∈ closedBall z₀ R := sphere_subset_closedBall hw
      have hb_eq : ‖hB w‖ = ‖f w‖ := by
        dsimp only [hB]
        rw [hfac w hwc, norm_mul, norm_mul, norm_prod, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun ρ _ => ?_
        rw [norm_pow, norm_pow, norm_blaschkeDenom_on_sphere hR hw]
      rw [hb_eq, le_div_iff₀ hRprod_pos]
      have h1 := hbound w hwc
      have hratio : (∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) =
          ∏ ρ ∈ Z₁, R ^ m ρ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ρ hρ => ?_
        rw [← mul_pow, mul_div_cancel₀ _ (hρ_ne_z0 ρ hρ).ne']
      calc ‖f w‖ * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ)
          ≤ (M * ‖f z₀‖) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) :=
            mul_le_mul_of_nonneg_right h1 hRprod_pos.le
        _ = M * (((∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ)) * ‖h z₀‖) := by
            rw [hf_z0]; ring
        _ = M * ‖hB z₀‖ := by rw [hratio, hhB_z0]
    exact (le_div_iff₀ hRprod_pos).mp hc
  have hhB_z0_pos : 0 < ‖hB z₀‖ :=
    norm_pos_iff.mpr (hhB_ne_r1 z₀ (mem_closedBall_self hr₁.le))
  have hprod_le_M : (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ M := by
    have hz0 := hmax z₀ (mem_closedBall_self hR.le)
    exact le_of_mul_le_mul_left (by linarith) hhB_z0_pos
  have hterm_ge_one : ∀ ρ ∈ Z₁, 1 ≤ (R / ‖z₀ - ρ‖) ^ m ρ := by
    intro ρ hρ
    refine one_le_pow₀ ?_
    rw [one_le_div (hρ_ne_z0 ρ hρ), norm_sub_rev, ← dist_eq_norm]
    exact (mem_closedBall.mp ((hZ₁ ρ).mp hρ).1).trans hr₁R.le
  have hcount_r1 : (∑ ρ ∈ Z₁, (m ρ : ℝ)) * Real.log (R / r₁) ≤ Real.log M := by
    have hpow : (R / r₁) ^ (∑ ρ ∈ Z₁, m ρ) ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div_of_nonneg_left hR.le (hρ_ne_z0 ρ hρ) ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mem_closedBall.mp ((hZ₁ ρ).mp hρ).1
    have hlog := Real.log_le_log (by positivity) (hpow.trans hprod_le_M)
    rwa [Real.log_pow, Nat.cast_sum] at hlog
  have hcount_r0 : (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀), (m ρ : ℝ)) *
      Real.log (R / r₀) ≤ Real.log M := by
    let Z₀ := Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀)
    have hpow1 : (R / r₀) ^ (∑ ρ ∈ Z₀, m ρ) ≤ ∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div_of_nonneg_left hR.le (hρ_ne_z0 ρ (Finset.mem_filter.mp hρ).1) ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mem_closedBall.mp (Finset.mem_filter.mp hρ).2
    have hpow2 : (∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun ρ => ρ ∈ closedBall z₀ r₀) Z₁)]
      have h1 : 1 ≤ ∏ ρ ∈ Z₁ \ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ :=
        one_le_prod_real _ _ fun ρ hρ => hterm_ge_one ρ (Finset.sdiff_subset hρ)
      have h2 : 0 ≤ ∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ :=
        Finset.prod_nonneg fun ρ _ => pow_nonneg (div_nonneg hR.le (norm_nonneg _)) _
      nlinarith
    have hlog := Real.log_le_log (by positivity) ((hpow1.trans hpow2).trans hprod_le_M)
    rwa [Real.log_pow, Nat.cast_sum] at hlog
  have hprod_ge_one : 1 ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ :=
    one_le_prod_real _ _ hterm_ge_one
  have hhB_bd_r1 : ∀ z ∈ closedBall z₀ r₁, ‖hB z‖ ≤ M * ‖hB z₀‖ := fun z hz =>
    (le_mul_of_one_le_right (norm_nonneg _) hprod_ge_one).trans
      (hmax z (closedBall_subset_closedBall hr₁R.le hz))
  have hbc := borelCaratheodory_logDeriv_on_subball hB z₀ r₁ r_eval M
    hr_eval_nn hr_eval₁ hM (hhB_diff.mono (closedBall_subset_closedBall hr₁R.le))
    hhB_ne_r1 hhB_bd_r1
  refine ⟨Z₁, hZ₁, hm_pos, hcount_r0, hcount_r1, fun s hs hfs => ?_⟩
  have hs_r1 : s ∈ closedBall z₀ r₁ := closedBall_subset_closedBall hr_eval₁.le hs
  have hs_bR : s ∈ ball z₀ R := closedBall_subset_ball hr₁R hs_r1
  have hfeq_loc : (fun w => f w * ∏ ρ ∈ Z₁, qFactor ρ w ^ m ρ) =ᶠ[𝓝 s]
      (fun w => (∏ ρ ∈ Z₁, (w - ρ) ^ m ρ) * hB w) := by
    filter_upwards [isOpen_ball.mem_nhds hs_bR] with w hw
    dsimp only [hB]
    rw [hfac w (ball_subset_closedBall hw)]
    ring
  have hs_ne_ρ : ∀ ρ ∈ Z₁, s - ρ ≠ 0 := fun ρ hρ he =>
    hfs (sub_eq_zero.mp he ▸ ((hZ₁ ρ).mp hρ).2)
  have hq_prod_ne : (∏ ρ ∈ Z₁, qFactor ρ s ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hq_ne_r1 ρ hρ s hs_r1)
  have hlin_prod_ne : (∏ ρ ∈ Z₁, (s - ρ) ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hs_ne_ρ ρ hρ)
  have hf_diff_s : DifferentiableAt ℂ f s :=
    hf.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hs_bR) ball_subset_closedBall)
  have hhB_diff_s : DifferentiableAt ℂ hB s :=
    hhB_diff.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hs_bR) ball_subset_closedBall)
  have hld_at : logDeriv (fun w => f w * ∏ ρ ∈ Z₁, qFactor ρ w ^ m ρ) s =
      logDeriv (fun w => (∏ ρ ∈ Z₁, (w - ρ) ^ m ρ) * hB w) s := by
    simp only [logDeriv_apply, hfeq_loc.deriv_eq, hfeq_loc.eq_of_nhds]
  rw [logDeriv_fun_mul s hfs hq_prod_ne hf_diff_s
      (differentiableAt_finset_prod Z₁ (fun ρ w => qFactor ρ w ^ m ρ) s
        fun ρ _ => ((hq_diff ρ) s).pow (m ρ)),
    logDeriv_fun_mul s hlin_prod_ne (hhB_ne_r1 s hs_r1)
      (differentiableAt_finset_prod Z₁ (fun ρ w => (w - ρ) ^ m ρ) s
        fun ρ _ => ((differentiableAt_id.sub_const ρ).pow (m ρ))) hhB_diff_s,
    logDeriv_finset_prod_pow Z₁ qFactor m s (fun ρ _ => (hq_diff ρ) s) (fun ρ hρ => hq_ne_r1 ρ hρ s hs_r1),
    logDeriv_finset_prod_pow Z₁ (fun ρ w => w - ρ) m s
      (fun ρ _ => differentiableAt_id.sub_const ρ) hs_ne_ρ] at hld_at
  have hld_lin : ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (fun w => w - ρ) s =
      ∑ ρ ∈ Z₁, (m ρ : ℂ) / (s - ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hd : HasDerivAt (fun w : ℂ => w - ρ) 1 s :=
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s ρ)).congr_deriv (sub_zero 1)
    rw [logDeriv_apply, hd.deriv, mul_one_div]
  have hld_q : ∀ ρ ∈ Z₁,
      logDeriv (qFactor ρ) s = -starRingEnd ℂ (ρ - z₀) / blaschkeDenom z₀ R ρ s := by
    intro ρ hρ
    have hd : HasDerivAt (qFactor ρ) (-starRingEnd ℂ (ρ - z₀) / (R : ℂ)) s := by
      unfold qFactor blaschkeDenom
      have h1 : HasDerivAt (fun w : ℂ => w - z₀) 1 s :=
        ((hasDerivAt_id s).fun_sub (hasDerivAt_const s z₀)).congr_deriv (sub_zero 1)
      have h2 := ((hasDerivAt_const s ((R : ℂ) ^ 2)).fun_sub
        (h1.const_mul (starRingEnd ℂ (ρ - z₀)))).div_const (R : ℂ)
      refine h2.congr_deriv ?_
      ring
    have hden_ne : blaschkeDenom z₀ R ρ s ≠ 0 := fun h0 =>
      hq_ne_r1 ρ hρ s hs_r1 (by unfold qFactor; rw [h0, zero_div])
    have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    rw [logDeriv_apply, hd.deriv]
    unfold qFactor
    field_simp [hden_ne, hR_ne]
  rw [hld_lin] at hld_at
  have hsplit : deriv f s / f s - ∑ ρ ∈ Z₁, (m ρ : ℂ) / (s - ρ) =
      deriv hB s / hB s - ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s := by
    simp only [logDeriv_apply] at hld_at ⊢
    linear_combination hld_at
  rw [hsplit]
  have hden_pos : 0 < R ^ 2 - r₁ * r_eval := by
    have h1 : r₁ * r_eval < r₁ * r₁ := mul_lt_mul_of_pos_left hr_eval₁ hr₁
    have h2 : r₁ * r₁ < R * R := mul_lt_mul'' hr₁R hr₁R hr₁.le hr₁.le
    nlinarith
  have hq_sum_le : ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖ ≤
      ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by
    have hlog_pos : 0 < Real.log (R / r₁) :=
      Real.log_pos ((one_lt_div hr₁).mpr hr₁R)
    have hcnt_div : (∑ ρ ∈ Z₁, (m ρ : ℝ)) ≤ Real.log M / Real.log (R / r₁) :=
      (le_div_iff₀ hlog_pos).mpr hcount_r1
    calc ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖
        ≤ ∑ ρ ∈ Z₁, ‖(m ρ : ℂ) * logDeriv (qFactor ρ) s‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (m ρ : ℝ) * (r₁ / (R ^ 2 - r₁ * r_eval)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [hld_q ρ hρ, norm_mul, Complex.norm_natCast, norm_div, norm_neg, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hnum_le : ‖ρ - z₀‖ ≤ r₁ := by
            simpa [mem_closedBall, dist_eq_norm] using ((hZ₁ ρ).mp hρ).1
          have hden_ge := norm_blaschkeDenom_ge (R := R) ((hZ₁ ρ).mp hρ).1 hs hr₁.le
          exact div_le_div₀ hr₁.le hnum_le hden_pos hden_ge
      _ = (∑ ρ ∈ Z₁, (m ρ : ℝ)) * (r₁ / (R ^ 2 - r₁ * r_eval)) := (Finset.sum_mul ..).symm
      _ ≤ (Real.log M / Real.log (R / r₁)) * (r₁ / (R ^ 2 - r₁ * r_eval)) :=
          mul_le_mul_of_nonneg_right hcnt_div (by positivity)
      _ = ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by ring
  calc ‖deriv hB s / hB s - ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖
      ≤ ‖deriv hB s / hB s‖ + ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖ := norm_sub_le _ _
    _ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * Real.log M +
          ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M :=
        (add_le_add (hbc s hs) hq_sum_le)
    _ = (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2 +
          (r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by ring

private lemma cpow_sub_eq_integral_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ} (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) = s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := Set.notMem_uIcc_of_lt hx (hx.trans_le hxy)
  have hr : (-s - 1) ≠ -1 := fun h => hs (by linear_combination -h)
  have hs' : -s ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s - 1 + 1 = -s := by ring
  rw [e, mul_div_assoc', eq_div_iff hs']
  ring

private lemma norm_cpow_sub_le_rpow_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  rw [cpow_sub_eq_integral_of_pos hx (by linarith) hs0, norm_mul]
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := Set.notMem_uIcc_of_lt hx (by linarith)
  have hint_norm : ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖ ≤ ∫ t in x..(x + 1), t ^ (-s.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht => ?_) ?_
    · have ht0 : 0 < t := lt_trans hx ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    · refine (continuousOn_id.rpow_const fun t ht => Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (lt_of_lt_of_le hx ht.1).ne'
  have hint_eq : ∫ t in x..(x + 1), t ^ (-s.re - 1) = (x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have e : -s.re - 1 + 1 = -s.re := by ring
    rw [e, div_neg, ← neg_div, neg_sub]
  calc ‖s‖ * ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ((x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans_eq hint_eq) (norm_nonneg _)
    _ = (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by ring

private lemma norm_cpow_sub_le_rpow_point {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a + 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [cpow_sub_eq_integral_of_pos hxpos hxa hs0, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hC : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le hxa] at ht
    have hta : a ≤ t := le_trans hax ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le ha hta)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
  calc ‖∫ t in x..(a + 1), (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ a ^ (-s.re - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        rw [abs_of_nonneg (by linarith)]; linarith
    _ = a ^ (-s.re - 1) := mul_one _

private lemma norm_character_sum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) + 1 := by
  have hmod0 : ∑ n ∈ Finset.range q, χ (n : ZMod q) = 0 := by
    have hbij : Function.Bijective (fun i : Fin q => ((i : ℕ) : ZMod q)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
      have h1 := congrArg ZMod.val hab
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h1
    rw [Finset.sum_range, Fintype.sum_bijective _ hbij (fun i => χ ((i : ℕ) : ZMod q)) χ (fun _ => rfl)]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hrange : ∀ K : ℕ, ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      by_cases hK : K < q
      · calc ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖
            ≤ ∑ n ∈ Finset.range K, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun n _ => χ.norm_le_one _
          _ = K := by simp
          _ ≤ q := by exact_mod_cast hK.le
      · obtain ⟨K', rfl⟩ : ∃ K', K = q + K' := ⟨K - q, by lia⟩
        rw [Finset.sum_range_add, hmod0, zero_add]
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
        exact ih K' (by have := NeZero.pos q; lia)
  have hsplit : ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) =
      (∑ n ∈ Finset.range (M + 1), χ (n : ZMod q)) - χ ((0 : ℕ) : ZMod q) := by
    have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), zero_add, hI]
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add (hrange (M + 1)) (χ.norm_le_one _))

private theorem norm_LFunction_le_of_sixteenth_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 16 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 68 * (q : ℝ) * (1 + ‖s‖) := by
  let Ap : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  let dterm : ℂ → ℕ → ℂ := fun w n => Ap n * ((n : ℂ) ^ (-w) - ((n : ℂ) + 1) ^ (-w))
  let G : ℂ → ℂ := fun w => ∑' n : ℕ, dterm w n
  let B : ℝ := (q : ℝ) + 1
  have hB : ∀ M : ℕ, ‖Ap M‖ ≤ B := norm_character_sum_Icc_le χ hχ
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hdterm_zero : ∀ w : ℂ, dterm w 0 = 0 := fun w => by simp [dterm, Ap]
  have hdterm_le : ∀ {w : ℂ}, 0 < w.re → ∀ n : ℕ,
      ‖dterm w n‖ ≤ B * (‖w‖ * (n : ℝ) ^ (-w.re - 1)) := by
    intro w hw n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hdterm_zero, norm_zero]
      exact mul_nonneg hB0 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have key := norm_cpow_sub_le_rpow_point hx le_rfl (by linarith) hw
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [← hcast, Complex.ofReal_natCast] at key
      dsimp only [dterm]
      rw [norm_mul]
      exact mul_le_mul (hB n) key (norm_nonneg _) hB0
  have hsummable : ∀ {w : ℂ}, 0 < w.re → Summable (dterm w) := by
    intro w hw
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdterm_le hw) ?_).of_norm
    exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left ‖w‖).mul_left B
  have hpart_id : ∀ (w : ℂ) (M : ℕ),
      ∑ n ∈ Finset.range (M + 1), dterm w n + Ap M * ((M : ℂ) + 1) ^ (-w) =
        ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * (n : ℂ) ^ (-w) := by
    intro w M
    induction M with
    | zero => simp [hdterm_zero, Ap]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by lia), ← ih]
      dsimp only [dterm, Ap]
      rw [Finset.sum_Icc_succ_top (by lia)]
      push_cast
      ring
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    let U : Set ℂ := {w : ℂ | s0.re / 2 < w.re} ∩ ball 0 (‖s0‖ + 1)
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hs0U : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, by simp⟩
    have hdiff : DifferentiableOn ℂ (fun w => ∑' n, dterm w n) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n : ℕ => B * ((‖s0‖ + 1) * (n : ℝ) ^ (-(s0.re / 2) - 1)))
        (((Real.summable_nat_rpow.mpr (by linarith)).mul_left _).mul_left _) ?_ hUo ?_
      · intro n w hw
        have hw0 : w ≠ 0 := fun h => by
          have h1 : s0.re / 2 < w.re := hw.1
          rw [h, zero_re] at h1
          linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp only [dterm]
        exact ((differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0))).sub
          (differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0)))).const_mul _
      · intro n w hw
        have h1 : s0.re / 2 < w.re := hw.1
        have h2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [hdterm_zero, norm_zero]
          exact mul_nonneg hB0 (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · refine (hdterm_le (by linarith) n).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hB0
          exact mul_le_mul h2.le
            (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    exact (hdiff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt
  have hL_eq_G : ∀ {w : ℂ}, 0 < w.re → DirichletCharacter.LFunction χ w = G w := by
    intro w hw
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
    have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hU
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] G := by
      have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
      have hsumL := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
      have ht1 := (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have ht_d := ((hsummable (by linarith : 0 < z.re)).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
      have ht_rem : Tendsto (fun M : ℕ => Ap M * ((M : ℂ) + 1) ^ (-z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg : Tendsto (fun M : ℕ => B * ((M : ℝ) + 1) ^ (-z.re)) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul B
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hg
        have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hcast : ((M : ℂ) + 1) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hM, Complex.neg_re]
        exact mul_le_mul_of_nonneg_right (hB M) (Real.rpow_nonneg hM.le _)
      have ht2 := (ht_d.add ht_rem).congr (hpart_id z)
      rw [add_zero] at ht2
      refine tendsto_nhds_unique (ht1.congr fun M => ?_) ht2
      dsimp only [Function.comp_apply]
      have hIcc_range : ∑ n ∈ Finset.range (M + 1), LSeries.term (χ ·) z n =
          ∑ n ∈ Finset.Icc 1 M, LSeries.term (χ ·) z n := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M),
          LSeries.term_zero, zero_add]
        have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia
        rw [hI]
      rw [hIcc_range]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    exact hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an
      (convex_halfSpace_re_gt 0).isPreconnected (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hw
  have hs_pos : 0 < s.re := by linarith
  rw [hL_eq_G hs_pos]
  have hsplitG : G s = (∑ n ∈ Finset.range 2, dterm s n) + ∑' i : ℕ, dterm s (i + 2) :=
    ((hsummable hs_pos).sum_add_tsum_nat_add 2).symm
  have h1_id := hpart_id s 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, mul_one] at h1_id
  have hrewG : G s = χ (1 : ZMod q) + (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s)) := by
    have h1_eq : ∑ n ∈ Finset.range 2, dterm s n = χ (1 : ZMod q) - Ap 1 * ((1 : ℂ) + 1) ^ (-s) :=
      eq_sub_of_add_eq h1_id
    rw [hsplitG, h1_eq]
    ring
  rw [hrewG]
  have htail : ‖∑' i : ℕ, dterm s (i + 2)‖ ≤ B * (‖s‖ / s.re) := by
    let maj : ℕ → ℝ := fun i => B * ((‖s‖ / s.re) *
      ((((i + 2 : ℕ) : ℝ)) ^ (-s.re) - (((i + 1 + 2 : ℕ) : ℝ)) ^ (-s.re)))
    have hterm_maj : ∀ i : ℕ, ‖dterm s (i + 2)‖ ≤ maj i := by
      intro i
      dsimp only [dterm, maj]
      rw [norm_mul]
      have hx : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
      have key := norm_cpow_sub_le_rpow_diff hx hs_pos
      have hcast1 : (((i + 2 : ℕ) : ℂ) + 1) = ((((i + 2 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : (((i + 2 : ℕ) : ℝ) + 1) = ((i + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast1, Complex.ofReal_natCast, hcast2] at key
      exact mul_le_mul (hB (i + 2)) key (norm_nonneg _) hB0
    have hmaj_nn : ∀ i : ℕ, 0 ≤ maj i := by
      intro i
      dsimp only [maj]
      refine mul_nonneg hB0 (mul_nonneg (div_nonneg (norm_nonneg _) hs_pos.le) (sub_nonneg.mpr ?_))
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by lia : i + 2 ≤ i + 1 + 2))
        (by linarith)
    have hpart_maj : ∀ n : ℕ, ∑ i ∈ Finset.range n, maj i ≤ B * (‖s‖ / s.re) := by
      intro n
      dsimp only [maj]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub']
      have h2_le : (((0 + 2 : ℕ) : ℝ)) ^ (-s.re) ≤ 1 := by
        rw [Nat.zero_add, Nat.cast_ofNat]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hend_nn : 0 ≤ (((n + 2 : ℕ) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      have hc_nn : 0 ≤ B * (‖s‖ / s.re) := mul_nonneg hB0 (div_nonneg (norm_nonneg _) hs_pos.le)
      calc B * ((‖s‖ / s.re) * ((((0 + 2 : ℕ) : ℝ)) ^ (-s.re) - (((n + 2 : ℕ) : ℝ)) ^ (-s.re)))
          = (B * (‖s‖ / s.re)) * ((((0 + 2 : ℕ) : ℝ)) ^ (-s.re) - (((n + 2 : ℕ) : ℝ)) ^ (-s.re)) := by ring
        _ ≤ (B * (‖s‖ / s.re)) * 1 := mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = B * (‖s‖ / s.re) := mul_one _
    have hsf := summable_of_sum_range_le hmaj_nn hpart_maj
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_maj hsf
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((Summable.tsum_le_tsum hterm_maj hsn hsf).trans (Real.tsum_le_of_sum_range_le hmaj_nn hpart_maj))
  have hAp1 : ‖Ap 1 * ((1 : ℂ) + 1) ^ (-s)‖ ≤ B := by
    have hcast : ((1 : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    have h2_le : (2 : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc ‖Ap 1‖ * (2 : ℝ) ^ (-s.re) ≤ B * 1 :=
          mul_le_mul (hB 1) h2_le (Real.rpow_nonneg (by norm_num) _) hB0
      _ = B := mul_one B
  have hdiv : ‖s‖ / s.re ≤ 16 * ‖s‖ := by
    rw [div_le_iff₀ hs_pos]
    nlinarith [norm_nonneg s]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hnorm_tot : ‖χ (1 : ZMod q) + (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s))‖ ≤
      1 + B * (16 * ‖s‖) + B := by
    have ht1 := norm_add_le (χ (1 : ZMod q))
      (∑' i : ℕ, dterm s (i + 2) - Ap 1 * ((1 : ℂ) + 1) ^ (-s))
    have ht2 := norm_sub_le (∑' i : ℕ, dterm s (i + 2)) (Ap 1 * ((1 : ℂ) + 1) ^ (-s))
    have hc1 := χ.norm_le_one (1 : ZMod q)
    nlinarith
  refine hnorm_tot.trans ?_
  dsimp [B]
  nlinarith [norm_nonneg s]

private lemma tsum_inv_sq_from_two_le_three_quarters :
    ∑' k : ℕ, (1 / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 1 / 4 else 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp only [g]
    split_ifs with hk0
    · norm_num
    · refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast (by lia : k + 1 ≤ k + 2)
  have hle : ∀ k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ g k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [g]
    · dsimp only [g]
      simp only [hk0, ↓reduceIte]
      have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsub : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      push_cast; nlinarith
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ 3 / 4 := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp; norm_num
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by lia⟩
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
      have hIco : ∑ k ∈ Finset.Ico 1 (M + 1), g k =
          ∑ j ∈ Finset.range M, (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 1 + 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        have hj1 : 1 + j ≠ 0 := by lia
        simp only [hj1, ↓reduceIte]
        congr 2 <;> lia
      rw [hIco, Finset.sum_range_sub']
      dsimp only [g]
      simp only [↓reduceIte, zero_add]
      have hnn : 0 ≤ 1 / (((M + 2 : ℕ) : ℝ)) := by positivity
      push_cast at hnn ⊢
      linarith
  have hsg := summable_of_sum_range_le hg_nn hpart
  have hsf := Summable.of_nonneg_of_le (fun _ => by positivity) hle hsg
  exact (Summable.tsum_le_tsum hle hsf hsg).trans (Real.tsum_le_of_sum_range_le hg_nn hpart)

private theorem quarter_le_norm_LFunction_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {c : ℂ} (hc : 2 ≤ c.re) :
    (1 / 4 : ℝ) ≤ ‖DirichletCharacter.LFunction χ c‖ := by
  have hre1 : 1 < c.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre1]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre1
  have hsplit := (hsum.sum_add_tsum_nat_add 2).symm
  change 1 / 4 ≤ ‖∑' n : ℕ, LSeries.term (χ ·) c n‖
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
    LSeries.term_of_ne_zero one_ne_zero]
  simp only [Nat.cast_one, one_cpow, div_one, map_one]
  have htail : ‖∑' k : ℕ, LSeries.term (χ ·) c (k + 2)‖ ≤ 3 / 4 := by
    have hterm : ∀ k : ℕ, ‖LSeries.term (χ ·) c (k + 2)‖ ≤ 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      intro k
      rw [LSeries.term_of_ne_zero (by lia), norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_two ((k + 2 : ℕ) : ℝ)]
      exact div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k + 2 by omega)) hc)
    have hsn := (hsum.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))).norm
    have hsg : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      have hs' := Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)
      refine Summable.congr (hs'.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))) fun k => ?_
      have hp : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [Function.comp_apply, Real.rpow_neg hp.le, Real.rpow_two, one_div]
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((Summable.tsum_le_tsum hterm hsn hsg).trans tsum_inv_sq_from_two_le_three_quarters)
  have htri := norm_sub_norm_le (1 : ℂ) (-∑' k : ℕ, LSeries.term (χ ·) c (k + 2))
  rw [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith

private lemma one_sixth_le_log_thirty_one_twenty_sixths :
    (1 / 6 : ℝ) ≤ Real.log (31 / 26) := by
  have hexp : Real.exp 1 ≤ (31 / 26 : ℝ) ^ (6 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma one_sixteenth_le_log_thirty_one_twenty_ninths :
    (1 / 16 : ℝ) ≤ Real.log (31 / 29) := by
  have hexp : Real.exp 1 ≤ (31 / 29 : ℝ) ^ (16 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private theorem local_expansion_LFunction_at_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ∃ Z₁ : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z₁ ↔
        (ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (29 / 16) ∧
          DirichletCharacter.LFunction χ ρ = 0)) ∧
      (∀ ρ ∈ Z₁, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (13 / 8)),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        6 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) ∧
      (∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        16 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) ∧
      ∀ s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (7 / 4),
        DirichletCharacter.LFunction χ s ≠ 0 →
          ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
              ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
            3750 * (Real.log (q : ℝ) + Real.log (680 * (|t| + 2))) := by
  set z₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  set M : ℝ := 680 * (q : ℝ) * (|t| + 2)
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t]
  have hlow := quarter_le_norm_LFunction_of_two_le_re χ (c := z₀) (by simp [z₀])
  have hfz₀ : DirichletCharacter.LFunction χ z₀ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlow)
  have hbound : ∀ z ∈ closedBall z₀ (31 / 16),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * ‖DirichletCharacter.LFunction χ z₀‖ := by
    intro z hz
    have hre : 1 / 16 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - z₀)).trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
      have h2 : z₀.re = 2 := by simp [z₀]
      rw [sub_re, h2, abs_le] at h1
      linarith
    have hzn : 1 + ‖z‖ ≤ (5 / 2) * (|t| + 2) := by
      have h1 : ‖z - z₀‖ ≤ 31 / 16 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖z₀‖ ≤ 2 + |t| := (norm_add_le _ _).trans (by simp)
      have h4 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      linarith [abs_nonneg t]
    have hg := norm_LFunction_le_of_sixteenth_le_re χ hχ hre
    have h4low : 1 ≤ 4 * ‖DirichletCharacter.LFunction χ z₀‖ := by linarith
    calc ‖DirichletCharacter.LFunction χ z‖
        ≤ 68 * (q : ℝ) * (1 + ‖z‖) := hg
      _ ≤ 68 * (q : ℝ) * ((5 / 2) * (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = (170 * (q : ℝ) * (|t| + 2)) * 1 := by ring
      _ ≤ (170 * (q : ℝ) * (|t| + 2)) * (4 * ‖DirichletCharacter.LFunction χ z₀‖) :=
          mul_le_mul_of_nonneg_left h4low (by positivity)
      _ = M * ‖DirichletCharacter.LFunction χ z₀‖ := by dsimp [M]; ring
  obtain ⟨Z₁, hZ₁, hm_pos, hc0, hc1, hder⟩ :=
    blaschke_borel_disk (DirichletCharacter.LFunction χ) z₀ (31 / 16) (29 / 16) (13 / 8) (7 / 4) M
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hfz₀ hbound
  have hlogM_eq : Real.log M = Real.log (q : ℝ) + Real.log (680 * (|t| + 2)) := by
    have heq : M = (q : ℝ) * (680 * (|t| + 2)) := by dsimp [M]; ring
    rw [heq, Real.log_mul (by positivity) (by positivity)]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hrat0 : (31 / 16 : ℝ) / (13 / 8) = 31 / 26 := by norm_num
  have hrat1 : (31 / 16 : ℝ) / (29 / 16) = 31 / 29 := by norm_num
  rw [hrat0] at hc0
  rw [hrat1] at hc1 hder
  have hl26 := one_sixth_le_log_thirty_one_twenty_sixths
  have hl29 := one_sixteenth_le_log_thirty_one_twenty_ninths
  refine ⟨Z₁, hZ₁, hm_pos, ?_, ?_, fun s hs hfs => ?_⟩
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ (13 / 8)),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl26 hsum_nn
    rw [← hlogM_eq]
    linarith
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl29 hsum_nn
    rw [← hlogM_eq]
    linarith
  · refine (hder s hs hfs).trans ?_
    rw [← hlogM_eq]
    refine mul_le_mul_of_nonneg_right ?_ hlogM_nn
    have hdiv_le : ((29 / 16 : ℝ) / ((31 / 16) ^ 2 - (29 / 16) * (7 / 4))) /
        Real.log (31 / 29) ≤ 64 := by
      have hnum : (29 / 16 : ℝ) / ((31 / 16) ^ 2 - (29 / 16) * (7 / 4)) = 464 / 149 := by norm_num
      rw [hnum, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl29)]
      linarith
    have hmain_const : (4 : ℝ) * (7 / 4 + 29 / 16) / (29 / 16 - 7 / 4) ^ 2 = 3648 := by norm_num
    linarith

private theorem exists_far_from_finset (S : Finset ℝ) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ x ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |x - T'| := by
  classical
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have key : ∀ k ∈ Finset.range (S.card + 1), ∃ x ∈ S,
      |x - (T + (k : ℝ) / ((S.card : ℝ) + 1))| < 1 / (2 * ((S.card : ℝ) + 1)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ S.card := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    apply hcon
    · have : 0 ≤ (k : ℝ) / ((S.card : ℝ) + 1) := by positivity
      linarith
    · have : (k : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith
      linarith
  choose! g hgS hg using key
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S)
      (by simp) (fun k hk => hgS k hk)
  have h1 := hg a ha
  have h2 := hg b hb
  rw [heq] at h1
  have hclose : |(a : ℝ) / ((S.card : ℝ) + 1) - (b : ℝ) / ((S.card : ℝ) + 1)|
      < 1 / ((S.card : ℝ) + 1) := by
    calc |(a : ℝ) / ((S.card : ℝ) + 1) - (b : ℝ) / ((S.card : ℝ) + 1)|
        = |(g b - (T + (b : ℝ) / ((S.card : ℝ) + 1))) -
            (g b - (T + (a : ℝ) / ((S.card : ℝ) + 1)))| := by congr 1; ring
      _ ≤ |g b - (T + (b : ℝ) / ((S.card : ℝ) + 1))| +
            |g b - (T + (a : ℝ) / ((S.card : ℝ) + 1))| := abs_sub _ _
      _ < 1 / (2 * ((S.card : ℝ) + 1)) + 1 / (2 * ((S.card : ℝ) + 1)) := add_lt_add h2 h1
      _ = 1 / ((S.card : ℝ) + 1) := by field_simp; ring
  rw [← sub_div, abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn] at hclose
  have hsep : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith

private lemma closedBall_cover_of_crit_zero {y₀ y : ℝ} {w : ℂ}
    (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + 1) (hw_re : w.re = 1 / 2)
    (h5 : w ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16)) :
    w ∈ closedBall ((2 : ℂ) + (y₀ : ℂ) * I) (29 / 16) ∨
      w ∈ closedBall ((2 : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * I) (29 / 16) := by
  have hnorm_iff : ∀ η : ℝ,
      w ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) ↔
        (w.re - 2) ^ 2 + (w.im - η) ^ 2 ≤ (29 / 16) ^ 2 := by
    intro η
    have heq : Complex.normSq (w - ((2 : ℂ) + (η : ℂ) * I)) = (w.re - 2) ^ 2 + (w.im - η) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      ring
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, heq]
  rw [hnorm_iff, hw_re] at h5
  rw [hnorm_iff, hnorm_iff, hw_re]
  by_cases hv : w.im ≤ y₀ + 1 / 2
  · left
    by_cases hv' : y₀ ≤ w.im
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hv)]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ y + y₀ - 2 * w.im by linarith)]
  · right
    push Not at hv
    by_cases hv' : w.im ≤ y₀ + 1
    · nlinarith [mul_nonneg (show 0 ≤ w.im - y₀ - 1 / 2 by linarith) (sub_nonneg.mpr hv')]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2 * w.im - y - y₀ - 1 by linarith)]

private theorem exists_good_shift_height_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ (x y : ℝ), 1 / 4 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3000 * (Real.log (q : ℝ) + Real.log (680 * (T + 3))) ^ 2 := by
  classical
  obtain ⟨Z_p0, hZp0, hmp0, _, hcp0, _⟩ := local_expansion_LFunction_at_height χ hχ T
  obtain ⟨Z_p1, hZp1, hmp1, _, hcp1, _⟩ := local_expansion_LFunction_at_height χ hχ (T + 1)
  obtain ⟨Z_n0, hZn0, hmn0, _, hcn0, _⟩ := local_expansion_LFunction_at_height χ hχ (-T)
  obtain ⟨Z_n1, hZn1, hmn1, _, hcn1, _⟩ := local_expansion_LFunction_at_height χ hχ (-(T + 1))
  let L_max : ℝ := Real.log (q : ℝ) + Real.log (680 * (T + 3))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hL_ge6 : 6 ≤ L_max := by
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have h680 : Real.exp 6 ≤ 680 * (T + 3) := by
      have he1 := Real.exp_one_lt_d9
      have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he6]
      have hp : (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
      norm_num at hp
      linarith
    have hl2 : 6 ≤ Real.log (680 * (T + 3)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr h680
    dsimp [L_max]; linarith
  have hcard_le : ∀ (Z : Finset ℂ) (η : ℝ), |η| ≤ T + 1 →
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        16 * (Real.log (q : ℝ) + Real.log (680 * (|η| + 2))) →
      (Z.card : ℝ) ≤ 16 * L_max := by
    intro Z η hη hm hc
    have h1 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hm ρ hρ
    have hlog_mono : Real.log (680 * (|η| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    dsimp [L_max]; linarith
  let Z_all : Finset ℂ := (Z_p0 ∪ Z_p1) ∪ (Z_n0 ∪ Z_n1)
  let S_sym : Finset ℝ := Z_all.image (fun ρ => |ρ.im|)
  have hS_card : (S_sym.card : ℝ) + 1 ≤ 65 * L_max := by
    have hc_img : S_sym.card ≤ Z_all.card := Finset.card_image_le
    have hc_u : Z_all.card ≤ Z_p0.card + Z_p1.card + Z_n0.card + Z_n1.card := by
      have u1 := Finset.card_union_le (Z_p0 ∪ Z_p1) (Z_n0 ∪ Z_n1)
      have u2 := Finset.card_union_le Z_p0 Z_p1
      have u3 := Finset.card_union_le Z_n0 Z_n1
      dsimp [Z_all] at u1 ⊢; lia
    have h1 : (S_sym.card : ℝ) ≤
        (Z_p0.card : ℝ) + (Z_p1.card : ℝ) + (Z_n0.card : ℝ) + (Z_n1.card : ℝ) := by
      exact_mod_cast hc_img.trans hc_u
    have b0 := hcard_le Z_p0 T (by rw [abs_of_nonneg (by linarith)]; linarith) hmp0 hcp0
    have b1 := hcard_le Z_p1 (T + 1) (by rw [abs_of_nonneg (by linarith)]) hmp1 hcp1
    have bn0 := hcard_le Z_n0 (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) hmn0 hcn0
    have bn1 := hcard_le Z_n1 (-(T + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) hmn1 hcn1
    linarith
  obtain ⟨T', hT1, hT2, hfar⟩ := exists_far_from_finset S_sym T
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg, abs_of_nonneg (by linarith)]
  have hcrit_of_ball : ∀ (η : ℝ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2 := by
    intro η ρ hb hz
    have hre_pos : 0 < ρ.re := by
      have h1 := (Complex.abs_re_le_norm (ρ - ((2 : ℂ) + (η : ℂ) * I))).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hb)
      rw [sub_re, abs_le] at h1; simp at h1; linarith
    have hre_lt1 : ρ.re < 1 := by
      by_contra hge1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp hge1) hz
    exact hLine ρ hre_pos hre_lt1 hz
  have hmem_Zall : ∀ ρ : ℂ, ρ ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → ρ ∈ Z_all := by
    intro ρ hb hz
    have hhalf := hcrit_of_ball y ρ hb hz
    rcases hy with rfl | rfl
    · rcases closedBall_cover_of_crit_zero hT1 hT2 hhalf hb with hcov | hcov
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hZp0 ρ).mpr ⟨hcov, hz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hZp1 ρ).mpr ⟨hcov, hz⟩))
    · have hcov_neg := closedBall_cover_of_crit_zero (y₀ := -(T + 1)) (y := -T')
        (by linarith) (by linarith) hhalf hb
      have hshift_eq : ((-(T + 1) + 1 : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
      rcases hcov_neg with hcov | hcov
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((hZn1 ρ).mpr ⟨hcov, hz⟩))
      · rw [hshift_eq] at hcov
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ((hZn0 ρ).mpr ⟨hcov, hz⟩))
  have hgap : ∀ ρ ∈ Z_all, 1 / (130 * L_max) ≤ |ρ.im - y| := by
    intro ρ hρ
    have hmem_S : |ρ.im| ∈ S_sym := Finset.mem_image_of_mem _ hρ
    have hf := hfar |ρ.im| hmem_S
    have hpos_S : 0 < 2 * ((S_sym.card : ℝ) + 1) := by
      have : (0 : ℝ) ≤ S_sym.card := Nat.cast_nonneg _
      linarith
    have hden_le : 1 / (130 * L_max) ≤ 1 / (2 * ((S_sym.card : ℝ) + 1)) :=
      one_div_le_one_div_of_le hpos_S (by linarith)
    have hgap0 : 1 / (130 * L_max) ≤ |(|ρ.im| - T')| := hden_le.trans hf
    have hsmall : 1 / (130 * L_max) ≤ 2 := by
      have : (1 : ℝ) ≤ 130 * L_max := by linarith
      exact (div_le_one (by linarith)).mpr this |>.trans (by norm_num)
    rcases hy with hy_eq | hy_eq <;> rw [hy_eq]
    · rcases le_or_gt 0 ρ.im with him | him
      · rwa [abs_of_nonneg him] at hgap0
      · have : 2 ≤ |ρ.im - T'| := by rw [abs_of_neg (by linarith)]; linarith
        exact hsmall.trans this
    · rcases le_or_gt ρ.im 0 with him | him
      · rw [abs_of_nonpos him] at hgap0
        have heq : |ρ.im - -T'| = |-ρ.im - T'| := by
          rw [← abs_neg]; congr 1; ring
        rwa [heq]
      · have : 2 ≤ |ρ.im - -T'| := by rw [abs_of_pos (by linarith)]; linarith
        exact hsmall.trans this
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_mem : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : s - ((2 : ℂ) + (y : ℂ) * I) = ((x - 2 : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ne0 : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h0
    have hs_29 : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) :=
      closedBall_subset_closedBall (by norm_num) hs_mem
    have hs_Zall := hmem_Zall s hs_29 h0
    have hg := hgap s hs_Zall
    have him_s : s.im = y := by simp [s]
    rw [him_s, sub_self, abs_zero] at hg
    have hpos : 0 < 1 / (130 * L_max) := by positivity
    linarith
  refine ⟨hs_ne0, ?_⟩
  obtain ⟨Z₁, hZ₁, _, _, hc1, hder⟩ := local_expansion_LFunction_at_height χ hχ y
  have hmain := hder s hs_mem hs_ne0
  have hLy_le : Real.log (q : ℝ) + Real.log (680 * (|y| + 2)) ≤ L_max := by
    dsimp [L_max]
    have hmono : Real.log (680 * (|y| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsum_le : ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
      2080 * L_max ^ 2 := by
    calc ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z₁, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (130 * L_max) *
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases (hZ₁ ρ).mp hρ with ⟨hρ_ball, hρ_zero⟩
          have hρ_Zall := hmem_Zall ρ hρ_ball hρ_zero
          have hdist : 1 / (130 * L_max) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_im_le_norm (s - ρ)
            have him_s : s.im = y := by simp [s]
            rw [sub_im, him_s, abs_sub_comm] at h1
            exact (hgap ρ hρ_Zall).trans h1
          have hpos_d : 0 < 1 / (130 * L_max) := by positivity
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (lt_of_lt_of_le hpos_d hdist)]
          have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
            Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hdist
            (show 0 ≤ (130 * L_max) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              by positivity)
          have hcancel : ((130 * L_max) *
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
                (1 / (130 * L_max)) =
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
            field_simp [(show (0 : ℝ) < L_max by linarith).ne']
          linarith
      _ = (130 * L_max) *
            ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (130 * L_max) * (16 * L_max) :=
          mul_le_mul_of_nonneg_left (hc1.trans (by linarith)) (by positivity)
      _ = 2080 * L_max ^ 2 := by ring
  have hmain_sq : 3750 * (Real.log (q : ℝ) + Real.log (680 * (|y| + 2))) ≤ 625 * L_max ^ 2 := by
    nlinarith [hLy_le, hL_ge6]
  have htri := norm_add_le
    (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
      ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at htri
  nlinarith

end LandauLFunction

/-! ### Section 6: Normalized Completed L-Function, Functional + Conjugation Symmetry, and Wide Good Heights -/

section CompletedL

private lemma log_pi_le_7_5 : Real.log Real.pi ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have hl2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  calc Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    _ = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
    _ ≤ 7 / 5 := by linarith

private lemma ne_one_of_isPrimitive_of_three_le {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l}
    (hl : 3 ≤ l) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  have h1 : (1 : DirichletCharacter ℂ l).conductor = l := hprim
  rw [DirichletCharacter.conductor_one] at h1
  omega

private lemma conj_chi_eq_inv {l : ℕ} (χ : DirichletCharacter ℂ l) (a : ZMod l) :
    starRingEnd ℂ (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hmul : χ (u : ZMod l) * χ⁻¹ (u : ZMod l) = 1 := by
      rw [MulChar.inv_apply, ← map_mul]
      have hu : (u : ZMod l) * Ring.inverse (u : ZMod l) = 1 := by
        rw [Ring.inverse_unit]; exact u.mul_inv
      rw [hu, map_one]
    have hnorm : ‖χ (u : ZMod l)‖ = 1 := by
      have h1 := χ.norm_le_one (u : ZMod l)
      have h2 := χ⁻¹.norm_le_one (u : ZMod l)
      have hprod : ‖χ (u : ZMod l)‖ * ‖χ⁻¹ (u : ZMod l)‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (χ (u : ZMod l)), norm_nonneg (χ⁻¹ (u : ZMod l))]
    have hmc : χ (u : ZMod l) * starRingEnd ℂ (χ (u : ZMod l)) = 1 := by
      rw [Complex.mul_conj', hnorm]; norm_num
    have hne : χ (u : ZMod l) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmc.trans hmul.symm)
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, map_zero]

private lemma even_inv_of_even {l : ℕ} {χ : DirichletCharacter ℂ l} (h : χ.Even) : χ⁻¹.Even := by
  change χ⁻¹ (-1) = 1
  rw [← conj_chi_eq_inv, show χ (-1) = 1 from h, map_one]

private lemma odd_inv_of_odd {l : ℕ} {χ : DirichletCharacter ℂ l} (h : χ.Odd) : χ⁻¹.Odd := by
  change χ⁻¹ (-1) = -1
  rw [← conj_chi_eq_inv, show χ (-1) = -1 from h, map_neg, map_one]

private lemma gammaFactor_inv {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℂ) :
    DirichletCharacter.gammaFactor χ⁻¹ s = DirichletCharacter.gammaFactor χ s := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, (even_inv_of_even h).gammaFactor_def]
  · rw [h.gammaFactor_def, (odd_inv_of_odd h).gammaFactor_def]

private lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.exp_conj, map_mul, map_div₀, map_neg, map_ofNat,
      ← Complex.ofReal_log Real.pi_pos.le, Complex.conj_ofReal]
  · rw [← Complex.Gamma_conj, map_div₀, map_ofNat]

private lemma gammaFactor_conj {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℂ) :
    DirichletCharacter.gammaFactor χ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.gammaFactor χ s) := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, h.gammaFactor_def, Gammaℝ_conj]
  · rw [h.gammaFactor_def, h.gammaFactor_def, ← Gammaℝ_conj]
    simp

private lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {w a : ℂ}
    (hf : HasDerivAt f a (starRingEnd ℂ w)) :
    HasDerivAt (fun z : ℂ => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ a) w := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hmap : Tendsto (fun u : ℂ => starRingEnd ℂ u) (𝓝[≠] w) (𝓝[≠] (starRingEnd ℂ w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu h =>
        hu (by have := congrArg (starRingEnd ℂ) h; simpa using this)
  have hcomp := (Complex.continuous_conj.tendsto a).comp (hf.comp hmap)
  refine hcomp.congr fun z => ?_
  simp only [Function.comp_def, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

private lemma gammaFactor_ne_zero_of_re_pos {l : ℕ} (χ : DirichletCharacter ℂ l)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma differentiableOn_Gammaℝ_rightHalf :
    DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) (not_neg_nat_of_re_pos hs2)).comp s
      (differentiableAt_id.div_const 2)
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (hd1.mul hd2).differentiableWithinAt

private lemma differentiableOn_gammaFactor_rightHalf {l : ℕ} (χ : DirichletCharacter ℂ l) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor χ) {s : ℂ | 0 < s.re} := by
  have hd_GR := differentiableOn_Gammaℝ_rightHalf
  rcases χ.even_or_odd with h | h
  · rw [show DirichletCharacter.gammaFactor χ = Gammaℝ from funext h.gammaFactor_def]
    exact hd_GR
  · rw [show DirichletCharacter.gammaFactor χ = fun s => Gammaℝ (s + 1) from funext h.gammaFactor_def]
    intro s hs
    have hs1 : s + 1 ∈ {w : ℂ | 0 < w.re} := by
      have hs' : 0 < s.re := hs
      change 0 < (s + 1).re; simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact ((hd_GR.differentiableAt (hopen.mem_nhds hs1)).comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt

private lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℝ s / Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := not_neg_nat_of_re_pos hs2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hpi_ne)).congr_deriv ?_
    rw [Complex.ofReal_log Real.pi_pos.le]
    ring
  have hp_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hpi_ne h.1
  have hg_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  have hd_g : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hm).comp s (differentiableAt_id.div_const 2)
  change logDeriv Gammaℝ s = _
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def,
    logDeriv_fun_mul s hp_ne hg_ne hd_pow.differentiableAt hd_g]
  have hlg1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ hp_ne]
  have hlg2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    have hlin2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℂ)
    exact hlin2.logDeriv_Gamma hm
  rw [hlg1, hlg2]

private lemma LFunction_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ⁻¹) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr (DirichletCharacter.differentiable_LFunction hχinv)
  have hdiff2 : Differentiable ℂ (fun z : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) :=
    fun z => (hasDerivAt_conj_comp (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hdiff2
  have hev : DirichletCharacter.LFunction χ⁻¹ =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz, DirichletCharacter.LFunction_eq_LSeries χ hzc]
    have hsum1 := DirichletCharacter.LSeriesSummable_of_one_lt_re χ⁻¹ hz
    have hsum2 := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hzc
    have hterm : ∀ n : ℕ,
        starRingEnd ℂ (LSeries.term (fun k => χ k) (starRingEnd ℂ z) n) =
          LSeries.term (fun k => χ⁻¹ k) z n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, map_div₀, conj_chi_eq_inv]
        congr 1
        have harg : (n : ℂ).arg ≠ Real.pi := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
          exact Real.pi_ne_zero.symm
        have hc := Complex.cpow_conj (n : ℂ) z harg
        have hc' := congrArg (starRingEnd ℂ) hc
        simpa using hc'
    have hmap := (Complex.continuous_conj.tendsto _).comp hsum2.hasSum.tendsto_sum_nat
    have hfun : ((fun w : ℂ => starRingEnd ℂ w) ∘
        fun N => ∑ n ∈ Finset.range N, LSeries.term (fun k => χ k) (starRingEnd ℂ z) n) =
        fun N => ∑ n ∈ Finset.range N, LSeries.term (fun k => χ⁻¹ k) z n := by
      ext N; simp only [Function.comp_def, map_sum]
      exact Finset.sum_congr rfl fun n _ => hterm n
    rw [hfun] at hmap
    exact tendsto_nhds_unique hsum1.hasSum.tendsto_sum_nat hmap
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (mem_univ (2 : ℂ)) hev
    (mem_univ (starRingEnd ℂ s))
  simpa using heq

private lemma completedLFunction_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.completedLFunction χ⁻¹ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.completedLFunction χ s) := by
  have hl1 : l ≠ 1 := by
    rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ⁻¹) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr (DirichletCharacter.differentiable_completedLFunction hχinv)
  have hdiff2 : Differentiable ℂ (fun z : ℂ => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z))) :=
    fun z => (hasDerivAt_conj_comp (DirichletCharacter.differentiable_completedLFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z))) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hdiff2
  have hev : DirichletCharacter.completedLFunction χ⁻¹ =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ => starRingEnd ℂ (DirichletCharacter.completedLFunction χ (starRingEnd ℂ z)) := by
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (0 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hzc : 0 < (starRingEnd ℂ z).re := by simpa using hz
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ z (Or.inr hl1)
    have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (starRingEnd ℂ z) (Or.inr hl1)
    have hg1 := gammaFactor_ne_zero_of_re_pos χ⁻¹ hz
    have hg2 := gammaFactor_ne_zero_of_re_pos χ hzc
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ z =
        DirichletCharacter.LFunction χ⁻¹ z * DirichletCharacter.gammaFactor χ⁻¹ z :=
      ((eq_div_iff hg1).mp h1).symm
    have hc2 : DirichletCharacter.completedLFunction χ (starRingEnd ℂ z) =
        DirichletCharacter.LFunction χ (starRingEnd ℂ z) * DirichletCharacter.gammaFactor χ (starRingEnd ℂ z) :=
      ((eq_div_iff hg2).mp h2).symm
    rw [hc1, hc2, map_mul, gammaFactor_inv, gammaFactor_conj, starRingEnd_self_apply]
    have hL := LFunction_conj χ hχ (starRingEnd ℂ z)
    simp only [starRingEnd_self_apply] at hL
    rw [hL]
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (mem_univ (2 : ℂ)) hev
    (mem_univ (starRingEnd ℂ s))
  simpa using heq

private noncomputable def starL {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  (l : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

private noncomputable def Kchi {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  (l : ℂ) ^ (s / 2) * DirichletCharacter.gammaFactor χ s

private noncomputable def Pstar {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  deriv (starL χ) s / starL χ s

private noncomputable def archChi {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℂ) : ℂ :=
  (Real.log (l : ℝ) : ℂ) / 2 +
    deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s

private lemma lpow_ne_zero {l : ℕ} [NeZero l] (z : ℂ) : (l : ℂ) ^ z ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => Nat.cast_ne_zero.mpr (NeZero.ne l) h.1

private lemma lpow_conj {l : ℕ} (z : ℂ) :
    (l : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((l : ℂ) ^ z) := by
  have harg : (l : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  exact Complex.cpow_conj (l : ℂ) z harg

private lemma differentiable_starL {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) :
    Differentiable ℂ (starL χ) := by
  intro s
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  exact ((differentiableAt_id.div_const 2).const_cpow (Or.inl hl)).mul
    (DirichletCharacter.differentiable_completedLFunction hχ s)

private lemma Kchi_ne_zero_of_re_pos {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {s : ℂ} (hs : 0 < s.re) : Kchi χ s ≠ 0 :=
  mul_ne_zero (lpow_ne_zero _) (gammaFactor_ne_zero_of_re_pos χ hs)

private lemma differentiableOn_Kchi_rightHalf {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) :
    DifferentiableOn ℂ (Kchi χ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  exact ((differentiableAt_id.div_const 2).const_cpow (Or.inl hl)).differentiableWithinAt.mul
    (differentiableOn_gammaFactor_rightHalf χ s hs)

private lemma starL_eq_Kchi_mul_LFunction {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hl1 : l ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    starL χ s = Kchi χ s * DirichletCharacter.LFunction χ s := by
  unfold starL Kchi
  have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hl1)
  have hg := gammaFactor_ne_zero_of_re_pos χ hs
  have hc : DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.gammaFactor χ s * DirichletCharacter.LFunction χ s := by
    rw [h1, mul_div_cancel₀ _ hg]
  rw [hc]; ring

private lemma rootNumber_ne_zero_of_primitive {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    DirichletCharacter.rootNumber χ ≠ 0 := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  have hcomp2 : DirichletCharacter.completedLFunction χ 2 ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hl1)] at hL2
    exact fun h0 => hL2 (by rw [h0, zero_div])
  have hfe := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe
  intro hr0
  rw [hr0, mul_zero, zero_mul] at hfe
  exact hcomp2 hfe

private lemma starL_one_sub {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (s : ℂ) :
    starL χ (1 - s) = χ.rootNumber * starL χ⁻¹ s := by
  unfold starL
  rw [hprim.completedLFunction_one_sub s]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hpow : (l : ℂ) ^ ((1 - s) / 2) * (l : ℂ) ^ (s - 1 / 2) = (l : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hl]
    congr 1; ring
  calc (l : ℂ) ^ ((1 - s) / 2) * ((l : ℂ) ^ (s - 1 / 2) * χ.rootNumber *
          DirichletCharacter.completedLFunction χ⁻¹ s)
      = ((l : ℂ) ^ ((1 - s) / 2) * (l : ℂ) ^ (s - 1 / 2)) *
          (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = (l : ℂ) ^ (s / 2) * (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by rw [hpow]
    _ = χ.rootNumber * ((l : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring

private lemma starL_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) (s : ℂ) :
    starL χ⁻¹ (starRingEnd ℂ s) = starRingEnd ℂ (starL χ s) := by
  unfold starL
  rw [completedLFunction_conj χ hχ s, map_mul, ← lpow_conj, map_div₀, map_ofNat]

private lemma starL_one_sub_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (s : ℂ) :
    starL χ (1 - starRingEnd ℂ s) = χ.rootNumber * starRingEnd ℂ (starL χ s) := by
  rw [starL_one_sub χ hprim, starL_conj χ hχ]

private lemma Pstar_one_sub_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} :
    Pstar χ (1 - starRingEnd ℂ s) = -starRingEnd ℂ (Pstar χ s) := by
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hr : χ.rootNumber ≠ 0 := rootNumber_ne_zero_of_primitive χ hprim hχ
  have h1 : deriv (starL χ) (1 - starRingEnd ℂ s) =
      -(χ.rootNumber * deriv (starL χ⁻¹) (starRingEnd ℂ s)) := by
    have hfun : (fun u : ℂ => starL χ (1 - u)) = fun u : ℂ => χ.rootNumber * starL χ⁻¹ u :=
      funext (starL_one_sub χ hprim)
    have hL : HasDerivAt (fun u : ℂ => starL χ (1 - u))
        (deriv (starL χ) (1 - starRingEnd ℂ s) * (-1)) (starRingEnd ℂ s) := by
      have hsub : HasDerivAt (fun u : ℂ => (1 : ℂ) - u) (-1) (starRingEnd ℂ s) := by
        simpa using (hasDerivAt_const (starRingEnd ℂ s) (1 : ℂ)).fun_sub (hasDerivAt_id (starRingEnd ℂ s))
      exact (differentiable_starL χ hχ (1 - starRingEnd ℂ s)).hasDerivAt.comp (starRingEnd ℂ s) hsub
    have hR : HasDerivAt (fun u : ℂ => χ.rootNumber * starL χ⁻¹ u)
        (χ.rootNumber * deriv (starL χ⁻¹) (starRingEnd ℂ s)) (starRingEnd ℂ s) :=
      (differentiable_starL χ⁻¹ hχinv (starRingEnd ℂ s)).hasDerivAt.const_mul χ.rootNumber
    rw [hfun] at hL
    have heq := hL.unique hR
    linear_combination -heq
  have h2 : deriv (starL χ⁻¹) (starRingEnd ℂ s) = starRingEnd ℂ (deriv (starL χ) s) := by
    have hd0 : HasDerivAt (starL χ) (deriv (starL χ) s) (starRingEnd ℂ (starRingEnd ℂ s)) := by
      rw [starRingEnd_self_apply]
      exact (differentiable_starL χ hχ s).hasDerivAt
    have hd : HasDerivAt (fun z : ℂ => starRingEnd ℂ (starL χ (starRingEnd ℂ z)))
        (starRingEnd ℂ (deriv (starL χ) s)) (starRingEnd ℂ s) :=
      hasDerivAt_conj_comp hd0
    have hfun : (fun z : ℂ => starRingEnd ℂ (starL χ (starRingEnd ℂ z))) = starL χ⁻¹ := by
      ext z
      have hz := starL_conj χ hχ (starRingEnd ℂ z)
      simpa using hz.symm
    rw [hfun] at hd
    exact hd.deriv
  unfold Pstar
  rw [h1, h2, starL_one_sub_conj χ hprim hχ s, map_div₀]
  rw [neg_div, mul_div_mul_left _ _ hr]

private lemma logDeriv_Kchi_eq {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {s : ℂ} (hs : 0 < s.re) :
    deriv (Kchi χ) s / Kchi χ s = archChi χ s := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hd_pow : HasDerivAt (fun z : ℂ => (l : ℂ) ^ (z / 2))
      ((l : ℂ) ^ (s / 2) * ((Real.log (l : ℝ) : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hl)).congr_deriv ?_
    have hcast : ((l : ℝ) : ℂ) = (l : ℂ) := by norm_cast
    rw [← hcast, ← Complex.ofReal_log (Nat.cast_nonneg l)]
    ring
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s :=
    (differentiableOn_gammaFactor_rightHalf χ).differentiableAt (hopen.mem_nhds hs)
  change logDeriv (fun z : ℂ => (l : ℂ) ^ (z / 2) * DirichletCharacter.gammaFactor χ z) s = _
  rw [logDeriv_fun_mul (f := fun z : ℂ => (l : ℂ) ^ (z / 2)) (g := DirichletCharacter.gammaFactor χ) s
      (lpow_ne_zero _) (gammaFactor_ne_zero_of_re_pos χ hs) hd_pow.differentiableAt hd_g]
  have h1 : logDeriv (fun z : ℂ => (l : ℂ) ^ (z / 2)) s = (Real.log (l : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ (lpow_ne_zero _)]
  rw [h1, logDeriv_apply, archChi]

private lemma Pstar_eq_right {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) (hL_ne : DirichletCharacter.LFunction χ s ≠ 0) :
    Pstar χ s = deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s +
      archChi χ s := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : starL χ =ᶠ[𝓝 s] fun w => Kchi χ w * DirichletCharacter.LFunction χ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    exact starL_eq_Kchi_mul_LFunction χ hl1 hw
  have hdK : DifferentiableAt ℂ (Kchi χ) s :=
    (differentiableOn_Kchi_rightHalf χ).differentiableAt (hopen.mem_nhds hs)
  have hdL : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    DirichletCharacter.differentiable_LFunction hχ s
  change logDeriv (starL χ) s = _
  have hld : logDeriv (starL χ) s =
      logDeriv (fun w => Kchi χ w * DirichletCharacter.LFunction χ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s (Kchi_ne_zero_of_re_pos χ hs) hL_ne hdK hdL,
    logDeriv_apply, logDeriv_apply, logDeriv_Kchi_eq χ hs, add_comm]

private lemma starL_eq_zero_iff_crit {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (s : ℂ) :
    starL χ s = 0 ↔ (s.re = 1 / 2 ∧ DirichletCharacter.LFunction χ s = 0) := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  constructor
  · intro hs0
    rcases lt_or_ge 0 s.re with hpos | hnp
    · rw [starL_eq_Kchi_mul_LFunction χ hl1 hpos, mul_eq_zero] at hs0
      have hLz : DirichletCharacter.LFunction χ s = 0 :=
        hs0.resolve_left (Kchi_ne_zero_of_re_pos χ hpos)
      have hlt1 : s.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp hge1) hLz
      exact ⟨hLine s hpos hlt1 hLz, hLz⟩
    · exfalso
      have h1s_ge1 : 1 ≤ (1 - s).re := by simp; linarith
      have h1s_pos : 0 < (1 - s).re := by linarith
      have hLinv_ne0 : DirichletCharacter.LFunction χ⁻¹ (1 - s) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv) h1s_ge1
      have hstar_inv_ne0 : starL χ⁻¹ (1 - s) ≠ 0 := by
        rw [starL_eq_Kchi_mul_LFunction χ⁻¹ hl1 h1s_pos]
        exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ⁻¹ h1s_pos) hLinv_ne0
      have hfe := starL_one_sub χ hprim (1 - s)
      rw [show 1 - (1 - s) = s by ring, hs0] at hfe
      exact (mul_ne_zero (rootNumber_ne_zero_of_primitive χ hprim hχ) hstar_inv_ne0) hfe.symm
  · rintro ⟨hhalf, hLz⟩
    rw [starL_eq_Kchi_mul_LFunction χ hl1 (by linarith), hLz, mul_zero]

private lemma starL_strip_iff {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (s : ℂ) :
    (0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0) ↔ starL χ s = 0 := by
  rw [starL_eq_zero_iff_crit χ hprim hχ hLine s]
  constructor
  · rintro ⟨h0, h1, hLz⟩; exact ⟨hLine s h0 h1 hLz, hLz⟩
  · rintro ⟨hhalf, hLz⟩; exact ⟨by linarith, by linarith, hLz⟩

private lemma analyticOrderNatAt_starL_eq {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderNatAt (starL χ) s = analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : starL χ =ᶠ[𝓝 s] Kchi χ * DirichletCharacter.LFunction χ := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    exact starL_eq_Kchi_mul_LFunction χ hl1 hw
  have haK : AnalyticAt ℂ (Kchi χ) s :=
    (differentiableOn_Kchi_rightHalf χ).analyticOnNhd hopen s hs
  have haL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul haK haL,
    haK.analyticOrderAt_eq_zero.mpr (Kchi_ne_zero_of_re_pos χ hs), zero_add]

private lemma archChi_eq_digamma {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 0 < s.re) :
    (χ.Even → archChi χ s = (Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * Complex.digamma (s / 2)) ∧
    (χ.Odd → archChi χ s = (Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2)) := by
  constructor
  · intro heven
    unfold archChi
    rw [show DirichletCharacter.gammaFactor χ = Gammaℝ from funext heven.gammaFactor_def,
      logDeriv_Gammaℝ_eq hs]
    ring
  · intro hodd
    unfold archChi
    have hfun : DirichletCharacter.gammaFactor χ = fun z => Gammaℝ (z + 1) :=
      funext hodd.gammaFactor_def
    have hd : deriv (DirichletCharacter.gammaFactor χ) s = deriv Gammaℝ (s + 1) := by
      rw [hfun, deriv_comp_add_const]
    rw [hd, hodd.gammaFactor_def, logDeriv_Gammaℝ_eq (by simp; linarith)]
    ring

private lemma archChi_diff {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (archChi χ) s := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ) s :=
    (differentiableOn_gammaFactor_rightHalf χ).analyticOnNhd hopen s hs
  unfold archChi
  exact (differentiableAt_const _).fun_add
    (ha.deriv.differentiableAt.fun_div ha.differentiableAt (gammaFactor_ne_zero_of_re_pos χ hs))

private lemma norm_archChi_le {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {x y : ℝ} (hx : 1 / 2 ≤ x) :
    ‖archChi χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (l : ℝ) / 2 + Real.log (2 + x + |y|) / 2 + 6 := by
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs : 0 < s.re := by simp [s]; linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hbound_z : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 + ‖z‖ ≤ 2 + x + |y| →
      ‖(Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 +
          (1 / 2 : ℂ) * Complex.digamma z‖ ≤
        Real.log (l : ℝ) / 2 + Real.log (2 + x + |y|) / 2 + 6 := by
    intro z hz hzn
    have hD := digamma_log_bound hz
    have hdig : ‖Complex.digamma z‖ ≤ Real.log (1 + ‖z‖) + 10 := by
      have h := (norm_sub_norm_le (Complex.digamma z) (Real.log (1 + ‖z‖) : ℂ)).trans hD
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg z]))] at h
      linarith
    have hlog : Real.log (1 + ‖z‖) ≤ Real.log (2 + x + |y|) :=
      Real.log_le_log (by positivity) hzn
    have htri1 := norm_add_le ((Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2)
      ((1 / 2 : ℂ) * Complex.digamma z)
    have htri2 := norm_sub_le ((Real.log (l : ℝ) : ℂ) / 2) ((Real.log Real.pi : ℂ) / 2)
    have hn1 : ‖(Real.log (l : ℝ) : ℂ) / 2‖ = Real.log (l : ℝ) / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogl_nn, Complex.norm_ofNat]
    have hn2 : ‖(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogpi_nn, Complex.norm_ofNat]
    have hn3 : ‖(1 / 2 : ℂ) * Complex.digamma z‖ = ‖Complex.digamma z‖ / 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
    linarith [log_pi_le_7_5]
  have hs_norm : ‖s‖ ≤ x + |y| := by
    have h := norm_add_le (x : ℂ) ((y : ℂ) * I)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x),
      norm_mul, norm_I, mul_one] at h
    exact h
  rcases χ.even_or_odd with heven | hodd
  · rw [(archChi_eq_digamma χ hs).1 heven]
    refine hbound_z (s / 2) (by simp [s, div_ofNat_re]; linarith) ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith [abs_nonneg y]
  · rw [(archChi_eq_digamma χ hs).2 hodd]
    refine hbound_z ((s + 1) / 2) (by simp [s, div_ofNat_re]; linarith) ?_
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le s (1 : ℂ)
    rw [norm_one] at h1
    linarith [abs_nonneg y]

private lemma tsum_vonMangoldt_div_three_halves_le :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 := by
  have hsum_L := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
  have hterm_eq : (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (3 / 2 : ℂ) n‖) =
      fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      norm_num
  have hsum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    hterm_eq ▸ hsum_L
  let Λ := ArithmeticFunction.vonMangoldt
  change (∑' n : ℕ, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4
  let g : ℝ → ℝ := fun t => Real.log t * t ^ (-(3 / 2 : ℝ))
  let G : ℝ → ℝ := fun t => -(2 * Real.log t + 4) * t ^ (-(1 / 2 : ℝ))
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (g t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun u => -(2 * Real.log u + 4)) (-(2 * t⁻¹)) t :=
      (((Real.hasDerivAt_log ht.ne').const_mul 2).add_const 4).neg
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')
    refine (hd1.mul hd2).congr_deriv ?_
    have hr1 : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; norm_num
    have hr2 : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    dsimp [g]; rw [hr2]
    calc -(2 * t⁻¹) * t ^ (-(1 / 2 : ℝ)) + -(2 * Real.log t + 4) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        = -2 * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) + (Real.log t + 2) * t ^ (-(3 / 2 : ℝ)) := by ring
      _ = -2 * t ^ (-(3 / 2 : ℝ)) + (Real.log t + 2) * t ^ (-(3 / 2 : ℝ)) := by rw [hr1]
      _ = Real.log t * t ^ (-(3 / 2 : ℝ)) := by ring
  have hg_anti : AntitoneOn g (Set.Ici 4) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u : ℝ => u⁻¹ * u ^ (-(3 / 2 : ℝ)) + Real.log u * (-(3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ) - 1)))
      (convex_Ici 4)
      (ContinuousOn.mul (Real.continuousOn_log.mono fun u hu => (by linarith [Set.mem_Ici.mp hu] : (0 : ℝ) < u).ne')
        (continuousOn_id.rpow_const fun u hu => Or.inl (by linarith [Set.mem_Ici.mp hu] : (0 : ℝ) < u).ne'))
      (fun u hu => by
        have hu0 : 0 < u := by rw [interior_Ici] at hu; exact lt_trans (by norm_num) (Set.mem_Ioi.mp hu)
        exact ((Real.hasDerivAt_log hu0.ne').mul
          (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu0.ne'))).hasDerivWithinAt)
      (fun u hu => by
        have hu4 : 4 < u := by rw [interior_Ici] at hu; exact hu
        have hu0 : 0 < u := by linarith
        have hl4 : 1 ≤ Real.log u := by
          have he : Real.exp 1 ≤ u := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
          simpa using Real.log_le_log (Real.exp_pos 1) he
        have hr1 : u⁻¹ * u ^ (-(3 / 2 : ℝ)) = u ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; congr 1; norm_num
        have hr2 : u ^ (-(3 / 2 : ℝ) - 1) = u ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
        rw [hr1, hr2]; nlinarith [Real.rpow_pos_of_pos hu0 (-(5 / 2 : ℝ))])
  have hc_g_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    exact (ContinuousOn.mul
      (Real.continuousOn_log.mono fun u hu => by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne')
      (continuousOn_id.rpow_const fun u hu => Or.inl (by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne'))).intervalIntegrable
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog3_le : Real.log 3 ≤ 11 / 10 := by
    have h : Real.exp (11 / 10 : ℝ) ≥ 3 := by
      have h1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10 : (3 : ℝ) ^ (10 : ℕ) ≤ Real.exp 11 := by
        rw [show Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) by rw [← Real.exp_nat_mul]; simp]
        exact (by norm_num : (3 : ℝ) ^ (10 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (11 : ℕ)).trans
          (pow_le_pow_left₀ (by norm_num) h1 11)
      have hl := Real.log_le_log (by positivity) h10
      rw [Real.log_pow, Real.log_exp] at hl
      have := Real.exp_le_exp.mpr (show Real.log 3 ≤ 11 / 10 by norm_num at hl; linarith)
      rwa [Real.exp_log (by norm_num)] at this
    have hl := Real.log_le_log (by norm_num) h
    rwa [Real.log_exp] at hl
  have hlog4_le : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
  have hhead : ∑ n ∈ Finset.range 5, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h4 : Λ 4 = Real.log 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
    rw [ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, h4]
    have hr2 : (14 / 10 : ℝ) * 2 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : ((14 / 10 : ℝ) * 2) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
        norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
    have hr3 : (51 / 10 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (51 / 10 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
    have hr4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul zero_le_two]; norm_num
    have ht2 : Real.log 2 / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (7 / 10) / (14 / 5) :=
      div_le_div₀ (by norm_num) hlog2_le (by norm_num) (by linarith)
    have ht3 : Real.log 3 / (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (11 / 10) / (51 / 10) :=
      div_le_div₀ (by norm_num) hlog3_le (by norm_num) hr3
    have ht4 : Real.log 2 / (4 : ℝ) ^ (3 / 2 : ℝ) ≤ (7 / 10) / 8 := by
      rw [hr4]; linarith
    norm_num at ht2 ht3 ht4 ⊢; linarith
  have hrange_le : ∀ N : ℕ, 5 ≤ N → ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    intro N hN
    have hsplit : Finset.range N = Finset.range 5 ∪ Finset.Ico 5 N := by
      ext n; simp; lia
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; lia)]
    have hstep : ∀ n ∈ Finset.Ico 5 N,
        Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
      intro n hn
      have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hle1 : Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ g (n : ℝ) := by
        dsimp [g]
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
          (Real.rpow_nonneg hn_pos.le _)
      have hle2 : g (n : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
        have hab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by lia : 1 ≤ n)]; simp
        have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hc_g_int _ _ (by exact_mod_cast (show 0 < n - 1 by lia)) hab) fun t ht =>
          hg_anti (Set.mem_Ici.mpr (le_trans (by exact_mod_cast (show 4 ≤ n - 1 by lia)) ht.1))
            (Set.mem_Ici.mpr (by exact_mod_cast (show 4 ≤ n by lia))) ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hm
        exact hm
      exact hle1.trans hle2
    have hsum_int : ∀ m : ℕ, 5 ≤ m →
        ∑ n ∈ Finset.Ico 5 m, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t =
          ∫ t in (4 : ℝ)..((m - 1 : ℕ) : ℝ), g t := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        have h1 : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k - 1 by lia)
        have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hi1 := hc_g_int 4 ((k - 1 : ℕ) : ℝ) (by norm_num) h1
        have hi2 := hc_g_int ((k - 1 : ℕ) : ℝ) (k : ℝ) (by linarith) h2
        have hks : k + 1 - 1 = k := by lia
        rw [show ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) by rw [hks]]
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsum_int' := hsum_int N hN
    have hftc : ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t = G ((N - 1 : ℕ) : ℝ) - G 4 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ N - 1 by lia))] at ht
          exact hG_deriv t (lt_of_lt_of_le (by norm_num) ht.1))
        (hc_g_int _ _ (by norm_num) (by exact_mod_cast (show 4 ≤ N - 1 by lia)))
    have hGN_neg : G ((N - 1 : ℕ) : ℝ) ≤ 0 := by
      dsimp [G]
      have hge4 : (4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ N - 1 by lia)
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)),
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)) (-(1 / 2 : ℝ))]
    have hG4 : -G 4 ≤ 17 / 5 := by
      dsimp [G]
      have hr4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul zero_le_two]; norm_num
      rw [hr4]; linarith [hlog4_le]
    have hIco := (Finset.sum_le_sum hstep).trans_eq (hsum_int'.trans hftc)
    linarith
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 5))
    fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)).trans
    (hrange_le (max N 5) (le_max_right N 5))

private lemma norm_logDeriv_LFunction_of_three_halves_le {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 4 := by
  have hre : 1 < s.re := by linarith
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hre,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre] at hL
  have heq : deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      -LSeries ((fun n : ℕ => χ (n : ZMod l)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
    rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre).norm
  have hsum_v := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
  have hsum_rhs : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    refine hsum_v.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
  have hle_t : ∀ n : ℕ,
      ‖LSeries.term ((fun k : ℕ => χ (k : ZMod l)) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖ ≤
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      refine div_le_div₀ (by positivity)
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
        (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((Summable.tsum_le_tsum hle_t hsum hsum_rhs).trans tsum_vonMangoldt_div_three_halves_le)

private theorem exists_good_shift_height_starL_wide {l : ℕ} [NeZero l]
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {σ : ℝ} (_hσ : 2 ≤ σ) {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), 1 - σ ≤ x → x ≤ σ → (y = T' ∨ y = -T') →
        starL χ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖Pstar χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3000 * (Real.log (l : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 +
              Real.log (l : ℝ) / 2 + Real.log (2 + σ + ((M : ℝ) + 1)) / 2 + 10 := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  obtain ⟨T', hT1, hT2, hgood⟩ := exists_good_shift_height_LFunction χ hχ hLine
    (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by lia : 2 ≤ M))
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hright : ∀ (x y : ℝ), 1 / 2 ≤ x → x ≤ σ → (y = T' ∨ y = -T') →
      starL χ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
        ‖Pstar χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
          3000 * (Real.log (l : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 +
            Real.log (l : ℝ) / 2 + Real.log (2 + σ + ((M : ℝ) + 1)) / 2 + 10 := by
    intro x y hx1 hx2 hy
    set s : ℂ := (x : ℂ) + (y : ℂ) * I
    have hy_abs : |y| = T' := by
      rcases hy with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
    have hs_pos : 0 < s.re := by simp [s]; linarith
    have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := by
      rcases le_or_gt x (3 / 2 : ℝ) with hx32 | hx32
      · exact (hgood x y (by linarith) hx32 hy).1
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [s]; linarith)
    have hstar_ne : starL χ s ≠ 0 := by
      rw [starL_eq_Kchi_mul_LFunction χ hl1 hs_pos]
      exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ hs_pos) hL_ne
    refine ⟨hstar_ne, ?_⟩
    rw [Pstar_eq_right χ hχ hs_pos hL_ne]
    have hL_bd : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        3000 * (Real.log (l : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 + 4 := by
      rcases le_or_gt x (3 / 2 : ℝ) with hx32 | hx32
      · linarith [(hgood x y (by linarith) hx32 hy).2]
      · have h4 := norm_logDeriv_LFunction_of_three_halves_le χ (s := s) (by simp [s]; linarith)
        have hsq : 0 ≤ 3000 * (Real.log (l : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by positivity
        linarith
    have harch_bd : ‖archChi χ s‖ ≤ Real.log (l : ℝ) / 2 + Real.log (2 + σ + ((M : ℝ) + 1)) / 2 + 6 := by
      have h1 := norm_archChi_le χ (x := x) (y := y) hx1
      have h2 : Real.log (2 + x + |y|) ≤ Real.log (2 + σ + ((M : ℝ) + 1)) :=
        Real.log_le_log (by positivity) (by rw [hy_abs]; linarith)
      linarith
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) (archChi χ s)
    linarith
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) x with hx_ge | hx_lt
  · exact hright x y hx_ge hx2 hy
  · have h1x_ge : 1 / 2 ≤ 1 - x := by linarith
    have h1x_le : 1 - x ≤ σ := by linarith
    obtain ⟨hne1, hbd1⟩ := hright (1 - x) y h1x_ge h1x_le hy
    have heq_pt : (x : ℂ) + (y : ℂ) * I =
        1 - starRingEnd ℂ (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [heq_pt]
    refine ⟨?_, ?_⟩
    · rw [starL_one_sub_conj χ hprim hχ]
      exact mul_ne_zero (rootNumber_ne_zero_of_primitive χ hprim hχ)
        (fun h => hne1 (by have := congrArg (starRingEnd ℂ) h; simpa using this))
    · rw [Pstar_one_sub_conj χ hprim hχ, norm_neg, Complex.norm_conj]
      exact hbd1

end CompletedL

/-! ### Section 7: Horizontal Poisson Sum and Vertical Log-Magnitude Identity (All Real t) -/

section HorizontalPoisson

private abbrev Zeros {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) :=
  {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0}

private noncomputable def mult {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (ρ : Zeros χ) : ℝ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.1

private noncomputable def line (u t : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (t : ℂ) * I
private noncomputable def V (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private noncomputable def slabZeros {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hχ : χ ≠ 1) (Y : ℝ) : Finset ℂ := by
  classical
  have hd : AnalyticOnNhd ℂ (starL χ) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr (differentiable_starL χ hχ)
  have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hne2 : starL χ 2 ≠ 0 := by
    rw [starL_eq_Kchi_mul_LFunction χ hl1 (by norm_num)]
    exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ (by norm_num)) hL2
  exact ((isCompact_Icc.reProdIm isCompact_Icc).finite_sdiff_of_mem_codiscreteWithin
    (K := Icc (0 : ℝ) 1 ×ℂ Icc (-Y) Y)
    (codiscreteWithin_mono (subset_univ _) (hd.preimage_zero_mem_codiscrete hne2))).toFinset

private lemma mem_slabZeros {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hχ : χ ≠ 1) (p : ℂ) (Y : ℝ) :
    p ∈ slabZeros χ hχ Y ↔ (p ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-Y) Y ∧ starL χ p = 0) := by
  classical
  simp [slabZeros]

private noncomputable def zeroCut {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hχ : χ ≠ 1) (Y : ℝ) : Finset (Zeros χ) :=
  (slabZeros χ hχ Y).preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_zeroCut {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (Y : ℝ) (r : Zeros χ) :
    r ∈ zeroCut χ hχ Y ↔ |r.1.im| ≤ Y := by
  simp only [zeroCut, Finset.mem_preimage, mem_slabZeros]
  have h1 := r.2.1
  have h2 := r.2.2.1
  have h3 := (starL_strip_iff χ hprim hχ hLine r.1).mp r.2
  change ((_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)) ∧ _ ↔ _
  rw [abs_le]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨⟨by linarith, by linarith⟩, h⟩, h3⟩⟩

private lemma countable_zeros {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    Countable (Zeros χ) := by
  let f : Zeros χ → Σ n : ℕ, {r : Zeros χ // r ∈ zeroCut χ hχ (n : ℝ)} :=
    fun r => ⟨⌈|r.1.im|⌉₊, ⟨r, (mem_zeroCut χ hprim hχ hLine _ r).mpr (Nat.le_ceil _)⟩⟩
  refine Function.Injective.countable (f := f) fun r₁ r₂ h => ?_
  have h1 := congrArg (fun p => p.2.1) h
  simpa [f] using h1

private lemma cut_tendsto {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop) :
    Tendsto (fun n => zeroCut χ hχ (Y n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro S
  exact S.eventually_all.mpr fun r _ =>
    (hY.eventually_ge_atTop |r.1.im|).mono fun n hn => (mem_zeroCut χ hprim hχ hLine (Y n) r).mpr hn

private noncomputable def pKern (u t : ℝ) (w : ℂ) : ℂ :=
  ((2 * u : ℝ) : ℂ) / ((line u t - w) * (w - (1 - starRingEnd ℂ (line u t))))

private noncomputable def pIntg {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (u t : ℝ) (w : ℂ) : ℂ :=
  Pstar χ w * pKern u t w

private lemma line_refl (u t : ℝ) :
    1 - starRingEnd ℂ (line u t) = ((1 / 2 - u : ℝ) : ℂ) + (t : ℂ) * I := by
  unfold line
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma V_one_sub_conj (x y : ℝ) :
    1 - starRingEnd ℂ (V x y) = V (1 - x) y := by
  unfold V
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma pKern_one_sub_conj (u t : ℝ) (w : ℂ) :
    pKern u t (1 - starRingEnd ℂ w) = starRingEnd ℂ (pKern u t w) := by
  set s := line u t
  set s' := 1 - starRingEnd ℂ s
  have h1 : s - (1 - starRingEnd ℂ w) = starRingEnd ℂ (w - s') := by
    simp only [s', map_sub, map_one, starRingEnd_self_apply]; ring
  have h2 : (1 - starRingEnd ℂ w) - s' = starRingEnd ℂ (s - w) := by
    simp only [s', map_sub]; ring
  unfold pKern
  change ((2 * u : ℝ) : ℂ) / ((s - (1 - starRingEnd ℂ w)) * ((1 - starRingEnd ℂ w) - s')) =
    starRingEnd ℂ (((2 * u : ℝ) : ℂ) / ((s - w) * (w - s')))
  rw [h1, h2, map_div₀, map_mul, Complex.conj_ofReal]
  ring

private lemma pIntg_one_sub_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (u t : ℝ) (w : ℂ) :
    pIntg χ u t (1 - starRingEnd ℂ w) = -starRingEnd ℂ (pIntg χ u t w) := by
  unfold pIntg
  rw [Pstar_one_sub_conj χ hprim hχ, pKern_one_sub_conj, map_mul, neg_mul]

private lemma pKern_on_crit (u t : ℝ) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    pKern u t ρ = (((2 * u) / (u ^ 2 + (t - ρ.im) ^ 2) : ℝ) : ℂ) := by
  unfold pKern
  rw [line_refl, Complex.ofReal_div]
  congr 1
  set y : ℝ := ρ.im
  have hρ : ρ = (1 / 2 : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp [hre, y]
  rw [hρ]
  unfold line
  push_cast
  linear_combination -((t : ℂ) - (y : ℂ)) ^ 2 * Complex.I_sq

private lemma poisson_rect_residues {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {u t σ Y : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (hσ : 5 ≤ σ) (hYt : |t| < Y)
    (hfree : ∀ p : ℂ, 1 - σ ≤ p.re → p.re ≤ σ → (p.im = Y ∨ p.im = -Y) → starL χ p ≠ 0) :
    rectBdInt (1 - σ) σ (-Y) Y (pIntg χ u t) =
      2 * Real.pi * I *
        (((∑ r ∈ zeroCut χ hχ Y, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) -
          2 * (Pstar χ (line u t)).re : ℝ) : ℂ) := by
  classical
  set s : ℂ := line u t
  set s' : ℂ := 1 - starRingEnd ℂ s
  have hs_re : s.re = 1 / 2 + u := by simp [s, line]
  have hs_im : s.im = t := by simp [s, line]
  have hs'_re : s'.re = 1 / 2 - u := by simp [s', s, line_refl]
  have hs'_im : s'.im = t := by simp [s', s, line_refl]
  have hss' : s - s' = ((2 * u : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hs_re, hs'_re]; ring
    · simp [hs_im, hs'_im]
  have hss'_ne : s ≠ s' := by
    intro h; have hre := congrArg Complex.re h; rw [hs_re, hs'_re] at hre; linarith
  have hs_star : starL χ s ≠ 0 := fun h0 => by
    have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine s).mp h0).1
    linarith
  have hs'_star : starL χ s' ≠ 0 := fun h0 => by
    have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine s').mp h0).1
    linarith
  have hs_notZ : s ∉ slabZeros χ hχ Y := fun hm => hs_star ((mem_slabZeros χ hχ s Y).mp hm).2
  have hs'_notZ : s' ∉ slabZeros χ hχ Y := fun hm => hs'_star ((mem_slabZeros χ hχ s' Y).mp hm).2
  let S : Finset ℂ := insert s (insert s' (slabZeros χ hχ Y))
  let res : ℂ → ℂ := fun p =>
    if p = s then -Pstar χ s
    else if p = s' then Pstar χ s'
    else (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * pKern u t p
  have hd_star := differentiable_starL χ hχ
  have han_star : AnalyticOnNhd ℂ (starL χ) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hd_star
  have hY_pos : 0 < Y := lt_of_le_of_lt (abs_nonneg t) hYt
  have hres := residue_rectangle_simple_poles (pIntg χ u t) (1 - σ) σ (-Y) Y S res
    (by linarith) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · rw [hs_re, hs_im]; rcases abs_lt.mp hYt with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith, h1, h2⟩
      · rcases Finset.mem_insert.mp hp1 with rfl | hpZ
        · rw [hs'_re, hs'_im]; rcases abs_lt.mp hYt with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith, h1, h2⟩
        · obtain ⟨hmem, hz⟩ := (mem_slabZeros χ hχ p Y).mp hpZ
          have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine p).mp hz).1
          have hlo := hmem.2.1
          have hhi := hmem.2.2
          exact ⟨by linarith, by linarith,
            lt_of_le_of_ne hlo (fun e => hfree p (by linarith) (by linarith) (.inr e.symm) hz),
            lt_of_le_of_ne hhi (fun e => hfree p (by linarith) (by linarith) (.inl e) hz)⟩)
    (fun w hw => by
      have hw_s : w ≠ s := fun e => hw.2 (by rw [e]; exact Finset.mem_insert_self _ _)
      have hw_s' : w ≠ s' := fun e =>
        hw.2 (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hw_star : starL χ w ≠ 0 := by
        intro h0
        have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine w).mp h0).1
        exact hw.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((mem_slabZeros χ hχ w Y).mpr ⟨⟨⟨by linarith, by linarith⟩, hw.1.2⟩, h0⟩)))
      have hdP : DifferentiableAt ℂ (Pstar χ) w :=
        (hd_star.deriv w).div (hd_star w) hw_star
      have hdK : DifferentiableAt ℂ (pKern u t) w := by
        unfold pKern
        refine (differentiableAt_const _).fun_div ?_ ?_
        · exact ((differentiableAt_const _).fun_sub differentiableAt_id).fun_mul
            (differentiableAt_id.fun_sub (differentiableAt_const _))
        · exact mul_ne_zero (sub_ne_zero.mpr hw_s.symm) (sub_ne_zero.mpr hw_s')
      exact (hdP.fun_mul hdK).differentiableWithinAt)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · let H : ℂ → ℂ := fun w => -(Pstar χ w * ((2 * u : ℝ) : ℂ) / (w - s'))
        have haP : AnalyticAt ℂ (Pstar χ) s :=
          (han_star s (mem_univ s)).deriv.div (han_star s (mem_univ s)) hs_star
        have haH : AnalyticAt ℂ H s :=
          ((haP.mul analyticAt_const).div (analyticAt_id.sub analyticAt_const)
            (sub_ne_zero.mpr hss'_ne)).neg
        have hHs : H s = -Pstar χ s := by
          dsimp [H]; rw [hss', mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        refine ⟨dslope H s, haH.dslope s, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds hss'_ne)] with w hws hws'
        have hws_ne : w ≠ s := hws
        have hws'_ne : w ≠ s' := hws'
        have hw1 : w - s ≠ 0 := sub_ne_zero.mpr hws_ne
        have hw2 : w - s' ≠ 0 := sub_ne_zero.mpr hws'_ne
        have hw3 : s - w ≠ 0 := sub_ne_zero.mpr hws_ne.symm
        rw [dslope_of_ne _ hws_ne, slope_def_field]
        simp only [res, ↓reduceIte, ← hHs, pIntg, pKern]
        change Pstar χ w * (((2 * u : ℝ) : ℂ) / ((s - w) * (w - s'))) =
          H s / (w - s) + (H w - H s) / (w - s)
        dsimp only [H]
        field_simp [hw1, hw2, hw3]
        ring
      · rcases Finset.mem_insert.mp hp1 with rfl | hpZ
        · let H' : ℂ → ℂ := fun w => Pstar χ w * ((2 * u : ℝ) : ℂ) / (s - w)
          have haP : AnalyticAt ℂ (Pstar χ) s' :=
            (han_star s' (mem_univ s')).deriv.div (han_star s' (mem_univ s')) hs'_star
          have haH' : AnalyticAt ℂ H' s' :=
            (haP.mul analyticAt_const).div (analyticAt_const.sub analyticAt_id)
              (sub_ne_zero.mpr hss'_ne)
          have hHs' : H' s' = Pstar χ s' := by
            dsimp [H']; rw [hss', mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
          refine ⟨dslope H' s', haH'.dslope s', ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds hss'_ne.symm)] with w hws' hws
          have hws'_ne : w ≠ s' := hws'
          have hws_ne : w ≠ s := hws
          have hw1 : w - s' ≠ 0 := sub_ne_zero.mpr hws'_ne
          have hw2 : s - w ≠ 0 := sub_ne_zero.mpr hws_ne.symm
          rw [dslope_of_ne _ hws'_ne, slope_def_field]
          simp only [res, hss'_ne.symm, ↓reduceIte, ← hHs', pIntg, pKern]
          change Pstar χ w * (((2 * u : ℝ) : ℂ) / ((s - w) * (w - s'))) =
            H' s' / (w - s') + (H' w - H' s') / (w - s')
          dsimp only [H']
          field_simp [hw1, hw2]
          ring
        · have hp_zero : starL χ p = 0 := ((mem_slabZeros χ hχ p Y).mp hpZ).2
          have hp_half : p.re = 1 / 2 := ((starL_eq_zero_iff_crit χ hprim hχ hLine p).mp hp_zero).1
          have hp_ne_s : p ≠ s := fun e => by rw [e, hs_re] at hp_half; linarith
          have hp_ne_s' : p ≠ s' := fun e => by rw [e, hs'_re] at hp_half; linarith
          have hnot0 : ¬ ∀ᶠ w in 𝓝 p, starL χ w = 0 := by
            intro hev
            have h0 := han_star.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              isPreconnected_univ (mem_univ p) hev (mem_univ s)
            exact hs_star h0
          obtain ⟨g, hg, he⟩ := logDeriv_eq_order_div_add_analytic (starL χ) p (han_star p (mem_univ p)) hnot0
          rw [analyticOrderNatAt_starL_eq χ hχ (by linarith : 0 < p.re)] at he
          have haK : AnalyticAt ℂ (pKern u t) p := by
            have hopen : IsOpen {w : ℂ | w ≠ s ∧ w ≠ s'} := isOpen_ne.inter isOpen_ne
            have hdiff : DifferentiableOn ℂ (pKern u t) {w : ℂ | w ≠ s ∧ w ≠ s'} := by
              intro w hw
              have hnum : DifferentiableAt ℂ (fun _ : ℂ => ((2 * u : ℝ) : ℂ)) w := differentiableAt_const _
              have hden : DifferentiableAt ℂ (fun z : ℂ => (s - z) * (z - s')) w :=
                ((differentiableAt_const s).sub differentiableAt_id).mul
                  (differentiableAt_id.sub (differentiableAt_const s'))
              have hne : (s - w) * (w - s') ≠ 0 :=
                mul_ne_zero (sub_ne_zero.mpr hw.1.symm) (sub_ne_zero.mpr hw.2)
              exact (hnum.div hden hne).differentiableWithinAt
            exact hdiff.analyticAt (hopen.mem_nhds ⟨hp_ne_s, hp_ne_s'⟩)
          obtain ⟨G, hG, hmul⟩ := pos_mul_eq_residue_div_add_analytic hg haK (he.mono fun _ hw => hw.2)
          refine ⟨G, hG, hmul.mono fun w hw => ?_⟩
          simp only [res, hp_ne_s, hp_ne_s', ↓reduceIte]
          exact hw)
  rw [hres]
  congr 1
  have hsumS : ∑ p ∈ S, res p = -Pstar χ s + Pstar χ s' +
      ∑ p ∈ slabZeros χ hχ Y, (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * pKern u t p := by
    dsimp only [S]
    rw [Finset.sum_insert (fun hm => by
        rcases Finset.mem_insert.mp hm with h | h
        · exact hss'_ne h
        · exact hs_notZ h),
      Finset.sum_insert hs'_notZ]
    have h1 : res s = -Pstar χ s := by simp [res]
    have h2 : res s' = Pstar χ s' := by simp [res, hss'_ne.symm]
    have h3 : ∑ p ∈ slabZeros χ hχ Y, res p =
        ∑ p ∈ slabZeros χ hχ Y, (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * pKern u t p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_ne_s : p ≠ s := fun e => hs_notZ (e ▸ hp)
      have hp_ne_s' : p ≠ s' := fun e => hs'_notZ (e ▸ hp)
      simp [res, hp_ne_s, hp_ne_s']
    rw [h1, h2, h3]; ring
  rw [hsumS]
  have hpair : -Pstar χ s + Pstar χ s' = -((2 * (Pstar χ s).re : ℝ) : ℂ) := by
    have hP' : Pstar χ s' = -starRingEnd ℂ (Pstar χ s) := Pstar_one_sub_conj χ hprim hχ
    rw [hP']
    have hadd := Complex.add_conj (Pstar χ s)
    push_cast at hadd ⊢
    linear_combination -hadd
  have hzeros : ∑ p ∈ slabZeros χ hχ Y,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * pKern u t p =
      ((∑ r ∈ zeroCut χ hχ Y, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_bij'
      (fun p hp => (⟨p, (starL_strip_iff χ hprim hχ hLine p).mpr ((mem_slabZeros χ hχ p Y).mp hp).2⟩ : Zeros χ))
      (fun r _ => r.val) (fun p hp => Finset.mem_preimage.mpr hp)
      (fun _ hr => Finset.mem_preimage.mp hr) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro p hp
    have hp_half : p.re = 1 / 2 :=
      ((starL_eq_zero_iff_crit χ hprim hχ hLine p).mp ((mem_slabZeros χ hχ p Y).mp hp).2).1
    rw [pKern_on_crit u t hp_half]
    simp [mult]
  rw [hpair, hzeros]
  push_cast; ring

private lemma pIntg_right_bound {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1)
    {u t σ : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (hσ : 5 ≤ σ) (y : ℝ) :
    ‖pIntg χ u t (V σ y)‖ ≤
      (4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
        (σ / 2) ^ (1 / 2 : ℝ)) * (1 + |y - t|) ^ (-(5 / 4 : ℝ)) := by
  set w : ℂ := V σ y
  set v : ℝ := y - t
  have hw_re : w.re = σ := by simp [w, V]
  have hw_im : w.im = y := by simp [w, V]
  have hσ2 : 1 ≤ σ / 2 := by linarith
  have hσ2_pos : 0 < σ / 2 := by linarith
  have hden_lb : (σ / 2) ^ 2 + v ^ 2 ≤ ‖line u t - w‖ * ‖w - (1 - starRingEnd ℂ (line u t))‖ := by
    have h1 : (σ / 2) ^ 2 + v ^ 2 ≤ ‖line u t - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, line, hw_re, hw_im, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero, add_im, mul_I_im, zero_add]
      have hre : σ / 2 ≤ σ - (1 / 2 + u) := by linarith
      have hsq : (σ / 2) ^ 2 ≤ (1 / 2 + u - σ) ^ 2 := by nlinarith
      have him : (t - y) ^ 2 = v ^ 2 := by dsimp [v]; ring
      linarith
    have h2 : (σ / 2) ^ 2 + v ^ 2 ≤ ‖w - (1 - starRingEnd ℂ (line u t))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, line_refl]
      simp only [sub_re, sub_im, hw_re, hw_im, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero, add_im, mul_I_im, zero_add]
      have hre : σ / 2 ≤ σ - (1 / 2 - u) := by linarith
      have hsq : (σ / 2) ^ 2 ≤ (σ - (1 / 2 - u)) ^ 2 := by nlinarith
      linarith
    have hprod_sq : ((σ / 2) ^ 2 + v ^ 2) ^ 2 ≤
        (‖line u t - w‖ * ‖w - (1 - starRingEnd ℂ (line u t))‖) ^ 2 := by
      rw [mul_pow, sq]
      exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
    exact (sq_le_sq₀ (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hprod_sq
  have hden_split : (1 / 2 : ℝ) * (σ / 2) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) ≤
      (σ / 2) ^ 2 + v ^ 2 := by
    have hbase : 0 < (σ / 2) ^ 2 + v ^ 2 := by positivity
    have ha : (σ / 2) ^ (1 / 2 : ℝ) ≤ ((σ / 2) ^ 2 + v ^ 2) ^ (1 / 4 : ℝ) := by
      have hsq : (σ / 2) ^ (1 / 2 : ℝ) = ((σ / 2) ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (σ / 2) 2, ← Real.rpow_mul hσ2_pos.le]; norm_num
      rw [hsq]
      exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg v]) (by norm_num)
    have hb : (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) ≤ ((σ / 2) ^ 2 + v ^ 2) ^ (3 / 4 : ℝ) := by
      have hv_sq : (1 + |v|) ^ 2 / 2 ≤ (σ / 2) ^ 2 + v ^ 2 := by
        nlinarith [sq_abs v, sq_nonneg (|v| - 1), hσ2]
      have h1 : ((1 + |v|) ^ 2 / 2) ^ (3 / 4 : ℝ) ≤ ((σ / 2) ^ 2 + v ^ 2) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hv_sq (by norm_num)
      have h2 : ((1 + |v|) ^ 2 / 2) ^ (3 / 4 : ℝ) =
          (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (1 + |v|) 2, ← Real.rpow_mul (by positivity),
          one_div, mul_comm]
        norm_num
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans h1
    have hmul := mul_le_mul ha hb (by positivity) (by positivity)
    rw [← Real.rpow_add hbase] at hmul
    norm_num at hmul
    linarith
  have hK_bd : ‖pKern u t w‖ ≤ (4 * u / (σ / 2) ^ (1 / 2 : ℝ)) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    unfold pKern
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * u)]
    have hpos : 0 < (1 / 2 : ℝ) * (σ / 2) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hpos (hden_split.trans hden_lb)).trans_eq ?_
    rw [Real.rpow_neg (by positivity)]
    field_simp [(show (0 : ℝ) < (σ / 2) ^ (1 / 2 : ℝ) by positivity).ne',
      (show (0 : ℝ) < (1 + |v|) ^ (3 / 2 : ℝ) by positivity).ne']
    ring
  have hP_bd : ‖Pstar χ w‖ ≤
      (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) *
        (1 + |v|) ^ (1 / 4 : ℝ) := by
    have hL_ne : DirichletCharacter.LFunction χ w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith)
    rw [Pstar_eq_right χ hχ (by linarith) hL_ne]
    have hL4 := norm_logDeriv_LFunction_of_three_halves_le χ (s := w) (by linarith)
    have hA : ‖archChi χ w‖ ≤ Real.log (l : ℝ) / 2 + Real.log (2 + σ + |y|) / 2 + 6 :=
      norm_archChi_le χ (x := σ) (y := y) (by linarith)
    have hlog_prod : Real.log (2 + σ + |y|) ≤
        Real.log (2 + σ) + Real.log (1 + |t|) + Real.log (1 + |v|) := by
      have hy_le : |y| ≤ |t| + |v| := by
        have := abs_add_le t v
        simpa [v] using this
      have htv : 1 + |t| + |v| ≤ (1 + |t|) * (1 + |v|) := by
        nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg v)]
      have hle : 2 + σ + |y| ≤ (2 + σ) * (1 + |t|) * (1 + |v|) := by
        rw [mul_assoc]
        nlinarith [hσ, hy_le, htv, abs_nonneg t, abs_nonneg v]
      have h1 := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at h1
      exact h1
    have hr1 : Real.log (2 + σ) ≤ 8 * σ ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_rpow_div (show 0 ≤ 2 + σ by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 : (2 + σ) ^ (1 / 4 : ℝ) ≤ (2 * σ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h3 : (2 * σ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * σ ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have h4 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h5 : (2 + σ) ^ (1 / 4 : ℝ) ≤ 2 * σ ^ (1 / 4 : ℝ) :=
        h2.trans (h3.symm ▸ mul_le_mul_of_nonneg_right h4 (by positivity))
      linarith
    have hr2 : Real.log (1 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (show 0 ≤ 1 + |t| by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hr3 : Real.log (1 + |v|) ≤ 4 * (1 + |v|) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (show 0 ≤ 1 + |v| by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
    have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1
    have htri := norm_add_le (deriv (DirichletCharacter.LFunction χ) w / DirichletCharacter.LFunction χ w)
      (archChi χ w)
    have hv1 : 1 ≤ (1 + |v|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg v]) (by norm_num)
    have hmain : ‖deriv (DirichletCharacter.LFunction χ) w / DirichletCharacter.LFunction χ w + archChi χ w‖ ≤
        (10 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) +
          2 * (1 + |v|) ^ (1 / 4 : ℝ) := by
      have hs_nn : 0 ≤ σ ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      have ht_nn : 0 ≤ (1 + |t|) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith
    have hCnn : 0 ≤ 10 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ) := by
      positivity
    nlinarith [hmain, hv1, hCnn]
  unfold pIntg
  rw [norm_mul]
  calc ‖Pstar χ w‖ * ‖pKern u t w‖
      ≤ ((12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) *
          (1 + |v|) ^ (1 / 4 : ℝ)) *
        ((4 * u / (σ / 2) ^ (1 / 2 : ℝ)) * (1 + |v|) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul hP_bd hK_bd (norm_nonneg _) (by positivity)
    _ = (4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
          (σ / 2) ^ (1 / 2 : ℝ)) *
        ((1 + |v|) ^ (1 / 4 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ))) := by ring
    _ = (4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
          (σ / 2) ^ (1 / 2 : ℝ)) * (1 + |v|) ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 + |v|)]; norm_num

private lemma integrable_one_add_abs_neg_five_quarters (t : ℝ) :
    Integrable (fun y : ℝ => (1 + |y - t|) ^ (-(5 / 4 : ℝ))) := by
  have h : Integrable (fun y : ℝ => (1 + |y|) ^ (-(5 / 4 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 5 / 4) (by norm_num))
  simpa [sub_eq_add_neg] using h.comp_add_right (-t)

private lemma pIntg_right_integrable {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1)
    {u t σ : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (hσ : 5 ≤ σ) :
    Integrable (fun y : ℝ => pIntg χ u t (V σ y)) := by
  have hcV : Continuous (V σ) := by unfold V; fun_prop
  have hstar_ne : ∀ y : ℝ, starL χ (V σ y) ≠ 0 := by
    intro y
    have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
    rw [starL_eq_Kchi_mul_LFunction χ hl1 (by simp [V]; linarith)]
    exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ (by simp [V]; linarith))
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [V]; linarith))
  have hcP : Continuous (fun y : ℝ => Pstar χ (V σ y)) := by
    unfold Pstar
    exact ((differentiable_starL χ hχ).deriv.continuous.comp hcV).div
      ((differentiable_starL χ hχ).continuous.comp hcV) hstar_ne
  have hcK : Continuous (fun y : ℝ => pKern u t (V σ y)) := by
    have hnum : Continuous (fun _ : ℝ => ((2 * u : ℝ) : ℂ)) := continuous_const
    have hden : Continuous (fun y : ℝ => (line u t - V σ y) * (V σ y - (1 - starRingEnd ℂ (line u t)))) :=
      (continuous_const.sub hcV).mul (hcV.sub continuous_const)
    have hne : ∀ y : ℝ, (line u t - V σ y) * (V σ y - (1 - starRingEnd ℂ (line u t))) ≠ 0 := by
      intro y
      refine mul_ne_zero ?_ ?_
      · intro h; have hre := congrArg Complex.re h; simp [V, line] at hre; linarith
      · intro h; have hre := congrArg Complex.re h; rw [line_refl] at hre; simp [V] at hre; linarith
    exact hnum.div hden hne
  exact ((integrable_one_add_abs_neg_five_quarters t).const_mul _).mono'
    (hcP.mul hcK).aestronglyMeasurable
    (ae_of_all _ fun y => pIntg_right_bound χ hχ hu hu2 hσ y)

private lemma poisson_sigma_limit {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {u t σ : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (hσ : 5 ≤ σ) :
    Summable (fun r : Zeros χ => mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) ∧
      (∑' r : Zeros χ, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) =
        2 * (Pstar χ (line u t)).re +
          (1 / Real.pi) * (∫ y : ℝ, (pIntg χ u t (V σ y)).re) := by
  classical
  let m : ℕ → ℕ := fun n => n + 4
  choose Y hYlo hYhi hgood using fun n =>
    exists_good_shift_height_starL_wide χ hprim hχ hLine (σ := σ) (by linarith) (M := m n) (by dsimp [m]; omega)
  have hm_top : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono hYlo hm_top
  have hY_pos : ∀ n : ℕ, 0 < Y n := fun n => lt_of_lt_of_le (by dsimp [m]; positivity) (hYlo n)
  let H : ℝ → ℂ := fun y => ∫ x in (1 - σ)..σ, pIntg χ u t (V x y)
  have hor : ∀ v : ℕ → ℝ, (∀ n, v n = Y n ∨ v n = -Y n) → Tendsto (fun n => H (v n)) atTop (𝓝 0) := by
    intro v hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let A0 : ℝ := Real.log (l : ℝ) + 4 * (680 * 2 : ℝ)
    let C_hor : ℝ := (2 * σ - 1) * (8 * u) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (2 + σ + 2) + 10)
    have hlim : Tendsto (fun n : ℕ => C_hor * (m n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hm_top).const_mul C_hor
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hm_top.eventually_ge_atTop (2 * |t| + 4)] with n hn
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith [abs_nonneg t]
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith
    have hm_q : (1 : ℝ) ≤ (m n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hm_h : (1 : ℝ) ≤ (m n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hv_abs : |v n| = Y n := by rcases hv n with e | e <;> simp [e, (hY_pos n).le]
    have hvt : (m n : ℝ) / 2 ≤ |v n - t| := by
      have h1 := abs_sub_abs_le_abs_sub (v n) t
      rw [hv_abs] at h1
      linarith [hYlo n]
    have hpt : ∀ x ∈ Set.uIoc (1 - σ) σ,
        ‖pIntg χ u t (V x (v n))‖ ≤
          ((8 * u) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (2 + σ + 2) + 10)) *
            (m n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hP : ‖Pstar χ (V x (v n))‖ ≤
          3000 * (Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3))) ^ 2 + Real.log (l : ℝ) / 2 +
            Real.log (2 + σ + ((m n : ℝ) + 1)) / 2 + 10 :=
        (hgood n x (v n) hx.1.le hx.2 (hv n)).2
      have hlog1 : Real.log (680 * ((m n : ℝ) + 3)) ≤ 4 * (680 * 2 : ℝ) * (m n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_rpow_div (show 0 ≤ 680 * ((m n : ℝ) + 3) by positivity)
          (by norm_num : (0 : ℝ) < 1 / 4)
        have h2 : (680 * ((m n : ℝ) + 3)) ^ (1 / 4 : ℝ) ≤ ((680 * 2 : ℝ) * (m n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by norm_num)
        rw [Real.mul_rpow (by positivity) hm_pos.le] at h2
        have h3 : (680 * 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (680 * 2 : ℝ) := by
          calc (680 * 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (680 * 2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 680 * 2 := Real.rpow_one _
        have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        linarith
      have hlog2 : Real.log (2 + σ + ((m n : ℝ) + 1)) ≤ 4 * (2 + σ + 2) * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_rpow_div (show 0 ≤ 2 + σ + ((m n : ℝ) + 1) by linarith)
          (by norm_num : (0 : ℝ) < 1 / 4)
        have h2 : (2 + σ + ((m n : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ ((2 + σ + 2) * (m n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
        rw [Real.mul_rpow (by linarith) hm_pos.le] at h2
        have h3 : (2 + σ + 2) ^ (1 / 4 : ℝ) ≤ 2 + σ + 2 := by
          calc (2 + σ + 2) ^ (1 / 4 : ℝ) ≤ (2 + σ + 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 2 + σ + 2 := Real.rpow_one _
        have hmq_le : (m n : ℝ) ^ (1 / 4 : ℝ) ≤ (m n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        have h4 : (2 + σ + ((m n : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ (2 + σ + 2) * (m n : ℝ) ^ (1 / 2 : ℝ) :=
          h2.trans (mul_le_mul h3 hmq_le (by positivity) (by linarith))
        linarith
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
      have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1
      have hA_sq : (Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3))) ^ 2 ≤
          A0 ^ 2 * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsum : Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3)) ≤ A0 * (m n : ℝ) ^ (1 / 4 : ℝ) := by
          dsimp [A0]; nlinarith
        have hsq := pow_le_pow_left₀ (add_nonneg hlogl_nn (Real.log_nonneg (by linarith))) hsum 2
        rw [mul_pow, ← Real.rpow_natCast ((m n : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at hsq
        norm_num at hsq; exact hsq
      have hP_m : ‖Pstar χ (V x (v n))‖ ≤
          (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (2 + σ + 2) + 10) * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (l : ℝ) / 2 ≤ (Real.log (l : ℝ) / 2) * (m n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        have h2 : (10 : ℝ) ≤ 10 * (m n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        have h3 : 0 ≤ 4 * (2 + σ + 2) * (m n : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
      have hK_m : ‖pKern u t (V x (v n))‖ ≤ (8 * u) / (m n : ℝ) ^ 2 := by
        unfold pKern
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * u)]
        have hi1 : (m n : ℝ) / 2 ≤ ‖line u t - V x (v n)‖ := by
          have h := Complex.abs_im_le_norm (line u t - V x (v n))
          simp only [sub_im, line, V, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at h
          rw [abs_sub_comm] at h; exact hvt.trans h
        have hi2 : (m n : ℝ) / 2 ≤ ‖V x (v n) - (1 - starRingEnd ℂ (line u t))‖ := by
          have h := Complex.abs_im_le_norm (V x (v n) - (1 - starRingEnd ℂ (line u t)))
          have him : (V x (v n) - (1 - starRingEnd ℂ (line u t))).im = v n - t := by
            rw [line_refl]; simp [V]
          rw [him] at h
          exact hvt.trans h
        have hprod : ((m n : ℝ) / 2) ^ 2 ≤ ‖line u t - V x (v n)‖ * ‖V x (v n) - (1 - starRingEnd ℂ (line u t))‖ := by
          rw [sq]; exact mul_le_mul hi1 hi2 (by positivity) (norm_nonneg _)
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod).trans_eq ?_
        field_simp [hm_pos.ne']; ring
      unfold pIntg
      rw [norm_mul]
      refine (mul_le_mul hP_m hK_m (norm_nonneg _) (by positivity)).trans_eq ?_
      have hpow : (m n : ℝ) ^ (1 / 2 : ℝ) * ((m n : ℝ) ^ (2 : ℕ))⁻¹ = (m n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (m n : ℝ) 2, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
        norm_num
      rw [div_eq_mul_inv (8 * u)]
      linear_combination ((8 * u) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (2 + σ + 2) + 10)) * hpow
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |σ - (1 - σ)| = 2 * σ - 1 := by rw [abs_of_pos (by linarith)]; ring
    rw [hlen] at hint
    exact hint.trans_eq (by dsimp [C_hor]; ring)
  have hR_int : Integrable (fun y : ℝ => pIntg χ u t (V σ y)) := pIntg_right_integrable χ hχ hu hu2 hσ
  have hR_re_int : Integrable (fun y : ℝ => (pIntg χ u t (V σ y)).re) := hR_int.re
  have hfold : ∀ n : ℕ,
      I * (∫ y in -(Y n)..(Y n), pIntg χ u t (V σ y)) -
        I * (∫ y in -(Y n)..(Y n), pIntg χ u t (V (1 - σ) y)) =
        2 * I * ((∫ y in -(Y n)..(Y n), (pIntg χ u t (V σ y)).re : ℝ) : ℂ) := by
    intro n
    have hL_eq : (∫ y in -(Y n)..(Y n), pIntg χ u t (V (1 - σ) y)) =
        -(∫ y in -(Y n)..(Y n), starRingEnd ℂ (pIntg χ u t (V σ y))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← V_one_sub_conj σ y, pIntg_one_sub_conj χ hprim hχ]
    rw [hL_eq, mul_neg, sub_neg_eq_add, ← mul_add]
    have h1 : IntervalIntegrable (fun y : ℝ => pIntg χ u t (V σ y)) volume (-(Y n)) (Y n) :=
      hR_int.intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ => starRingEnd ℂ (pIntg χ u t (V σ y))) volume (-(Y n)) (Y n) :=
      (hR_int.norm.mono'
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hR_int.aestronglyMeasurable)
        (ae_of_all _ fun y => by simp)).intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2]
    have hadd : ∀ y : ℝ, pIntg χ u t (V σ y) + starRingEnd ℂ (pIntg χ u t (V σ y)) =
        ((2 * (pIntg χ u t (V σ y)).re : ℝ) : ℂ) := fun y => by
      have := Complex.add_conj (pIntg χ u t (V σ y)); push_cast at this ⊢; exact this
    simp_rw [hadd, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  let term : Zeros χ → ℝ := fun r => mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))
  have hterm_nn : ∀ r : Zeros χ, 0 ≤ term r := fun r => by
    unfold term mult; positivity
  let target : ℝ := 2 * (Pstar χ (line u t)).re + (1 / Real.pi) * (∫ y : ℝ, (pIntg χ u t (V σ y)).re)
  have hS_tend : Tendsto (fun n => ∑ r ∈ zeroCut χ hχ (Y n), term r) atTop (𝓝 target) := by
    have hv_re : Tendsto (fun n => ∫ y in -(Y n)..(Y n), (pIntg χ u t (V σ y)).re) atTop
        (𝓝 (∫ y : ℝ, (pIntg χ u t (V σ y)).re)) :=
      intervalIntegral_tendsto_integral hR_re_int (tendsto_neg_atTop_atBot.comp hY) hY
    have h1 : Tendsto (fun n => (H (-(Y n)) - H (Y n)).im) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => H (-(Y n)) - H (Y n)) atTop (𝓝 0) := by
        simpa using (hor (fun n => -Y n) (fun _ => Or.inr rfl)).sub (hor Y (fun _ => Or.inl rfl))
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp h0
    have h_lhs : Tendsto (fun n =>
        2 * (Pstar χ (line u t)).re +
          ((H (-(Y n)) - H (Y n)).im + 2 * ∫ y in -(Y n)..(Y n), (pIntg χ u t (V σ y)).re) /
            (2 * Real.pi)) atTop (𝓝 target) := by
      have hnum := h1.add (hv_re.const_mul 2)
      have hdiv := hnum.div_const (2 * Real.pi)
      have hadd := (tendsto_const_nhds (x := 2 * (Pstar χ (line u t)).re)).add hdiv
      have hlim_eq : 2 * (Pstar χ (line u t)).re +
          (0 + 2 * ∫ y : ℝ, (pIntg χ u t (V σ y)).re) / (2 * Real.pi) = target := by
        dsimp [target]; field_simp [Real.pi_ne_zero]; ring
      rwa [hlim_eq] at hadd
    refine h_lhs.congr' ?_
    filter_upwards [hY.eventually_gt_atTop |t|] with n hn
    have hrect := poisson_rect_residues χ hprim hχ hLine hu hu2 hσ hn
      (fun p hp1 hp2 hpim => by
        have h := (hgood n p.re p.im hp1 hp2 hpim).1
        rwa [Complex.re_add_im] at h)
    have hbd : rectBdInt (1 - σ) σ (-(Y n)) (Y n) (pIntg χ u t) =
        (H (-(Y n)) - H (Y n)) + 2 * I * ((∫ y in -(Y n)..(Y n), (pIntg χ u t (V σ y)).re : ℝ) : ℂ) := by
      dsimp only [rectBdInt, H, V]
      have hf := hfold n
      dsimp only [V] at hf
      linear_combination hf
    rw [hbd] at hrect
    have him := congrArg Complex.im hrect
    simp only [add_im, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, sub_re, Complex.ofReal_sub] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
    dsimp [term]
    linear_combination him
  have hsum : Summable term := by
    obtain ⟨N0, hN0⟩ := (Filter.eventually_atTop.mp
      (hS_tend.eventually (gt_mem_nhds (lt_add_one target))))
    refine summable_of_sum_le (c := target + 1) hterm_nn fun F => ?_
    obtain ⟨n, hn1, hn2⟩ := ((Filter.eventually_ge_atTop N0).and
      ((cut_tendsto χ hprim hχ hLine hY).eventually (Filter.eventually_ge_atTop F))).exists
    exact (Finset.sum_le_sum_of_subset_of_nonneg hn2 fun _ _ _ => hterm_nn _).trans (hN0 n hn1).le
  refine ⟨hsum, ?_⟩
  have htsum_tend := hsum.hasSum.comp (cut_tendsto χ hprim hχ hLine hY)
  exact tendsto_nhds_unique htsum_tend hS_tend

private lemma mass_sum_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {u t : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) :
    HasSum (fun r : Zeros χ => mult χ r * (u / (u ^ 2 + (t - r.1.im) ^ 2)))
      (Pstar χ (line u t)).re := by
  have h5 := poisson_sigma_limit χ hprim hχ hLine (t := t) hu hu2 (σ := 5) le_rfl
  have hsum2 : Summable (fun r : Zeros χ => mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) := h5.1
  have hsum1 : Summable (fun r : Zeros χ => mult χ r * (u / (u ^ 2 + (t - r.1.im) ^ 2))) := by
    refine (hsum2.mul_left (1 / 2)).congr fun r => ?_; ring
  let J54 : ℝ := ∫ y : ℝ, (1 + |y - t|) ^ (-(5 / 4 : ℝ))
  have hJ54 : 0 ≤ J54 := integral_nonneg fun _ => by positivity
  let fσ : ℕ → ℝ := fun n =>
    (1 / Real.pi) * (∫ y : ℝ, (pIntg χ u t (V ((n : ℝ) + 5) y)).re)
  have hfσ_tend : Tendsto fσ atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let C1 : ℝ := 4 * u * (12 + Real.log (l : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ))
    let C2 : ℝ := 4 * u * 8
    have hg1 : Tendsto (fun n : ℕ => ((1 / Real.pi) * J54 * C1 * Real.sqrt 2) *
        ((n : ℝ) + 5) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul _
    have hg2 : Tendsto (fun n : ℕ => ((1 / Real.pi) * J54 * C2 * Real.sqrt 2) *
        ((n : ℝ) + 5) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul _
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hg1.add hg2)
    set σ : ℝ := (n : ℝ) + 5
    have hσ5 : 5 ≤ σ := by dsimp [σ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hσ_pos : 0 < σ := by linarith
    have hre_le : |∫ y : ℝ, (pIntg χ u t (V σ y)).re| ≤
        (4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
          (σ / 2) ^ (1 / 2 : ℝ)) * J54 := by
      have h1 : |∫ y : ℝ, (pIntg χ u t (V σ y)).re| ≤
          ∫ y : ℝ, |(pIntg χ u t (V σ y)).re| := abs_integral_le_integral_abs
      have hint_r := pIntg_right_integrable χ hχ (t := t) hu hu2 hσ5
      have h2 : (∫ y : ℝ, |(pIntg χ u t (V σ y)).re|) ≤
          ∫ y : ℝ, (4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
            (σ / 2) ^ (1 / 2 : ℝ)) * (1 + |y - t|) ^ (-(5 / 4 : ℝ)) := by
        refine integral_mono hint_r.re.abs ((integrable_one_add_abs_neg_five_quarters t).const_mul _) fun y => ?_
        exact (Complex.abs_re_le_norm _).trans (pIntg_right_bound χ hχ hu hu2 hσ5 y)
      rw [integral_const_mul] at h2
      exact h1.trans h2
    have hdiv : (σ / 2) ^ (1 / 2 : ℝ) = σ ^ (1 / 2 : ℝ) / Real.sqrt 2 := by
      rw [Real.div_rpow hσ_pos.le (by norm_num), Real.sqrt_eq_rpow]
    have hpow1 : σ ^ (1 / 4 : ℝ) / σ ^ (1 / 2 : ℝ) = σ ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hσ_pos.le, ← Real.rpow_add hσ_pos]; norm_num
    have hpow2 : (σ ^ (1 / 2 : ℝ))⁻¹ = σ ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hσ_pos.le _).symm
    dsimp only [fσ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    refine (mul_le_mul_of_nonneg_left hre_le (by positivity)).trans_eq ?_
    rw [hdiv]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsp : σ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hσ_pos _).ne'
    have hstep : 4 * u * (12 + Real.log (l : ℝ) + 8 * σ ^ (1 / 4 : ℝ) + 4 * (1 + |t|) ^ (1 / 4 : ℝ)) /
        (σ ^ (1 / 2 : ℝ) / Real.sqrt 2) =
        C1 * Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) + C2 * Real.sqrt 2 * σ ^ (-(1 / 4 : ℝ)) := by
      rw [← hpow1, ← hpow2]
      dsimp only [C1, C2]
      field_simp [hs2, hsp]
      ring
    rw [hstep]
    dsimp only [σ]
    simp only [one_div]
    ring
  have hconst : Tendsto (fun n : ℕ => 2 * (Pstar χ (line u t)).re + fσ n) atTop
      (𝓝 (2 * (Pstar χ (line u t)).re)) := by
    simpa using tendsto_const_nhds.add hfσ_tend
  have heq_seq : (fun _ : ℕ => ∑' r : Zeros χ, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) =
      fun n : ℕ => 2 * (Pstar χ (line u t)).re + fσ n := by
    ext n
    exact (poisson_sigma_limit χ hprim hχ hLine (t := t) hu hu2
      (σ := (n : ℝ) + 5) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  rw [← heq_seq] at hconst
  have heq2 : (∑' r : Zeros χ, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) =
      2 * (Pstar χ (line u t)).re :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  have heq1 : (∑' r : Zeros χ, mult χ r * (u / (u ^ 2 + (t - r.1.im) ^ 2))) =
      (Pstar χ (line u t)).re := by
    have h2 : (∑' r : Zeros χ, mult χ r * (2 * u / (u ^ 2 + (t - r.1.im) ^ 2))) =
        2 * (∑' r : Zeros χ, mult χ r * (u / (u ^ 2 + (t - r.1.im) ^ 2))) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun r => by ring
    linarith
  rw [← heq1]
  exact hsum1.hasSum

private lemma moving_deriv_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y => Real.log ‖starL χ (line y t)‖) (Pstar χ (line x t)).re x := by
  let f (z : ℂ) := starL χ (1 / 2 + z + (t : ℂ) * I)
  have he (y : ℝ) : f y = starL χ (line y t) := by simp [f, line]
  have hn : f x ≠ 0 := by
    rw [he x]
    intro h0
    have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine (line x t)).mp h0).1
    simp [line] at hhalf; linarith
  have hd : HasDerivAt f (deriv (starL χ) (line x t)) (x : ℂ) := by
    have hi := (((hasDerivAt_id' (x : ℂ)).const_add (1 / 2)).add_const ((t : ℂ) * I))
    simpa [f, line, Function.comp_def] using (differentiable_starL χ hχ _).hasDerivAt.comp _ hi
  have H := ((hd.comp_ofReal.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2)
  convert H using 1
  · funext y
    rw [Real.log_pow, he]; ring
  · rw [Pstar, ← he, Complex.div_re, ← Complex.sq_norm, real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
    ring

private lemma vertical_log_identity {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (t : ℝ) :
    -Real.log ‖DirichletCharacter.LFunction χ (line a t)‖ =
      (1 / 2 : ℝ) * (∑' r : Zeros χ, mult χ r * Real.log ((4 + (t - r.1.im) ^ 2) / (a ^ 2 + (t - r.1.im) ^ 2))) -
      Real.log ‖Kchi χ (line 2 t) / Kchi χ (line a t)‖ -
      Real.log ‖DirichletCharacter.LFunction χ (line 2 t)‖ := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  let : Countable (Zeros χ) := countable_zeros χ hprim hχ hLine
  let mass_r (r : Zeros χ) (x : ℝ) := mult χ r * (x / (x ^ 2 + (t - r.1.im) ^ 2))
  let vel (x : ℝ) := (Pstar χ (line x t)).re
  have cLine : Continuous (fun x : ℝ => line x t) := by unfold line; fun_prop
  have hstar_ne : ∀ x : ℝ, 0 < x → starL χ (line x t) ≠ 0 := fun x hx h0 => by
    have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine (line x t)).mp h0).1
    simp [line] at hhalf; linarith
  have cVel : ContinuousOn vel (Icc a 2) := by
    refine continuous_re.comp_continuousOn
      (((differentiable_starL χ hχ).deriv.continuous.comp cLine).continuousOn.div
        ((differentiable_starL χ hχ).continuous.comp cLine).continuousOn
        fun x hx => hstar_ne x (ha.trans_le hx.1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => moving_deriv_chi χ hprim hχ hLine
      (ha.trans_le (show x ∈ Icc a 2 by simpa [uIcc_of_le ha2] using hx).1) t)
    (cVel.intervalIntegrable_of_Icc ha2)
  let B (r : Zeros χ) := (2 / a) * mass_r r a
  have hb : Summable B := (mass_sum_chi χ hprim hχ hLine ha ha2 (t := t)).summable.mul_left _
  have bound (r : Zeros χ) (x : ℝ) (hx : x ∈ uIoc a 2) : ‖mass_r r x‖ ≤ B r := by
    rw [uIoc_of_le ha2] at hx
    have hx0 := ha.trans hx.1
    have hden : a ^ 2 + (t - r.1.im) ^ 2 ≤ x ^ 2 + (t - r.1.im) ^ 2 := by
      nlinarith [sq_nonneg (x - a), mul_nonneg ha.le (sub_nonneg.mpr hx.1.le)]
    have ea : 0 < a ^ 2 + (t - r.1.im) ^ 2 := by positivity
    have hm : 0 ≤ mult χ r := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (show 0 ≤ mass_r r x by unfold mass_r mult; positivity)]
    calc mass_r r x ≤ mult χ r * (2 / (a ^ 2 + (t - r.1.im) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hx.2 ea hden) hm
      _ = B r := by dsimp [B, mass_r]; field_simp
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (f := vel) (F := mass_r) (a := a) (b := 2) (fun r _ => B r)
    (fun r => (show Measurable (mass_r r) by unfold mass_r; fun_prop).aestronglyMeasurable)
    (fun r => ae_of_all _ (bound r)) (ae_of_all _ fun _ _ => hb) intervalIntegrable_const
    (ae_of_all _ fun x hx => by
      rw [uIoc_of_le ha2] at hx
      exact mass_sum_chi χ hprim hχ hLine (ha.trans hx.1) hx.2)
  have hprim_r : ∀ r : Zeros χ,
      (∫ x in a..2, mass_r r x) =
        (1 / 2 : ℝ) * (mult χ r * Real.log ((4 + (t - r.1.im) ^ 2) / (a ^ 2 + (t - r.1.im) ^ 2))) := by
    intro r
    let d := (t - r.1.im) ^ 2
    have hd : 0 ≤ d := sq_nonneg _
    have hD (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 + d := by positivity
    have hc_r : ContinuousOn (mass_r r) (Icc a 2) := by
      unfold mass_r
      refine continuousOn_const.mul (continuousOn_id.div
        ((continuous_id.pow 2).add continuous_const).continuousOn fun x hx => (hD x (ha.trans_le hx.1)).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => mult χ r * (Real.log (x ^ 2 + d) / 2)) (f' := mass_r r)
      (a := a) (b := 2) (fun x hx => by
        rw [uIcc_of_le ha2] at hx
        have h0 := hD x (ha.trans_le hx.1)
        have hd0 := (((((hasDerivAt_id' x).pow 2).add_const d).log h0.ne').div_const 2).const_mul (mult χ r)
        convert hd0 using 1
        dsimp [mass_r, d]; ring)
      (hc_r.intervalIntegrable_of_Icc ha2)
    rw [h, Real.log_div (by positivity) (hD a ha).ne']
    dsimp [d]; norm_num; ring
  have hdelta : Real.log ‖starL χ (line 2 t)‖ - Real.log ‖starL χ (line a t)‖ =
      (1 / 2 : ℝ) * ∑' r : Zeros χ, mult χ r * Real.log ((4 + (t - r.1.im) ^ 2) / (a ^ 2 + (t - r.1.im) ^ 2)) := by
    rw [← hFTC, ← hs.tsum_eq, ← tsum_mul_left]
    exact tsum_congr hprim_r
  have hlog_star : ∀ x : ℝ, 0 < x →
      Real.log ‖starL χ (line x t)‖ =
        Real.log ‖Kchi χ (line x t)‖ + Real.log ‖DirichletCharacter.LFunction χ (line x t)‖ := by
    intro x hx
    have hre : 0 < (line x t).re := by simp [line]; linarith
    have he := starL_eq_Kchi_mul_LFunction χ hl1 hre
    have hn := hstar_ne x hx
    rw [he] at hn ⊢
    exact (congrArg Real.log (norm_mul _ _)).trans
      (Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hn))
        (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hn)))
  rw [hlog_star 2 (by norm_num), hlog_star a ha] at hdelta
  have hK2 : ‖Kchi χ (line 2 t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Kchi_ne_zero_of_re_pos χ (by simp [line]; norm_num))
  have hKa : ‖Kchi χ (line a t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Kchi_ne_zero_of_re_pos χ (by simp [line]; linarith))
  rw [norm_div, Real.log_div hK2 hKa]
  linarith

private theorem summable_majorant_zeros_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    Summable (fun r : Zeros χ => mult χ r * (majorant a h (t - r.1.im : ℝ)).re) := by
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh 0
  have hm := (mass_sum_chi χ hprim hχ hLine (u := 1) (t := t) zero_lt_one (by norm_num)).summable.mul_right B
  apply Summable.of_norm_bounded hm
  intro r
  have hm0 : 0 ≤ mult χ r := Nat.cast_nonneg _
  have hb := hB (t - r.1.im) 0 le_rfl
  simp only [ofReal_zero, zero_mul, add_zero] at hb
  change _ ≤ (mult χ r * (1 / (1 ^ 2 + (t - r.1.im) ^ 2))) * B
  simp only [one_pow, one_div, norm_mul, Real.norm_eq_abs, abs_of_nonneg hm0]
  rw [mul_right_comm (mult χ r), mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by rwa [mul_comm])) hm0

private theorem zero_majorization_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    -Real.log ‖DirichletCharacter.LFunction χ (line a t)‖ ≤
      (1 / 2 : ℝ) * (∑' r : Zeros χ, mult χ r * (majorant a h (t - r.1.im : ℝ)).re) -
      Real.log ‖Kchi χ (line 2 t) / Kchi χ (line a t)‖ -
      Real.log ‖DirichletCharacter.LFunction χ (line 2 t)‖ := by
  obtain ⟨_, _, _, _, _, _, H⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let f (r : Zeros χ) := mult χ r * Real.log ((4 + (t - r.1.im) ^ 2) / (a ^ 2 + (t - r.1.im) ^ 2))
  let m (r : Zeros χ) := mult χ r * (majorant a h (t - r.1.im : ℝ)).re
  have nonneg (r : Zeros χ) : 0 ≤ f r := by
    unfold f mult
    apply mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg _)
    apply (one_le_div (by positivity)).mpr
    nlinarith
  have hle (r : Zeros χ) : f r ≤ m r := by
    unfold f m
    rw [majorant_real ha, ofReal_re]
    exact mul_le_mul_of_nonneg_left ((H a h ha ha1 hh).1 _) (Nat.cast_nonneg _)
  have hs := summable_majorant_zeros_chi χ hprim hχ hLine ha ha1 hh t
  rw [vertical_log_identity χ hprim hχ hLine ha (by linarith) t]
  apply sub_le_sub_right
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact (Summable.of_nonneg_of_le nonneg hle hs).tsum_le_tsum hle hs

end HorizontalPoisson

/-! ### Section 8: Guinand-Weil Explicit Formula, Conductor-Digamma Cancellation, and Final Bound -/

section GuinandWeil

private lemma Q_zero {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (t : ℝ) (r : Zeros χ) :
    Q a h t r.1 = ((majorant a h (t - r.1.im : ℝ)).re : ℂ) := by
  have hre : r.1.re = 1 / 2 := hLine r.1 r.2.1 r.2.2.1 r.2.2.2
  conv_lhs => rw [← Complex.re_add_im r.1, Q_line, hre, sub_self]
  simp only [ofReal_zero, zero_mul, add_zero, majorant_real ha, ofReal_re]

private lemma residue_sum_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (t Y : ℝ) :
    (∑ p ∈ slabZeros χ hχ Y, (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * Q a h t p) =
      ((∑ r ∈ zeroCut χ hχ Y, mult χ r * (majorant a h (t - r.1.im : ℝ)).re : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_bij'
    (fun p hp => (⟨p, (starL_strip_iff χ hprim hχ hLine p).mpr ((mem_slabZeros χ hχ p Y).mp hp).2⟩ : Zeros χ))
    (fun r _ => r.val) (fun p hp => Finset.mem_preimage.mpr hp)
    (fun _ hr => Finset.mem_preimage.mp hr) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro p hp
  let r : Zeros χ := ⟨p, (starL_strip_iff χ hprim hχ hLine p).mpr ((mem_slabZeros χ hχ p Y).mp hp).2⟩
  change (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * Q a h t r.val = _
  rw [Q_zero χ hLine ha t r]
  simp [mult, r]

private noncomputable def weightedStarL {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (a h t : ℝ) (s : ℂ) : ℂ :=
  Pstar χ s * Q a h t s

private lemma weightedStarL_one_sub_conj {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (a h t : ℝ) (s : ℂ) :
    weightedStarL χ a h t (1 - starRingEnd ℂ s) = -starRingEnd ℂ (weightedStarL χ a h t s) := by
  unfold weightedStarL
  rw [Pstar_one_sub_conj χ hprim hχ, Q_conj_refl, map_mul, neg_mul]

private lemma Q_starL_residues {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (t : ℝ) {Y : ℝ} (hY : 0 < Y)
    (hfree : ∀ p : ℂ, -1 ≤ p.re → p.re ≤ 2 → (p.im = Y ∨ p.im = -Y) → starL χ p ≠ 0) :
    rectBdInt (-1) 2 (-Y) Y (weightedStarL χ a h t) =
      2 * Real.pi * I *
        ((∑ r ∈ zeroCut χ hχ Y, mult χ r * (majorant a h (t - r.1.im : ℝ)).re : ℝ) : ℂ) := by
  classical
  have hd_star := differentiable_starL χ hχ
  have han_star : AnalyticOnNhd ℂ (starL χ) univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hd_star
  have hdQ := Q_entire ha hh t
  have hstar2 : starL χ 2 ≠ 0 := by
    have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
    rw [starL_eq_Kchi_mul_LFunction χ hl1 (by norm_num)]
    exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ (by norm_num))
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num))
  have hres := residue_rectangle_simple_poles (weightedStarL χ a h t) (-1) 2 (-Y) Y
    (slabZeros χ hχ Y)
    (fun p => (analyticOrderNatAt (DirichletCharacter.LFunction χ) p : ℂ) * Q a h t p)
    (by norm_num) (by linarith)
    (fun p hp => by
      obtain ⟨hmem, hz⟩ := (mem_slabZeros χ hχ p Y).mp hp
      have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine p).mp hz).1
      exact ⟨by linarith, by linarith,
        lt_of_le_of_ne hmem.2.1 (fun e => hfree p (by linarith) (by linarith) (.inr e.symm) hz),
        lt_of_le_of_ne hmem.2.2 (fun e => hfree p (by linarith) (by linarith) (.inl e) hz)⟩)
    (fun w hw => by
      have hw_star : starL χ w ≠ 0 := by
        intro h0
        have hhalf := ((starL_eq_zero_iff_crit χ hprim hχ hLine w).mp h0).1
        exact hw.2 ((mem_slabZeros χ hχ w Y).mpr ⟨⟨⟨by linarith, by linarith⟩, hw.1.2⟩, h0⟩)
      exact (((hd_star.deriv w).div (hd_star w) hw_star).fun_mul (hdQ w)).differentiableWithinAt)
    (fun p hp => by
      have hp_zero : starL χ p = 0 := ((mem_slabZeros χ hχ p Y).mp hp).2
      have hp_half : p.re = 1 / 2 := ((starL_eq_zero_iff_crit χ hprim hχ hLine p).mp hp_zero).1
      have hnot0 : ¬ ∀ᶠ w in 𝓝 p, starL χ w = 0 := by
        intro hev
        have h0 := han_star.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (mem_univ p) hev (mem_univ (2 : ℂ))
        exact hstar2 h0
      obtain ⟨g, hg, he⟩ := logDeriv_eq_order_div_add_analytic (starL χ) p (han_star p (mem_univ p)) hnot0
      rw [analyticOrderNatAt_starL_eq χ hχ (by linarith : 0 < p.re)] at he
      obtain ⟨G, hG, hmul⟩ := pos_mul_eq_residue_div_add_analytic hg (hdQ.analyticAt p)
        (he.mono fun _ hw => hw.2)
      exact ⟨G, hG, hmul⟩)
  rw [hres, residue_sum_chi χ hprim hχ hLine ha t Y]

private noncomputable def decay (y : ℝ) := (1 + |y|) ^ (-(3 / 2 : ℝ))
private noncomputable def growth (y : ℝ) := (1 + |y|) ^ ((1 / 2 : ℝ))

private lemma decay_int : Integrable decay := by
  change Integrable (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num))

private lemma decay_limit : Tendsto decay atTop (𝓝 0) := by
  have H := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy using by simp [decay, abs_of_nonneg hy]

private lemma growth_ge (y : ℝ) : 1 ≤ growth y :=
  Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)

private lemma decay_growth (y : ℝ) : (1 + |y|) ^ (-2 : ℝ) * growth y = decay y := by
  rw [growth, decay, ← Real.rpow_add (by positivity)]
  norm_num

private lemma Q_decay {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-1 : ℝ) 2, ∀ y : ℝ,
      ‖Q a h t (V x y)‖ ≤ B * (1 + |y|) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh (3 / 2)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0 (by norm_num))
  refine ⟨4 * (1 + t ^ 2) * B, by positivity, fun x hx y => ?_⟩
  rw [V, Q_line]
  have H := hB (t - y) (x - 1 / 2)
    (by rw [abs_le, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; constructor <;> linarith [hx.1, hx.2])
  apply H.trans
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hy : y ^ 2 ≤ 2 * (t ^ 2 + (t - y) ^ 2) := by nlinarith [sq_nonneg (2 * t - y)]
  have he : (1 + |y|) ^ 2 ≤ 4 * (1 + t ^ 2) * (1 + (t - y) ^ 2) := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, mul_nonneg (sq_nonneg t) (sq_nonneg (t - y))]
  nlinarith only [mul_le_mul_of_nonneg_right he hB0]

private lemma archChi_norm_strip {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (y : ℝ) :
    ‖archChi χ (V x y)‖ ≤ (Real.log (l : ℝ) / 2 + 10) * growth y := by
  have hA : ‖archChi χ (V x y)‖ ≤ Real.log (l : ℝ) / 2 + Real.log (2 + x + |y|) / 2 + 6 :=
    norm_archChi_le χ hx.1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1
  have hlog : Real.log (2 + x + |y|) ≤ Real.log 4 + Real.log (1 + |y|) := by
    have h1 := Real.log_le_log (by linarith [hx.1, abs_nonneg y])
      (show 2 + x + |y| ≤ 4 * (1 + |y|) by linarith [hx.2, abs_nonneg y])
    rwa [Real.log_mul (by norm_num) (by positivity)] at h1
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hroot := Real.log_le_rpow_div (show 0 ≤ 1 + |y| by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  change Real.log (1 + |y|) ≤ growth y / (1 / 2) at hroot
  have hgr := growth_ge y
  nlinarith [hA, hlog, hlog4, hroot, hgr, hlogl_nn]

private lemma Pstar_right_norm {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1) (y : ℝ) :
    ‖Pstar χ (V 2 y)‖ ≤ (Real.log (l : ℝ) / 2 + 14) * growth y := by
  have hLne : DirichletCharacter.LFunction χ (V 2 y) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [V])
  rw [Pstar_eq_right χ hχ (by simp [V]) hLne]
  have h1 := norm_logDeriv_LFunction_of_three_halves_le χ (s := V 2 y) (by simp [V]; norm_num)
  have h2 := archChi_norm_strip χ (x := 2) (by norm_num) y
  have htri := norm_add_le (deriv (DirichletCharacter.LFunction χ) (V 2 y) /
    DirichletCharacter.LFunction χ (V 2 y)) (archChi χ (V 2 y))
  linarith [growth_ge y]

private lemma good_integral_chi {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) {P : ℂ → ℂ} (hc : Continuous (fun y => P (V x y)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖P (V x y)‖ ≤ C * growth y) :
    Integrable (fun y => P (V x y) * Q a h t (V x y)) := by
  obtain ⟨B, hB, hQ⟩ := Q_decay ha ha1 hh t
  have hV : Continuous (V x) := by unfold V; fun_prop
  have HC := hc.mul ((Q_entire ha hh t).continuous.comp hV)
  apply (decay_int.const_mul (C * B)).mono' HC.aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖P (V x y) * Q a h t (V x y)‖ ≤ _
  rw [norm_mul, ← decay_growth]
  calc _ ≤ (C * growth y) * (B * (1 + |y|) ^ (-2 : ℝ)) :=
         mul_le_mul (hb y) (hQ x hx y) (norm_nonneg _) (mul_nonneg hC (by linarith [growth_ge y]))
       _ = _ := by ring

private lemma weightedStarL_right_int {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    Integrable (fun y : ℝ => weightedStarL χ a h t (V 2 y)) := by
  have hl1 : l ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hcV : Continuous (V 2) := by unfold V; fun_prop
  have hstar_ne : ∀ y : ℝ, starL χ (V 2 y) ≠ 0 := fun y => by
    rw [starL_eq_Kchi_mul_LFunction χ hl1 (by simp [V])]
    exact mul_ne_zero (Kchi_ne_zero_of_re_pos χ (by simp [V]))
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [V]))
  have hcP : Continuous (fun y : ℝ => Pstar χ (V 2 y)) :=
    ((differentiable_starL χ hχ).deriv.continuous.comp hcV).div
      ((differentiable_starL χ hχ).continuous.comp hcV) hstar_ne
  exact good_integral_chi ha ha1 hh t (by norm_num : (2 : ℝ) ∈ Icc (-1 : ℝ) 2)
    hcP (by positivity) (Pstar_right_norm χ hχ)

private noncomputable def vertical (x : ℝ) (F : ℂ → ℂ) := ∫ y : ℝ, F (V x y)

private lemma contour_limit_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (1 / 2 : ℝ) * (∑' r : Zeros χ, mult χ r * (majorant a h (t - r.1.im : ℝ)).re) =
      (vertical 2 (weightedStarL χ a h t)).re / (2 * Real.pi) := by
  classical
  let m : ℕ → ℕ := fun n => n + 4
  choose Y hYlo hYhi hgood using fun n =>
    exists_good_shift_height_starL_wide χ hprim hχ hLine (σ := 2) (by norm_num) (M := m n) (by dsimp [m]; omega)
  have hm_top : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono hYlo hm_top
  have hY_pos : ∀ n : ℕ, 0 < Y n := fun n => lt_of_lt_of_le (by dsimp [m]; positivity) (hYlo n)
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh (3 / 2)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0 (by norm_num))
  let F := weightedStarL χ a h t
  let H : ℝ → ℂ := fun y => ∫ x in (-1 : ℝ)..2, F (V x y)
  have hor : ∀ v : ℕ → ℝ, (∀ n, v n = Y n ∨ v n = -Y n) → Tendsto (fun n => H (v n)) atTop (𝓝 0) := by
    intro v hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let A0 : ℝ := Real.log (l : ℝ) + 4 * (680 * 2 : ℝ)
    let C_hor : ℝ := 3 * (4 * B) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (6 : ℝ) + 10)
    have hlim : Tendsto (fun n : ℕ => C_hor * (m n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hm_top).const_mul C_hor
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hm_top.eventually_ge_atTop (2 * |t| + 4)] with n hn
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith [abs_nonneg t]
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith
    have hm_q : (1 : ℝ) ≤ (m n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hm_h : (1 : ℝ) ≤ (m n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hv_abs : |v n| = Y n := by rcases hv n with e | e <;> simp [e, (hY_pos n).le]
    have hvt : (m n : ℝ) / 2 ≤ |t - v n| := by
      have h1 := abs_sub_abs_le_abs_sub (v n) t
      rw [hv_abs, abs_sub_comm] at h1
      linarith [hYlo n]
    have hpt : ∀ x ∈ Set.uIoc (-1 : ℝ) 2,
        ‖F (V x (v n))‖ ≤
          ((4 * B) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (6 : ℝ) + 10)) *
            (m n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hP : ‖Pstar χ (V x (v n))‖ ≤
          3000 * (Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3))) ^ 2 + Real.log (l : ℝ) / 2 +
            Real.log (2 + 2 + ((m n : ℝ) + 1)) / 2 + 10 :=
        (hgood n x (v n) (by linarith [hx.1]) hx.2 (hv n)).2
      have hlog1 : Real.log (680 * ((m n : ℝ) + 3)) ≤ 4 * (680 * 2 : ℝ) * (m n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_rpow_div (show 0 ≤ 680 * ((m n : ℝ) + 3) by positivity)
          (by norm_num : (0 : ℝ) < 1 / 4)
        have h2 : (680 * ((m n : ℝ) + 3)) ^ (1 / 4 : ℝ) ≤ ((680 * 2 : ℝ) * (m n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by norm_num)
        rw [Real.mul_rpow (by positivity) hm_pos.le] at h2
        have h3 : (680 * 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (680 * 2 : ℝ) := by
          calc (680 * 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (680 * 2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 680 * 2 := Real.rpow_one _
        have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        linarith
      have hlog2 : Real.log (2 + 2 + ((m n : ℝ) + 1)) ≤ 4 * (6 : ℝ) * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_rpow_div (show 0 ≤ 2 + 2 + ((m n : ℝ) + 1) by linarith)
          (by norm_num : (0 : ℝ) < 1 / 4)
        have h2 : (2 + 2 + ((m n : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ ((6 : ℝ) * (m n : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hm_pos.le] at h2
        have h3 : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 := by
          calc (6 : ℝ) ^ (1 / 4 : ℝ) ≤ (6 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 6 := Real.rpow_one _
        have hmq_le : (m n : ℝ) ^ (1 / 4 : ℝ) ≤ (m n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        have h4 : (2 + 2 + ((m n : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ 6 * (m n : ℝ) ^ (1 / 2 : ℝ) :=
          h2.trans (mul_le_mul h3 hmq_le (by positivity) (by norm_num))
        linarith
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
      have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hl1
      have hA_sq : (Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3))) ^ 2 ≤
          A0 ^ 2 * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsum : Real.log (l : ℝ) + Real.log (680 * ((m n : ℝ) + 3)) ≤ A0 * (m n : ℝ) ^ (1 / 4 : ℝ) := by
          dsimp [A0]; nlinarith
        have hsq := pow_le_pow_left₀ (add_nonneg hlogl_nn (Real.log_nonneg (by linarith))) hsum 2
        rw [mul_pow, ← Real.rpow_natCast ((m n : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at hsq
        norm_num at hsq; exact hsq
      have hP_m : ‖Pstar χ (V x (v n))‖ ≤
          (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (6 : ℝ) + 10) * (m n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (l : ℝ) / 2 ≤ (Real.log (l : ℝ) / 2) * (m n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        have h2 : (10 : ℝ) ≤ 10 * (m n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        have h3 : 0 ≤ 4 * (6 : ℝ) * (m n : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
      have hQ_m : ‖Q a h t (V x (v n))‖ ≤ (4 * B) / (m n : ℝ) ^ 2 := by
        rw [V, Q_line]
        have hb := hB (t - v n) (x - 1 / 2)
          (by rw [abs_le, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; constructor <;> linarith [hx.1, hx.2])
        have hsq : (m n : ℝ) ^ 2 / 4 ≤ 1 + (t - v n) ^ 2 := by
          have h1 : ((m n : ℝ) / 2) ^ 2 ≤ |t - v n| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hvt 2
          rw [sq_abs] at h1
          linarith
        apply hb.trans
        rw [← div_eq_mul_inv B, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hsq hB0]
      change ‖Pstar χ (V x (v n)) * Q a h t (V x (v n))‖ ≤ _
      rw [norm_mul]
      refine (mul_le_mul hP_m hQ_m (norm_nonneg _) (by positivity)).trans_eq ?_
      have hpow : (m n : ℝ) ^ (1 / 2 : ℝ) * ((m n : ℝ) ^ (2 : ℕ))⁻¹ = (m n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (m n : ℝ) 2, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
        norm_num
      rw [div_eq_mul_inv (4 * B)]
      linear_combination ((4 * B) * (3000 * A0 ^ 2 + Real.log (l : ℝ) / 2 + 4 * (6 : ℝ) + 10)) * hpow
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(2 : ℝ) - (-1)| = 3 := by norm_num
    rw [hlen] at hint
    exact hint.trans_eq (by dsimp [C_hor]; ring)
  have hR_int : Integrable (fun y : ℝ => F (V 2 y)) := weightedStarL_right_int χ hχ ha ha1 hh t
  have hR_re_int : Integrable (fun y : ℝ => (F (V 2 y)).re) := hR_int.re
  have hfold : ∀ n : ℕ,
      I * (∫ y in -(Y n)..(Y n), F (V 2 y)) -
        I * (∫ y in -(Y n)..(Y n), F (V (-1) y)) =
        2 * I * ((∫ y in -(Y n)..(Y n), (F (V 2 y)).re : ℝ) : ℂ) := by
    intro n
    have hL_eq : (∫ y in -(Y n)..(Y n), F (V (-1) y)) =
        -(∫ y in -(Y n)..(Y n), starRingEnd ℂ (F (V 2 y))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hv : V (-1) y = 1 - starRingEnd ℂ (V 2 y) := by rw [V_one_sub_conj]; norm_num
      dsimp only [F]
      rw [hv, weightedStarL_one_sub_conj χ hprim hχ]
    rw [hL_eq, mul_neg, sub_neg_eq_add, ← mul_add]
    have h1 : IntervalIntegrable (fun y : ℝ => F (V 2 y)) volume (-(Y n)) (Y n) :=
      hR_int.intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ => starRingEnd ℂ (F (V 2 y))) volume (-(Y n)) (Y n) :=
      (hR_int.norm.mono'
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hR_int.aestronglyMeasurable)
        (ae_of_all _ fun y => by simp)).intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2]
    have hadd : ∀ y : ℝ, F (V 2 y) + starRingEnd ℂ (F (V 2 y)) =
        ((2 * (F (V 2 y)).re : ℝ) : ℂ) := fun y => by
      have := Complex.add_conj (F (V 2 y)); push_cast at this ⊢; exact this
    simp_rw [hadd, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have sumlim : Tendsto (fun n => ∑ r ∈ zeroCut χ hχ (Y n),
      mult χ r * (majorant a h (t - r.1.im : ℝ)).re) atTop
      (𝓝 (∑' r : Zeros χ, mult χ r * (majorant a h (t - r.1.im : ℝ)).re)) :=
    (summable_majorant_zeros_chi χ hprim hχ hLine ha ha1 hh t).hasSum.comp
      (cut_tendsto χ hprim hχ hLine hY)
  have hv_re : Tendsto (fun n => ∫ y in -(Y n)..(Y n), (F (V 2 y)).re) atTop
      (𝓝 (∫ y : ℝ, (F (V 2 y)).re)) :=
    intervalIntegral_tendsto_integral hR_re_int (tendsto_neg_atTop_atBot.comp hY) hY
  have h1 : Tendsto (fun n => (H (-(Y n)) - H (Y n)).im) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => H (-(Y n)) - H (Y n)) atTop (𝓝 0) := by
      simpa using (hor (fun n => -Y n) (fun _ => Or.inr rfl)).sub (hor Y (fun _ => Or.inl rfl))
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp h0
  have h_lhs : Tendsto (fun n =>
      ((H (-(Y n)) - H (Y n)).im + 2 * ∫ y in -(Y n)..(Y n), (F (V 2 y)).re) / (2 * Real.pi))
      atTop (𝓝 ((vertical 2 F).re / Real.pi)) := by
    have hnum := h1.add (hv_re.const_mul 2)
    have hdiv := hnum.div_const (2 * Real.pi)
    have hlim_eq : (0 + 2 * ∫ y : ℝ, (F (V 2 y)).re) / (2 * Real.pi) = (vertical 2 F).re / Real.pi := by
      have hint_re : (vertical 2 F).re = ∫ y : ℝ, (F (V 2 y)).re := (integral_re hR_int).symm
      rw [hint_re]; field_simp [Real.pi_ne_zero]; ring
    rwa [hlim_eq] at hdiv
  have hseq_eq : (fun n =>
      ((H (-(Y n)) - H (Y n)).im + 2 * ∫ y in -(Y n)..(Y n), (F (V 2 y)).re) / (2 * Real.pi)) =
      fun n => ∑ r ∈ zeroCut χ hχ (Y n), mult χ r * (majorant a h (t - r.1.im : ℝ)).re := by
    ext n
    have hrect := Q_starL_residues χ hprim hχ hLine ha hh t (hY_pos n)
      (fun p hp1 hp2 hpim => by
        have h := (hgood n p.re p.im (by linarith) hp2 hpim).1
        rwa [Complex.re_add_im] at h)
    have hbd : rectBdInt (-1) 2 (-(Y n)) (Y n) F =
        (H (-(Y n)) - H (Y n)) + 2 * I * ((∫ y in -(Y n)..(Y n), (F (V 2 y)).re : ℝ) : ℂ) := by
      dsimp only [rectBdInt, H, V]
      have hf := hfold n
      dsimp only [V] at hf
      linear_combination hf
    rw [hbd] at hrect
    have him := congrArg Complex.im hrect
    simp only [add_im, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
    rw [Complex.sub_im]
    linarith
  rw [hseq_eq] at h_lhs
  have heq := tendsto_nhds_unique sumlim h_lhs
  rw [heq]
  ring

private lemma archChi_int {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t x : ℝ)
    (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
    Integrable (fun y => archChi χ (V x y) * Q a h t (V x y)) := by
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  apply good_integral_chi ha ha1 hh t ⟨by linarith [hx.1], hx.2⟩ _ (by positivity)
    (archChi_norm_strip χ hx)
  apply continuous_iff_continuousAt.mpr
  intro y
  have hv : Continuous (V x) := by unfold V; fun_prop
  exact (archChi_diff χ (s := V x y) (by simp [V]; linarith [hx.1])).continuousAt.comp hv.continuousAt

private lemma Lld_int {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (hχ : χ ≠ 1)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    Integrable (fun y => (deriv (DirichletCharacter.LFunction χ) (V 2 y) /
      DirichletCharacter.LFunction χ (V 2 y)) * Q a h t (V 2 y)) := by
  refine good_integral_chi (P := fun s => deriv (DirichletCharacter.LFunction χ) s /
    DirichletCharacter.LFunction χ s) ha ha1 hh t (by norm_num : (2 : ℝ) ∈ Icc (-1 : ℝ) 2) ?_
    (by norm_num : (0 : ℝ) ≤ 4)
    (fun y => (norm_logDeriv_LFunction_of_three_halves_le χ (s := V 2 y)
      (by simp [V]; norm_num)).trans (by linarith [growth_ge y]))
  have hv : Continuous (V 2) := by unfold V; fun_prop
  have hdL := DirichletCharacter.differentiable_LFunction hχ
  exact ((hdL.deriv.continuous.comp hv).div (hdL.continuous.comp hv) fun y =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [V]))

private lemma rectangle_limit_chi {F : ℂ → ℂ} {l_end r_end B : ℝ} {c : ℂ} (hlr : l_end ≤ r_end)
    (hL : Integrable (fun y => F (V l_end y))) (hR : Integrable (fun y => F (V r_end y)))
    (hb : ∀ x ∈ Icc l_end r_end, ∀ y : ℝ, 1 ≤ |y| → ‖F (V x y)‖ ≤ B * decay y)
    (hr : ∀ Y : ℝ, 1 < Y → rectBdInt l_end r_end (-Y) Y F = c) :
    I * vertical r_end F - I * vertical l_end F = c := by
  let H := fun y : ℝ => ∫ x in l_end..r_end, F (V x y)
  have hlim (v : ℝ → ℝ) (hv : ∀ y, |v y| = |y|) : Tendsto (fun y => H (v y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun y => B * decay y * |r_end - l_end|)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hlr] at hx
      simpa only [decay, hv] using hb x ⟨hx.1.le, hx.2⟩ (v y) (by rw [hv]; exact hy.trans (le_abs_self _))
    · simpa using (decay_limit.const_mul B).mul_const |r_end - l_end|
  have hl := intervalIntegral_tendsto_integral hL tendsto_neg_atTop_atBot tendsto_id
  have hu := intervalIntegral_tendsto_integral hR tendsto_neg_atTop_atBot tendsto_id
  have lim := ((((hlim Neg.neg abs_neg).sub (hlim id (fun _ => rfl))).add (hu.const_mul I)).sub (hl.const_mul I))
  apply tendsto_nhds_unique (l := atTop) (f := fun _ : ℝ => c) _ tendsto_const_nhds
  apply Tendsto.congr' _ (by simpa [vertical] using lim)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy using hr y hy

private lemma archChi_shift {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    vertical 2 (fun s => archChi χ s * Q a h t s) =
      vertical (1 / 2) (fun s => archChi χ s * Q a h t s) := by
  obtain ⟨B, hB, hQ⟩ := Q_decay ha ha1 hh t
  have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  let F := fun s => archChi χ s * Q a h t s
  have h := rectangle_limit_chi (F := F) (l_end := 1 / 2) (r_end := 2)
    (B := (Real.log (l : ℝ) / 2 + 10) * B) (c := 0) (by norm_num)
    (archChi_int χ ha ha1 hh t _ (by norm_num)) (archChi_int χ ha ha1 hh t _ (by norm_num))
    (fun x hx y _ => by
      rw [show ‖F (V x y)‖ = _ from norm_mul _ _, ← decay_growth]
      exact (mul_le_mul (archChi_norm_strip χ hx y) (hQ x ⟨by linarith [hx.1], hx.2⟩ y)
        (norm_nonneg _) (mul_nonneg (by positivity) (by linarith [growth_ge y]))).trans_eq (by ring))
    (fun Y _ => by
      have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨1 / 2, -Y⟩ ⟨2, Y⟩ (by
        intro s hs
        have hx := hs.1
        change s.re ∈ uIcc (1 / 2 : ℝ) 2 at hx
        rw [uIcc_of_le (by norm_num)] at hx
        exact ((archChi_diff χ (by linarith [hx.1] : 0 < s.re)).mul (Q_entire ha hh t s)).differentiableWithinAt)
      exact H)
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h)

private noncomputable def primesChi {l : ℕ} (χ : DirichletCharacter ℂ l) (a h t : ℝ) :=
  ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
    ((weight a h (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
      (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) *
    ((n : ℂ) ^ (-(t : ℂ) * I))

private lemma prime_right_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    vertical 2 (fun s => (deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) * Q a h t s) = -(2 * (Real.pi : ℂ)) * primesChi χ a h t := by
  unfold primesChi
  rw [← prime_integral_chi χ ha ha1 hh t]
  unfold vertical
  rw [← integral_sub_left_eq_self (fun y : ℝ =>
    (deriv (DirichletCharacter.LFunction χ) (V 2 y) /
      DirichletCharacter.LFunction χ (V 2 y)) * Q a h t (V 2 y)) volume t]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [V, Q_line]
  norm_num [W, rightLine, sub_sub_cancel]
  exact mul_comm _ _

private lemma explicit_formula_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (1 / 2 : ℝ) * (∑' r : Zeros χ, mult χ r * (majorant a h (t - r.1.im : ℝ)).re) =
      -(primesChi χ a h t).re +
        (vertical (1 / 2) (fun s => archChi χ s * Q a h t s)).re / (2 * Real.pi) := by
  rw [contour_limit_chi χ hprim hχ hLine ha ha1 hh t]
  have hsplit : vertical 2 (weightedStarL χ a h t) =
      -(2 * (Real.pi : ℂ)) * primesChi χ a h t +
        vertical (1 / 2) (fun s => archChi χ s * Q a h t s) := by
    rw [← archChi_shift χ ha ha1 hh t, ← prime_right_chi χ ha ha1 hh t]
    unfold vertical
    let U := fun y => (deriv (DirichletCharacter.LFunction χ) (V 2 y) /
      DirichletCharacter.LFunction χ (V 2 y)) * Q a h t (V 2 y)
    let G := fun y => archChi χ (V 2 y) * Q a h t (V 2 y)
    have hU : Integrable U := Lld_int χ hχ ha ha1 hh t
    have hG : Integrable G := archChi_int χ ha ha1 hh t 2 (by norm_num)
    calc _ = ∫ y : ℝ, U y + G y := integral_congr_ae (ae_of_all _ fun y => by
           have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
             (s := V 2 y) (by simp [V])
           dsimp only [weightedStarL, U, G]
           rw [Pstar_eq_right χ hχ (by simp [V]) hLne]; ring)
         _ = _ := integral_add hU hG
  rw [hsplit, add_re, neg_mul, neg_re, mul_re]
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, mul_im]
  field_simp [Real.pi_ne_zero]
  ring

private noncomputable def Mval (a h x : ℝ) := (majorant a h x).re
private noncomputable def err (a h : ℝ) := 1 + (1 - L h a) / h ^ 2
private noncomputable def mass (a h : ℝ) := ∫ x : ℝ, Mval a h x
private noncomputable def dtChi (l : ℕ) (t : ℝ) := Real.log ((l : ℝ) * (2 + |t|))

private lemma m_nonneg {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (x : ℝ) :
    0 ≤ Mval a h x := by
  obtain ⟨_, _, _, _, _, _, H⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  unfold Mval
  rw [majorant_real ha, ofReal_re]
  apply le_trans _ ((H a h ha ha1 hh).1 x)
  apply Real.log_nonneg ((one_le_div (by positivity)).mpr _)
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]

private lemma m_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) :
    Integrable (Mval a h) := by
  obtain ⟨B, hB⟩ := majorant_strip ha (by linarith) hh 0
  have hc := Complex.continuous_re.comp ((majorant_entire ha hh).continuous.comp Complex.continuous_ofReal)
  apply (integrable_inv_one_add_sq.const_mul B).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun x => (Complex.abs_re_le_norm _).trans (by simpa using hB x 0 le_rfl)

private lemma m_log_bound {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (x : ℝ) :
    Mval a h x * Real.log (1 + |x|) ≤ Mval a h x + 64 * err a h * decay x := by
  have hm := m_nonneg ha ha1 hh x
  have he : 0 ≤ err a h := by
    unfold err; exact add_nonneg zero_le_one (div_nonneg (by linarith [L_nonpos ha hh]) (sq_nonneg _))
  have hdec : 0 ≤ decay x := by unfold decay; positivity
  by_cases hx : |x| ≤ 1
  · have hl := Real.log_le_log (by positivity : 0 < 1 + |x|) (show 1 + |x| ≤ 2 by linarith)
    have hl1 : Real.log (1 + |x|) ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left hl1 hm, mul_nonneg (show 0 ≤ 64 * err a h by positivity) hdec]
  · have htail := majorant_tail ha (by linarith) hh (x : ℂ)
    simp only [ofReal_re, ofReal_im, abs_zero, mul_zero, Real.exp_zero] at htail
    have hs : x ^ 2 * Mval a h x ≤ 8 * err a h := by
      apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg x)).trans
      unfold err; convert htail using 1; ring
    have hq : (1 + |x|) ^ 2 ≤ 4 * x ^ 2 := by
      nlinarith [sq_abs x, mul_nonneg (by linarith : 0 ≤ |x| - 1) (by positivity : 0 ≤ 3 * |x| + 1)]
    have hb : Mval a h x ≤ 32 * err a h * (1 + |x|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hq hm, hs]
    have hlog := Real.log_le_rpow_div (show 0 ≤ 1 + |x| by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    change Real.log (1 + |x|) ≤ growth x / (1 / 2) at hlog
    have H := mul_le_mul hb hlog (Real.log_nonneg (by linarith [abs_nonneg x])) (by positivity)
    rw [← decay_growth]
    linarith only [H, hm]

private lemma archChi_central_re {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (t x : ℝ) :
    (archChi χ (V (1 / 2) (t - x))).re ≤ dtChi l t / 2 + 5 + Real.log (1 + |x|) / 2 := by
  set s := V (1 / 2) (t - x)
  have hs_pos : 0 < s.re := by simp [s, V]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hdt_split : dtChi l t = Real.log (l : ℝ) + Real.log (2 + |t|) :=
    Real.log_mul hl_pos.ne' (by positivity)
  have hpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hmain : ∀ z : ℂ, 1 / 4 ≤ z.re → 1 + ‖z‖ ≤ (2 + |t|) * (1 + |x|) →
      ((Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * Complex.digamma z).re ≤ dtChi l t / 2 + 5 + Real.log (1 + |x|) / 2 := by
    intro z hz hzn
    have hD := (Complex.re_le_norm _).trans (digamma_log_bound hz)
    simp only [sub_re, ofReal_re] at hD
    have hl := Real.log_le_log (by positivity) hzn
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    simp only [add_re, sub_re, div_ofNat_re, ofReal_re, mul_re, one_div, inv_re, re_ofNat, im_ofNat,
      inv_im, neg_zero, zero_div, zero_mul, sub_zero]
    norm_num [Complex.normSq_apply] at *
    linarith
  have hs_norm : ‖s‖ ≤ 1 / 2 + |t - x| := by
    have ht := norm_add_le ((1 / 2 : ℝ) : ℂ) (((t - x : ℝ) : ℂ) * I)
    simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
    simpa [s, V] using ht
  rcases χ.even_or_odd with heven | hodd
  · rw [(archChi_eq_digamma χ hs_pos).1 heven]
    refine hmain (s / 2) (by simp [s, V, div_ofNat_re]; norm_num) ?_
    rw [norm_div, Complex.norm_ofNat]
    nlinarith [abs_sub t x, mul_nonneg (abs_nonneg t) (abs_nonneg x), abs_nonneg x, abs_nonneg t]
  · rw [(archChi_eq_digamma χ hs_pos).2 hodd]
    refine hmain ((s + 1) / 2) (by simp [s, V, div_ofNat_re]; norm_num) ?_
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le s (1 : ℂ)
    rw [norm_one] at h1
    nlinarith [abs_sub t x, mul_nonneg (abs_nonneg t) (abs_nonneg x), abs_nonneg x, abs_nonneg t]

private lemma archChi_estimate {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (vertical (1 / 2) (fun s => archChi χ s * Q a h t s)).re / (2 * Real.pi) ≤
      dtChi l t * ((2 - a) / 2 + (-L h a) / h) + 12 * (1 + (-L h a) / h) +
        16 * err a h * (∫ x, decay x) := by
  let F := fun y : ℝ => archChi χ (V (1 / 2) y) * Q a h t (V (1 / 2) y)
  have hF : Integrable F := archChi_int χ ha ha1 hh t _ (by norm_num)
  let G := fun x : ℝ => (F (t - x)).re
  have hG : Integrable G := by
    have H : Integrable (fun x : ℝ => F (t - x)) := by
      simpa [sub_eq_add_neg] using (hF.comp_add_left t).comp_neg
    exact H.re
  have eqn : (vertical (1 / 2) (fun s => archChi χ s * Q a h t s)).re = ∫ x, G x := by
    have E : (∫ y, (F y).re) = (∫ y, F y).re := integral_re hF
    change (∫ y, F y).re = _
    rw [← E]
    exact (integral_sub_left_eq_self (fun y => (F y).re) volume t).symm
  have hmi := m_int ha ha1 hh
  have hraw : (vertical (1 / 2) (fun s => archChi χ s * Q a h t s)).re ≤
      (dtChi l t / 2 + 6) * mass a h + 32 * err a h * (∫ x, decay x) := by
    rw [eqn, mass, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hmi.const_mul _) (decay_int.const_mul _)]
    apply integral_mono hG ((hmi.const_mul _).add (decay_int.const_mul _))
    intro x
    have HQ : Q a h t (V (1 / 2) (t - x)) = (Mval a h x : ℂ) := by
      rw [V, Q_line]
      simp only [sub_self, ofReal_zero, zero_mul, add_zero, sub_sub_cancel, Mval,
        majorant_real ha, ofReal_re]
    change (archChi χ _ * Q a h t _).re ≤ _
    rw [HQ, Complex.re_mul_ofReal]
    dsimp only [Pi.add_apply]
    have hm := m_nonneg ha ha1 hh x
    linarith only [mul_le_mul_of_nonneg_right (archChi_central_re χ t x) hm,
      m_log_bound ha ha1 hh x, hm]
  have hD : 0 ≤ dtChi l t := by
    unfold dtChi
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast NeZero.one_le
    exact Real.log_nonneg (by nlinarith [abs_nonneg t])
  have hm : mass a h / (4 * Real.pi) ≤ (2 - a) / 2 + (-L h a) / h := by
    change (∫ x : ℝ, (majorant a h x).re) / (4 * Real.pi) ≤ _
    rw [majorant_mass ha ha1 hh]
    gcongr
    linarith [L_nonpos (a := 2) (by norm_num) hh]
  have he : 0 ≤ err a h := by
    exact add_nonneg zero_le_one (div_nonneg (by linarith [L_nonpos ha hh]) (sq_nonneg _))
  have hi : 0 ≤ ∫ x, decay x := integral_nonneg fun x => by unfold decay; positivity
  calc _ ≤ ((dtChi l t / 2 + 6) * mass a h + 32 * err a h * (∫ x, decay x)) / (2 * Real.pi) :=
           div_le_div_of_nonneg_right hraw (by positivity)
       _ = (dtChi l t + 12) * (mass a h / (4 * Real.pi)) + (16 * err a h * (∫ x, decay x)) / Real.pi := by ring
       _ ≤ (dtChi l t + 12) * ((2 - a) / 2 + (-L h a) / h) + 16 * err a h * (∫ x, decay x) := by
           apply add_le_add (mul_le_mul_of_nonneg_left hm (by linarith))
           exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
       _ ≤ _ := by linarith only [ha]

private lemma line_log_Kchi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {u t : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x => Real.log ‖Kchi χ (line x t)‖) (archChi χ (line u t)).re u := by
  set z := line u t
  have hr : 0 < z.re := by simp [z, line]; linarith
  have hn := Kchi_ne_zero_of_re_pos χ hr
  let f := fun w : ℂ => Kchi χ (1 / 2 + w + (t : ℂ) * I)
  have he (x : ℝ) : f x = Kchi χ (line x t) := by simp [f, line]
  have hd : HasDerivAt f (deriv (Kchi χ) z) (u : ℂ) := by
    have hi := (((hasDerivAt_id' (u : ℂ)).const_add (1 / 2)).add_const ((t : ℂ) * I))
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hz_eq : (1 / 2 : ℂ) + (u : ℂ) + (t : ℂ) * I = z := by simp [z, line]
    have H : DifferentiableAt ℂ (Kchi χ) ((1 / 2 : ℂ) + (u : ℂ) + (t : ℂ) * I) := by
      rw [hz_eq]
      exact (differentiableOn_Kchi_rightHalf χ).differentiableAt (hopen.mem_nhds hr)
    rw [← hz_eq]
    simpa [f, Function.comp_def] using H.hasDerivAt.comp (u : ℂ) hi
  have hfne : f u ≠ 0 := (he u).symm ▸ hn
  have H := ((hd.comp_ofReal.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfne))).div_const 2)
  convert H using 1
  · funext x
    rw [Real.log_pow, he]; ring
  · rw [← logDeriv_Kchi_eq χ hr, show Kchi χ z = f u from (he u).symm,
      Complex.div_re, ← Complex.sq_norm, real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
    ring

private lemma Kchi_growth {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (2 - a) / 2 * dtChi l t - 14 ≤ Real.log ‖Kchi χ (line 2 t) / Kchi χ (line a t)‖ := by
  let f (x : ℝ) := Real.log ‖Kchi χ (line x t)‖
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hdt_split : dtChi l t = Real.log (l : ℝ) + Real.log (2 + |t|) :=
    Real.log_mul hl_pos.ne' (by positivity)
  have hb (u : ℝ) (hu : 0 ≤ u) : dtChi l t / 2 - 7 ≤ deriv f u := by
    set s := line u t
    have hs_pos : 0 < s.re := by simp [s, line]; linarith
    rw [show deriv f u = (archChi χ s).re from (line_log_Kchi χ hu).deriv]
    have hlow : ∀ z : ℂ, 1 / 4 ≤ z.re → z.im = t / 2 →
        dtChi l t / 2 - 7 ≤
          ((Real.log (l : ℝ) : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2 +
            (1 / 2 : ℂ) * Complex.digamma z).re := by
      intro z hz hzim
      have hd := (Complex.abs_re_le_norm _).trans (digamma_log_bound hz)
      simp only [sub_re, ofReal_re, abs_le] at hd
      have hi := Complex.abs_im_le_norm z
      rw [hzim, abs_div, abs_two] at hi
      have hl := Real.log_le_log (by positivity : 0 < 2 + |t|)
        (show 2 + |t| ≤ 2 * (1 + ‖z‖) by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at hl
      simp only [add_re, sub_re, div_ofNat_re, ofReal_re, mul_re, one_div, inv_re, re_ofNat, im_ofNat,
        inv_im, neg_zero, zero_div, zero_mul, sub_zero]
      norm_num [Complex.normSq_apply] at *
      linarith [hd.1, Real.log_two_lt_d9, log_pi_le_7_5]
    rcases χ.even_or_odd with heven | hodd
    · rw [(archChi_eq_digamma χ hs_pos).1 heven]
      exact hlow (s / 2) (by simp [s, line, div_ofNat_re]; linarith) (by simp [s, line])
    · rw [(archChi_eq_digamma χ hs_pos).2 hodd]
      exact hlow ((s + 1) / 2) (by simp [s, line, div_ofNat_re]; linarith) (by simp [s, line])
  have hD := (convex_Icc a (2 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x hx => (line_log_Kchi χ (t := t) (ha.le.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (line_log_Kchi χ (t := t) (ha.le.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
    (fun x hx => hb x (ha.le.trans (interior_subset hx).1))
    a (left_mem_Icc.mpr (by linarith)) 2 (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp only [f] at hD
  have hK2 : ‖Kchi χ (line 2 t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Kchi_ne_zero_of_re_pos χ (by simp [line]; norm_num))
  have hKa : ‖Kchi χ (line a t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Kchi_ne_zero_of_re_pos χ (by simp [line]; linarith))
  rw [norm_div, Real.log_div hK2 hKa]
  linarith

private lemma L_lower_chi {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (line 2 t)‖ :=
  quarter_le_norm_LFunction_of_two_le_re χ (by simp [line])

private theorem finished
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (a h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < a → a ≤ 1 → 0 < h →
      -Real.log ‖DirichletCharacter.LFunction χ (line a t)‖ ≤
        dtChi l t * (-L h a) / h - (primesChi χ a h t).re +
          C * (1 + (-L h a) / h + (1 - L h a) / h ^ 2) := by
  let J : ℝ := ∫ x, decay x
  have hJ : 0 ≤ J := integral_nonneg fun x => by unfold decay; positivity
  refine ⟨30 + 16 * J, by positivity, fun l _ χ a h t hl hprim ha ha1 hh => ?_⟩
  have hχ : χ ≠ 1 := ne_one_of_isPrimitive_of_three_le hl hprim
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    fun s h0 h1 hz => hGRH l χ s h0 h1 hz
  have H := zero_majorization_chi χ hprim hχ hLine ha ha1 hh t
  rw [explicit_formula_chi χ hprim hχ hLine ha ha1 hh t] at H
  have hA := archChi_estimate χ ha ha1 hh t
  have hK := Kchi_growth χ ha ha1 (t := t)
  have hz := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) (L_lower_chi χ t)
  have hc : -(2 : ℝ) ≤ Real.log (1 / 4) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hH := L_nonpos ha hh
  have h1 : 0 ≤ (-L h a) / h := div_nonneg (by linarith) hh.le
  have h2 : 0 ≤ (1 - L h a) / h ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  change _ ≤ dtChi l t * ((2 - a) / 2 + (-L h a) / h) + 12 * (1 + (-L h a) / h) + 16 * err a h * J at hA
  let U := 1 + (-L h a) / h + (1 - L h a) / h ^ 2
  have e1 : 1 ≤ U := by dsimp [U]; linarith
  have e2 : 1 + (-L h a) / h ≤ U := by dsimp [U]; linarith
  have e4 : err a h ≤ U := by dsimp [U, err]; linarith
  have e5 := mul_le_mul_of_nonneg_right e4 hJ
  change _ ≤ dtChi l t * (-L h a) / h - _ + (30 + 16 * J) * U
  simp only [div_eq_mul_inv] at H hA hK hz hc e1 e2 e4 e5 ⊢
  linarith only [H, hA, hK, hz, hc, e1, e2, e5]

end GuinandWeil

end NegMomentsDirichletGW

open NegMomentsDirichletGW in
theorem Conjectures.NegMoments.DirichletGuinandWeilInequality :
open MeasureTheory in (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ), 3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h → let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h))); let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|)); let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0; -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤ Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re + C * (1 + H1 / h + (1 + H1) / h ^ 2) := by
  intro hGRH
  obtain ⟨C, hC, H⟩ := finished hGRH
  refine ⟨C, hC, fun l _ χ η h t hl hprim hη hη1 hh => ?_⟩
  simpa only [line, dtChi, L, E, primesChi, weight, sub_eq_add_neg] using H l χ η h t hl hprim hη hη1 hh
