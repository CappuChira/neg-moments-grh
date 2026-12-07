import Mathlib
import Conjectures.NegMoments.BeurlingSelbergMajorant
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open Complex MeasureTheory Set Filter
open scoped Topology
namespace NegMomentsGW

private noncomputable def sc := dslope Complex.sinh 0

private lemma sc_diff : Differentiable ℂ sc :=
  fun z => ((Complex.differentiable_sinh.analyticAt z).dslope 0).differentiableAt

private lemma mul_sc (w : ℂ) : w * sc w = Complex.sinh w := by
  simpa [sc] using sub_smul_dslope Complex.sinh 0 w

private noncomputable def w (h u : ℝ) (z : ℂ) := (h : ℂ) / 2 * (u + z * I)
private noncomputable def c (h u : ℝ) : ℂ :=
  ((u * h ^ 2 / (Real.cosh (h * u) - 1) : ℝ) : ℂ)
private noncomputable def kernel (h u : ℝ) (z : ℂ) :=
  c h u * sc (w h u z) * sc (w h u (-z))
private noncomputable def majorant (a h : ℝ) (z : ℂ) :=
  ∫ u in Icc a 2, kernel h u z

private lemma kernel_id (h u : ℝ) (z : ℂ) :
    ((u : ℂ)^2 + z^2) * kernel h u z =
      2*(u : ℂ)* (Complex.cosh (h*u) - Complex.cos (h*z)) / (Real.cosh (h*u)-1 : ℝ) := by
  let p := w h u z
  let q := w h u (-z)
  have e : 4 * p * q = (h : ℂ)^2 * ((u : ℂ)^2 + z^2) := by
    dsimp [p,q,w]
    linear_combination (norm := ring_nf) -((h : ℂ)^2*z^2) * Complex.I_sq
  have ep : p + q = (h*u : ℂ) := by dsimp [p,q,w]; ring
  have eq : p - q = (h*z : ℂ)*I := by dsimp [p,q,w]; ring
  have hs : 2 * (Complex.sinh p * Complex.sinh q) =
      Complex.cosh (h*u) - Complex.cos (h*z) := by
    rw [← ep, ← Complex.cosh_mul_I, ← eq, Complex.cosh_add, Complex.cosh_sub]
    ring
  unfold kernel c
  push_cast
  change _ * (_ * sc p * sc q) = _
  rw [← hs, ← mul_sc p, ← mul_sc q]
  linear_combination (norm := ring) -(u : ℂ) * sc p * sc q / (Complex.cosh ((h:ℂ)*u)-1) * e

private lemma kernel_real {u : ℝ} (hu : 0 < u) (h v : ℝ) :
    kernel h u v = ((2 * (u / (u ^ 2 + v ^ 2)) *
      ((Real.cosh (h*u)-Real.cos (h*v))/(Real.cosh (h*u)-1)) : ℝ) : ℂ) := by
  have hn : (u : ℂ)^2 + (v : ℂ)^2 ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < u^2 + v^2))
  apply mul_left_cancel₀ hn
  rw [kernel_id]
  push_cast
  field_simp [hn]

private lemma majorant_real {a : ℝ} (ha : 0 < a) (h v : ℝ) :
    majorant a h v = ((2 * ∫ u in Icc a 2, (u / (u ^ 2 + v ^ 2)) *
      ((Real.cosh (h*u)-Real.cos (h*v))/(Real.cosh (h*u)-1)) : ℝ) : ℂ) := by
  unfold majorant
  rw [← integral_const_mul, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simpa only [mul_assoc] using kernel_real (ha.trans_le hu.1) h v

private noncomputable def dk (h u : ℝ) (z : ℂ) :=
  c h u * (deriv sc (w h u z) * ((h:ℂ)/2*I)) * sc (w h u (-z)) +
    c h u * sc (w h u z) * (deriv sc (w h u (-z)) * (-((h:ℂ)/2*I)))

private lemma kernel_deriv (h u : ℝ) (z : ℂ) :
    HasDerivAt (kernel h u) (dk h u z) z := by
  have hw (x : ℂ) : HasDerivAt (w h u) ((h:ℂ)/2*I) x := by
    unfold w
    simpa using ((((hasDerivAt_id' x).mul_const I).const_add (u : ℂ)).const_mul ((h:ℂ)/2))
  have hp := hw z
  have hm : HasDerivAt (fun y => w h u (-y)) (-((h:ℂ)/2*I)) z := by
    simpa [Function.comp_def] using (hw (-z)).comp z (hasDerivAt_neg z)
  exact (((sc_diff _).hasDerivAt.comp z hp).const_mul _).mul ((sc_diff _).hasDerivAt.comp z hm)

private lemma c_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (c h) (Icc a 2) := by
  unfold c
  exact Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div
    (f := fun u : ℝ => u*h^2) (g := fun u => Real.cosh (h*u)-1) (by fun_prop)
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
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z 1).prod isCompact_Icc).exists_bound_of_continuousOn dcont'
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x u => kernel h u x)
    (F' := fun x u => dk h u x) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun x => (kcont x).aestronglyMeasurable measurableSet_Icc)
    ((kcont z).integrableOn_compact isCompact_Icc)
    ((dcont z).aestronglyMeasurable measurableSet_Icc) ?_
    (integrableOn_const isCompact_Icc.measure_ne_top) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu x hx
    exact hB (x,u) ⟨hx,hu⟩
  · exact .of_forall fun u x _ => kernel_deriv h u x

private noncomputable def D (h u : ℝ) := Real.cosh (h * u) - 1

private noncomputable def E (h u : ℝ) := Real.exp (-(u*h))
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
  convert ((he.const_sub 1).log (sub_pos.mpr (elt hh hu)).ne') using 1 <;> first | rfl | simp [R, mul_div_assoc]


private lemma dform {h u : ℝ} : D h u = (1-E h u)^2 / (2*E h u) := by
  have eqn : Real.exp (h*u) = (E h u)⁻¹ := by simp [E, Real.exp_neg, mul_comm]
  unfold D
  rw [Real.cosh_eq, eqn, show Real.exp (-(h*u)) = E h u by simp [E, mul_comm]]
  field_simp [(ep h u).ne']
  ring


private noncomputable def T (h u : ℝ) := u / D h u
private lemma tc {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (T h) (Icc a 2) := by
  unfold T D
  exact continuousOn_id.div (g := fun u => Real.cosh (h*u)-1) (by fun_prop)
    fun u hu => (dp hh (ha.trans_le hu.1)).ne'

/-- The primitive L h u - h*u*R h u controls the integral uniformly in both endpoints. -/
private lemma tint {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) :
    h^2/2 * (∫ u in Icc a 2, T h u) ≤ 1-L h a := by
  let F := fun u => L h u - h*u*R h u
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt F (h^2/2 * T h u) u := by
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
  have hx := Real.add_one_le_exp (a*h)
  have invq : Real.exp (a*h) = (E h a)⁻¹ := by simp [E, Real.exp_neg]
  rw [invq, ← one_div, le_div_iff₀ (ep h a)] at hx
  have hr1 : h*a*R h a ≤ 1 := by
    unfold R
    rw [← mul_div_assoc, div_le_one (sub_pos.mpr (elt hh ha))]
    nlinarith
  dsimp [F] at eqn
  linarith [mul_nonneg (mul_nonneg hh.le (by norm_num : (0:ℝ) ≤ 2)) hr]


private lemma cos_bound (v : ℂ) : ‖Complex.cos v‖ ≤ Real.exp |v.im| := by
  have he := norm_add_le (Complex.exp (v*I)) (Complex.exp (-v*I))
  rw [← Complex.two_cos, norm_mul, Complex.norm_ofNat, Complex.norm_exp_mul_I,
    Complex.norm_exp_mul_I, Complex.neg_im, neg_neg] at he
  linarith [Real.exp_le_exp.mpr (le_abs_self v.im),
    Real.exp_le_exp.mpr (neg_le_abs v.im)]

private lemma den_bound (u : ℝ) (z : ℂ) : z.re^2 ≤ ‖(u : ℂ)^2 + z^2‖ := by
  have e : (u : ℂ)^2 + z^2 = (u + z*I)*(u-z*I) := by
    linear_combination (norm := ring_nf) z^2 * Complex.I_sq
  have hp := Complex.abs_im_le_norm ((u : ℂ) + z*I)
  have hm := Complex.abs_im_le_norm ((u : ℂ) - z*I)
  simp at hp hm
  rw [e,norm_mul,← sq_abs z.re,sq]
  exact mul_le_mul hp hm (abs_nonneg _) (norm_nonneg _)

private lemma kernel_tail {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (z : ℂ) :
    z.re^2 * ‖kernel h u z‖ ≤ 2*u + (2*(1 + Real.exp (h*|z.im|))) * T h u := by
  let d := D h u
  have hd : 0 < d := dp hh hu
  let v := Complex.cos (h*z)
  have hv : ‖v‖ ≤ Real.exp (h*|z.im|) := by
    simpa [v,abs_mul,abs_of_pos hh] using cos_bound (h*z)
  have hn : ‖((Real.cosh (h*u) : ℝ) : ℂ) - v‖ ≤ d + (1+Real.exp (h*|z.im|)) := by
    have e : ((Real.cosh (h*u) : ℝ) : ℂ) - v = (d : ℂ) + (1-v) := by
      dsimp [d,D]; push_cast; ring
    rw [e]
    have h1 := norm_add_le (d : ℂ) (1-v)
    have h2 := norm_sub_le (1 : ℂ) v
    simp only [Complex.norm_real,Real.norm_eq_abs, abs_of_pos hd, norm_one] at h1 h2
    linarith
  calc
    _ ≤ ‖((u:ℂ)^2+z^2)*kernel h u z‖ := by
      rw [norm_mul]; gcongr; exact den_bound u z
    _ = 2*u * ‖((Real.cosh (h*u) : ℝ) : ℂ) - v‖ / d := by
      rw [kernel_id,norm_div,norm_mul,norm_mul]
      change _ / ‖(d:ℂ)‖ = _
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd, abs_of_pos hu,Complex.norm_ofNat, v, Complex.ofReal_cosh,Complex.ofReal_mul]
    _ ≤ 2*u*(d+(1+Real.exp (h*|z.im|)))/d := by gcongr
    _ = _ := by change _ = 2*u+_*(u/d); field_simp

private lemma majorant_tail {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) (z : ℂ) :
    z.re^2 * ‖majorant a h z‖ ≤ 8 + 4 * (1 + Real.exp (h*|z.im|)) * (1-L h a)/h^2 := by
  let b := 2*(1+Real.exp (h*|z.im|))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc := c_cont ha hh
  have hsc := sc_diff.continuous
  have hk : ContinuousOn (fun u => kernel h u z) (Icc a 2) := by
    unfold kernel w
    fun_prop
  have ht := (tc ha hh).integrableOn_compact (μ := volume) isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => (4:ℝ)) (Icc a 2) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have have_int : (∫ u in Icc a 2, z.re^2 * ‖kernel h u z‖) ≤
      ∫ u in Icc a 2, 4 + b*T h u := by
    apply setIntegral_mono_on ((hk.norm.integrableOn_compact isCompact_Icc).const_mul _)
      (hconst.add (ht.const_mul b)) measurableSet_Icc
    intro u hu
    exact (kernel_tail (ha.trans_le hu.1) hh z).trans (by dsimp [b]; linarith [hu.2])
  rw [integral_const_mul,integral_add hconst (ht.const_mul b),integral_const_mul] at have_int
  have e : (∫ _u in Icc a 2, (4:ℝ)) = (2-a)*4 := by
    simp [Real.volume_real_Icc_of_le ha2]
  rw [e] at have_int
  have hti : (∫ u in Icc a 2, T h u) ≤ 2*(1-L h a)/h^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hh)]
    linarith only [tint ha ha2 hh]
  calc
    _ ≤ z.re^2 * ∫ u in Icc a 2, ‖kernel h u z‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg _)
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hti hb
      dsimp [b] at H have_int
      simp only [div_eq_mul_inv] at H ⊢
      linarith only [H,have_int,ha]

private lemma L_nonpos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : L h a ≤ 0 :=
  Real.log_nonpos (sub_pos.mpr (elt hh ha)).le (sub_le_self _ (ep h a).le)

private lemma majorant_strip {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h)
    (s : ℝ) : ∃ B : ℝ, ∀ x v : ℝ, |v| ≤ |s| →
      ‖majorant a h (x + v * I)‖ ≤ B * (1+x^2)⁻¹ := by
  let M := 8 + 4*(1+Real.exp (h*|s|))*(1-L h a)/h^2
  let f := fun p : ℝ × ℝ => majorant a h (p.1 + p.2*I)
  have hc := (majorant_entire ha hh).continuous
  have hc' : Continuous f := by unfold f; fun_prop
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Icc (-1:ℝ) 1) ×ˢ (Icc (-|s|) |s|)) hc'.continuousOn
  refine ⟨max A M + M, fun x v hv => ?_⟩
  have hL := L_nonpos ha hh
  have hm : x^2 * ‖majorant a h (x + v*I)‖ ≤ M := by
    have ht := majorant_tail ha ha2 hh ((x:ℂ)+(v:ℂ)*I)
    simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,zero_add] at ht
    apply ht.trans
    dsimp [M]
    gcongr; linarith
  have hn : ‖majorant a h (x + v*I)‖ ≤ max A M := by
    by_cases hx : |x| ≤ 1
    · exact le_max_of_le_left (hA (x,v) ⟨abs_le.mp hx,abs_le.mp hv⟩)
    · apply le_max_of_le_right
      exact (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_abs x] : 1 ≤ x^2)).trans hm
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

private lemma shift {F : ℂ → ℂ} (hf : Differentiable ℂ F) {s B : ℝ}
    (hb : ∀ x v : ℝ, |v| ≤ |s| → ‖F (x+v*I)‖ ≤ B*(1+x^2)⁻¹) :
    (∫ x : ℝ, F (x+s*I)) = ∫ x : ℝ, F x := by
  have lineint (v : ℝ) (hv : |v| ≤ |s|) : Integrable (fun x : ℝ => F (x+v*I)) := by
    have hc := hf.continuous
    exact (integrable_inv_one_add_sq.const_mul B).mono'
      (show Continuous (fun x : ℝ => F (x+v*I)) by fun_prop).aestronglyMeasurable
      (.of_forall fun x => hb x v hv)
  have hlow : Integrable (fun x : ℝ => F x) := by simpa using lineint 0 (by simp)
  let V := fun x : ℝ => ∫ v in (0:ℝ)..s, F (x+v*I)
  have bound (x : ℝ) : ‖V x‖ ≤ B*(1+x^2)⁻¹*|s| := by
    unfold V
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (fun v hv => hb x v (by
        rcases le_total 0 s with hs | hs
        · rw [uIoc_of_le hs] at hv
          simpa [abs_of_nonneg hs,abs_of_nonneg hv.1.le] using hv.2
        · rw [uIoc_of_ge hs] at hv
          simpa [abs_of_nonpos hs,abs_of_nonpos hv.2] using neg_le_neg hv.1.le))
  have hvlim : Tendsto (fun x : ℝ => B*(1+x^2)⁻¹*|s|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atTop hsq)).const_mul B).mul_const |s|
  have vr : Tendsto V atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) bound hvlim)
  have vl : Tendsto (fun x => V (-x)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun x => by simpa using bound (-x)) hvlim)
  have hl := intervalIntegral_tendsto_integral hlow tendsto_neg_atTop_atBot tendsto_id
  have hr := intervalIntegral_tendsto_integral (lineint s le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hl.sub hr).add (vr.const_smul I)).sub (vl.const_smul I))
  have he (x : ℝ) := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨-x,0⟩ ⟨x,s⟩ hf.differentiableOn
  have hzero : Tendsto (fun x : ℝ => (0:ℂ)) atTop (𝓝 ((∫ x : ℝ, F x)-(∫ x : ℝ, F (x+s*I)))) := by
    apply Tendsto.congr (fun x => ?_) (by simpa using hlim)
    simpa [V] using he x
  exact (sub_eq_zero.mp (tendsto_nhds_unique hzero tendsto_const_nhds)).symm

private noncomputable def phase (y : ℝ) (z : ℂ) := Complex.exp (-I*y*z)
private noncomputable def spectrum (a h y : ℝ) :=
  if |y| ≤ h then 2*Real.pi*∫ u in Icc a 2,
    Real.sinh ((h-|y|)*u)/(Real.cosh (h*u)-1) else 0
private lemma phase_line (x v y : ℝ) :
    phase y (x+v*I) = (Real.exp (y*v) : ℂ)*phase y x := by
  unfold phase
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (norm := ring_nf) -((y:ℂ)*v)*Complex.I_sq

private lemma phase_real (y x : ℝ) : ‖phase y x‖ = 1 := by
  simp [phase,Complex.norm_exp]

private lemma shifted_fourier {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h)
    (s y : ℝ) :
    (∫ x : ℝ, majorant a h (x+s*I)*phase y x) =
      (Real.exp (-(y*s)) : ℂ) * (spectrum a h y : ℂ) := by
  let F := fun z => majorant a h z * phase y z
  have hf : Differentiable ℂ F := by
    have hm := majorant_entire ha hh
    unfold F phase
    fun_prop
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh s
  have hshift := shift hf (s := s) (B := Real.exp (|y| * |s|)*B) (by
    intro x v hv
    rw [show F (x+v*I) = majorant a h (x+v*I) * phase y (x+v*I) from rfl,
      norm_mul,phase_line,norm_mul,phase_real,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm _ (Real.exp _), mul_assoc]
    apply mul_le_mul _ (hB x v hv) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (y*v)).trans ((abs_mul y v) ▸ mul_le_mul_of_nonneg_left hv (abs_nonneg y)))
  have hFT := (Conjectures.NegMoments.BeurlingSelbergMajorant)
  obtain ⟨_,_,_,_,_,_,H⟩ := hFT
  have H' := (H a h ha ha1 hh).2.2.1 y
  have Hreal : (∫ x : ℝ, F x) = (spectrum a h y : ℂ) := by
    simpa only [F,majorant_real ha, phase,spectrum] using H'
  have Hline : (∫ x : ℝ, F (x+s*I)) =
      (Real.exp (y*s) : ℂ) * ∫ x : ℝ, majorant a h (x+s*I)*phase y x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall (fun x => by dsimp [F]; rw [phase_line]; ring))
  rw [Hline,Hreal] at hshift
  rw [← hshift,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]


noncomputable section
open Metric
private def gaussTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹

private def gaussDigamma (z : ℂ) : ℂ :=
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
  have hpartial : ∀ n : ℕ,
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
    rw [hpartial n, Complex.norm_real, Real.norm_eq_abs]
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

/-- **Gauss's Series Formula for `Complex.digamma`** on the open right half-plane `0 < Re(z)`. -/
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

end
private lemma digamma_log_bound {z : ℂ} (hz : 1/4 ≤ z.re) :
    ‖Complex.digamma z - (Real.log (1+‖z‖) : ℂ)‖ ≤ 10 := by
  have hr : 0 < z.re := by linarith
  have hn : 1/4 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
  have hp : 0 < ‖z‖ := by linarith
  let N := ⌊1+‖z‖⌋₊
  have hN : ‖z‖ ≤ (N:ℝ) := by have := Nat.lt_floor_add_one (1+‖z‖); dsimp [N]; linarith
  have hN' : (N:ℝ) ≤ 1+‖z‖ := Nat.floor_le (by positivity)
  have hN0 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun e => by rw [e,Nat.cast_zero] at hN; linarith)
  have replus (k : ℕ) : (k : ℝ) ≤ ‖z+k‖ := by
    have e := Complex.re_le_norm (z+k)
    simpa using (le_trans (show (k:ℝ) ≤ (z+k).re by simp; linarith) e)
  have nplus (k : ℕ) : ‖z‖ ≤ ‖z+k‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply,add_re,add_im,natCast_re,natCast_im,add_zero]
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) k), sq_nonneg (k:ℝ)]
  have head : ‖∑ k ∈ Finset.range N, (z+k)⁻¹‖ ≤ 5 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range N, ‖z‖⁻¹ :=
        Finset.sum_le_sum (fun k _ => by rw [norm_inv]; gcongr; exact nplus k)
      _ ≤ 5 := by simp; rw [← div_eq_mul_inv,div_le_iff₀ hp]; linarith
  have summ := (summable_nat_add_iff N).mpr (summable_gaussTerm hr)
  have tail : ‖∑' k : ℕ, gaussTerm (k+N) z‖ ≤ 2 := by
    apply (norm_tsum_le_tsum_norm summ.norm).trans
    apply summ.norm.tsum_le_of_sum_range_le
    intro n
    let g := fun k : ℕ => ‖z-1‖ / ((k+N:ℕ):ℝ)
    have est (j : ℕ) : ‖gaussTerm (j+N) z‖ ≤ g j-g (j+1) := by
      let k := j+N
      have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < j+N by omega)
      have hb : 0 < ‖z+(k:ℂ)‖ := hk.trans_le (replus _)
      rw [gaussTerm_eq_div hr,norm_div,norm_mul,Complex.norm_natCast]
      change ‖z-1‖ / (((k+1:ℕ):ℝ)*‖z+k‖) ≤ _
      calc
        _ ≤ ‖z-1‖ / (((k+1:ℕ):ℝ)*(k:ℝ)) := by gcongr; exact replus _
        _ = g j-g (j+1) := by
          have e : j+1+N = k+1 := by dsimp [k]; omega
          dsimp only [g]; rw [e]
          change _ = ‖z-1‖ / (k:ℝ) - _
          push_cast; field_simp; ring
    refine (Finset.sum_le_sum (fun j _ => est j)).trans ?_
    rw [Finset.sum_range_sub']
    have hnp : 0 < (N:ℝ) := hp.trans_le hN
    have hb : g 0 ≤ 2 := by
      simp only [g,zero_add,div_le_iff₀ hnp]
      have tri := norm_sub_le z (1:ℂ)
      rw [norm_one] at tri
      have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN0
      linarith
    have hg : 0 ≤ g n := by dsimp [g]; positivity
    linarith
  have hH : (∑ k ∈ Finset.range N, (((k+1:ℕ):ℂ))⁻¹) = (harmonic N : ℂ) := by
    unfold harmonic; push_cast; rfl
  have hgauss := digamma_eq_gaussDigamma hr
  unfold gaussDigamma at hgauss
  rw [← (summable_gaussTerm hr).sum_add_tsum_nat_add N] at hgauss
  simp only [gaussTerm,Finset.sum_sub_distrib,hH] at hgauss
  let rest := ∑' k : ℕ, gaussTerm (k+N) z
  have e : Complex.digamma z - (Real.log (1+‖z‖) : ℂ) =
      ((((harmonic N:ℝ) - Real.log (1+‖z‖) - Real.eulerMascheroniConstant : ℝ) : ℂ) -
      (∑ k ∈ Finset.range N, (z+k)⁻¹)) + rest := by
    rw [hgauss]
    dsimp only [rest,gaussTerm]; push_cast; ring
  rw [e]
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlo := log_le_harmonic_floor (1+‖z‖) (by positivity)
  have hhi := harmonic_floor_le_one_add_log (1+‖z‖) (by linarith)
  have hmain : ‖((((harmonic N:ℝ) - Real.log (1+‖z‖) - Real.eulerMascheroniConstant : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp [N]; constructor <;> linarith
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  linarith only [hmain,head,show ‖rest‖ ≤ 2 from tail]

private noncomputable def rightLine (t x : ℝ) : ℂ := 2 + ((t-x:ℝ):ℂ)*I
private noncomputable def W (a h x : ℝ) := majorant a h ((x:ℂ)+(3/2:ℝ)*I)
private noncomputable def coef (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private lemma eval_term {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h)
    (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x : ℝ, W a h x * LSeries.term coef (rightLine t x) n) =
    ((spectrum a h (Real.log n) : ℂ) * coef n / (Real.sqrt n : ℝ)) *
      ((n:ℂ)^(-(t:ℂ)*I)) := by
  let y := Real.log (n:ℝ)
  have hr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Complex.log (n:ℂ) = (y:ℂ) := by simp [y,natCast_log]
  let scale := coef n * (n:ℂ)^(-(t:ℂ)*I) * (Real.exp (-2*y):ℂ)
  have term (x : ℝ) : LSeries.term coef (rightLine t x) n = scale*phase (-y) x := by
    rw [LSeries.term_of_ne_zero hn.ne',Complex.cpow_def_of_ne_zero hc,hlog]
    unfold rightLine scale phase
    rw [Complex.cpow_def_of_ne_zero hc,hlog,Complex.ofReal_exp]
    push_cast
    rw [div_eq_mul_inv,← Complex.exp_neg]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have hshift := shifted_fourier ha ha1 hh (3/2) (-y)
  have e : spectrum a h (-y) = spectrum a h y := by simp [spectrum]
  have he : (∫ x : ℝ, W a h x * LSeries.term coef (rightLine t x) n) =
      scale * ∫ x : ℝ, W a h x * phase (-y) x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [term]; ring)
  change (∫ x : ℝ, W a h x * phase (-y) x) = _ at hshift
  rw [he,hshift,e]
  have ex : Real.exp (-2*y) * Real.exp (-(-y*(3/2))) = (Real.sqrt n)⁻¹ := by
    rw [← Real.exp_add, show -2*y+-(-y*(3/2)) = -(y/2) by ring, Real.exp_neg]
    congr 1
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hr,Real.sq_sqrt hr.le]
  dsimp only [scale]
  have ec := congrArg Complex.ofReal ex
  simp only [Complex.ofReal_mul,Complex.ofReal_inv] at ec
  change _ = (spectrum a h y : ℂ)*coef n / _ * _
  linear_combination (norm := ring) (spectrum a h y : ℂ) * coef n * ((n:ℂ)^(-(t:ℂ)*I)) * ec

private noncomputable def weight (a h y : ℝ) :=
  if |y| ≤ h then y*∫ u in Icc a 2, Real.sinh ((h-|y|)*u)/(Real.cosh (h*u)-1) else 0

private theorem prime_integral {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (∫ x : ℝ, W a h x * (deriv riemannZeta (rightLine t x) / riemannZeta (rightLine t x))) =
    -(2*(Real.pi:ℂ)) * ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      ((weight a h (Real.log n) * ArithmeticFunction.vonMangoldt n /
        (Real.log n * Real.sqrt n) : ℝ) : ℂ) * (n:ℂ)^(-(t:ℂ)*I) := by
  let F := fun n x => W a h x * LSeries.term coef (rightLine t x) n
  have hw := (majorant_entire ha hh).continuous
  have wc : Continuous (W a h) := by unfold W; fun_prop
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh (3/2)
  have wi : Integrable (W a h) := (integrable_inv_one_add_sq.const_mul B).mono'
    wc.aestronglyMeasurable (.of_forall fun x => hB x _ le_rfl)
  have hs : LSeriesSummable coef 2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hn (n : ℕ) (x : ℝ) :
      ‖LSeries.term coef (rightLine t x) n‖ = ‖LSeries.term coef 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    simp only [LSeries.term_of_ne_zero h0,norm_div]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp [rightLine]
  have fi (n : ℕ) : Integrable (F n) := by
    refine (wi.norm.mul_const ‖LSeries.term coef 2 n‖).mono' ?_
      (.of_forall fun x => by simp [F,hn])
    apply Continuous.aestronglyMeasurable
    unfold F
    apply wc.mul
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [LSeries.term_zero]; exact continuous_const
    simp only [LSeries.term_of_ne_zero hn']
    have hcx : Continuous (rightLine t) := by unfold rightLine; fun_prop
    exact continuous_const.div (hcx.const_cpow (.inl (Nat.cast_ne_zero.mpr hn')))
      (fun _ => by simp [Complex.cpow_eq_zero_iff,hn'])
  have sn : Summable (fun n => ∫ x : ℝ, ‖F n x‖) := by
    simpa only [F,norm_mul,hn,integral_mul_const] using hs.norm.mul_left (∫ x : ℝ, ‖W a h x‖)
  have ls (x : ℝ) : (∑' n, F n x) =
      -(W a h x * (deriv riemannZeta (rightLine t x) / riemannZeta (rightLine t x))) := by
    unfold F
    rw [tsum_mul_left]
    change W a h x * LSeries coef _ = _
    rw [show LSeries coef (rightLine t x) = _ from
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [rightLine])]
    ring
  have eqn := integral_tsum_of_summable_integral_norm fi sn
  simp_rw [ls] at eqn
  rw [integral_neg] at eqn
  have hterm (n : ℕ) (hn' : 0 < n) := eval_term ha ha1 hh t hn'
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  have support (n : ℕ) (hnot : n ∉ S) : (∫ x, F n x) = 0 := by
    rcases n with _ | n
    · simp [F]
    cases n with
    | zero => simp [F,LSeries.term_of_ne_zero,coef]
    | succ n =>
      rw [show (∫ x, F (n+2) x) = _ from hterm _ (by omega)]
      have hout : ⌊Real.exp h⌋₊ < n+2 := by
        by_contra! hin; exact hnot (Finset.mem_Icc.mpr ⟨by omega,hin⟩)
      have hl : h < Real.log ((n+2:ℕ):ℝ) := by
        apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
        exact lt_of_not_ge (fun he => hout.not_ge ((Nat.le_floor_iff (Real.exp_pos _).le).mpr he))
      rw [spectrum,ite_eq_right (show ¬ |Real.log ((n+2:ℕ):ℝ)| ≤ h by linarith [le_abs_self (Real.log ((n+2:ℕ):ℝ))])]
      simp
  rw [tsum_eq_sum (s := S) support] at eqn
  rw [← neg_inj, ← eqn, neg_mul, neg_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn'
  have hn2 := (Finset.mem_Icc.mp hn').1
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  rw [show (∫ x, F n x) = _ from hterm n (by omega)]
  unfold spectrum weight coef
  have hc : Complex.log (n:ℂ) ≠ 0 := by simpa only [← Complex.natCast_log] using (Complex.ofReal_ne_zero.mpr hl.ne')
  split_ifs <;> push_cast <;> field_simp [hc]; ring

private theorem pole_bound {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h)
    (t v : ℝ) (ht : 10 ≤ |t|) (hv : |v| ≤ 1/2) :
    ‖majorant a h ((t:ℂ)+(v:ℂ)*I)‖ ≤
      8 * (|t|^(-2:ℤ) * (1 + (1 + Real.exp (h/2))*(1 + -Real.log (1-Real.exp (-(a*h))))/h^2)) := by
  have htail := majorant_tail ha (by linarith) hh ((t:ℂ)+(v:ℂ)*I)
  simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,zero_add] at htail
  have hL := L_nonpos ha hh
  have he : Real.exp (h*|v|) ≤ Real.exp (h/2) := Real.exp_le_exp.mpr (by nlinarith)
  have hp : 0 < |t|^2 := by positivity
  rw [zpow_neg]; norm_cast
  rw [show (8:ℝ)*((|t|^2)⁻¹ * (1+_)) = (8*(1+ (1+Real.exp (h/2))*
      (1-L h a)/h^2))/|t|^2 by dsimp [L,E]; ring, le_div_iff₀ hp,sq_abs]
  have hprod : 4*(1+Real.exp (h*|v|))*(1-L h a)/h^2 ≤
      8*(1+Real.exp (h/2))*(1-L h a)/h^2 := by gcongr <;> linarith
  simp only [div_eq_mul_inv] at htail hprod ⊢
  linarith only [htail,hprod]

private abbrev Zeros := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}
private noncomputable def mult (ρ : Zeros) : ℝ := analyticOrderNatAt riemannZeta ρ.1
private noncomputable def completion (s : ℂ) :=
  (s*(s-1)/2) * ((Real.pi:ℂ)^(-s/2))*Complex.Gamma (s/2)
private noncomputable def line (u t : ℝ) : ℂ := ((1/2+u : ℝ):ℂ)+(t:ℂ)*I

private theorem zero_majorization (hRH : RiemannHypothesis) {a h t : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (ht : t ≠ 0)
    (hs : Summable (fun r : Zeros => mult r * (majorant a h (t-r.1.im : ℝ)).re)) :
    -Real.log ‖riemannZeta (line a t)‖ ≤
      (1/2:ℝ) * (∑' r : Zeros, mult r * (majorant a h (t-r.1.im : ℝ)).re) -
      Real.log ‖completion (line 2 t)/completion (line a t)‖ - Real.log ‖riemannZeta (line 2 t)‖ := by
  obtain ⟨_,_,_,_,_,_,H⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  let f (r : Zeros) := mult r * Real.log ((4+(t-r.1.im)^2)/(a^2+(t-r.1.im)^2))
  let m (r : Zeros) := mult r * (majorant a h (t-r.1.im : ℝ)).re
  have nonneg (r : Zeros) : 0 ≤ f r := by
    unfold f mult
    apply mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg _)
    apply (one_le_div (by positivity)).mpr
    nlinarith
  have hle (r : Zeros) : f r ≤ m r := by
    unfold f m
    rw [majorant_real ha,ofReal_re]
    exact mul_le_mul_of_nonneg_left ((H a h ha ha1 hh).1 _) (Nat.cast_nonneg _)
  have Hlog := (Conjectures.NegMoments.ZetaHadamardVerticalDeriv hRH).2 a t ha (by linarith) ht
  dsimp only at Hlog
  have htwo : (5/2:ℝ) = 1/2+2 := by norm_num
  rw [htwo] at Hlog
  change -Real.log ‖riemannZeta (line a t)‖ = 1/2 * (∑' r, f r) - _ - _ at Hlog
  rw [Hlog]
  apply sub_le_sub_right
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  exact (Summable.of_nonneg_of_le nonneg hle hs).tsum_le_tsum hle hs

end NegMomentsGW

namespace NegMomentsGW

open Topology

noncomputable section

/- The finite rectangle calculation follows RectangleResidueMultiplicity in BuchstabSwitchingK2. -/
/-- At any point `p` where `f` is analytic and not identically zero in a neighborhood, `f'/f` equals
`(analyticOrderNatAt f p) / (s - p)` plus an analytic function on `𝓝[≠] p`. -/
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
    {φ g W : ℂ → ℂ} {p k : ℂ}
    (hg : AnalyticAt ℂ g p) (hW : AnalyticAt ℂ W p)
    (hφ : ∀ᶠ s in 𝓝[≠] p, φ s = k / (s - p) + g s) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧
      ∀ᶠ s in 𝓝[≠] p, φ s * W s = (k * W p) / (s - p) + G s := by
  refine ⟨fun s => k * dslope W p s + g s * W s,
    (analyticAt_const.mul (hW.dslope p)).add (hg.mul hW), ?_⟩
  filter_upwards [hφ, self_mem_nhdsWithin] with s hs hsp
  rw [hs, dslope_of_ne _ hsp, slope_def_field]
  field_simp [sub_ne_zero.mpr hsp]
  ring

/-- Counterclockwise boundary integral around `[a, b] × [c, d]`. -/
private def rectBdInt (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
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

/-- **Cauchy's Rectangle Residue Theorem for Simple Principal Parts**: if `f` is holomorphic on
`[x0, x1] × [y0, y1] \ S` and at each `p ∈ S` strictly inside the open rectangle admits
`f s = r p / (s - p) + g_p s` with `g_p` analytic at `p`, then
`rectBdInt x0 x1 y0 y1 f = 2πi * ∑ p ∈ S, r p`. -/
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

end
end NegMomentsGW

namespace NegMomentsGW

open private NegMomentVertical.mass_sum from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

private theorem summable_majorant_zeros (hRH : RiemannHypothesis) {a h : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    Summable (fun r : Zeros => mult r * (majorant a h (t-r.1.im : ℝ)).re) := by
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh 0
  have hm := (NegMomentVertical.mass_sum hRH (by norm_num : (0:ℝ) < 1) t).summable.mul_right B
  apply Summable.of_norm_bounded hm
  intro r
  have hm0 : 0 ≤ mult r := Nat.cast_nonneg _
  have hb := hB (t-r.1.im) 0 le_rfl
  simp only [ofReal_zero, zero_mul, add_zero] at hb
  change _ ≤ (mult r * (1/(1^2+(t-r.1.im)^2))) * B
  simp only [one_pow, one_div, norm_mul, Real.norm_eq_abs, abs_of_nonneg hm0]
  rw [mul_right_comm (mult r), mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by rwa [mul_comm])) hm0

open private Conjectures.NegMoments.rint Conjectures.NegMoments.rc
  Conjectures.NegMoments.kform from Conjectures.NegMoments.BeurlingSelbergMajorant

private theorem majorant_mass {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) :
    (∫ x : ℝ, (majorant a h x).re) / (4*Real.pi) =
      (2-a)/2 + (L h 2 - L h a)/h := by
  have ha2 : a ≤ 2 := by linarith
  have ft := congrArg Complex.re (shifted_fourier ha ha1 hh 0 0)
  have hc := (majorant_entire ha hh).continuous
  obtain ⟨B,hB⟩ := majorant_strip ha ha2 hh 0
  have hi : Integrable (fun x : ℝ => majorant a h x) :=
    (integrable_inv_one_add_sq.const_mul B).mono'
      (hc.comp Complex.continuous_ofReal).aestronglyMeasurable
      (.of_forall fun x => by simpa using hB x 0 le_rfl)
  simp only [ofReal_zero, zero_mul, add_zero, phase, mul_zero, neg_zero, Complex.exp_zero,
    mul_one, Real.exp_zero, ofReal_one, one_mul, ofReal_re] at ft
  have hr : h * (∫ u in Icc a 2, R h u) = L h 2 - L h a :=
    Conjectures.NegMoments.rint ha ha2 hh
  have hcR : IntegrableOn (R h) (Icc a 2) volume :=
    (Conjectures.NegMoments.rc ha hh).integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc a 2) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have heq (u : ℝ) (hu : u ∈ Icc a 2) :
      Real.sinh (h*u)/(Real.cosh (h*u)-1) = 1+2*R h u := by
    have K := Conjectures.NegMoments.kform (y := 0) hh (ha.trans_le hu.1)
    change Real.sinh ((h-0)*u) / (Real.cosh (h*u)-1) =
      (Real.exp (-(u*0))-E h u)*(Real.exp (-(u*0))+E h u) /
        (Real.exp (-(u*0))*(1-E h u)^2) at K
    simp only [sub_zero,mul_zero,neg_zero,Real.exp_zero,one_mul] at K
    rw [K]
    unfold R
    field_simp [(sub_pos.mpr (elt hh (ha.trans_le hu.1))).ne']
    ring
  have mass_re : (∫ x : ℝ, (majorant a h x).re) = spectrum a h 0 := (integral_re hi).trans ft
  rw [mass_re]
  simp only [spectrum, abs_zero, ite_eq_left hh.le,sub_zero]
  rw [setIntegral_congr_fun measurableSet_Icc heq,integral_add hconst (hcR.const_mul 2),
    integral_const_mul]
  simp only [setIntegral_const, Real.volume_real_Icc_of_le ha2, smul_eq_mul, mul_one]
  rw [← hr]
  field_simp [hh.ne', Real.pi_ne_zero]
  ring

private noncomputable def Q (a h t : ℝ) (s : ℂ) :=
  majorant a h ((t : ℂ) + I * (s - 1/2))

private lemma Q_entire {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (t : ℝ) :
    Differentiable ℂ (Q a h t) := (majorant_entire ha hh).comp (by fun_prop)

end NegMomentsGW

namespace NegMomentsGW

open private Complex.riemannXi Complex.differentiable_riemannXi Complex.riemannXi_zero
  NegMomentVertical.orders NegMomentVertical.strip_iff
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

private abbrev slab (Y : ℝ) := Icc (-1 : ℝ) 2 ×ℂ Icc (-Y) Y
private noncomputable def slabZeros (Y : ℝ) : Finset ℂ := by
  classical
  have hd : AnalyticOnNhd ℂ Complex.riemannXi univ :=
    analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_riemannXi
  have hn : Complex.riemannXi 0 ≠ 0 := by rw [Complex.riemannXi_zero]; norm_num
  exact ((isCompact_Icc.reProdIm isCompact_Icc).finite_sdiff_of_mem_codiscreteWithin
    (K := slab Y) (codiscreteWithin_mono (subset_univ _) (hd.preimage_zero_mem_codiscrete hn))).toFinset

private lemma mem_slabZeros (p : ℂ) (Y : ℝ) :
    p ∈ slabZeros Y ↔ p ∈ slab Y ∧ Complex.riemannXi p = 0 := by
  classical
  simp [slabZeros]

private lemma Q_xi_residues {a h Y : ℝ} (ha : 0 < a) (hh : 0 < h) (t : ℝ) (hY : 0 < Y)
    (hfree : ∀ p ∈ slab Y, (p.im = Y ∨ p.im = -Y) → Complex.riemannXi p ≠ 0) :
    rectBdInt (-1) 2 (-Y) Y (fun s => deriv Complex.riemannXi s / Complex.riemannXi s * Q a h t s) =
      2 * Real.pi * I * ∑ p ∈ slabZeros Y, (analyticOrderNatAt riemannZeta p : ℂ) * Q a h t p := by
  have hd := Complex.differentiable_riemannXi
  have hQ := Q_entire ha hh t
  have hl : AnalyticOnNhd ℂ Complex.riemannXi univ := analyticOnNhd_univ_iff_differentiable.mpr hd
  apply residue_rectangle_simple_poles _ _ _ _ _ _ _ (by norm_num) (by linarith)
  · intro p hp
    obtain ⟨hmem,hzero⟩ := (mem_slabZeros p Y).mp hp
    obtain ⟨hx,hx',_⟩ := (NegMomentVertical.strip_iff p).mpr hzero
    have hlo := hmem.2.1
    have hhi := hmem.2.2
    exact ⟨by linarith, by linarith, lt_of_le_of_ne hlo
      (fun e => hfree p hmem (.inr e.symm) hzero), lt_of_le_of_ne hhi
      (fun e => hfree p hmem (.inl e) hzero)⟩
  · intro p hp
    have hn : Complex.riemannXi p ≠ 0 := fun e => hp.2 ((mem_slabZeros p Y).mpr ⟨hp.1,e⟩)
    exact (((hd.deriv p).div (hd p) hn).mul (hQ p)).differentiableWithinAt
  · intro p hp
    have hnot : ¬ ∀ᶠ s in 𝓝 p, Complex.riemannXi s = 0 := by
      intro e
      have h0 := hl.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ p) e (mem_univ 0)
      rw [Complex.riemannXi_zero] at h0
      norm_num at h0
    obtain ⟨g,hg,he⟩ := logDeriv_eq_order_div_add_analytic Complex.riemannXi p (hd.analyticAt _) hnot
    have hz := ((NegMomentVertical.strip_iff p).mpr ((mem_slabZeros p Y).mp hp).2)
    rw [← NegMomentVertical.orders (⟨p,hz⟩ : Zeros)]
    exact pos_mul_eq_residue_div_add_analytic hg (hQ.analyticAt p) (he.mono fun _ hz => hz.2)

end NegMomentsGW

/- The height estimates follow RightHalfPlaneLandau and PureGRHHadamard in BuchstabSwitchingK2. -/
namespace NegMomentsGW.Landau
open Complex Set Filter Topology Metric MeasureTheory
open scoped Classical
noncomputable section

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

private def blaschkeDenom (z₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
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
        Finset.prod_nonneg fun ρ hρ => pow_nonneg (div_nonneg hR.le (norm_nonneg _)) _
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

private theorem norm_riemannZeta₁_le_of_sixteenth_le_re {s : ℂ} (hs : 1 / 16 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 36 * (1 + ‖s‖) ^ 2 := by
  let eint : ℂ → ℕ → ℂ := fun w k =>
    ∫ x in ((k + 1 : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ) + 1),
      ((x : ℂ) ^ (-w) - ((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-w))
  let Fk : ℂ → ℕ → ℂ := fun w k =>
    (((k + 1 : ℕ) : ℂ) ^ (1 - w) - ((k + 2 : ℕ) : ℂ) ^ (1 - w)) -
      (w - 1) * ((k + 2 : ℕ) : ℂ) ^ (-w)
  have hFk_eq : ∀ (w : ℂ) (k : ℕ), Fk w k = (w - 1) * eint w k := by
    intro w k
    by_cases hw1 : w = 1
    · subst hw1; simp [Fk, eint]
    set a : ℝ := ((k + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have h0 : (0 : ℝ) ∉ Set.uIcc a (a + 1) := Set.notMem_uIcc_of_lt ha (by linarith)
    have hr : -w ≠ -1 := fun h => hw1 (by linear_combination -h)
    have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-w)) volume a (a + 1) :=
      intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
    dsimp only [Fk, eint]
    change (((k + 1 : ℕ) : ℂ) ^ (1 - w) - ((k + 2 : ℕ) : ℂ) ^ (1 - w)) -
        (w - 1) * ((k + 2 : ℕ) : ℂ) ^ (-w) =
      (w - 1) * ∫ x in a..(a + 1), ((x : ℂ) ^ (-w) - ((a + 1 : ℝ) : ℂ) ^ (-w))
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
      integral_cpow (Or.inr ⟨hr, h0⟩), intervalIntegral.integral_const, Complex.real_smul]
    have hca : (a : ℂ) = ((k + 1 : ℕ) : ℂ) := Complex.ofReal_natCast (k + 1)
    have hcb : ((a + 1 : ℝ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by simp [a]; ring
    have hexp : -w + 1 = 1 - w := by ring
    have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    have hlen : ((a + 1 - a : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [hexp, hca, hcb, hlen]
    set A : ℂ := ((k + 1 : ℕ) : ℂ) ^ (1 - w)
    set B : ℂ := ((k + 2 : ℕ) : ℂ) ^ (1 - w)
    set C : ℂ := ((k + 2 : ℕ) : ℂ) ^ (-w)
    field_simp [h1mw]
    ring
  have hFk_norm : ∀ {w : ℂ}, 0 < w.re → ∀ k : ℕ,
      ‖Fk w k‖ ≤ ‖w - 1‖ * ‖w‖ * ((k + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
    intro w hw k
    rw [hFk_eq w k, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set a : ℝ := ((k + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hC : ∀ x ∈ Set.uIoc a (a + 1),
        ‖(x : ℂ) ^ (-w) - ((a + 1 : ℝ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact norm_cpow_sub_le_rpow_point ha hx.1.le hx.2 hw
    calc ‖eint w k‖ ≤ ‖w‖ * a ^ (-w.re - 1) * |a + 1 - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hC
      _ = ‖w‖ * a ^ (-w.re - 1) := by rw [show a + 1 - a = 1 by ring, abs_one, mul_one]
  have hFk_sum : ∀ {w : ℂ}, 0 < w.re → Summable (fun k : ℕ => Fk w k) := by
    intro w hw
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hFk_norm hw) ?_).of_norm
    exact (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective
      (fun _ _ h => Nat.succ.inj h)).mul_left (‖w - 1‖ * ‖w‖))
  let Gz : ℂ → ℂ := fun w => w - ∑' k : ℕ, Fk w k
  have hGz_diff : DifferentiableOn ℂ Gz {w : ℂ | 0 < w.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    let U : Set ℂ := {w : ℂ | s0.re / 2 < w.re} ∩ ball 0 (‖s0‖ + 1)
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hs0U : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, by simp⟩
    have htsum_diff : DifferentiableOn ℂ (fun w => ∑' k : ℕ, Fk w k) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun k : ℕ => ((‖s0‖ + 2) * (‖s0‖ + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1))
        (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective
          (fun _ _ h => Nat.succ.inj h)).mul_left _) ?_ hUo ?_
      · intro k w _
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp only [Fk]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        exact (((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).const_cpow (Or.inl hk1)
          |>.fun_sub (((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).const_cpow (Or.inl hk2)))
          |>.fun_sub ((differentiableAt_id.sub_const 1).fun_mul
            (differentiableAt_id.fun_neg.const_cpow (Or.inl hk2)))
      · intro k w hw
        have h1 : s0.re / 2 < w.re := hw.1
        have h2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
        have hw1_le : ‖w - 1‖ ≤ ‖s0‖ + 2 := by
          have := norm_sub_le w 1
          rw [norm_one] at this
          linarith
        refine (hFk_norm (by linarith) k).trans ?_
        have hprod_w : ‖w - 1‖ * ‖w‖ ≤ (‖s0‖ + 2) * (‖s0‖ + 1) :=
          mul_le_mul hw1_le h2.le (norm_nonneg _) (by positivity)
        exact mul_le_mul hprod_w
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith))
          (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact (differentiableWithinAt_id.fun_sub
      (htsum_diff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt)
  have hzeta_eq_Gz : ∀ {w : ℂ}, 0 < w.re → riemannZeta₁ w = Gz w := by
    intro w hw
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
    have h2_an : AnalyticOnNhd ℂ Gz {z : ℂ | 0 < z.re} := hGz_diff.analyticOnNhd hU
    have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] Gz := by
      have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      have hz_ne1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz
      have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
        rw [riemannZeta_eq_inv_sub_mul hz_ne1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz_ne1)]
      rw [hzeta1, zeta_eq_tsum_one_div_nat_add_one_cpow hz]
      have hsum_z : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ z) := by
        have hs' := Real.summable_nat_rpow.mpr (show -z.re < -1 by linarith)
        refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hs'.comp_injective (fun _ _ h => Nat.succ.inj h))).of_norm
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        dsimp only [Function.comp_apply]
        rw [norm_div, norm_one, hc, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_neg hn_pos.le, one_div]
      have ht_z := ((hsum_z.hasSum.tendsto_sum_nat).const_mul (z - 1)).comp (tendsto_add_atTop_nat 1)
      have ht_F := (tendsto_const_nhds (x := z)).sub
        ((hFk_sum (by linarith : 0 < z.re)).hasSum.tendsto_sum_nat)
      have hpart_z : ∀ M : ℕ,
          (z - ∑ k ∈ Finset.range M, Fk z k) - ((M + 1 : ℕ) : ℂ) ^ (1 - z) =
            (z - 1) * ∑ n ∈ Finset.range (M + 1), 1 / ((n : ℂ) + 1) ^ z := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, Nat.cast_one,
            one_cpow, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, div_one, mul_one]
        | succ M ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1)]
          have hc1 : ((M + 1 + 1 : ℕ) : ℂ) = ((M + 2 : ℕ) : ℂ) := rfl
          have hc2 : (((M + 1 : ℕ) : ℂ) + 1) = ((M + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [hc1, hc2, one_div, ← Complex.cpow_neg]
          dsimp only [Fk]
          linear_combination ih
      have ht_rem : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg : Tendsto (fun M : ℕ => (((M : ℝ) + 1) ^ (-(z.re - 1)))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hg
        have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM]
        have hre : (1 - z).re = -(z.re - 1) := by simp
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
        rw [hre, hcast]
      have ht_lhs := (ht_F.sub ht_rem).congr hpart_z
      rw [sub_zero] at ht_lhs
      exact tendsto_nhds_unique ht_z ht_lhs
    exact h1_an.eqOn_of_preconnected_of_eventuallyEq h2_an
      (convex_halfSpace_re_gt 0).isPreconnected (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hw
  have hs_pos : 0 < s.re := by linarith
  rw [hzeta_eq_Gz hs_pos]
  dsimp only [Gz]
  have hsum_rpow : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) ≤ 17 := by
    let g : ℕ → ℝ := fun k =>
      if k = 0 then 1 else 16 * ((k : ℝ) ^ (-(1 / 16 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)))
    have hg_nn : ∀ k : ℕ, 0 ≤ g k := by
      intro k
      dsimp only [g]
      split_ifs with hk0
      · norm_num
      · refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
          (by exact_mod_cast Nat.le_succ k) (by norm_num)
    have hle_g : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) ≤ g k := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [g]
      · dsimp only [g]
        simp only [hk0, ↓reduceIte]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have h0 : (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
          Set.notMem_uIcc_of_lt hk_pos (by exact_mod_cast (by lia : 0 < k + 1))
        have hint_eq : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-(17 / 16 : ℝ)) =
            16 * ((k : ℝ) ^ (-(1 / 16 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 / 16 : ℝ))) := by
          rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
          have he : -(17 / 16 : ℝ) + 1 = -(1 / 16 : ℝ) := by norm_num
          rw [he]
          ring
        rw [← hint_eq]
        have hconst : ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) =
            ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
          intervalIntegrable_const ?_ fun t ht => ?_
        · refine (continuousOn_id.rpow_const fun t ht => Or.inl ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at ht
          exact (lt_of_lt_of_le hk_pos ht.1).ne'
        · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos ht.1) ht.2 (by norm_num)
    have hpart_g : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k ≤ 17 := by
      intro N
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by lia⟩
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
        have hIco : ∑ k ∈ Finset.Ico 1 (M + 1), g k =
            ∑ j ∈ Finset.range M, 16 * (((j + 1 : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) -
              (((j + 1 + 1 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ))) := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g]
          have hj1 : 1 + j ≠ 0 := by lia
          simp only [hj1, ↓reduceIte]
          rw [Nat.add_comm 1 j]
        rw [hIco, ← Finset.mul_sum, Finset.sum_range_sub']
        dsimp only [g]
        simp only [↓reduceIte, zero_add, Nat.cast_one, Real.one_rpow]
        have hnn : 0 ≤ (((M + 1 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg (by positivity) _
        linarith
    have hsg := summable_of_sum_range_le hg_nn hpart_g
    have hsf : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) hle_g hsg
    exact (Summable.tsum_le_tsum hle_g hsf hsg).trans (Real.tsum_le_of_sum_range_le hg_nn hpart_g)
  have htsum_Fk : ‖∑' k : ℕ, Fk s k‖ ≤ 17 * (‖s - 1‖ * ‖s‖) := by
    have hterm : ∀ k : ℕ, ‖Fk s k‖ ≤ (‖s - 1‖ * ‖s‖) * ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) := by
      intro k
      refine (hFk_norm hs_pos k).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
    have hsr : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective (fun _ _ h => Nat.succ.inj h)
    have hsn := (hFk_sum hs_pos).norm
    calc ‖∑' k : ℕ, Fk s k‖ ≤ ∑' k : ℕ, ‖Fk s k‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, (‖s - 1‖ * ‖s‖) * ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) :=
          Summable.tsum_le_tsum hterm hsn (hsr.mul_left _)
      _ = (‖s - 1‖ * ‖s‖) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) := tsum_mul_left
      _ ≤ (‖s - 1‖ * ‖s‖) * 17 := mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = 17 * (‖s - 1‖ * ‖s‖) := by ring
  have hs1_le : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    have := norm_sub_le s 1
    rw [norm_one] at this
    linarith
  calc ‖s - ∑' k : ℕ, Fk s k‖ ≤ ‖s‖ + ‖∑' k : ℕ, Fk s k‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + 17 * (‖s - 1‖ * ‖s‖) := by linarith [htsum_Fk]
    _ ≤ ‖s‖ + 17 * ((1 + ‖s‖) * ‖s‖) := by gcongr
    _ ≤ 36 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]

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
        field_simp
        push_cast
        ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      push_cast
      nlinarith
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

private theorem quarter_le_norm_LFunction_two_add_im {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖DirichletCharacter.LFunction χ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hre : c.re = 2 := by simp [c]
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
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre, Real.rpow_two]
      exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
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

private theorem quarter_le_norm_riemannZeta₁_two_add_im (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta₁ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hc_re : c.re = 2 := by simp [c]
  have hc_ne1 : c ≠ 1 := fun h => by rw [h, one_re] at hc_re; norm_num at hc_re
  have hzeta1 : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc_ne1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hc_ne1)]
  have hL1 := quarter_le_norm_LFunction_two_add_im (1 : DirichletCharacter ℂ 1) t
  rw [DirichletCharacter.LFunction_modOne_eq] at hL1
  have hc1_ge : 1 ≤ ‖c - 1‖ := by
    have := Complex.re_le_norm (c - 1)
    rw [sub_re, hc_re, one_re] at this
    linarith
  rw [hzeta1, norm_mul]
  calc (1 / 4 : ℝ) = 1 * (1 / 4) := by ring
    _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := mul_le_mul hc1_ge hL1 (by norm_num) (norm_nonneg _)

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

private theorem local_expansion_zeta_at_height (t : ℝ) :
    ∃ Z₁ : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z₁ ↔
        (ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (29 / 16) ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0)) ∧
      (∀ ρ ∈ Z₁, 1 ≤ analyticOrderNatAt riemannZeta ρ) ∧
      (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (13 / 8)),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        6 * Real.log (1440 * (|t| + 2) ^ 2) ∧
      (∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        16 * Real.log (1440 * (|t| + 2) ^ 2) ∧
      ∀ s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (7 / 4),
        s ≠ 1 → riemannZeta s ≠ 0 →
          ‖deriv riemannZeta s / riemannZeta s + 1 / (s - 1) -
              ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
            3750 * Real.log (1440 * (|t| + 2) ^ 2) := by
  set z₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
  set M : ℝ := 1440 * (|t| + 2) ^ 2
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [abs_nonneg t]
  have hlow := quarter_le_norm_riemannZeta₁_two_add_im t
  have hfz₀ : riemannZeta₁ z₀ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlow)
  have hbound : ∀ z ∈ closedBall z₀ (31 / 16),
      ‖riemannZeta₁ z‖ ≤ M * ‖riemannZeta₁ z₀‖ := by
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
    have hg := norm_riemannZeta₁_le_of_sixteenth_le_re hre
    have hsq : (1 + ‖z‖) ^ 2 ≤ ((5 / 2) * (|t| + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hzn 2
    have h4low : 1 ≤ 4 * ‖riemannZeta₁ z₀‖ := by linarith
    calc ‖riemannZeta₁ z‖ ≤ 36 * (1 + ‖z‖) ^ 2 := hg
      _ ≤ 36 * ((5 / 2) * (|t| + 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (225 * (|t| + 2) ^ 2) * 1 := by ring
      _ ≤ (360 * (|t| + 2) ^ 2) * (4 * ‖riemannZeta₁ z₀‖) := by
          nlinarith [norm_nonneg (riemannZeta₁ z₀)]
      _ = M * ‖riemannZeta₁ z₀‖ := by dsimp [M]; ring
  obtain ⟨Z₁, hZ₁, hm_pos, hc0, hc1, hder⟩ :=
    blaschke_borel_disk riemannZeta₁ z₀ (31 / 16) (29 / 16) (13 / 8) (7 / 4) M
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1
      differentiable_riemannZeta₁.differentiableOn hfz₀ hbound
  have hzeta1_eq : ∀ {w : ℂ}, w ≠ 1 → riemannZeta₁ w = (w - 1) * riemannZeta w := fun hw => by
    rw [riemannZeta_eq_inv_sub_mul hw, mul_inv_cancel_left₀ (sub_ne_zero.mpr hw)]
  have hord_eq : ∀ {w : ℂ}, w ≠ 1 →
      analyticOrderNatAt riemannZeta₁ w = analyticOrderNatAt riemannZeta w := by
    intro w hw
    unfold analyticOrderNatAt
    have hev : riemannZeta₁ =ᶠ[𝓝 w] (fun z => z - 1) * riemannZeta := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact hzeta1_eq hz
    have ha1 : AnalyticAt ℂ (fun z : ℂ => z - 1) w := analyticAt_id.sub analyticAt_const
    have ha2 : AnalyticAt ℂ riemannZeta w := analyticOn_riemannZeta w hw
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul ha1 ha2,
      ha1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hw), zero_add]
  have hne1_of_Z1 : ∀ ρ ∈ Z₁, ρ ≠ 1 := by
    intro ρ hρ h1
    have hz0 := ((hZ₁ ρ).mp hρ).2
    rw [h1, riemannZeta₁_one] at hz0
    exact one_ne_zero hz0
  have hZ1_iff : ∀ ρ : ℂ, ρ ∈ Z₁ ↔ (ρ ∈ closedBall z₀ (29 / 16) ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := by
    intro ρ
    rw [hZ₁]
    constructor
    · rintro ⟨hb, hz⟩
      have hne1 : ρ ≠ 1 := fun h => by rw [h, riemannZeta₁_one] at hz; exact one_ne_zero hz
      rw [hzeta1_eq hne1, mul_eq_zero] at hz
      exact ⟨hb, hne1, hz.resolve_left (sub_ne_zero.mpr hne1)⟩
    · rintro ⟨hb, hne1, hz⟩
      refine ⟨hb, ?_⟩
      rw [hzeta1_eq hne1, hz, mul_zero]
  have hl26 := one_sixth_le_log_thirty_one_twenty_sixths
  have hl29 := one_sixteenth_le_log_thirty_one_twenty_ninths
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hrat0 : (31 / 16 : ℝ) / (13 / 8) = 31 / 26 := by norm_num
  have hrat1 : (31 / 16 : ℝ) / (29 / 16) = 31 / 29 := by norm_num
  rw [hrat0] at hc0
  rw [hrat1] at hc1 hder
  refine ⟨Z₁, hZ1_iff, fun ρ hρ => hord_eq (hne1_of_Z1 ρ hρ) ▸ hm_pos ρ hρ, ?_, ?_, ?_⟩
  · have heq_sum : ∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ (13 / 8)),
        (analyticOrderNatAt riemannZeta ρ : ℝ) =
      ∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ (13 / 8)),
        (analyticOrderNatAt riemannZeta₁ ρ : ℝ) :=
      Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq (hne1_of_Z1 ρ (Finset.mem_filter.mp hρ).1)]
    rw [heq_sum]
    have hnn : 0 ≤ ∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ (13 / 8)),
        (analyticOrderNatAt riemannZeta₁ ρ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl26 hnn
    linarith
  · have heq_sum : ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℝ) =
        ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) :=
      Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq (hne1_of_Z1 ρ hρ)]
    rw [heq_sum]
    have hnn : 0 ≤ ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hl29 hnn
    linarith
  · intro s hs hs1 hzs
    have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hz1_ne : riemannZeta₁ s ≠ 0 := by
      rw [hzeta1_eq hs1]
      exact mul_ne_zero hs_sub hzs
    have hld_id : deriv riemannZeta₁ s / riemannZeta₁ s =
        deriv riemannZeta s / riemannZeta s + 1 / (s - 1) := by
      rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
      field_simp [hs_sub, hz1_ne]
      ring
    have hsum_id : ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ) =
        ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ) :=
      Finset.sum_congr rfl fun ρ hρ => by rw [hord_eq (hne1_of_Z1 ρ hρ)]
    rw [← hld_id, hsum_id]
    refine (hder s hs hz1_ne).trans (mul_le_mul_of_nonneg_right ?_ hlogM_nn)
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

private theorem exists_good_shift_height_zeta
    (hRH : RiemannHypothesis) {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ (x y : ℝ), 1 / 4 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        riemannZeta ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv riemannZeta ((x : ℂ) + (y : ℂ) * I) /
              riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3000 * Real.log (1440 * (T + 3) ^ 2) ^ 2 := by
  classical
  obtain ⟨Z_p0, hZp0, hmp0, _, hcp0, _⟩ := local_expansion_zeta_at_height T
  obtain ⟨Z_p1, hZp1, hmp1, _, hcp1, _⟩ := local_expansion_zeta_at_height (T + 1)
  obtain ⟨Z_n0, hZn0, hmn0, _, hcn0, _⟩ := local_expansion_zeta_at_height (-T)
  obtain ⟨Z_n1, hZn1, hmn1, _, hcn1, _⟩ := local_expansion_zeta_at_height (-(T + 1))
  let L_max : ℝ := Real.log (1440 * (T + 3) ^ 2)
  have hL_ge7 : 7 ≤ L_max := by
    have h1440 : Real.exp 7 ≤ 1440 * (T + 3) ^ 2 := by
      have he1 := Real.exp_one_lt_d9
      have he7 : Real.exp 7 = (Real.exp 1) ^ (7 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he7]
      have hp : (Real.exp 1) ^ (7 : ℕ) ≤ (2.72 : ℝ) ^ (7 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 7
      norm_num at hp
      nlinarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1440
  have hcard_le : ∀ (Z : Finset ℂ) (η : ℝ), |η| ≤ T + 1 →
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt riemannZeta ρ) →
      (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        16 * Real.log (1440 * (|η| + 2) ^ 2) →
      (Z.card : ℝ) ≤ 16 * L_max := by
    intro Z η hη hm hc
    have h1 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hm ρ hρ
    have hsq : (|η| + 2) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hlog_mono : Real.log (1440 * (|η| + 2) ^ 2) ≤ L_max :=
      Real.log_le_log (by positivity) (by nlinarith)
    linarith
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
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcrit_of_ball : ∀ (η : ℝ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2 := by
    intro η ρ hb hne1 hz
    have hre_pos : 0 < ρ.re := by
      have h1 := (Complex.abs_re_le_norm (ρ - ((2 : ℂ) + (η : ℂ) * I))).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hb)
      rw [sub_re, abs_le] at h1; simp at h1; linarith
    exact hRH ρ hz (hnot_triv ρ hre_pos) hne1
  have hmem_Zall : ∀ ρ : ℂ, ρ ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_all := by
    intro ρ hb hne1 hz
    have hhalf := hcrit_of_ball y ρ hb hne1 hz
    rcases hy with rfl | rfl
    · rcases closedBall_cover_of_crit_zero hT1 hT2 hhalf hb with hcov | hcov
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hZp0 ρ).mpr ⟨hcov, hne1, hz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hZp1 ρ).mpr ⟨hcov, hne1, hz⟩))
    · have hcov_neg := closedBall_cover_of_crit_zero (y₀ := -(T + 1)) (y := -T')
        (by linarith) (by linarith) hhalf hb
      have hshift_eq : ((-(T + 1) + 1 : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
      rcases hcov_neg with hcov | hcov
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((hZn1 ρ).mpr ⟨hcov, hne1, hz⟩))
      · rw [hshift_eq] at hcov
        exact Finset.mem_union_right _ (Finset.mem_union_left _ ((hZn0 ρ).mpr ⟨hcov, hne1, hz⟩))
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
  have hs_ne1 : s ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    simp [s] at him
    rw [him, abs_zero] at hy_abs
    linarith
  have hs_mem : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : s - ((2 : ℂ) + (y : ℂ) * I) = ((x - 2 : ℝ) : ℂ) := by
      dsimp [s]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ne0 : riemannZeta s ≠ 0 := by
    intro h0
    have hs_29 : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) :=
      closedBall_subset_closedBall (by norm_num) hs_mem
    have hs_Zall := hmem_Zall s hs_29 hs_ne1 h0
    have hg := hgap s hs_Zall
    have him_s : s.im = y := by simp [s]
    rw [him_s, sub_self, abs_zero] at hg
    have hpos : 0 < 1 / (130 * L_max) := by positivity
    linarith
  refine ⟨hs_ne0, ?_⟩
  obtain ⟨Z₁, hZ₁, _, _, hc1, hder⟩ := local_expansion_zeta_at_height y
  have hmain := hder s hs_mem hs_ne1 hs_ne0
  have hLy_le : Real.log (1440 * (|y| + 2) ^ 2) ≤ L_max := by
    dsimp [L_max]
    have hsq : (|y| + 2) ^ 2 ≤ (T + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hsum_le : ‖∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
      2080 * L_max ^ 2 := by
    calc ‖∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z₁, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (130 * L_max) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases (hZ₁ ρ).mp hρ with ⟨hρ_ball, hρ_ne1, hρ_zero⟩
          have hρ_Zall := hmem_Zall ρ hρ_ball hρ_ne1 hρ_zero
          have hdist : 1 / (130 * L_max) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_im_le_norm (s - ρ)
            have him_s : s.im = y := by simp [s]
            rw [sub_im, him_s, abs_sub_comm] at h1
            exact (hgap ρ hρ_Zall).trans h1
          have hpos_d : 0 < 1 / (130 * L_max) := by positivity
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (lt_of_lt_of_le hpos_d hdist)]
          have hmul := mul_le_mul_of_nonneg_left hdist
            (show 0 ≤ (130 * L_max) * (analyticOrderNatAt riemannZeta ρ : ℝ) by positivity)
          have hcancel : ((130 * L_max) * (analyticOrderNatAt riemannZeta ρ : ℝ)) *
                (1 / (130 * L_max)) =
              (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            field_simp [(show (0 : ℝ) < L_max by linarith).ne']
          linarith
      _ = (130 * L_max) * ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (130 * L_max) * (16 * L_max) :=
          mul_le_mul_of_nonneg_left (hc1.trans (by linarith)) (by positivity)
      _ = 2080 * L_max ^ 2 := by ring
  have hpole_le : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / 2 := by
    have h1 : 2 ≤ ‖s - 1‖ := by
      have him := Complex.abs_im_le_norm (s - 1)
      have him_s : s.im = y := by simp [s]
      rw [sub_im, him_s, one_im, sub_zero, hy_abs] at him
      linarith
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hsplit : deriv riemannZeta s / riemannZeta s =
      (deriv riemannZeta s / riemannZeta s + 1 / (s - 1) -
          ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)) +
        (∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)) - 1 / (s - 1) := by ring
  rw [hsplit]
  have htri1 := norm_sub_le
    ((deriv riemannZeta s / riemannZeta s + 1 / (s - 1) -
        ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)))
    (1 / (s - 1))
  have htri2 := norm_add_le
    (deriv riemannZeta s / riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ Z₁, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ))
  nlinarith [hLy_le, hL_ge7]


end
end NegMomentsGW.Landau

namespace NegMomentsGW
open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
noncomputable section
private lemma log_pi_le_7_5 : Real.log Real.pi ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have hl2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  calc Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    _ = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
    _ ≤ 7 / 5 := by linarith

private lemma not_neg_nat_of_re_gt_neg_one {z : ℂ} (hz : -1 < z.re) (hz0 : z ≠ 0) :
    ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hm; exact hz0 hm
  · have hre := congrArg Complex.re hm
    simp at hre
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    linarith

private lemma analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    isOpen_compl_singleton) s hs1

private def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

private lemma xi_zero : xi 0 = 1 := by unfold xi; simp
private lemma xi_one : xi 1 = 1 := by unfold xi; simp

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

private lemma riemannZeta_conj {s : ℂ} (hs1 : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hconn : IsPreconnected ({z : ℂ | z ≠ 1}) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have han1 : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => analyticAt_riemannZeta hz
  have hdiff2 : DifferentiableOn ℂ (fun z : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))
      {z : ℂ | z ≠ 1} := by
    intro z hz
    have hzc : starRingEnd ℂ z ≠ 1 := fun h => hz (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    exact (hasDerivAt_conj_comp (differentiableAt_riemannZeta hzc).hasDerivAt).differentiableAt.differentiableWithinAt
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))
      {z : ℂ | z ≠ 1} :=
    hdiff2.analyticOnNhd isOpen_compl_singleton
  have hreal : ∀ x : ℝ, 1 < x →
      riemannZeta (x : ℂ) = starRingEnd ℂ (riemannZeta (starRingEnd ℂ (x : ℂ))) := by
    intro x hx
    have hx_re : 1 < ((x : ℂ)).re := by simpa using hx
    rw [Complex.conj_ofReal, zeta_eq_tsum_one_div_nat_cpow hx_re]
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (x : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hx_re
    have hterm : ∀ n : ℕ, starRingEnd ℂ (1 / (n : ℂ) ^ (x : ℂ)) = 1 / (n : ℂ) ^ (x : ℂ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        simp [Complex.zero_cpow hx0]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.conj_ofReal]
    have hmap := (Complex.continuous_conj.tendsto _).comp hsum.hasSum.tendsto_sum_nat
    have hfun : ((fun z : ℂ => starRingEnd ℂ z) ∘ fun N => ∑ n ∈ Finset.range N, 1 / (n : ℂ) ^ (x : ℂ)) =
        fun N => ∑ n ∈ Finset.range N, 1 / (n : ℂ) ^ (x : ℂ) := by
      ext N; simp only [Function.comp_def, map_sum]
      exact Finset.sum_congr rfl fun n _ => hterm n
    rw [hfun] at hmap
    exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hmap
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      riemannZeta z = starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)) := by
    let seq : ℕ → ℂ := fun m => ((2 + 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m hm => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 2).comp hr
      · have hre := congrArg Complex.re hm
        simp [seq] at hre
        rcases hre with h | h <;> exact absurd (show m + 2 = 0 by exact_mod_cast h) (by lia)
    intro hnot
    obtain ⟨m, hm⟩ := (hseq.eventually hnot).exists
    have hgt : (1 : ℝ) < 2 + 1 / ((m + 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    exact hm (hreal _ hgt)
  have heq := han1.eqOn_of_preconnected_of_frequently_eq han2 hconn (show (2 : ℂ) ≠ 1 by norm_num) hfreq hs1
  have h := congrArg (starRingEnd ℂ) heq
  simp only [starRingEnd_self_apply] at h
  exact h.symm

private lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.exp_conj, map_mul, map_div₀, map_neg, map_ofNat,
      ← Complex.ofReal_log Real.pi_pos.le, Complex.conj_ofReal]
  · rw [← Complex.Gamma_conj, map_div₀, map_ofNat]

private lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => Complex.ofReal_ne_zero.mpr Real.pi_ne_zero h.1
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hg : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)
  exact mul_ne_zero hpi hg

private lemma differentiableAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)).mul
    ((Complex.differentiableAt_Gamma (s / 2)
      (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)).comp s
      (differentiableAt_id.div_const 2))

private lemma logDeriv_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    deriv Gammaℝ s / Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hm := not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hpi_ne)).congr_deriv ?_
    rw [Complex.ofReal_log Real.pi_pos.le]; ring
  have hp_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hpi_ne h.1
  have hg_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  change logDeriv Gammaℝ s = _
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  have hd_gam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hm).comp s (differentiableAt_id.div_const 2)
  rw [logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Complex.Gamma (z / 2)) s hp_ne hg_ne hd_pow.differentiableAt hd_gam]
  have h1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ hp_ne]
  have h2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) :=
    ((hasDerivAt_id s).div_const (2 : ℂ) |>.congr_deriv (by ring)).logDeriv_Gamma hm
  rw [h1, h2]

private lemma xi_eq_mul_riemannZeta_of_re_gt_neg_two {s : ℂ}
    (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by
  have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hg_ne := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have hmul : riemannZeta s * Gammaℝ s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hg_ne]
  calc xi s = s * (s - 1) * completedRiemannZeta s := by
        unfold xi; rw [completedRiemannZeta_eq s]; field_simp [hs0, h1s_ne0]; ring
    _ = s * (s - 1) * (riemannZeta s * Gammaℝ s) := by rw [hmul]
    _ = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by ring

private lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [xi_zero]
  by_cases hs1 : s = 1
  · subst hs1; simp [xi_one]
  have h1 : ∀ z : ℂ, -2 < z.re → z ≠ 0 → z ≠ 1 → xi (starRingEnd ℂ z) = starRingEnd ℂ (xi z) := by
    intro z hz hz0 hz1
    have hzc0 : starRingEnd ℂ z ≠ 0 := fun h => hz0 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hzc1 : starRingEnd ℂ z ≠ 1 := fun h => hz1 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hzc_re : -2 < (starRingEnd ℂ z).re := by simpa using hz
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two hzc_re hzc0 hzc1,
      xi_eq_mul_riemannZeta_of_re_gt_neg_two hz hz0 hz1,
      riemannZeta_conj hz1, Gammaℝ_conj]
    simp [map_mul, map_sub]
  rcases lt_or_ge (-2 : ℝ) s.re with hs_gt | hs_le
  · exact h1 s hs_gt hs0 hs1
  · have h1s_gt : -2 < (1 - s).re := by simp; linarith
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
    have h := h1 (1 - s) h1s_gt h1s0 h1s1
    rw [map_sub, map_one, xi_one_sub, xi_one_sub] at h
    exact h

private lemma deriv_xi_conj (w : ℂ) :
    deriv xi (starRingEnd ℂ w) = starRingEnd ℂ (deriv xi w) := by
  have hd : HasDerivAt (fun z : ℂ => starRingEnd ℂ (xi (starRingEnd ℂ z)))
      (starRingEnd ℂ (deriv xi (starRingEnd ℂ w))) w :=
    hasDerivAt_conj_comp (differentiable_xi (starRingEnd ℂ w)).hasDerivAt
  have hfun : (fun z : ℂ => starRingEnd ℂ (xi (starRingEnd ℂ z))) = xi := by
    ext z; rw [xi_conj, starRingEnd_self_apply]
  rw [hfun] at hd
  have := congrArg (starRingEnd ℂ) hd.deriv
  simpa using this.symm

private lemma xi_logDeriv_conj (w : ℂ) :
    deriv xi (starRingEnd ℂ w) / xi (starRingEnd ℂ w) =
      starRingEnd ℂ (deriv xi w / xi w) := by
  rw [deriv_xi_conj, xi_conj, map_div₀]

private lemma xi_eq_zero_iff_crit (hRH : RiemannHypothesis) (s : ℂ) :
    xi s = 0 ↔ (s.re = 1 / 2 ∧ s ≠ 1 ∧ riemannZeta s = 0) := by
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro hxi0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hs1 : s ≠ 1 := fun h1 => by rw [h1, xi_one] at hxi0; exact one_ne_zero hxi0
      have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs_pos
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) hs0 hs1, mul_eq_zero] at hxi0
      have hz : riemannZeta s = 0 := hxi0.resolve_right
        (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0))
      exact ⟨hRH s hz (hnot_triv s hs_pos) hs1, hs1, hz⟩
    · have h1s_pos : 0 < (1 - s).re := by simp; linarith
      have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_pos
      have hxi1 : xi (1 - s) = 0 := by rw [xi_one_sub]; exact hxi0
      have h1s_ne1 : 1 - s ≠ 1 := fun h1 => by rw [h1, xi_one] at hxi1; exact one_ne_zero hxi1
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) h1s_ne0 h1s_ne1, mul_eq_zero] at hxi1
      have hz1 : riemannZeta (1 - s) = 0 := hxi1.resolve_right
        (mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) h1s_ne0))
      have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
      simp at hhalf1; linarith
  · rintro ⟨hhalf, hs1, hz⟩
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith)
      (Complex.ne_zero_of_re_pos (by linarith)) hs1, hz, zero_mul]

private lemma xi_logDeriv_eq_of_re_gt_neg_two {s : ℂ}
    (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hz_ne : riemannZeta s ≠ 0) :
    deriv xi s / xi s =
      deriv riemannZeta s / riemannZeta s + 1 / s + 1 / (s - 1) +
        deriv Gammaℝ s / Gammaℝ s := by
  have hopen : IsOpen (({w : ℂ | -2 < w.re} \ {(0 : ℂ)}) \ {(1 : ℂ)}) :=
    ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).sdiff
      isClosed_singleton
  have hev : xi =ᶠ[𝓝 s] fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w) := by
    filter_upwards [hopen.mem_nhds ⟨⟨hs, hs0⟩, hs1⟩] with w hw
    simpa [mul_assoc] using xi_eq_mul_riemannZeta_of_re_gt_neg_two hw.1.1 hw.1.2 hw.2
  have hd_GR := differentiableAt_Gammaℝ_of_re_gt_neg_two hs hs0
  have hd_z : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hd_p : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub_const 1)
  have hg_ne := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have hp_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  change logDeriv xi s = _
  have hld : logDeriv xi s = logDeriv (fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hpg_ne : s * (s - 1) * Gammaℝ s ≠ 0 := mul_ne_zero hp_ne hg_ne
  rw [hld,
    logDeriv_fun_mul (f := riemannZeta) (g := fun w => w * (w - 1) * Gammaℝ w) s
      hz_ne hpg_ne hd_z (hd_p.fun_mul hd_GR),
    logDeriv_fun_mul (f := fun w => w * (w - 1)) (g := Gammaℝ) s hp_ne hg_ne hd_p hd_GR,
    logDeriv_fun_mul (f := fun w => w) (g := fun w => w - 1) s hs0 (sub_ne_zero.mpr hs1)
      differentiableAt_id (differentiableAt_id.sub_const 1)]
  have h1 : logDeriv (fun w : ℂ => w) s = 1 / s := by simp [logDeriv_apply]
  have h2 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    have hd : HasDerivAt (fun w : ℂ => w - 1) 1 s :=
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s 1)).congr_deriv (sub_zero 1)
    rw [logDeriv_apply, hd.deriv]
  rw [h1, h2, logDeriv_apply, logDeriv_apply]; ring

private lemma xi_neg_logDeriv_eq_one_sub {w : ℂ} :
    -(deriv xi w / xi w) = deriv xi (1 - w) / xi (1 - w) := by
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hcomp := logDeriv_comp (f := xi) (g := fun u : ℂ => 1 - u) (x := z)
    (differentiable_xi (1 - z)) ((differentiableAt_const 1).sub differentiableAt_id)
  have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
    (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
  have hfun : (xi ∘ fun u : ℂ => 1 - u) = xi := funext xi_one_sub
  rw [hfun, hd_sub, h1z, logDeriv_apply, logDeriv_apply] at hcomp
  linear_combination -hcomp
private lemma norm_logDeriv_zeta_of_three_halves_le {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 4 := by
  have hre : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have heq : deriv riemannZeta s / riemannZeta s = -LSeries (fun n : ℕ => (Λ n : ℂ)) s := by
    rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).norm
  have hsum_rhs : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hv := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
    refine hv.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
  have hle_t : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) s n‖ ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  have htsum_le : (∑' n : ℕ, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 := by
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
          have hks2 : k + 1 - 1 = k := by lia
          rw [show ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) by rw [hks]]
          
          exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      
      have hsum_int' : ∑ n ∈ Finset.Ico 5 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t =
          ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t := hsum_int N hN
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
    refine hsum_rhs.tsum_le_of_sum_range_le fun N => ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 5))
      fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)).trans
      (hrange_le (max N 5) (le_max_right N 5))
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((Summable.tsum_le_tsum hle_t hsum hsum_rhs).trans htsum_le)

private lemma log_sq_le_four_mul {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ 4 * y := by
  have hy_pos : 0 < y := by linarith
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hl1 : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hl_nn : 0 ≤ Real.log (Real.sqrt y) := Real.log_nonneg (Real.one_le_sqrt.mpr hy)
  have hly : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy_pos.le]; ring
  rw [hly]
  have hsq : (Real.log (Real.sqrt y)) ^ 2 ≤ y := by
    calc (Real.log (Real.sqrt y)) ^ 2 ≤ (Real.sqrt y) ^ 2 := by nlinarith
      _ = y := Real.sq_sqrt hy_pos.le
  nlinarith

private theorem exists_good_shift_height_xi_wide (hRH : RiemannHypothesis)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), (-1 : ℝ) ≤ x → x ≤ (2 : ℝ) → (y = T' ∨ y = -T') →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            600000000 * (M : ℝ) := by
  obtain ⟨T', hT1, hT2, hgood⟩ := Landau.exists_good_shift_height_zeta hRH
    (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by lia : 2 ≤ M))
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_xi_ne0 : xi s ≠ 0 := by
    intro hxi0
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hhalf, _, hz⟩
    exact (hgood x y (by simp [s] at hhalf; linarith) (by simp [s] at hhalf; linarith) hy).1 hz
  have hlogM : (Real.log (1440 * ((M : ℝ) + 3) ^ 2)) ^ 2 ≤ 1500 * (M : ℝ) := by
    have h1 : 1440 * ((M : ℝ) + 3) ^ 2 ≤ (38 * ((M : ℝ) + 3)) ^ 2 := by nlinarith
    have h2 : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 2 * Real.log (38 * ((M : ℝ) + 3)) := by
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at hl; norm_num at hl; linarith
    have h3 : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
    have h4 := log_sq_le_four_mul (show (1 : ℝ) ≤ 38 * ((M : ℝ) + 3) by linarith)
    nlinarith
  have hright_xi : ∀ (u v : ℝ), 1 / 2 ≤ u → u ≤ (2 : ℝ) → (v = T' ∨ v = -T') →
      ‖deriv xi ((u : ℂ) + (v : ℂ) * I) / xi ((u : ℂ) + (v : ℂ) * I)‖ ≤ 600000000 * (M : ℝ) := by
    intro u v hu1 hu2 hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hv_abs : |v| = T' := by
      rcases hv with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
    have hw_ne0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [w]; linarith)
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have him := congrArg Complex.im h1; simp [w] at him; rw [him, abs_zero] at hv_abs; linarith
    have hz_pair : riemannZeta w ≠ 0 ∧ ‖deriv riemannZeta w / riemannZeta w‖ ≤ 18000000 * (M : ℝ) := by
      rcases le_or_gt u (3 / 2) with hu32 | hu32
      · obtain ⟨hz_ne, hz_bd⟩ := hgood u v (by linarith) hu32 hv
        exact ⟨hz_ne, hz_bd.trans (by linarith)⟩
      · exact ⟨riemannZeta_ne_zero_of_one_lt_re (by simp [w]; linarith),
          (norm_logDeriv_zeta_of_three_halves_le (by simp [w]; linarith)).trans (by linarith)⟩
    rw [xi_logDeriv_eq_of_re_gt_neg_two (by simp [w]; linarith) hw_ne0 hw_ne1 hz_pair.1,
      logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [w]; linarith) hw_ne0]
    have hp1 : ‖(1 : ℂ) / w‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w‖ := by have him := Complex.abs_im_le_norm w; simp [w] at him; linarith
      exact (div_le_one (by linarith)).mpr h1
    have hp2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w - 1‖ := by
        have him := Complex.abs_im_le_norm (w - 1); simp [w] at him; linarith
      exact (div_le_one (by linarith)).mpr h1
    have hdig := digamma_log_bound (z := w/2) (by simp [w]; linarith)
    have hn := norm_sub_norm_le (w/2).digamma (Real.log (1+‖w/2‖) : ℂ)
    have hlog0 : 0 ≤ Real.log (1+‖w/2‖) := Real.log_nonneg (by linarith [norm_nonneg (w/2)])
    rw [Complex.norm_real, Real.norm_of_nonneg hlog0] at hn
    have hw : ‖w‖ ≤ u + |v| := (norm_add_le _ _).trans_eq (by simp [Complex.norm_real,abs_of_nonneg (show 0 ≤ u by linarith)])
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+‖w/2‖)
    rw [norm_div,Complex.norm_ofNat] at hl hn hdig
    rw [hv_abs] at hw
    have hG_bd := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * (w / 2).digamma)
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])),
      Complex.norm_ofNat,norm_mul,show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num] at hG_bd
    have t1 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w + 1 / (w - 1))
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * (w / 2).digamma)
    have t2 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w) (1 / (w - 1))
    have t3 := norm_add_le (deriv riemannZeta w / riemannZeta w) (1 / w)
    linarith [hz_pair.2,log_pi_le_7_5]
  have hs_xi_bd : ‖deriv xi s / xi s‖ ≤ 600000000 * (M : ℝ) := by
    rcases le_or_gt (1 / 2 : ℝ) x with hxh | hxh
    · exact hright_xi x y hxh hx2 hy
    · have hny : -y = T' ∨ -y = -T' := by
        rcases hy with rfl | rfl
        · exact Or.inr rfl
        · rw [neg_neg]; exact Or.inl rfl
      have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by dsimp [s]; push_cast; ring
      have hfe := xi_neg_logDeriv_eq_one_sub (w := s)
      have heq : deriv xi s / xi s = -(deriv xi (1 - s) / xi (1 - s)) := by linear_combination -hfe
      rw [heq, norm_neg, h1s_eq]
      exact hright_xi (1 - x) (-y) (by linarith)
        (by linarith) hny
  exact ⟨hs_xi_ne0,hs_xi_bd⟩

end
end NegMomentsGW
namespace NegMomentsGW

open Complex MeasureTheory Set Filter
open scoped Topology

open private Complex.riemannXi NegMomentVertical.strip_iff
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

private lemma xi_ratio (s : ℂ) : deriv Complex.riemannXi s / Complex.riemannXi s =
    deriv xi s / xi s := by
  have eqn : Complex.riemannXi = fun s => xi s / 2 := rfl
  rw [eqn,deriv_div_const]
  ring

private lemma Q_line (a h t x y : ℝ) :
    Q a h t ((x:ℂ)+y*I) = majorant a h ((t-y:ℝ)+(x-1/2:ℝ)*I) := by
  unfold Q
  congr 1
  push_cast
  linear_combination (norm := ring_nf) (y:ℂ)*Complex.I_sq

private lemma Q_zero (hRH : RiemannHypothesis) {a h : ℝ} (ha : 0 < a) (t : ℝ) (r : Zeros) :
    Q a h t r.1 = ((majorant a h (t-r.1.im : ℝ)).re : ℂ) := by
  have hre : r.1.re = 1/2 := hRH _ r.2.2.2 (by
    rintro ⟨n,h⟩
    have e := congrArg Complex.re h
    have hpos := r.2.1
    simp at e
    linarith [Nat.cast_nonneg (α := ℝ) n]) (fun e => by
      have := r.2.2.1
      rw [e] at this
      exact lt_irrefl _ this)
  conv_lhs => rw [← Complex.re_add_im r.1,Q_line,hre,sub_self]
  simp only [ofReal_zero,zero_mul,add_zero,majorant_real ha,ofReal_re]

private noncomputable def zeroCut (Y : ℝ) : Finset Zeros :=
  (slabZeros Y).preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_zeroCut (Y : ℝ) (r : Zeros) :
    r ∈ zeroCut Y ↔ |r.1.im| ≤ Y := by
  simp only [zeroCut,Finset.mem_preimage,mem_slabZeros]
  have h1 := r.2.1
  have h2 := r.2.2.1
  have h3 := (NegMomentVertical.strip_iff r.1).mp r.2
  change ((_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)) ∧ _ ↔ _
  rw [abs_le]
  exact ⟨fun h => h.1.2,fun h => ⟨⟨⟨by linarith,by linarith⟩,h⟩,h3⟩⟩

private lemma residue_sum (hRH : RiemannHypothesis) {a h : ℝ} (ha : 0 < a) (t Y : ℝ) :
    (∑ p ∈ slabZeros Y, (analyticOrderNatAt riemannZeta p : ℂ) * Q a h t p) =
      ((∑ r ∈ zeroCut Y, mult r * (majorant a h (t-r.1.im : ℝ)).re : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_bij' (fun p hp => (⟨p,(NegMomentVertical.strip_iff p).mpr ((mem_slabZeros p Y).mp hp).2⟩ : Zeros))
    (fun r _ => r.val) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_preimage.mpr hp
  · exact fun _ hr => Finset.mem_preimage.mp hr
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro p hp
    let r : Zeros := ⟨p,(NegMomentVertical.strip_iff p).mpr ((mem_slabZeros p Y).mp hp).2⟩
    change (analyticOrderNatAt riemannZeta p : ℂ) * Q a h t r.val = _
    rw [Q_zero hRH ha t r]
    simp [mult,r]

private lemma cut_tendsto {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop) :
    Tendsto (fun n => zeroCut (Y n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro S
  exact S.eventually_all.mpr fun r _ =>
    (hY.eventually_ge_atTop |r.1.im|).mono fun n hn => (mem_zeroCut (Y n) r).mpr hn

private noncomputable def weightedXi (a h t : ℝ) (s : ℂ) : ℂ :=
  deriv xi s / xi s * Q a h t s

private lemma contour_limit (hRH : RiemannHypothesis) {a h : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ)
    (hR : Integrable (fun y : ℝ => weightedXi a h t (2+y*I)))
    (hL : Integrable (fun y : ℝ => weightedXi a h t (-1+y*I))) :
    I*(∫ y : ℝ, weightedXi a h t (2+y*I)) - I*(∫ y : ℝ, weightedXi a h t (-1+y*I)) =
      2*Real.pi*I*((∑' r : Zeros, mult r * (majorant a h (t-r.1.im : ℝ)).re : ℝ) : ℂ) := by
  classical
  let m (n : ℕ) := n+4
  choose Y hYlo hYhi hgood using fun n => exists_good_shift_height_xi_wide hRH (M := m n) (by dsimp [m]; omega)
  have ym : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hY := tendsto_atTop_mono hYlo ym
  have hYpos (n : ℕ) : 0 < Y n := lt_of_lt_of_le (by dsimp [m]; positivity) (hYlo n)
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh (3/2)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0 (by norm_num))
  let F := weightedXi a h t
  let H (y : ℝ) := ∫ x in (-1:ℝ)..2, F ((x:ℂ)+y*I)
  have hor (v : ℕ → ℝ) (hv : ∀ n, v n = Y n ∨ v n = -Y n) :
      Tendsto (fun n => H (v n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun n => (7200000000*B) / Y n)
    · filter_upwards [hY.eventually_ge_atTop (2*|t|)] with n hn
      have hvabs : |v n| = Y n := by rcases hv n with e|e <;> simp [e,(hYpos n).le]
      have hd : Y n ≤ 2*|t-v n| := by
        have he := abs_sub_abs_le_abs_sub (v n) t
        rw [hvabs,abs_sub_comm] at he
        linarith [le_abs_self (Y n - |t|)]
      have hs : (Y n)^2 ≤ 4*(t-v n)^2 := by
        nlinarith [sq_abs (t-v n),mul_nonneg (show 0 ≤ 2*|t-v n|-Y n by linarith)
          (show 0 ≤ 2*|t-v n|+Y n by linarith [abs_nonneg (t-v n),hYpos n])]
      have bound (x : ℝ) (hx : x ∈ uIoc (-1:ℝ) 2) :
          ‖F ((x:ℂ)+v n*I)‖ ≤ (2400000000*B) / Y n := by
        rw [uIoc_of_le (by norm_num)] at hx
        have hg := (hgood n x (v n) hx.1.le hx.2 (hv n)).2
        have hb := hB (t-v n) (x-1/2) (by rw [abs_le,abs_of_pos (by norm_num : (0:ℝ)<3/2)]; constructor <;> linarith [hx.1,hx.2])
        change ‖_ * Q a h t _‖ ≤ _
        rw [norm_mul,Q_line]
        apply (mul_le_mul hg hb (norm_nonneg _) (by positivity)).trans
        rw [← div_eq_mul_inv,mul_div_assoc',div_le_div_iff₀ (by positivity) (hYpos n)]
        have hs' : (m n : ℝ) * Y n ≤ 4*(1+(t-v n)^2) :=
          (mul_le_mul_of_nonneg_right (hYlo n) (hYpos n).le).trans (by nlinarith)
        nlinarith only [mul_le_mul_of_nonneg_right hs' hB0]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans (by norm_num; ring_nf; rfl)
    · exact tendsto_const_nhds.div_atTop hY
  have hres (n : ℕ) := Q_xi_residues ha hh t (hYpos n) (fun p hp h => by
    have hx := (hgood n p.re p.im hp.1.1 hp.1.2 h).1
    rw [Complex.re_add_im] at hx
    change xi p / 2 ≠ 0
    exact div_ne_zero hx two_ne_zero)
  have sumlim := (summable_majorant_zeros hRH ha ha1 hh t).hasSum.comp (cut_tendsto hY)
  have edge := (((hor Y (fun _ => Or.inl rfl)).sub (hor (fun n => -Y n) (fun _ => Or.inr rfl))))
  have vl := (intervalIntegral_tendsto_integral hL (tendsto_neg_atTop_atBot.comp hY) hY).const_mul I
  have vr := (intervalIntegral_tendsto_integral hR (tendsto_neg_atTop_atBot.comp hY) hY).const_mul I
  have hl := (((edge.neg).add vr).sub vl)
  have hr := (Complex.continuous_ofReal.continuousAt.tendsto.comp sumlim).const_mul (2*(Real.pi:ℂ)*I)
  apply tendsto_nhds_unique (f := fun n => 2*(Real.pi:ℂ)*I* ((∑ r ∈ zeroCut (Y n), mult r * (majorant a h (t-r.1.im : ℝ)).re : ℝ):ℂ)) _ hr
  apply Tendsto.congr (fun n => ?_) (by simpa using hl)
  simpa [Function.comp_def,rectBdInt,xi_ratio,F,H,weightedXi,residue_sum hRH ha,neg_sub] using hres n

end NegMomentsGW

namespace NegMomentsGW

open Complex MeasureTheory Set Filter
open scoped Topology

private lemma line_log_gamma {u t : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x => Real.log ‖Gammaℝ (line x t)‖)
      (deriv Gammaℝ (line u t) / Gammaℝ (line u t)).re u := by
  set z := line u t
  have hr : 0 < z.re := by simp [z,line]; linarith
  have hn := Gammaℝ_ne_zero_of_re_pos hr
  let f := fun w : ℂ => Gammaℝ (1/2+w+t*I)
  have he (x : ℝ) : f x = Gammaℝ (line x t) := by simp [f,line]
  have hd : HasDerivAt f (deriv Gammaℝ z) (u:ℂ) := by
    have hi := (((hasDerivAt_id' (u:ℂ)).const_add (1/2)).add_const ((t:ℂ)*I))
    have H : DifferentiableAt ℂ Gammaℝ ((1/2:ℂ)+(u:ℂ)+t*I) := by
      apply differentiableAt_Gammaℝ_of_re_gt_neg_two
      · simp; linarith
      · apply ne_zero_of_re_pos; simp; linarith
    simpa [f,z,line,Function.comp_def] using H.hasDerivAt.comp (u:ℂ) hi
  have hfne : f u ≠ 0 := (he u).symm ▸ hn
  have H := ((hd.comp_ofReal.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfne))).div_const 2)
  convert H using 1
  · funext x
    rw [Real.log_pow,he]; ring
  · rw [show Gammaℝ z = f u from (he u).symm,Complex.div_re,← Complex.sq_norm,real_inner_eq_re_inner ℂ]
    simp [RCLike.inner_apply]
    ring

private lemma gamma_growth {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (2-a)/2 * Real.log (2+|t|) - 14 ≤
      Real.log ‖Gammaℝ (line 2 t)‖ - Real.log ‖Gammaℝ (line a t)‖ := by
  let f (x : ℝ) := Real.log ‖Gammaℝ (line x t)‖
  have hb (u : ℝ) (hu : 0 ≤ u) : Real.log (2+|t|)/2 - 7 ≤ deriv f u := by
    let z := line u t
    have hr : 1/2 ≤ z.re := by simp [z,line]; linarith
    have hn := Complex.ne_zero_of_re_pos (by linarith : 0 < z.re)
    rw [show deriv f u = (deriv Gammaℝ z / Gammaℝ z).re from (line_log_gamma hu).deriv,
      logDeriv_Gammaℝ_of_re_gt_neg_two (by linarith) hn]
    have hd := (Complex.abs_re_le_norm _).trans (digamma_log_bound (z := z/2) (by simp; linarith))
    simp only [sub_re,ofReal_re,abs_le] at hd
    have hi := Complex.abs_im_le_norm (z/2)
    have him : (z/2).im = t/2 := by simp [z,line]
    rw [him,abs_div,abs_two] at hi
    have hl := Real.log_le_log (by positivity : 0 < 2+|t|)
      (show 2+|t| ≤ 2*(1+‖z/2‖) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    simp only [add_re,div_ofNat_re,neg_re,ofReal_re,mul_re,one_div,inv_re, re_ofNat,im_ofNat,
      inv_im,neg_zero,zero_div,zero_mul,sub_zero] 
    norm_num [Complex.normSq_apply] at *
    linarith [hd.1,Real.log_two_lt_d9,log_pi_le_7_5]
  have hD := (convex_Icc a (2:ℝ)).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x hx => (line_log_gamma (t := t) (ha.le.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (line_log_gamma (t := t) (ha.le.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
    (fun x hx => hb x (ha.le.trans (interior_subset hx).1))
    a (left_mem_Icc.mpr (by linarith)) 2 (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp only [f] at hD
  linarith

open private NegMomentVertical.fac_eq from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

private lemma completion_growth {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 10 ≤ |t|) :
    (2-a)/2 * Real.log (2+|t|) - 14 ≤ Real.log ‖completion (line 2 t)/completion (line a t)‖ := by
  have hre (u : ℝ) : (line u t).re = 1/2+u := by simp [line]
  have him (u : ℝ) : (line u t).im = t := by simp [line]
  have ht0 : t ≠ 0 := fun e => by norm_num [e] at ht
  let p := fun w : ℂ => w*(w-1)/2
  have hp (u : ℝ) : p (line u t) ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    apply mul_ne_zero
    · exact fun e => ht0 ((him u).symm.trans (congrArg Complex.im e))
    · exact sub_ne_zero.mpr fun e => ht0 ((him u).symm.trans (congrArg Complex.im e))
  have hG (u : ℝ) (hu : 0 ≤ u) := Gammaℝ_ne_zero_of_re_pos (s := line u t) (by rw [hre]; linarith)
  have he (u : ℝ) : completion (line u t) = p (line u t) * Gammaℝ (line u t) :=
    NegMomentVertical.fac_eq _
  have hm (d : ℝ) (hd : d = 0 ∨ d = 1) : ‖line a t - d‖ ≤ ‖line 2 t - d‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,hre,him]
    rcases hd with rfl|rfl <;> nlinarith [sq_nonneg a,mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hpmono : ‖p (line a t)‖ ≤ ‖p (line 2 t)‖ := by
    dsimp only [p]
    simp only [norm_div,norm_mul]
    gcongr
    · simpa using hm 0 (.inl rfl)
    · simpa using hm 1 (.inr rfl)
  rw [he,he,norm_div,Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero (hp 2) (hG 2 (by norm_num))))
    (norm_ne_zero_iff.mpr (mul_ne_zero (hp a) (hG a ha.le))),norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hp 2)) (norm_ne_zero_iff.mpr (hG 2 (by norm_num))),
    Real.log_mul (norm_ne_zero_iff.mpr (hp a)) (norm_ne_zero_iff.mpr (hG a ha.le))]
  linarith [gamma_growth (t := t) ha ha1,Real.log_le_log (norm_pos_iff.mpr (hp a)) hpmono]

end NegMomentsGW
namespace NegMomentsGW
open Complex MeasureTheory Set Filter
open scoped Topology

private noncomputable def V (x y : ℝ) : ℂ := (x:ℂ)+y*I
private noncomputable def arch (s : ℂ) := (Complex.digamma (s/2) - (Real.log Real.pi : ℂ))/2
private noncomputable def poles (s : ℂ) := 1/s + 1/(s-1)
private noncomputable def decay (y : ℝ) := (1+|y|)^(-(3/2:ℝ))
private noncomputable def growth (y : ℝ) := (1+|y|)^((1/2:ℝ))

private lemma decay_int : Integrable decay := by
  change Integrable (fun x : ℝ => (1+|x|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by norm_num))

private lemma decay_limit : Tendsto decay atTop (𝓝 0) := by
  have H := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3/2:ℝ))).comp
    ((tendsto_const_nhds (x := (1:ℝ))).add_atTop tendsto_id)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy using by simp [decay,abs_of_nonneg hy]

private lemma growth_ge (y : ℝ) : 1 ≤ growth y :=
  Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)

private lemma decay_growth (y : ℝ) : (1+|y|)^(-2:ℝ)*growth y = decay y := by
  rw [growth,decay,←Real.rpow_add (by positivity)]
  norm_num

private lemma Q_decay {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-1:ℝ) 2, ∀ y : ℝ,
      ‖Q a h t (V x y)‖ ≤ B*(1+|y|)^(-2:ℝ) := by
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh (3/2)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0 (by norm_num))
  refine ⟨4*(1+t^2)*B,by positivity, fun x hx y => ?_⟩
  rw [V,Q_line]
  have H := hB (t-y) (x-1/2) (by rw [abs_le,abs_of_pos (by norm_num : (0:ℝ)<3/2)]; constructor <;> linarith [hx.1,hx.2])
  apply H.trans
  rw [Real.rpow_neg (by positivity),Real.rpow_two,←div_eq_mul_inv,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hy : y^2 ≤ 2*(t^2+(t-y)^2) := by nlinarith [sq_nonneg (2*t-y)]
  have he : (1+|y|)^2 ≤ 4*(1+t^2)*(1+(t-y)^2) := by
    nlinarith [sq_nonneg (|y|-1),sq_abs y,mul_nonneg (sq_nonneg t) (sq_nonneg (t-y))]
  nlinarith only [mul_le_mul_of_nonneg_right he hB0]

private lemma arch_norm {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 2) (y : ℝ) :
    ‖arch (V x y)‖ ≤ 10 * growth y := by
  set z := V x y / 2
  have hn : ‖z‖ ≤ (2+|y|)/2 := by
    rw [show ‖z‖ = ‖V x y‖/2 by simp [z]]
    have H := norm_add_le (x:ℂ) ((y:ℂ)*I)
    simp [Complex.norm_real,abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)] at H
    dsimp [V] at *
    linarith [hx.2]
  have hD := digamma_log_bound (z := z) (by simp [z,V]; linarith [hx.1])
  have hlog := (norm_sub_norm_le (Complex.digamma z) (Real.log (1+‖z‖) : ℂ)).trans hD
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg z]))] at hlog
  have hl := Real.log_le_log (by positivity : 0 < 1+‖z‖) (show 1+‖z‖ ≤ 2*(1+|y|) by linarith [abs_nonneg y])
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have hroot := Real.log_le_rpow_div (show 0 ≤ 1+|y| by positivity) (by norm_num : (0:ℝ)<1/2)
  change Real.log (1+|y|) ≤ growth y / (1/2) at hroot
  have htri := norm_sub_le (Complex.digamma z) (Real.log Real.pi : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))] at htri
  change ‖(Complex.digamma z-(Real.log Real.pi : ℂ))/2‖ ≤ _
  rw [norm_div,Complex.norm_ofNat]
  linarith [log_pi_le_7_5,Real.log_two_lt_d9,growth_ge y]

private lemma arch_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ arch s := by
  have e : DifferentiableAt ℂ Complex.digamma (s/2) :=
    differentiableOn_digamma_rightHalf.differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith))
  exact ((e.comp s (differentiableAt_id.div_const 2)).sub_const _).div_const 2

private lemma V_refl (x y : ℝ) : 1-V x y = V (1-x) (-y) := by unfold V; push_cast; ring

private lemma right_split (y : ℝ) :
    deriv xi (V 2 y) / xi (V 2 y) =
      deriv riemannZeta (V 2 y) / riemannZeta (V 2 y) + poles (V 2 y) + arch (V 2 y) := by
  have hr : (V 2 y).re = 2 := by simp [V]
  have h0 := Complex.ne_zero_of_re_pos (by linarith : 0 < (V 2 y).re)
  have h1 : V 2 y ≠ 1 := by intro e; rw [e,one_re] at hr; norm_num at hr
  rw [xi_logDeriv_eq_of_re_gt_neg_two (by linarith) h0 h1 (riemannZeta_ne_zero_of_one_lt_re (by linarith)),
    logDeriv_Gammaℝ_of_re_gt_neg_two (by linarith) h0]
  unfold poles arch
  ring

private lemma poles_bound (y : ℝ) : ‖poles (V 2 y)‖ ≤ 2 := by
  have h1 : 1 ≤ ‖V 2 y‖ := (by norm_num [V] : 1 ≤ (V 2 y).re).trans (Complex.re_le_norm _)
  have h2 : 1 ≤ ‖V 2 y-1‖ := (by norm_num [V] : 1 ≤ (V 2 y-1).re).trans (Complex.re_le_norm _)
  exact (norm_add_le _ _).trans (by simp only [norm_div,norm_one]; linarith [(one_div_le_one_div_of_le zero_lt_one h1),(one_div_le_one_div_of_le zero_lt_one h2)])

private lemma xi_right_norm (y : ℝ) :
    ‖deriv xi (V 2 y) / xi (V 2 y)‖ ≤ 16 * growth y := by
  rw [right_split]
  apply (norm_add_le _ _).trans
  linarith [norm_add_le (deriv riemannZeta (V 2 y) / riemannZeta (V 2 y)) (poles (V 2 y)),
    norm_logDeriv_zeta_of_three_halves_le (s := V 2 y) (by norm_num [V]),poles_bound y,
    arch_norm (x := 2) (by norm_num) y,growth_ge y]

private lemma weighted_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ)
    {x : ℝ} (hx : x = 2 ∨ x = -1) : Integrable (fun y => weightedXi a h t (V x y)) := by
  obtain ⟨B,hB,hQ⟩ := Q_decay ha ha1 hh t
  have hr : ∀ y : ℝ, xi (V x y) ≠ 0 := by
    intro y
    have right (v : ℝ) : xi (V 2 v) ≠ 0 := by
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by norm_num [V]) (Complex.ne_zero_of_re_pos (by norm_num [V]))
        (by intro e; have := congrArg Complex.re e; norm_num [V] at this)]
      exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num [V]))
        (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos (by norm_num [V])) (sub_ne_zero.mpr
          (by intro e; have := congrArg Complex.re e; norm_num [V] at this))) (Gammaℝ_ne_zero_of_re_pos (by norm_num [V])))
    rcases hx with rfl|rfl
    · exact right y
    · rw [← xi_one_sub,V_refl]; norm_num; exact right (-y)
  have hcV : Continuous (V x) := by unfold V; fun_prop
  have hXi := differentiable_xi
  have hQd := Q_entire ha hh t
  have hcont : Continuous (fun y => weightedXi a h t (V x y)) :=
    (((hXi.deriv.continuous.comp hcV).div (hXi.continuous.comp hcV) hr).mul (hQd.continuous.comp hcV))
  apply (decay_int.const_mul (16*B)).mono' hcont.aestronglyMeasurable
  apply ae_of_all
  intro y
  have hx' : x ∈ Icc (-1:ℝ) 2 := by rcases hx with rfl|rfl <;> norm_num
  have H : ‖deriv xi (V x y) / xi (V x y)‖ ≤ 16*growth y := by
    rcases hx with rfl|rfl
    · exact xi_right_norm y
    · rw [←norm_neg (deriv xi _ / xi _),xi_neg_logDeriv_eq_one_sub,V_refl]
      convert xi_right_norm (-y) using 1 <;> norm_num [growth]
  change ‖(deriv xi (V x y)/xi (V x y))*Q a h t (V x y)‖ ≤ _
  rw [norm_mul]
  exact ((mul_le_mul H (hQ x hx' y) (norm_nonneg _) (by have := growth_ge y; linarith)).trans
    (by rw [←decay_growth]; ring_nf; rfl))

private lemma guinand_contour (hRH : RiemannHypothesis) {a h : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    I*(∫ y : ℝ, weightedXi a h t (V 2 y)) - I*(∫ y : ℝ, weightedXi a h t (V (-1) y)) =
      2*Real.pi*I*((∑' r : Zeros, mult r * (majorant a h (t-r.1.im : ℝ)).re : ℝ) : ℂ) := by
  exact contour_limit hRH ha ha1 hh t (weighted_int ha ha1 hh t (.inl rfl)) (weighted_int ha ha1 hh t (.inr rfl))

end NegMomentsGW

namespace NegMomentsGW
open Complex MeasureTheory Set Filter
open scoped Topology

private noncomputable def vertical (x : ℝ) (F : ℂ → ℂ) := ∫ y : ℝ, F (V x y)
private lemma majorant_neg (a h : ℝ) (z : ℂ) : majorant a h (-z) = majorant a h z := by
  unfold majorant
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  simp only [kernel,neg_neg]
  ring
private lemma Q_refl (a h t : ℝ) (s : ℂ) : Q a h t (1-s) = Q a h (-t) s := by
  unfold Q
  rw [←majorant_neg a h ((-t:ℝ)+I*(s-1/2))]
  congr 1
  push_cast
  ring
private noncomputable def zld (s : ℂ) := deriv riemannZeta s / riemannZeta s

private lemma poles_refl (s : ℂ) : poles (1-s) = -poles s := by
  unfold poles
  rw [show (1:ℂ)-s-1 = -s by ring,show (1:ℂ)-s = -(s-1) by ring]
  simp only [div_neg,neg_add_rev]

private lemma fold_left (a h t : ℝ) (P : ℂ → ℂ) (hP : ∀ s, P (1-s) = -P s) :
    vertical (-1) (fun s => P s * Q a h t s) = -vertical 2 (fun s => P s * Q a h (-t) s) := by
  unfold vertical
  rw [← integral_neg_eq_self (fun y : ℝ => P (V (-1) y)*Q a h t (V (-1) y)),←integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have e : V (-1) (-y) = 1 - V 2 y := by rw [V_refl]; norm_num
  change P _ * Q a h t _ = -(P _ * Q a h (-t) _)
  rw [e,hP,Q_refl,neg_mul]

private lemma good_integral {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) {P : ℂ → ℂ} (hc : Continuous (fun y => P (V x y)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖P (V x y)‖ ≤ C * growth y) :
    Integrable (fun y => P (V x y)*Q a h t (V x y)) := by
  obtain ⟨B,hB,hQ⟩ := Q_decay ha ha1 hh t
  have hV : Continuous (V x) := by unfold V; fun_prop
  have HC := hc.mul ((Q_entire ha hh t).continuous.comp hV)
  apply (decay_int.const_mul (C*B)).mono' HC.aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖P (V x y) * Q a h t (V x y)‖ ≤ _
  rw [norm_mul,←decay_growth]
  calc _ ≤ (C*growth y)*(B*(1+|y|)^(-2:ℝ)) :=
         mul_le_mul (hb y) (hQ x hx y) (norm_nonneg _) (mul_nonneg hC (by linarith [growth_ge y]))
       _ = _ := by ring

private lemma arch_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t x : ℝ)
    (hx : x ∈ Icc (1/2:ℝ) 2) :
    Integrable (fun y => arch (V x y)*Q a h t (V x y)) := by
  apply good_integral ha ha1 hh t ⟨by linarith [hx.1],hx.2⟩ _ (by norm_num : (0:ℝ) ≤ 10) (arch_norm hx)
  apply continuous_iff_continuousAt.mpr
  intro y
  have hv : Continuous (V x) := by unfold V; fun_prop
  exact (arch_diff (s := V x y) (by simp [V]; linarith [hx.1])).continuousAt.comp hv.continuousAt

private lemma zld_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    Integrable (fun y => zld (V 2 y)*Q a h t (V 2 y)) := by
  refine good_integral (P := zld) ha ha1 hh t (by norm_num : (2:ℝ) ∈ Icc (-1:ℝ) 2) ?_ (by norm_num : (0:ℝ) ≤ 4)
    (fun y => (norm_logDeriv_zeta_of_three_halves_le (s := V 2 y) (by norm_num [V])).trans (by linarith [growth_ge y]))
  have hv : Continuous (V 2) := by unfold V; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro y
  have han := analyticAt_riemannZeta (s := V 2 y) (by intro e; have := congrArg Complex.re e; norm_num [V] at this)
  exact (han.deriv.continuousAt.div han.continuousAt (riemannZeta_ne_zero_of_one_lt_re (by norm_num [V]))).comp hv.continuousAt

private lemma pole_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ)
    (x : ℝ) (hx : x = 2 ∨ x = -1) :
    Integrable (fun y => poles (V x y)*Q a h t (V x y)) := by
  have hspan : x ∈ Icc (-1:ℝ) 2 := by rcases hx with rfl|rfl <;> norm_num
  have hv : Continuous (V x) := by unfold V; fun_prop
  refine good_integral (P := poles) ha ha1 hh t hspan ?_ (by norm_num : (0:ℝ) ≤ 2) ?_
  · unfold poles
    apply Continuous.add
    · apply continuous_const.div hv
      intro y e
      have hh := congrArg Complex.re e
      rcases hx with rfl|rfl <;> norm_num [V] at hh
    · apply continuous_const.div (hv.sub continuous_const)
      intro y e
      have hh := congrArg Complex.re e
      rcases hx with rfl|rfl <;> norm_num [V] at hh
  · intro y
    apply le_trans _ (show (2:ℝ) ≤ 2*growth y by linarith [growth_ge y])
    rcases hx with rfl|rfl
    · exact poles_bound y
    · have e : V (-1) y = 1-V 2 (-y) := by rw [V_refl]; norm_num
      rw [e,poles_refl,norm_neg]
      exact poles_bound _

private lemma rectangle_limit {F : ℂ → ℂ} {l r B : ℝ} {c : ℂ} (hlr : l ≤ r)
    (hL : Integrable (fun y => F (V l y))) (hR : Integrable (fun y => F (V r y)))
    (hb : ∀ x ∈ Icc l r, ∀ y : ℝ, 1 ≤ |y| → ‖F (V x y)‖ ≤ B*decay y)
    (hr : ∀ Y : ℝ, 1 < Y → rectBdInt l r (-Y) Y F = c) :
    I*vertical r F - I*vertical l F = c := by
  let H := fun y : ℝ => ∫ x in l..r, F (V x y)
  have hlim (v : ℝ → ℝ) (hv : ∀ y, |v y| = |y|) : Tendsto (fun y => H (v y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun y => B*decay y*|r-l|)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hlr] at hx
      simpa only [decay,hv] using hb x ⟨hx.1.le,hx.2⟩ (v y) (by rw [hv]; exact hy.trans (le_abs_self _))
    · simpa using (decay_limit.const_mul B).mul_const |r-l|
  have hl := intervalIntegral_tendsto_integral hL tendsto_neg_atTop_atBot tendsto_id
  have hu := intervalIntegral_tendsto_integral hR tendsto_neg_atTop_atBot tendsto_id
  have lim := ((((hlim Neg.neg abs_neg).sub (hlim id (fun _ => rfl))).add (hu.const_mul I)).sub (hl.const_mul I))
  apply tendsto_nhds_unique (l := atTop) (f := fun _ : ℝ => c) _ tendsto_const_nhds
  apply Tendsto.congr' _ (by simpa [vertical] using lim)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy using hr y hy

private lemma arch_shift {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    vertical 2 (fun s => arch s*Q a h t s) = vertical (1/2) (fun s => arch s*Q a h t s) := by
  obtain ⟨B,hB,hQ⟩ := Q_decay ha ha1 hh t
  let F := fun s => arch s*Q a h t s
  have h := rectangle_limit (F := F) (l := 1/2) (r := 2) (B := 10*B) (c := 0) (by norm_num)
    (arch_int ha ha1 hh t _ (by norm_num)) (arch_int ha ha1 hh t _ (by norm_num))
    (fun x hx y _ => by
      rw [show ‖F (V x y)‖ = _ from norm_mul _ _,←decay_growth]
      exact (mul_le_mul (arch_norm hx y) (hQ x ⟨by linarith [hx.1],hx.2⟩ y) (norm_nonneg _) (by linarith [growth_ge y])).trans_eq (by ring))
    (fun Y _ => by
      have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨1/2,-Y⟩ ⟨2,Y⟩ (by
        intro s hs
        have hx := hs.1
        change s.re ∈ uIcc (1/2:ℝ) 2 at hx
        rw [uIcc_of_le (by norm_num)] at hx
        exact ((arch_diff (by linarith [hx.1] : 0 < s.re)).mul (Q_entire ha hh t s)).differentiableWithinAt)
      exact H)
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h)

end NegMomentsGW

namespace NegMomentsGW
open Complex MeasureTheory Set Filter
open scoped Topology

private lemma poles_sum {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    vertical 2 (fun s => poles s*Q a h t s) + vertical 2 (fun s => poles s*Q a h (-t) s) =
      2*Real.pi*(Q a h t 0 + Q a h t 1) := by
  classical
  obtain ⟨B,hB,hQ⟩ := Q_decay ha ha1 hh t
  let F := fun s => poles s*Q a h t s
  have hcon := Q_entire ha hh t
  have hcut (Y : ℝ) (hY : 1 < Y) :
      rectBdInt (-1) 2 (-Y) Y F = 2 * Real.pi * I * (Q a h t 0 + Q a h t 1) := by
    have hlocal (p q : ℂ) (hne : p ≠ q) :
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
        (1/(s-p)+1/(s-q))*Q a h t s = Q a h t p/(s-p)+g s := by
      refine ⟨fun s => dslope (Q a h t) p s + Q a h t s/(s-q),
        ((hcon.analyticAt p).dslope p).add ((hcon.analyticAt p).div
          (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)), ?_⟩
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with s hs hs'
      rw [dslope_of_ne _ hs,slope_def_field]
      field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr hs']
      ring
    have HR := residue_rectangle_simple_poles F (-1) 2 (-Y) Y {0,1} (Q a h t)
      (by norm_num) (by linarith) (fun p hp => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> norm_num <;> linarith)
      (fun p hp => by
        have h0 : p ≠ 0 := fun e => hp.2 (by simp [e])
        have h1 : p ≠ 1 := fun e => hp.2 (by simp [e])
        have hpole := (differentiableAt_const (1:ℂ)).div differentiableAt_id h0
        exact ((hpole.add ((differentiableAt_const (1:ℂ)).div (differentiableAt_id.sub_const 1)
          (sub_ne_zero.mpr h1))).mul (hcon p)).differentiableWithinAt)
      (fun p hp => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl
        · simpa [F,poles] using hlocal 0 1 zero_ne_one
        · simpa [F,poles,add_comm] using hlocal 1 0 one_ne_zero)
    simpa using HR
  have H := rectangle_limit (F := F) (B := 2*B) (by norm_num : (-1:ℝ) ≤ 2)
    (pole_int ha ha1 hh t _ (.inr rfl)) (pole_int ha ha1 hh t _ (.inl rfl))
    (fun x hx y hy => by
      have h1 := (Complex.abs_im_le_norm (V x y))
      have h2 := (Complex.abs_im_le_norm (V x y-1))
      change |(V x y).im| ≤ _ at h1
      rw [show (V x y).im = y by simp [V]] at h1
      rw [show (V x y-1).im = y by simp [V]] at h2
      have hp : ‖poles (V x y)‖ ≤ 2 := (norm_add_le _ _).trans (by
        simp only [norm_div,norm_one]
        linarith [one_div_le_one_div_of_le zero_lt_one (hy.trans h1),one_div_le_one_div_of_le zero_lt_one (hy.trans h2)])
      change ‖poles _ * Q a h t _‖ ≤ _
      rw [norm_mul,←decay_growth]
      have hl := mul_le_mul (hp.trans (show (2:ℝ) ≤ 2*growth y by linarith [growth_ge y])) (hQ x hx y)
        (norm_nonneg _) (show 0 ≤ 2*growth y by linarith [growth_ge y])
      convert hl using 1; ring) hcut
  dsimp only [F] at H
  rw [fold_left a h t poles poles_refl] at H
  apply mul_left_cancel₀ I_ne_zero
  linear_combination H

private noncomputable def primes (a h t : ℝ) := ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
  ((weight a h (Real.log n) * ArithmeticFunction.vonMangoldt n /
    (Real.log n * Real.sqrt n) : ℝ) : ℂ) * (n:ℂ)^(-(t:ℂ)*I)

private lemma prime_right {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    vertical 2 (fun s => zld s*Q a h t s) = -(2*(Real.pi:ℂ))*primes a h t := by
  unfold primes
  rw [←prime_integral ha ha1 hh t]
  unfold vertical
  rw [←integral_sub_left_eq_self (fun y : ℝ => zld (V 2 y)*Q a h t (V 2 y)) volume t]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [V,Q_line]
  norm_num [zld,W,rightLine,sub_sub_cancel]
  exact mul_comm _ _

private lemma primes_neg (a h t : ℝ) : (primes a h (-t)).re = (primes a h t).re := by
  have e : primes a h (-t) = starRingEnd ℂ (primes a h t) := by
    unfold primes
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    have ha : (n:ℂ).arg ≠ Real.pi := by
      rw [←Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
      exact Real.pi_ne_zero.symm
    rw [map_mul,Complex.conj_ofReal]
    congr 1
    have hc := Complex.cpow_conj (n:ℂ) (-(t:ℂ)*I) ha
    simpa using hc
  rw [e,Complex.conj_re]

private lemma explicit_formula (hRH : RiemannHypothesis) {a h : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    1/2*(∑' r : Zeros, mult r * (majorant a h (t-r.1.im : ℝ)).re) =
      -(primes a h t).re + (Q a h t 0 + Q a h t 1).re/2 +
        ((vertical (1/2) (fun s => arch s*Q a h t s)).re +
         (vertical (1/2) (fun s => arch s*Q a h (-t) s)).re)/(4*Real.pi) := by
  let P := fun s => deriv xi s / xi s
  have full := guinand_contour hRH ha ha1 hh t
  change I*vertical 2 (fun s => P s*Q a h t s) - I*vertical (-1) (fun s => P s*Q a h t s) = _ at full
  rw [fold_left a h t P (fun s => (xi_neg_logDeriv_eq_one_sub (w := s)).symm)] at full
  have split (v : ℝ) : vertical 2 (fun s => P s*Q a h v s) =
      -(2*(Real.pi:ℂ))*primes a h v + vertical 2 (fun s => poles s*Q a h v s) +
      vertical (1/2) (fun s => arch s*Q a h v s) := by
    rw [←arch_shift ha ha1 hh v,←prime_right ha ha1 hh v]
    unfold vertical
    let U := fun y => zld (V 2 y)*Q a h v (V 2 y)
    let T := fun y => poles (V 2 y)*Q a h v (V 2 y)
    let G := fun y => arch (V 2 y)*Q a h v (V 2 y)
    have hU : Integrable U := zld_int ha ha1 hh v
    have hT : Integrable T := pole_int ha ha1 hh v _ (.inl rfl)
    have hG : Integrable G := arch_int ha ha1 hh v 2 (by norm_num)
    calc _ = ∫ y : ℝ, (U+T) y + G y := integral_congr_ae (ae_of_all _ fun y => by
           dsimp [U,T,G,P,zld]; rw [right_split]; ring)
         _ = _ := by rw [integral_add (hU.add hT) hG]; congr 1; exact integral_add hU hT
  have H := poles_sum ha ha1 hh t
  rw [split,split] at full
  have E := congrArg Complex.im full
  have J := congrArg Complex.re H
  norm_num [Complex.mul_re,Complex.mul_im,primes_neg] at E J
  rw [Complex.add_re]
  simp only [Complex.ofReal_sub] at *
  field_simp [Real.pi_ne_zero]
  linarith only [E,J]

end NegMomentsGW

namespace NegMomentsGW
open Complex MeasureTheory Set Filter
open scoped Topology

private noncomputable def Mval (a h x : ℝ) := (majorant a h x).re
private noncomputable def err (a h : ℝ) := 1 + (1-L h a)/h^2
private noncomputable def mass (a h : ℝ) := ∫ x : ℝ, Mval a h x
private noncomputable def dt (t : ℝ) := Real.log (2+|t|)
private lemma m_nonneg {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (x : ℝ) :
    0 ≤ Mval a h x := by
  obtain ⟨_,_,_,_,_,_,H⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  unfold Mval
  rw [majorant_real ha,ofReal_re]
  apply le_trans _ ((H a h ha ha1 hh).1 x)
  apply Real.log_nonneg ((one_le_div (by positivity)).mpr _)
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
private lemma m_int {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) :
    Integrable (Mval a h) := by
  obtain ⟨B,hB⟩ := majorant_strip ha (by linarith) hh 0
  have hc := Complex.continuous_re.comp ((majorant_entire ha hh).continuous.comp Complex.continuous_ofReal)
  apply (integrable_inv_one_add_sq.const_mul B).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun x => (Complex.abs_re_le_norm _).trans (by simpa using hB x 0 le_rfl)
private lemma m_log_bound {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (x : ℝ) :
    Mval a h x * Real.log (1+|x|) ≤ Mval a h x + 64*err a h*decay x := by
  have hm := m_nonneg ha ha1 hh x
  have he : 0 ≤ err a h := by unfold err; exact add_nonneg zero_le_one (div_nonneg (by linarith [L_nonpos ha hh]) (sq_nonneg _))
  have hdec : 0 ≤ decay x := by unfold decay; positivity
  by_cases hx : |x| ≤ 1
  · have hl := Real.log_le_log (by positivity : 0 < 1+|x|) (show 1+|x| ≤ 2 by linarith)
    have hl1 : Real.log (1+|x|) ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left hl1 hm,mul_nonneg (show 0 ≤ 64*err a h by positivity) hdec]
  · have htail := majorant_tail ha (by linarith) hh (x:ℂ)
    simp only [ofReal_re,ofReal_im,abs_zero,mul_zero,Real.exp_zero] at htail
    have hs : x^2 * Mval a h x ≤ 8*err a h := by
      apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg x)).trans
      unfold err; convert htail using 1; ring
    have hq : (1+|x|)^2 ≤ 4*x^2 := by nlinarith [sq_abs x,mul_nonneg (by linarith : 0 ≤ |x|-1) (by positivity : 0 ≤ 3*|x|+1)]
    have hb : Mval a h x ≤ 32*err a h*(1+|x|)^(-2:ℝ) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_two,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hq hm,hs]
    have hlog := Real.log_le_rpow_div (show 0 ≤ 1+|x| by positivity) (by norm_num : (0:ℝ)<1/2)
    change Real.log (1+|x|) ≤ growth x/(1/2) at hlog
    have H := mul_le_mul hb hlog (Real.log_nonneg (by linarith [abs_nonneg x])) (by positivity)
    rw [←decay_growth]
    linarith only [H,hm]
private lemma arch_central_re (t x : ℝ) :
    (arch (V (1/2) (t-x))).re ≤ dt t/2 + 5 + Real.log (1+|x|)/2 := by
  set z := V (1/2) (t-x)/2
  have hD := (Complex.re_le_norm _).trans (digamma_log_bound (z := z) (by norm_num [z,V]))
  simp only [sub_re,ofReal_re] at hD
  have hn : 1+‖z‖ ≤ (2+|t|)*(1+|x|) := by
    have ht := norm_add_le ((1/2:ℝ):ℂ) ((t-x:ℝ)*I : ℂ)
    simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at ht
    have hz : ‖z‖ = ‖((1/2:ℝ):ℂ)+((t-x:ℝ):ℂ)*I‖ / 2 := by simp [z,V]
    rw [hz]
    nlinarith [abs_sub t x,mul_nonneg (abs_nonneg t) (abs_nonneg x),abs_nonneg x,abs_nonneg t]
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  change ((Complex.digamma z - (Real.log Real.pi : ℂ))/2).re ≤ _
  simp only [div_ofNat_re,sub_re,ofReal_re,dt]
  linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)]

private lemma arch_estimate {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    (vertical (1/2) (fun s => arch s*Q a h t s)).re ≤
      (dt t/2+6)*mass a h + 32*err a h*(∫ x, decay x) := by
  let F := fun y : ℝ => arch (V (1/2) y)*Q a h t (V (1/2) y)
  have hF : Integrable F := arch_int ha ha1 hh t _ (by norm_num)
  let G := fun x : ℝ => (F (t-x)).re
  have hG : Integrable G := by
    have H : Integrable (fun x : ℝ => F (t-x)) := by simpa [sub_eq_add_neg] using (hF.comp_add_left t).comp_neg
    exact H.re
  have eqn : (vertical (1/2) (fun s => arch s*Q a h t s)).re = ∫ x, G x := by
    have E : (∫ y, (F y).re) = (∫ y, F y).re := integral_re hF
    change (∫ y, F y).re = _
    rw [←E]
    exact (integral_sub_left_eq_self (fun y => (F y).re) volume t).symm
  have hmi := m_int ha ha1 hh
  rw [eqn, mass,←integral_const_mul,←integral_const_mul,←integral_add (hmi.const_mul _) (decay_int.const_mul _)]
  apply integral_mono hG ((hmi.const_mul _).add (decay_int.const_mul _))
  intro x
  have HQ : Q a h t (V (1/2) (t-x)) = (Mval a h x : ℂ) := by
    rw [V,Q_line]
    simp only [sub_self,ofReal_zero,zero_mul,add_zero,sub_sub_cancel,Mval,majorant_real ha,ofReal_re]
  change (arch _ * Q a h t _).re ≤ _
  rw [HQ,Complex.re_mul_ofReal]
  dsimp only [Pi.add_apply]
  have hm := m_nonneg ha ha1 hh x
  linarith only [mul_le_mul_of_nonneg_right (arch_central_re t x) hm,m_log_bound ha ha1 hh x,hm]

end NegMomentsGW

namespace NegMomentsGW
open Complex MeasureTheory Set Filter
private lemma zeta_lower (t : ℝ) : (1/4:ℝ) ≤ ‖riemannZeta (line 2 t)‖ := by
  let χ : DirichletCharacter ℂ 1 := 1
  set c := line 2 t
  rw [←DirichletCharacter.LFunction_modOne_eq]
  change 1/4 ≤ ‖DirichletCharacter.LFunction χ c‖
  have hre : c.re = 5/2 := by norm_num [c,line]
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
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
      rw [←Real.rpow_two ((k+2:ℕ):ℝ)]
      exact div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k+2 by omega)) (by norm_num))
    have hsn := (hsum.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))).norm
    have hsg : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      have hs' := Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)
      refine Summable.congr (hs'.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))) fun k => ?_
      have hp : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [Function.comp_apply, Real.rpow_neg hp.le, Real.rpow_two, one_div]
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((Summable.tsum_le_tsum hterm hsn hsg).trans NegMomentsGW.Landau.tsum_inv_sq_from_two_le_three_quarters)
  have htri := norm_sub_norm_le (1 : ℂ) (-∑' k : ℕ, LSeries.term (χ ·) c (k + 2))
  rw [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith

end NegMomentsGW

namespace NegMomentsGW
open Complex MeasureTheory Set Filter

private noncomputable def poleError (a h t : ℝ) :=
  |t|^(-2:ℤ) * (1+(1+Real.exp (h/2))*(1-L h a)/h^2)

private lemma pole_pair_bound {a h t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (ht : 10 ≤ |t|) :
    (Q a h t 0 + Q a h t 1).re / 2 ≤ 8*poleError a h t := by
  have h0 := pole_bound ha ha1 hh t (-1/2) ht (by norm_num)
  have h1 := pole_bound ha ha1 hh t (1/2) ht (by norm_num)
  have e0 : Q a h t 0 = majorant a h ((t:ℂ)+((-1/2:ℝ):ℂ)*I) := by unfold Q; push_cast; ring_nf
  have e1 : Q a h t 1 = majorant a h ((t:ℂ)+((1/2:ℝ):ℂ)*I) := by unfold Q; push_cast; ring_nf
  rw [add_re,e0,e1]
  have A := (Complex.re_le_norm _).trans h0
  have B := (Complex.re_le_norm _).trans h1
  change _ ≤ 8 * (|t|^(-2:ℤ) * (1 + (1+Real.exp (h/2))*(1-L h a)/h^2))
  simp only [L,E,sub_eq_add_neg] at *
  linarith only [A,B]

private lemma arch_pair_bound {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (t : ℝ) :
    ((vertical (1/2) (fun s => arch s*Q a h t s)).re +
      (vertical (1/2) (fun s => arch s*Q a h (-t) s)).re)/(4*Real.pi) ≤
      dt t * ((2-a)/2 + (-L h a)/h) + 12*(1+(-L h a)/h) + 16*err a h*(∫ x, decay x) := by
  have hD : 0 ≤ dt t := Real.log_nonneg (by linarith [abs_nonneg t])
  have hn := arch_estimate ha ha1 hh (-t)
  rw [show dt (-t) = dt t by simp [dt]] at hn
  have hm : mass a h/(4*Real.pi) ≤ (2-a)/2+(-L h a)/h := by
    change (∫ x : ℝ, (majorant a h x).re)/(4*Real.pi) ≤ _
    rw [majorant_mass ha ha1 hh]
    gcongr
    linarith [L_nonpos (a := 2) (by norm_num) hh]
  have he : 0 ≤ err a h := add_nonneg zero_le_one (div_nonneg (by linarith [L_nonpos ha hh]) (sq_nonneg _))
  have hi : 0 ≤ ∫ x, decay x := integral_nonneg fun x => by unfold decay; positivity
  calc _ ≤ ((dt t+12)*mass a h + 64*err a h*(∫ x, decay x))/(4*Real.pi) := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           linarith only [arch_estimate ha ha1 hh t,hn]
       _ = (dt t+12)*(mass a h/(4*Real.pi)) + (16*err a h*(∫ x, decay x))/Real.pi := by ring
       _ ≤ (dt t+12)*((2-a)/2+(-L h a)/h) + 16*err a h*(∫ x, decay x) := by
           apply add_le_add (mul_le_mul_of_nonneg_left hm (by linarith))
           exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
       _ ≤ _ := by linarith only [ha]

private theorem finished (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a h t : ℝ), 0 < a → a ≤ 1 → 0 < h → 10 ≤ |t| →
    -Real.log ‖riemannZeta (line a t)‖ ≤ dt t * (-L h a)/h - (primes a h t).re +
      C * (1+(-L h a)/h + (1-L h a)/h^2 + poleError a h t) := by
  let J : ℝ := ∫ x, decay x
  have hJ : 0 ≤ J := integral_nonneg fun x => by unfold decay; positivity
  refine ⟨40+16*J,by positivity,fun a h t ha ha1 hh ht => ?_⟩
  have H := zero_majorization hRH ha ha1 hh (t := t) (by intro e; norm_num [e] at ht)
    (summable_majorant_zeros hRH ha ha1 hh t)
  rw [explicit_formula hRH ha ha1 hh t] at H
  have hA := arch_pair_bound ha ha1 hh t
  have hP := pole_pair_bound ha ha1 hh ht
  have hK := completion_growth ha ha1 ht
  have hz := Real.log_le_log (by norm_num : (0:ℝ)<1/4) (zeta_lower t)
  have hc : -(2:ℝ) ≤ Real.log (1/4) := by
    rw [one_div,Real.log_inv,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hH := L_nonpos ha hh
  have h1 : 0 ≤ (-L h a)/h := div_nonneg (by linarith) hh.le
  have h2 : 0 ≤ (1-L h a)/h^2 := div_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ poleError a h t := by
    unfold poleError
    have hpos : 0 ≤ 1-L h a := by linarith
    positivity
  change _ ≤ dt t*((2-a)/2+(-L h a)/h)+12*(1+(-L h a)/h)+16*err a h*J at hA
  change (2-a)/2 * dt t - 14 ≤ _ at hK
  let U := 1+(-L h a)/h+(1-L h a)/h^2+poleError a h t
  have e1 : 1 ≤ U := by dsimp [U]; linarith
  have e2 : 1+(-L h a)/h ≤ U := by dsimp [U]; linarith
  have e3 : poleError a h t ≤ U := by dsimp [U]; linarith
  have e4 : err a h ≤ U := by dsimp [U,err]; linarith
  have e5 := mul_le_mul_of_nonneg_right e4 hJ
  change _ ≤ dt t * (-L h a)/h - _ + (40+16*J)*U
  simp only [div_eq_mul_inv] at H hA hP hK hz hc e1 e2 e3 e5 ⊢
  linarith only [H,hA,hP,hK,hz,hc,e1,e2,e3,e5]

end NegMomentsGW

open NegMomentsGW in
theorem Conjectures.NegMoments.ZetaGuinandWeilInequality :
open MeasureTheory in RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ (η h t : ℝ), 0 < η → η ≤ 1 → 0 < h → 10 ≤ |t| → let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h))); let Dt : ℝ := Real.log (2 + |t|); let Pt : ℝ := |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2); let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0; -Real.log ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤ Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re + C * (1 + H1 / h + (1 + H1) / h ^ 2 + Pt) := by
  intro hRH
  obtain ⟨C,hC,H⟩ := finished hRH
  refine ⟨C,hC,fun a h t ha ha1 hh ht => ?_⟩
  simpa only [line,dt,L,E,primes,weight,poleError,sub_eq_add_neg] using H a h t ha ha1 hh ht
