import Mathlib

open MeasureTheory Set Real
namespace Conjectures.NegMoments

private noncomputable def P (u v : ℝ) := u / (u ^ 2 + v ^ 2)
private noncomputable def D (h u : ℝ) := Real.cosh (h * u) - 1
private noncomputable def A (h u v : ℝ) :=
  P u v * ((Real.cosh (h * u) - Real.cos (h * v)) / D h u)
private noncomputable def K (h y u : ℝ) := Real.sinh ((h-y)*u) / D h u
private noncomputable def E (h u : ℝ) := Real.exp (-(u*h))
private noncomputable def R (h u : ℝ) := E h u / (1 - E h u)
private noncomputable def L (h u : ℝ) := Real.log (1 - E h u)

private lemma dp {h u : ℝ} (hh : 0 < h) (hu : 0 < u) : 0 < D h u :=
  sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh hu).ne')

private lemma ep (h u : ℝ) : 0 < E h u := Real.exp_pos _
private lemma elt {h u : ℝ} (hh : 0 < h) (hu : 0 < u) : E h u < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu hh))

private lemma pc {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ContinuousOn (fun u => P u v) (Icc a 2) := by
  unfold P
  apply ContinuousOn.div (f := fun u : ℝ => u) (g := fun u => u^2+v^2) (by fun_prop) (by fun_prop)
  intro u hu
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha.trans_le hu.1)) (sq_nonneg v)).ne'

private lemma ac {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (v : ℝ) :
    ContinuousOn (fun u => A h u v) (Icc a 2) := by
  unfold A D
  apply (pc ha v).mul
  refine ContinuousOn.div (f := fun u : ℝ => Real.cosh (h*u)-Real.cos (h*v)) (g := fun u => Real.cosh (h*u)-1) (by fun_prop) (by fun_prop) ?_
  exact fun u hu => (dp hh (ha.trans_le hu.1)).ne'

private lemma kc {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (y : ℝ) :
    ContinuousOn (K h y) (Icc a 2) := by
  unfold K D
  refine ContinuousOn.div (f := fun u : ℝ => Real.sinh ((h-y)*u)) (g := fun u => Real.cosh (h*u)-1) (by fun_prop) (by fun_prop) ?_
  exact fun u hu => (dp hh (ha.trans_le hu.1)).ne'

private lemma rc {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (R h) (Icc a 2) := by
  unfold R E
  refine ContinuousOn.div (f := fun u : ℝ => Real.exp (-(u*h))) (g := fun u => 1-Real.exp (-(u*h))) (by fun_prop) (by fun_prop) ?_
  exact fun u hu => (sub_pos.mpr (elt hh (ha.trans_le hu.1))).ne'

private lemma primitive {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (v : ℝ) :
    Real.log ((4 + v ^ 2)/(a ^ 2 + v ^ 2)) = 2 * ∫ u in Icc a 2, P u v := by
  rw [Real.log_div (by positivity) (by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha2, ← intervalIntegral.integral_const_mul]
  have eqn : ∀ u ∈ uIcc a 2, HasDerivAt (fun x : ℝ => Real.log (x^2 + v^2)) (2 * P u v) u := by
    intro u hu
    rw [uIcc_of_le ha2] at hu
    have hp : 0 < u := ha.trans_le hu.1
    convert ((((hasDerivAt_id u).pow 2).add_const (v^2)).log (by dsimp; positivity)) using 1 <;>
      simp [P]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt eqn
    ((continuousOn_const.mul (pc ha v)).intervalIntegrable_of_Icc ha2)
  norm_num only [Nat.reducePow, OfNat.ofNat, show (2 : ℝ)^2 = 4 by norm_num] at hi
  exact hi.symm

private lemma maj {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) (v : ℝ) :
    Real.log ((4 + v^2)/(a^2 + v^2)) ≤ 2 * ∫ u in Icc a 2, A h u v := by
  rw [primitive ha ha2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply setIntegral_mono_on ((pc ha v).integrableOn_compact isCompact_Icc)
    ((ac ha hh v).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro u hu
  have hp := ha.trans_le hu.1
  apply le_mul_of_one_le_right (by unfold P; positivity)
  exact (one_le_div (dp hh hp)).mpr (by unfold D; linarith [Real.cos_le_one (h*v)])

private lemma eint {a y : ℝ} (ha2 : a ≤ 2) (_hy : 0 < y) :
    y * (∫ u in Icc a 2, E y u) = E y a - E y 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha2]
  have hd (u : ℝ) : HasDerivAt (E y) (-y * E y u) u := by
    unfold E
    convert (((hasDerivAt_id u).mul_const y).neg.exp) using 1 <;> simp; ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := 2) (fun u _ => hd u)
    (Continuous.intervalIntegrable (by unfold E; fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at eqn
  linarith

private lemma ld {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt (L h) (h * R h u) u := by
  have he : HasDerivAt (E h) (-h * E h u) u := by
    unfold E
    convert (((hasDerivAt_id u).mul_const h).neg.exp) using 1 <;> simp; ring
  convert ((he.const_sub 1).log (sub_pos.mpr (elt hh hu)).ne') using 1 <;> first | rfl | simp [R, mul_div_assoc]

private lemma rint {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) :
    h * (∫ u in Icc a 2, R h u) = L h 2 - L h a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha2,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [uIcc_of_le ha2] at hu
    exact ld hh (ha.trans_le hu.1)
  · exact (continuousOn_const.mul (rc ha hh)).intervalIntegrable_of_Icc ha2

private lemma dform {h u : ℝ} : D h u = (1-E h u)^2 / (2*E h u) := by
  have eqn : Real.exp (h*u) = (E h u)⁻¹ := by simp [E, Real.exp_neg, mul_comm]
  unfold D
  rw [Real.cosh_eq, eqn, show Real.exp (-(h*u)) = E h u by simp [E, mul_comm]]
  field_simp [(ep h u).ne']
  ring

private lemma kform {h y u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    K h y u = (E y u - E h u)*(E y u + E h u)/(E y u*(1-E h u)^2) := by
  have eqn : Real.exp ((h-y)*u) = E y u / E h u := by
    unfold E
    rw [← Real.exp_sub]; congr 1; ring
  unfold K
  rw [Real.sinh_eq, Real.exp_neg, eqn, dform]
  field_simp [(ep y u).ne', (ep h u).ne', (sub_pos.mpr (elt hh hu)).ne']
  ring

/-- Use q = exp (-h*u) and s = exp (-y*u), with q ≤ s ≤ 1. -/
private lemma kbounds {h y u : ℝ} (hh : 0 < h) (hy : 0 < y) (hyh : y ≤ h) (hu : 0 < u) :
    0 ≤ K h y u ∧ K h y u ≤ E y u / (1-E h u)^2 ∧
    |K h y u - E y u| ≤ 2*R h u ∧
    K h y u ≤ 4*E y u + (8*(1-y/h))*R h u := by
  let q := E h u
  let s := E y u
  have hq : 0 < q := ep h u
  have hs : 0 < s := ep y u
  have hq1 : q < 1 := elt hh hu
  have hs1 : s < 1 := elt hy hu
  have hqs : q ≤ s := Real.exp_le_exp.mpr (by nlinarith)
  have hd : 0 < 1-q := by linarith
  have ht : 0 ≤ 1-y/h := sub_nonneg.mpr ((div_le_one hh).mpr hyh)
  have idn : K h y u = (s-q)*(s+q)/(s*(1-q)^2) := kform hh hu
  have hk0 : 0 ≤ K h y u := by rw [idn]; positivity
  have hk1 : K h y u ≤ s/(1-q)^2 := by
    rw [idn, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg q) (sq_nonneg (1-q))]
  have hklo : s-q ≤ K h y u := by
    rw [idn, le_div_iff₀ (by positivity)]
    have d1 : (1-q)^2 ≤ 1 := by nlinarith [mul_pos hq hd]
    calc
      (s-q)*(s*(1-q)^2) ≤ (s-q)*(s*1) := by gcongr
      _ ≤ (s-q)*(s+q) := by gcongr; linarith
  have hkhi : K h y u ≤ s + 2*q/(1-q) := by
    rw [idn, div_le_iff₀ (by positivity)]
    have alg : (s + 2*q/(1-q))*(s*(1-q)^2) = s^2*(1-q)^2 + 2*q*s*(1-q) := by
      field_simp
    rw [alg]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.le) hq.le)
      (mul_nonneg (sub_nonneg.mpr hs1.le) hd.le), mul_nonneg (sq_nonneg q) (mul_nonneg (sub_nonneg.mpr hs1.le) (by positivity : 0 ≤ 1+s))]
  refine ⟨hk0, hk1, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · change -(2*(q/(1-q))) ≤ _
    have : q ≤ 2 * (q/(1-q)) := by rw [← mul_div_assoc, le_div_iff₀ hd]; nlinarith [sq_nonneg q]
    linarith
  · change _ ≤ 2*(q/(1-q))
    rw [← mul_div_assoc]
    linarith
  · change K h y u ≤ 4*s + (8*(1-y/h))*(q/(1-q))
    by_cases half : q ≤ 1/2
    · have : s/(1-q)^2 ≤ 4*s := by
        rw [div_le_iff₀ (by positivity)]
        have hh' : (1/2:ℝ)^2 ≤ (1-q)^2 := by gcongr; linarith
        nlinarith [mul_le_mul_of_nonneg_left hh' hs.le]
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) ht) (div_nonneg hq.le hd.le)]
    · have eh := Real.add_one_le_exp (u*h)
      have invq : Real.exp (u*h) = q⁻¹ := by simp [q, E, Real.exp_neg]
      rw [invq, ← one_div, le_div_iff₀ hq] at eh
      have hdif : s-q ≤ (h-y)*u := by
        have e := Real.add_one_le_exp (-((h-y)*u))
        have prod : s * Real.exp (-((h-y)*u)) = q := by
          dsimp [s,q,E]; rw [← Real.exp_add]; congr 1; ring
        nlinarith [mul_le_mul_of_nonneg_left e hs.le,
          mul_nonneg (sub_nonneg.mpr hs1.le) (mul_nonneg (sub_nonneg.mpr hyh) hu.le)]
      have hsml : K h y u ≤ 2*((h-y)*u)/(1-q)^2 := by
        rw [idn, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn : (s-q)*(s+q) ≤ ((h-y)*u)*(2*s) := by gcongr; linarith
        nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (1-q))]
      have hx : h*u ≤ (1-q)/q := (le_div_iff₀ hq).mpr (by nlinarith)
      have hid : (h-y)*u = (1-y/h)*(h*u) := by field_simp
      rw [hid] at hsml
      have bound : 2*((1-y/h)*(h*u))/(1-q)^2 ≤ (8*(1-y/h))*(q/(1-q)) := by
        calc
          _ ≤ 2*((1-y/h)*((1-q)/q))/(1-q)^2 := by gcongr
          _ = (1-y/h)*(2/q)/(1-q) := by field_simp
          _ ≤ (1-y/h)*(8*q)/(1-q) := by
            gcongr
            rw [div_le_iff₀ hq]
            nlinarith [sq_nonneg (q-1/2)]
          _ = _ := by ring
      linarith

private lemma bineq {a h y : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h)
    (hy : 0 < y) (hyh : y ≤ h) :
    let b := y * ∫ u in Icc a 2, K h y u
    0 ≤ b ∧ b ≤ 8*(1+(y/h)*(1-y/h)*(-L h a)) ∧
    |b - (E y a - E y 2)| ≤ 2*(y/h)*(1+(-L h a)) ∧
    b ≤ (1-E h a)^(-2:ℤ)*E y a := by
  dsimp only
  let μ := volume.restrict (Icc a 2)
  have hi := kc ha hh y |>.integrableOn_compact (μ := volume) isCompact_Icc
  have hr := rc ha hh |>.integrableOn_compact (μ := volume) isCompact_Icc
  have he : Integrable (E y) μ := (show Continuous (E y) by unfold E; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hb : ∀ᵐ u ∂μ, 0 ≤ K h y u ∧ K h y u ≤ E y u / (1-E h u)^2 ∧
      |K h y u - E y u| ≤ 2*R h u ∧ K h y u ≤ 4*E y u + (8*(1-y/h))*R h u :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu => kbounds hh hy hyh (ha.trans_le hu.1)
  have hlog : L h 2 ≤ 0 := Real.log_nonpos (sub_pos.mpr (elt hh (by norm_num))).le
    (sub_le_self _ (ep h 2).le)
  have yint : y*(∫ u, E y u ∂μ) ≤ 1 := by
    rw [show y*(∫ u, E y u ∂μ) = _ from eint ha2 hy]
    linarith [elt hy ha, ep y 2]
  have ir : ∫ u, R h u ∂μ ≤ (-L h a)/h :=
    (le_div_iff₀ hh).mpr (by linarith [rint ha ha2 hh])
  refine ⟨mul_nonneg hy.le (integral_nonneg_of_ae (hb.mono fun _ hu => hu.1)), ?_, ?_, ?_⟩
  · have hcmp := integral_mono_ae hi ((he.const_mul 4).add (hr.const_mul (8*(1-y/h))))
      (hb.mono fun _ hu => hu.2.2.2)
    simp only [Pi.add_apply] at hcmp
    rw [integral_add (he.const_mul 4) (hr.const_mul (8*(1-y/h))), integral_const_mul, integral_const_mul] at hcmp
    have t0 := sub_nonneg.mpr ((div_le_one hh).mpr hyh)
    calc
      _ ≤ y*(4*(∫ u, E y u ∂μ)+(8*(1-y/h))*(∫ u, R h u ∂μ)) := by gcongr
      _ ≤ 4*(y*(∫ u, E y u ∂μ))+y*(8*(1-y/h))*((-L h a)/h) := by
        nlinarith only [mul_le_mul_of_nonneg_left ir (show 0 ≤ y*(8*(1-y/h)) by positivity)]
      _ ≤ _ := by linarith only [yint, show y*(8*(1-y/h))*((-L h a)/h) = 8*((y/h)*(1-y/h)*(-L h a)) by ring]
  · rw [← eint ha2 hy, ← mul_sub, abs_mul, abs_of_pos hy, ← integral_sub hi he]
    have leabs := abs_integral_le_integral_abs (μ := μ) (f := fun u => K h y u - E y u)
    have hm := integral_mono_ae (hi.sub he).abs (hr.const_mul 2) (hb.mono fun _ hu => hu.2.2.1)
    rw [integral_const_mul] at hm
    calc
      _ ≤ y*(2*((-L h a)/h)) := by gcongr; exact leabs.trans (hm.trans (by gcongr))
      _ ≤ _ := by linarith [show y*(2*((-L h a)/h)) = 2*(y/h)*(-L h a) by ring, div_pos hy hh]
  · let d := (1-E h a)^(-2:ℤ)
    have hd : 0 < d := zpow_pos (sub_pos.mpr (elt hh ha)) _
    have hcmp : ∀ᵐ u ∂μ, K h y u ≤ d * E y u := by
      filter_upwards [hb, ae_restrict_mem (μ := volume) measurableSet_Icc] with u hb' hu
      apply hb'.2.1.trans
      have hmono : E h u ≤ E h a := Real.exp_le_exp.mpr (by nlinarith [hu.1])
      change _ ≤ (1-E h a)^(-2:ℤ)*E y u
      rw [zpow_neg, ← div_eq_inv_mul]
      have hda := sub_pos.mpr (elt hh ha)
      have hs := ep y u
      apply div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hda)
      gcongr
    have hm := integral_mono_ae hi (he.const_mul d) hcmp
    rw [integral_const_mul] at hm
    calc
      _ ≤ y * (d * ∫ u, E y u ∂μ) := by gcongr
      _ = d*(E y a-E y 2) := by rw [← eint ha2 hy]; ring
      _ ≤ _ := by gcongr; linarith [ep y 2]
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

private lemma tail_bound {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) (v : ℝ)
    (hv : 1 ≤ |v|) :
    2*(∫ u in Icc a 2, A h u v)-Real.log ((4+v^2)/(a^2+v^2)) ≤
      8*(1 + -L h a)/(h^2*v^2) := by
  have hv2 : 0 < v^2 := sq_pos_of_ne_zero (abs_pos.mp (lt_of_lt_of_le zero_lt_one hv))
  rw [primitive ha ha2, ← mul_sub, ← integral_sub ((ac ha hh v).integrableOn_compact isCompact_Icc)
    ((pc ha v).integrableOn_compact isCompact_Icc)]
  have hm : ∫ u in Icc a 2, A h u v - P u v ≤ ∫ u in Icc a 2, (2/v^2)*T h u := by
    apply setIntegral_mono_on (((ac ha hh v).sub (pc ha v)).integrableOn_compact isCompact_Icc)
      ((continuousOn_const.mul (tc ha hh)).integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro u hu
    have hp := ha.trans_le hu.1
    have d := dp hh hp
    have dn : 0 < u^2+v^2 := by positivity
    have eqn : A h u v-P u v = P u v*((1-Real.cos (h*v))/D h u) := by
      unfold A
      field_simp [d.ne']; unfold D; ring
    change A h u v - P u v ≤ (2/v^2)*T h u
    rw [eqn]
    calc
      _ ≤ (u/v^2)*(2/D h u) := by
        apply mul_le_mul _ _ (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) d.le) (by positivity)
        · unfold P; gcongr; nlinarith [sq_nonneg u]
        · gcongr; linarith [Real.neg_one_le_cos (h*v)]
      _ = _ := by unfold T; ring
  rw [integral_const_mul] at hm
  rw [le_div_iff₀ (by positivity)]
  have b := tint ha ha2 hh
  have c := mul_le_mul_of_nonneg_right hm (show 0 ≤ h^2*v^2 by positivity)
  have alg : (2/v^2 * (∫ u in Icc a 2, T h u))*(h^2*v^2) = 2*h^2*(∫ u in Icc a 2, T h u) := by
    field_simp [abs_pos.mp (lt_of_lt_of_le zero_lt_one hv)]
  rw [alg] at c
  nlinarith only [c,b]
open scoped FourierTransform

private noncomputable def phase (y v : ℝ) : ℂ := Complex.exp (-Complex.I * y * v)
private noncomputable def lap (c x : ℝ) : ℂ := (Real.exp (-c * |x|) : ℝ)
/-- Integrate the decaying exponential on each half-line before applying Fourier inversion. -/
private lemma bilateral {c : ℝ} (hc : 0 < c) (t : ℝ) :
    let g := fun x : ℝ => Complex.exp (Complex.I * t * x) * lap c x
    Integrable g ∧ (∫ x, g x) = 2*c/((c:ℂ)^2+(t:ℂ)^2) := by
  let g := fun x : ℝ => Complex.exp (Complex.I * t * x) * lap c x
  let z : ℂ := c + Complex.I*t
  let w : ℂ := -c + Complex.I*t
  have hz : 0 < z.re := by simpa [z] using hc
  have hw : w.re < 0 := by simpa [w] using neg_lt_zero.mpr hc
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  have left : EqOn (fun x : ℝ => Complex.exp (z*x)) g (Iic 0) := by
    intro x hx
    dsimp [z,g,lap]
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have right : EqOn (fun x : ℝ => Complex.exp (w*x)) g (Ioi 0) := by
    intro x hx
    dsimp [w,g,lap]
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have il := (integrableOn_exp_mul_complex_Iic hz 0).congr_fun left measurableSet_Iic
  have ir := (integrableOn_exp_mul_complex_Ioi hw 0).congr_fun right measurableSet_Ioi
  change Integrable g ∧ _
  refine ⟨integrableOn_univ.mp (Iic_union_Ioi (a := (0:ℝ)) ▸ il.union ir), ?_⟩
  change (∫ x, g x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi il ir, ← setIntegral_congr_fun measurableSet_Iic left,
    ← setIntegral_congr_fun measurableSet_Ioi right, integral_exp_mul_complex_Iic hz,
    integral_exp_mul_complex_Ioi hw]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have prod : z*w = -((c:ℂ)^2+(t:ℂ)^2) := by
    dsimp [z,w]; linear_combination t^2 * Complex.I_sq
  have hn : (c:ℂ)^2+(t:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (c^2+t^2) ≠ 0)
  field_simp
  dsimp [z,w] at *
  linear_combination (-2*(c:ℂ)*(t:ℂ)^2) * Complex.I_sq

private lemma pint {u : ℝ} (hu : 0 < u) : Integrable (P u) := by
  refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hu.ne')).const_mul u⁻¹).congr
    (Filter.Eventually.of_forall fun v => ?_)
  unfold P
  field_simp

private lemma laptrans {u : ℝ} (hu : 0 < u) :
    𝓕⁻ (lap (2*Real.pi*u)) = fun v => (P u v : ℂ)/(Real.pi:ℂ) := by
  let c := 2*Real.pi*u
  have hc : 0 < c := by dsimp [c]; positivity
  funext v
  rw [Real.fourierInv_eq']
  convert (bilateral hc (2*Real.pi*v)).2 using 1
  · apply integral_congr_ae
    filter_upwards with x
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 2; ring
  · dsimp [c,P]
    push_cast
    field_simp

private lemma phase_fourier (u y : ℝ) : (∫ v, (P u v : ℂ)*phase y v)/(Real.pi:ℂ) =
      (𝓕 (fun v => (P u v : ℂ)/(Real.pi:ℂ))) (y/(2*Real.pi)) := by
  rw [Real.fourier_eq', ← integral_div]
  apply integral_congr_ae
  filter_upwards with v
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  unfold phase
  have arg : ((-2*Real.pi*(y/(2*Real.pi)*v) : ℝ) : ℂ)*Complex.I = -Complex.I*y*v := by
    push_cast; field_simp
  rw [arg]; ring

private lemma lpint {c : ℝ} (hc : 0 < c) : Integrable (lap c) := by
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using (bilateral hc 0).1

private lemma inverse_p {u : ℝ} (hu : 0 < u) (z : ℝ) :
    𝓕 (fun v => (P u v : ℂ)/(Real.pi:ℂ)) z = lap (2*Real.pi*u) z := by
  have hc : 0 < 2*Real.pi*u := by positivity
  have hf := laptrans hu
  have hfi : Integrable (fun v => (P u v : ℂ)/(Real.pi:ℂ)) :=
    ((pint hu).ofReal (𝕜 := ℂ)).div_const (Real.pi : ℂ)
  have hcon : Continuous (lap (2*Real.pi*u)) := by unfold lap; fun_prop
  have heven : (fun x => lap (2*Real.pi*u) (-x)) = lap (2*Real.pi*u) := by funext x; simp [lap]
  have hfor := hf
  rw [Real.fourierInv_eq_fourier_comp_neg] at hfor
  change 𝓕 (fun x => lap (2*Real.pi*u) (-x)) = _ at hfor
  rw [heven] at hfor
  have hv := (lpint hc).fourier_fourierInv_eq (hfor.symm ▸ hfi) (v := z) hcon.continuousAt
  rwa [hf] at hv

private lemma poisson {u : ℝ} (hu : 0 < u) (y : ℝ) :
    (∫ v, (P u v : ℂ)*phase y v) = (Real.pi * E |y| u : ℝ) := by
  have eqn := phase_fourier u y
  rw [inverse_p hu] at eqn
  have eqv := (div_eq_iff (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ) ≠ 0)).mp eqn
  rw [eqv]
  dsimp [lap,E]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have alg : -(2*Real.pi*u)*(|y|/(2*Real.pi)) = -(u*|y|) := by field_simp
  rw [alg, Complex.ofReal_mul, mul_comm]
private noncomputable def Freq (h u y : ℝ) :=
  Real.cosh (h*u)*E |y| u - (E |y-h| u + E |y+h| u)/2

private lemma freq_eval {h : ℝ} (hh : 0 < h) (u y : ℝ) :
    Freq h u y = if |y| ≤ h then Real.sinh ((h-|y|)*u) else 0 := by
  wlog hy : 0 ≤ y generalizing y
  · have e := this (-y) (by linarith)
    have e₁ : -y-h = -(y+h) := by ring
    have e₂ : -y+h = -(y-h) := by ring
    simpa only [Freq,e₁,e₂,abs_neg,add_comm (E |y+h| u)] using e
  unfold Freq
  rw [abs_of_nonneg hy, abs_of_nonneg (show 0 ≤ y+h by linarith)]
  split_ifs with hs
  · rw [abs_of_nonpos (show y-h ≤ 0 by linarith)]
    simp only [E, Real.cosh_eq, Real.sinh_eq, neg_sub, sub_mul, mul_sub, mul_add, neg_add_rev,
      neg_sub, Real.exp_add, Real.exp_sub, Real.exp_neg, mul_comm h u, mul_comm y u]
    field_simp; ring
  · rw [abs_of_nonneg (show 0 ≤ y-h by linarith)]
    simp only [E, Real.cosh_eq, mul_sub, mul_add, neg_add_rev, neg_sub,
      Real.exp_add, Real.exp_sub, Real.exp_neg, mul_comm h u]
    field_simp; ring

private lemma phnorm (y v : ℝ) : ‖phase y v‖ = 1 := by simp [phase, Complex.norm_exp]
private lemma waveint {u : ℝ} (hu : 0 < u) (y : ℝ) :
    Integrable (fun v => (P u v : ℂ)*phase y v) := by
  refine (pint hu).norm.mono' (by unfold P phase; fun_prop) ?_
  filter_upwards with v
  simp [phnorm, Real.norm_eq_abs]

private lemma awave {u h : ℝ} (hu : 0 < u) (_hh : 0 < h) (y : ℝ) :
    (∫ v, (A h u v : ℂ)*phase y v) = ((Real.pi * (Freq h u y / D h u) : ℝ) : ℂ) := by
  let W := fun t v => (P u v : ℂ)*phase t v
  have eqn (v : ℝ) : (A h u v : ℂ)*phase y v =
      (((Real.cosh (h*u):ℝ):ℂ)*W y v - (W (y-h) v + W (y+h) v)/2)/(D h u:ℂ) := by
    have tr : (Real.cos (h*v):ℂ)*phase y v = (phase (y-h) v + phase (y+h) v)/2 := by
      rw [Complex.ofReal_cos]
      unfold Complex.cos
      unfold phase
      rw [add_div, add_mul]
      push_cast
      have l : Complex.exp ((h:ℂ)*v*Complex.I) * Complex.exp (-Complex.I*y*v) =
          Complex.exp (-Complex.I*(y-h)*v) := by rw [← Complex.exp_add]; congr 1; ring
      have r : Complex.exp (-((h:ℂ)*v)*Complex.I) * Complex.exp (-Complex.I*y*v) =
          Complex.exp (-Complex.I*(y+h)*v) := by rw [← Complex.exp_add]; congr 1; ring
      linear_combination l/2 + r/2
    unfold A W
    push_cast at tr ⊢
    linear_combination -((P u v:ℂ)/(D h u:ℂ))*tr
  have wi (t : ℝ) : Integrable (W t) := waveint hu t
  simp_rw [eqn]
  rw [integral_div, integral_sub ((wi y).const_mul ((Real.cosh (h*u):ℝ):ℂ)) (show Integrable (fun v => (W (y-h) v + W (y+h) v)/2) from ((wi (y-h)).add (wi (y+h))).div_const 2), integral_const_mul, integral_div,
    integral_add (wi _) (wi _)]
  dsimp [W]
  rw [poisson hu, poisson hu, poisson hu]
  unfold Freq
  push_cast
  ring

/-- On the compact interval in u, compare P u v with (u/a)*P a v. -/
private lemma joint {a : ℝ} (ha : 0 < a) (G : ℝ → ℝ → ℝ) (M : ℝ → ℝ)
    (hG : Measurable (Function.uncurry G)) (hM : ContinuousOn M (Icc a 2))
    (hb : ∀ u ∈ Icc a 2, ∀ v, |G u v| ≤ M u*P u v) :
    Integrable (Function.uncurry G) ((volume.restrict (Icc a 2)).prod volume) := by
  have hc : ContinuousOn (fun u => M u * (u/a)) (Icc a 2) :=
    hM.mul (continuousOn_id.div_const _)
  apply ((hc.integrableOn_compact (μ := volume) isCompact_Icc).mul_prod (pint ha)).mono'
    hG.aestronglyMeasurable
  have hm := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Icc a 2)) (ν := (volume : Measure ℝ))).tendsto_ae
    (ae_restrict_mem (μ := volume) measurableSet_Icc)
  filter_upwards [hm] with z hz
  rcases z with ⟨u,v⟩
  change u ∈ Icc a 2 at hz
  change |G u v| ≤ M u*(u/a)*P a v
  have hp := ha.trans_le hz.1
  have hp' : 0 < P u v := by unfold P; positivity
  have hn : 0 ≤ M u := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb u hz v)) hp'
  apply (hb u hz v).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  unfold P
  have e : u/a*(a/(a^2+v^2)) = u/(a^2+v^2) := by field_simp
  rw [e]
  apply div_le_div_of_nonneg_left hp.le (by positivity)
  gcongr; exact hz.1

private lemma jointP {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry P) ((volume.restrict (Icc a 2)).prod volume) := by
  apply joint ha P (fun _ => 1) (by unfold P Function.uncurry; fun_prop) continuousOn_const
  intro u hu v
  have hp := ha.trans_le hu.1
  have hp' : 0 ≤ P u v := by unfold P; positivity
  simp [abs_of_nonneg hp']

private lemma jointA {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Integrable (Function.uncurry (A h)) ((volume.restrict (Icc a 2)).prod volume) := by
  let M := fun u => (Real.cosh (h*u)+1)/D h u
  have hc : ContinuousOn M (Icc a 2) := by
    exact ContinuousOn.div (f := fun u => Real.cosh (h*u)+1) (g := D h)
      (by fun_prop) (by unfold D; fun_prop) fun u hu => (dp hh (ha.trans_le hu.1)).ne'
  apply joint ha (A h) M (by unfold Function.uncurry A P D; fun_prop) hc
  intro u hu v
  have hp := ha.trans_le hu.1
  have hp' : 0 ≤ P u v := by unfold P; positivity
  have d := dp hh hp
  have hn : 0 ≤ Real.cosh (h*u)-Real.cos (h*v) := by linarith [Real.one_le_cosh (h*u), Real.cos_le_one (h*v)]
  unfold A M
  rw [abs_of_nonneg (mul_nonneg hp' (div_nonneg hn d.le)), mul_comm (P u v)]
  gcongr
  linarith [Real.neg_one_le_cos (h*v)]

private noncomputable def avg (a : ℝ) (G : ℝ → ℝ → ℝ) (v : ℝ) :=
  2 * ∫ u in Icc a 2, G u v

private lemma avgint {a : ℝ} {G : ℝ → ℝ → ℝ}
    (hi : Integrable (Function.uncurry G) ((volume.restrict (Icc a 2)).prod volume)) :
    Integrable (avg a G) := hi.integral_prod_right.const_mul 2

private lemma avgwave {a : ℝ} {G : ℝ → ℝ → ℝ}
    (hi : Integrable (Function.uncurry G) ((volume.restrict (Icc a 2)).prod volume)) (y : ℝ) :
    (∫ v, (avg a G v : ℂ)*phase y v) = 2*∫ u in Icc a 2, ∫ v, (G u v : ℂ)*phase y v := by
  have hj : Integrable (Function.uncurry fun u v => (G u v : ℂ)*phase y v)
      ((volume.restrict (Icc a 2)).prod volume) := by
    apply hi.norm.mono'
    · exact (hi.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        (show AEStronglyMeasurable (fun z : ℝ × ℝ => phase y z.2) _ by unfold phase; fun_prop)
    · filter_upwards with z
      simp [Function.uncurry, phnorm, Real.norm_eq_abs]
  rw [integral_integral_swap hj]
  unfold avg
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, integral_complex_ofReal, integral_mul_const,
    mul_assoc, integral_const_mul]

private lemma ft {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (y : ℝ) :
    (∫ v, (avg a (A h) v : ℂ)*phase y v) =
    ((if |y| ≤ h then 2*Real.pi*∫ u in Icc a 2, K h |y| u else 0 : ℝ) : ℂ) := by
  rw [avgwave (jointA ha hh)]
  have eqn := setIntegral_congr_fun (μ := volume) measurableSet_Icc
    (fun u (hu : u ∈ Icc a 2) => awave (ha.trans_le hu.1) hh y)
  rw [eqn, integral_complex_ofReal, integral_const_mul]
  simp_rw [freq_eval hh]
  split_ifs with hy <;> simp [K, mul_assoc]

/-- Evaluate both transforms at zero and integrate the difference of their kernels. -/
private lemma mass {a h : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hh : 0 < h) :
    (∫ v, avg a (A h) v - avg a P v) = (4*Real.pi/h)*((-L h a)-(-L h 2)) := by
  have fm := ft ha hh 0
  have fp := avgwave (jointP ha) 0
  simp only [phase, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    integral_complex_ofReal, abs_zero, ite_eq_left hh.le] at fm
  have eqp := setIntegral_congr_fun (μ := volume) measurableSet_Icc
    (fun u (hu : u ∈ Icc a 2) => poisson (ha.trans_le hu.1) 0)
  rw [eqp] at fp
  simp only [phase, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    integral_complex_ofReal, abs_zero, E, neg_zero, Real.exp_zero] at fp
  have hm : (∫ v, avg a (A h) v) = 2*Real.pi*∫ u in Icc a 2, K h 0 u := by exact_mod_cast fm
  have hp : (∫ v, avg a P v) = 2*Real.pi*∫ _u in Icc a 2, (1:ℝ) := by
    rw [mul_assoc, ← integral_const_mul]
    simpa using congrArg Complex.re fp
  rw [integral_sub (avgint (jointA ha hh)) (avgint (jointP ha)), hm, hp, ← mul_sub,
    ← integral_sub ((kc ha hh 0).integrableOn_compact isCompact_Icc) (integrableOn_const ?_)]
  · have eqn : ∀ u ∈ Icc a 2, K h 0 u - 1 = 2*R h u := by
      intro u hu
      have hp := ha.trans_le hu.1
      rw [kform hh hp]
      simp only [E, mul_zero, neg_zero, Real.exp_zero, one_mul]
      change (1-E h u)*(1+E h u)/(1-E h u)^2-1 = 2*(E h u/(1-E h u))
      field_simp [(sub_pos.mpr (elt hh hp)).ne']; ring
    rw [setIntegral_congr_fun measurableSet_Icc eqn, integral_const_mul]
    have r := rint ha ha2 hh
    field_simp
    linear_combination 4*r
  · exact isCompact_Icc.measure_ne_top

theorem BeurlingSelbergMajorant : open MeasureTheory in ∃ C1 C2 C3 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h → let f (v : ℝ) : ℝ := Real.log ((4 + v ^ 2) / (η ^ 2 + v ^ 2)); let m (v : ℝ) : ℝ := 2 * ∫ u in Set.Icc η 2, (u / (u ^ 2 + v ^ 2)) * ((Real.cosh (h * u) - Real.cos (h * v)) / (Real.cosh (h * u) - 1)); let mhat (y : ℝ) : ℝ := if |y| ≤ h then 2 * Real.pi * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0; let b (y : ℝ) : ℝ := y * mhat y / (2 * Real.pi); let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h))); (∀ v : ℝ, f v ≤ m v) ∧ (∫ v : ℝ, (m v - f v)) = (4 * Real.pi / h) * (H1 - (-Real.log (1 - Real.exp (-(2 * h))))) ∧ (∀ y : ℝ, (∫ v : ℝ, (m v : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (v : ℂ))) = (mhat y : ℂ)) ∧ (∀ v : ℝ, 1 ≤ |v| → m v - f v ≤ C1 * (1 + H1) / (h ^ 2 * v ^ 2)) ∧ (∀ y : ℝ, 0 < y → y ≤ h → 0 ≤ b y ∧ b y ≤ C2 * (1 + (y / h) * (1 - y / h) * H1) ∧ |b y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3 * (y / h) * (1 + H1) ∧ b y ≤ (1 - Real.exp (-(η * h))) ^ (-2 : ℤ) * Real.exp (-(η * y))) := by
  refine ⟨8, 8, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a h ha ha1 hh
  dsimp only
  have ha2 : a ≤ 2 := by linarith
  refine ⟨maj ha ha2 hh, ?_, ft ha hh, tail_bound ha ha2 hh, ?_⟩
  · simp_rw [primitive ha ha2]
    exact mass ha ha2 hh
  · intro y hy hyh
    rw [abs_of_pos hy, ite_eq_left hyh]
    have eqn : y*(2*Real.pi*(∫ u in Icc a 2, K h y u))/(2*Real.pi) =
        y*(∫ u in Icc a 2, K h y u) := by field_simp
    unfold K D at eqn
    simp only [eqn]
    exact bineq ha ha2 hh hy hyh

end Conjectures.NegMoments
