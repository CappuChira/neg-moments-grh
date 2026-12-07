import Mathlib

open MeasureTheory Real Set
namespace Conjectures.NegMoments

private abbrev unitSeg := Icc (0 : ℝ) 1
private noncomputable def phase (c t : ℝ) : ℂ :=
  Complex.exp ((c : ℂ) * Complex.I * t)
private noncomputable def factor (k a t : ℝ) : ℂ :=
  Complex.exp (((k*a : ℝ) : ℂ) * phase (2*π) t + ((k*a^2/2 : ℝ) : ℂ) * phase (4*π) t)
private noncomputable def exponent (k a t : ℝ) :=
  2*k*a*cos (2*π*t) + k*a^2*cos (4*π*t)
private noncomputable def weight (k a t : ℝ) := exp (exponent k a t)
private noncomputable def mass (k a : ℝ) := ∫ t in unitSeg, weight k a t

private lemma phase_eq (c t : ℝ) : phase c t = Complex.exp (↑(c*t) * Complex.I) := by
  unfold phase
  push_cast
  ring_nf

private lemma phase_norm (c t : ℝ) : ‖phase c t‖ = 1 := by
  simp [phase_eq, Complex.norm_exp]

private lemma weight_eq (k a t : ℝ) : ‖factor k a t‖ ^ 2 = weight k a t := by
  simp only [factor, Complex.norm_exp, ← Real.exp_nat_mul, weight, exponent, phase_eq,
    Complex.add_re, Complex.re_ofReal_mul, Complex.exp_re, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]
  congr 1
  push_cast
  ring

private lemma weight_cont (k a : ℝ) : Continuous (weight k a) := by
  unfold weight exponent
  fun_prop

private lemma box_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    (∫ x in univ.pi (fun _ : ι => unitSeg), ∏ i, f i (x i)) =
      ∏ i, ∫ t in unitSeg, f i t := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma unit_int (f : ℝ → ℝ) :
    (∫ t in unitSeg, f t) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma cos_int {c : ℝ} (hc : c ≠ 0) (hs : sin c = 0) :
    (∫ t in unitSeg, cos (c*t)) = 0 := by
  rw [unit_int, intervalIntegral.integral_comp_mul_left cos hc, integral_cos]
  simp [hs]

private lemma cos_sq_int : (∫ t in unitSeg, cos (2*π*t)^2) = 1/2 := by
  rw [unit_int, intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2)
    (show 2*π ≠ 0 by positivity), integral_cos_sq]
  simp [sin_two_pi, field]

private lemma integ {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f unitSeg :=
  h.continuousOn.integrableOn_compact isCompact_Icc

private lemma unit_const (c : ℝ) : (∫ _ : ℝ in unitSeg, c) = c := by
  simp [integral_const, Measure.real, Real.volume_Icc]

private lemma exponent_abs {k a : ℝ} (hk : 0 ≤ k) (ha : a ∈ unitSeg) (t : ℝ) :
    |exponent k a t| ≤ 3*k*a := by
  have ha0 := ha.1
  have ha1 := ha.2
  change 0 ≤ a at ha0
  change a ≤ 1 at ha1
  unfold exponent
  grw [abs_add_le, abs_mul, abs_mul (k*a^2), abs_cos_le_one, abs_cos_le_one]
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*k*a), abs_of_nonneg (by positivity : 0 ≤ k*a^2)]
  nlinarith [mul_nonneg (mul_nonneg hk ha0) (sub_nonneg.mpr ha1)]

private lemma taylor_exp (x : ℝ) (n : ℕ) :
    |exp x - ∑ j ∈ Finset.range n, x^j / j.factorial| ≤ |x|^n * exp |x| := by
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
    using Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n

private noncomputable def remainder (k : ℝ) := 3*k^2 + (3*k)^3 * exp (3*k)
private lemma weight_upper {k a : ℝ} (hk : 0 ≤ k) (ha : a ∈ unitSeg) (t : ℝ) :
    weight k a t ≤ 1 + exponent k a t + (2*k^2*a^2)*cos (2*π*t)^2 + remainder k*a^3 := by
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2
  let x := exponent k a t
  have hx : |x| ≤ 3*k*a := exponent_abs hk ha t
  have hx' : |x| ≤ 3*k := hx.trans (by nlinarith)
  have he := (abs_le.mp (taylor_exp x 3)).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hr := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx 3)
    (exp_le_exp.mpr hx') (exp_pos _).le (by positivity)
  let b := 2*k*a*cos (2*π*t)
  let c := k*a^2*cos (4*π*t)
  have hb : |b| ≤ 2*k*a := by
    dsimp [b]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*k*a)]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (2*π*t)) (by positivity : 0 ≤ 2*k*a)
  have hc : |c| ≤ k*a^2 := by
    dsimp [c]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k*a^2)]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (4*π*t)) (by positivity : 0 ≤ k*a^2)
  have hbc := (le_abs_self (b*c)).trans ((abs_mul b c).symm ▸
    mul_le_mul hb hc (abs_nonneg _) (by positivity))
  have hcc := sq_le_sq.mpr (hc.trans (le_abs_self _))
  have hxid : x = b+c := rfl
  change exp x ≤ 1 + x + _ + _
  unfold remainder
  have hb2 : b^2 = (2*k*a)^2*cos (2*π*t)^2 := mul_pow _ _ _
  nlinarith only [he, hr, hbc, hcc, hb2, congrArg (·^2) hxid,
    mul_nonneg (show 0 ≤ k^2*a^3 by positivity) (sub_nonneg.mpr ha1)]

private lemma mass_bounds {k a : ℝ} (hk : 0 ≤ k) (ha : a ∈ unitSeg) :
    1 ≤ mass k a ∧ mass k a ≤ exp (k^2*a^2 + remainder k*a^3) := by
  have he : Continuous (exponent k a) := by unfold exponent; fun_prop
  have hI : (∫ t in unitSeg, exponent k a t) = 0 := by
    unfold exponent
    rw [integral_add (integ (by fun_prop)) (integ (by fun_prop)), integral_const_mul,
      integral_const_mul, cos_int (by positivity) sin_two_pi, cos_int (by positivity)]
    · ring
    · rw [show 4*π = 2*(2*π) by ring, sin_two_mul, sin_two_pi]; ring
  have hJ : (∫ t in unitSeg, 1 + exponent k a t) = 1 := by
    rw [integral_add (integ continuous_const) (integ he), unit_const, hI, add_zero]
  constructor
  · rw [← hJ]
    exact integral_mono (integ (continuous_const.add he)) (integ (weight_cont k a))
      (fun t => by simpa [weight, add_comm] using add_one_le_exp (exponent k a t))
  · apply le_trans (integral_mono (integ (weight_cont k a))
      (integ (by unfold exponent; fun_prop)) (weight_upper hk ha))
    rw [integral_add (integ (by unfold exponent; fun_prop)) (integ continuous_const),
      integral_add (f := fun t => 1 + exponent k a t) (integ (by unfold exponent; fun_prop)) (integ (by fun_prop)),
      hJ, integral_const_mul, cos_sq_int, unit_const]
    linarith [add_one_le_exp (k^2*a^2 + remainder k*a^3)]

private noncomputable def drift (k : ℝ) := 3*k*exp (3*k)

private lemma weight_diff {k a : ℝ} (hk : 0 ≤ k) (ha : a ∈ unitSeg) (t : ℝ) :
    |weight k a t-1| ≤ drift k*a := by
  have ha1 : a ≤ 1 := ha.2
  have hx := exponent_abs hk ha t
  have hx' : |exponent k a t| ≤ 3*k := hx.trans (by nlinarith)
  have H := taylor_exp (exponent k a t) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at H
  apply H.trans
  unfold drift
  calc
    _ ≤ (3*k*a)*exp (3*k) := mul_le_mul hx (exp_le_exp.mpr hx') (exp_pos _).le
      (by have := ha.1; change 0 ≤ a at this; positivity)
    _ = _ := by ring

private lemma local_mgf {k a b : ℝ} (hk : 0 ≤ k) (ha : a ∈ unitSeg) (hb : 0 ≤ b)
    (X : ℝ → ℝ) (hc : Continuous X) (hX : ∀ t, |X t| ≤ b)
    (h0 : (∫ t in unitSeg, X t) = 0) :
    (∫ t in unitSeg, weight k a t * exp (X t)) ≤
      mass k a * exp (drift k*a*b + exp 1*b^2) := by
  have hw := weight_cont k a
  have hm := (mass_bounds hk ha).1
  have ha0 : 0 ≤ a := ha.1
  have hD : 0 ≤ drift k := by unfold drift; positivity
  have hmean : (∫ t in unitSeg, weight k a t * X t) ≤ drift k*a*b := by
    have H := integral_mono (integ (f := fun t => (weight k a t-1)*X t)
      ((hw.sub continuous_const).mul hc)) (integ (f := fun _ => drift k*a*b) continuous_const)
      (fun t => (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (weight_diff hk ha t) (hX t) (abs_nonneg _) (by positivity)))
    simp_rw [sub_mul, one_mul] at H
    rwa [integral_sub (f := fun t => weight k a t * X t) (integ (hw.mul hc)) (integ hc), h0, sub_zero, unit_const] at H
  by_cases hb1 : b ≤ 1
  · have hp (t : ℝ) : exp (X t) ≤ 1 + X t + exp 1*b^2 := by
      have H := (abs_le.mp (taylor_exp (X t) 2)).2
      norm_num [Finset.sum_range_succ] at H
      have Hr := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX t) 2)
        (exp_le_exp.mpr ((hX t).trans hb1)) (exp_pos _).le (sq_nonneg _)
      rw [sq_abs] at Hr
      linarith only [H,Hr]
    calc
      _ ≤ ∫ t in unitSeg, weight k a t + weight k a t*X t + weight k a t*(exp 1*b^2) := by
        apply integral_mono (integ (hw.mul hc.rexp)) (integ ((hw.add (hw.mul hc)).add
          (hw.mul continuous_const)))
        intro t
        simpa [weight, mul_add] using mul_le_mul_of_nonneg_left (hp t) (exp_pos (exponent k a t)).le
      _ ≤ mass k a * (1 + (drift k*a*b + exp 1*b^2)) := by
        rw [integral_add (f := fun t => weight k a t + weight k a t*X t) (g := fun t => weight k a t*(exp 1*b^2)) (integ (hw.add (hw.mul hc))) (integ (hw.mul continuous_const)),
          integral_add (g := fun t => weight k a t*X t) (integ hw) (integ (hw.mul hc)), integral_mul_const]
        change mass k a + _ + mass k a * _ ≤ _
        nlinarith only [hmean, mul_nonneg (sub_nonneg.mpr hm)
          (show 0 ≤ drift k*a*b by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (drift k*a*b+exp 1*b^2)])
        (by linarith)
  · calc
      _ ≤ ∫ t in unitSeg, weight k a t * exp (drift k*a*b + exp 1*b^2) := by
        apply integral_mono (integ (hw.mul hc.rexp)) (integ (hw.mul continuous_const))
        intro t
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        apply exp_le_exp.mpr
        have h := (le_abs_self _).trans (hX t)
        nlinarith only [h, mul_nonneg hb (show 0 ≤ b-1 by linarith),
          mul_nonneg (sq_nonneg b) (sub_nonneg.mpr (one_le_exp zero_le_one)),
          show 0 ≤ drift k*a*b by positivity]
      _ = _ := integral_mul_const _ _

private noncomputable def signal (u : ℂ) (t : ℝ) := (u*phase (2*π) t).re
private lemma signal_cont (u : ℂ) : Continuous (signal u) := by
  unfold signal phase
  fun_prop

private lemma signal_zero (u : ℂ) : (∫ t in unitSeg, signal u t) = 0 := by
  have he (t : ℝ) : signal u t = u.re*cos (2*π*t) - u.im*sin (2*π*t) := by
    simp [signal, phase_eq, Complex.mul_re, Complex.exp_re, Complex.exp_im, -Complex.ofReal_mul]
  simp_rw [he]
  rw [integral_sub (integ (by fun_prop)) (integ (by fun_prop)), integral_const_mul,
    integral_const_mul, cos_int (by positivity) sin_two_pi, unit_int,
    intervalIntegral.integral_comp_mul_left sin (show 2*π ≠ 0 by positivity), integral_sin]
  simp

private lemma signal_bound (u : ℂ) (t : ℝ) : |signal u t| ≤ ‖u‖ := by
  simpa [signal, norm_mul, phase_norm] using Complex.abs_re_le_norm (u*phase (2*π) t)

private abbrev cube (ι : Type*) := univ.pi (fun _ : ι => unitSeg)
private noncomputable def density {ι : Type*} [Fintype ι] (k : ℝ) (a : ι → ℝ) (x : ι → ℝ) :=
  ∏ i, weight k (a i) (x i)
private noncomputable def linearSum {ι : Type*} [Fintype ι] (d : ι → ℂ) (x : ι → ℝ) :=
  ∑ i, d i * phase (2*π) (x i)
private lemma density_nn {ι : Type*} [Fintype ι] (k : ℝ) (a : ι → ℝ) (x : ι → ℝ) :
    0 ≤ density k a x := Finset.prod_nonneg fun _ _ => (exp_pos _).le
private lemma density_cont {ι : Type*} [Fintype ι] (k : ℝ) (a : ι → ℝ) :
    Continuous (density k a) := by
  unfold density weight exponent
  fun_prop
private lemma linear_cont {ι : Type*} [Fintype ι] (d : ι → ℂ) : Continuous (linearSum d) := by
  unfold linearSum phase
  fun_prop

private lemma global_mgf {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 ≤ k) {a : ι → ℝ}
    (ha : ∀ i, a i ∈ unitSeg) (d : ι → ℂ) {v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cube ι, density k a x * exp (t*(v*linearSum d x).re)) ≤
    (∏ i, mass k (a i)) * exp (drift k*t*(∑ i, a i*‖d i‖) +
      exp 1*t^2*(∑ i, ‖d i‖^2)) := by
  classical
  let f i y := weight k (a i) y * exp (t * signal (v*d i) y)
  have heq (x : ι → ℝ) : density k a x * exp (t*(v*linearSum d x).re) = ∏ i, f i (x i) := by
    simp only [f, density, linearSum, Finset.mul_sum, Complex.re_sum, ← mul_assoc,
      Finset.prod_mul_distrib, ← Real.exp_sum, signal]
  simp_rw [heq]
  rw [box_prod]
  calc
    _ ≤ ∏ i, (mass k (a i) * exp (drift k*a i*(t*‖d i‖) + exp 1*(t*‖d i‖)^2)) := by
      apply Finset.prod_le_prod₀ (fun i _ => integral_nonneg (fun y =>
        mul_nonneg (exp_pos _).le (exp_pos _).le))
      intro i _
      apply local_mgf hk (ha i) (by positivity) (fun y => t*signal (v*d i) y)
        (continuous_const.mul (signal_cont _))
      · intro y
        rw [abs_mul, abs_of_nonneg ht]
        apply mul_le_mul_of_nonneg_left _ ht
        simpa only [norm_mul, hv, one_mul] using signal_bound (v*d i) y
      · rw [integral_const_mul, signal_zero, mul_zero]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

private noncomputable def directions : Finset ℂ := {1,-1,Complex.I,-Complex.I}
private lemma direction_norm {v : ℂ} (h : v ∈ directions) : ‖v‖ = 1 := by
  simp only [directions, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma direction_exists (z : ℂ) : ∃ v ∈ directions, ‖z‖ ≤ 2*(v*z).re := by
  have H := Complex.norm_le_abs_re_add_abs_im z
  by_cases h : |z.im| ≤ |z.re|
  · rcases le_total 0 z.re with h' | h'
    · exact ⟨1, by simp [directions], by rw [one_mul]; linarith [abs_of_nonneg h']⟩
    · exact ⟨-1, by simp [directions], by simp; linarith [abs_of_nonpos h']⟩
  · rcases le_total 0 z.im with h' | h'
    · exact ⟨-Complex.I, by simp [directions], by simp; linarith [abs_of_nonneg h']⟩
    · exact ⟨Complex.I, by simp [directions], by simp; linarith [abs_of_nonpos h']⟩

private lemma power_direction {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z‖^(2*m) ≤ ((4*r)^2)^m * (∑ v ∈ directions, exp ((m:ℝ)/r*(v*z).re)) := by
  obtain ⟨v,hv,H⟩ := direction_exists z
  have hn : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  let y := ‖z‖/(4*r)
  have hy : y ≤ exp y := le_trans (by linarith) (add_one_le_exp y)
  have hh := pow_le_pow_left₀ (show 0 ≤ y by dsimp [y]; positivity) hy (2*m)
  rw [← exp_nat_mul] at hh
  have hE : ((2*m:ℕ):ℝ)*y ≤ (m:ℝ)/r*(v*z).re := by
    dsimp [y]; push_cast; field_simp; nlinarith [mul_nonneg hn.le (sub_nonneg.mpr H)]
  have hsum := Finset.single_le_sum (fun w (_ : w ∈ directions) =>
    (exp_pos ((m:ℝ)/r*(w*z).re)).le) hv
  have hfin := mul_le_mul_of_nonneg_left (hh.trans ((exp_le_exp.mpr hE).trans hsum))
    (show 0 ≤ (4*r)^(2*m) by positivity)
  rw [← mul_pow, show 4*r*y = ‖z‖ by dsimp [y]; field_simp, pow_mul] at hfin
  simpa only [pow_mul] using hfin

private noncomputable def momentConst (k : ℝ) := 64 * exp (drift k + exp 1)
private lemma moment_bound {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 ≤ k) {a : ι → ℝ}
    (ha : ∀ i, a i ∈ unitSeg) (d : ι → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in cube ι, density k a x * ‖linearSum d x‖^(2*m)) ≤
      (∏ i, mass k (a i)) * (momentConst k *
        ((m:ℝ)*(∑ i, ‖d i‖^2) + (∑ i, a i*‖d i‖)^2))^m := by
  classical
  have hm0 : 0 < m := by omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hmasses : 0 ≤ ∏ i, mass k (a i) := Finset.prod_nonneg
    fun i _ => zero_le_one.trans (mass_bounds hk (ha i)).1
  by_cases h : ∀ i, d i = 0
  · simp [linearSum, h, zero_pow hm0.ne', Nat.ne_of_gt hm0]
  push Not at h
  obtain ⟨j,hj⟩ := h
  let V := ∑ i, ‖d i‖^2
  let L := ∑ i, a i*‖d i‖
  let T := (m:ℝ)*V + L^2
  let r := sqrt T
  have hV : 0 < V := (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖d i‖) (Finset.mem_univ j))
  have hT : 0 < T := add_pos_of_pos_of_nonneg (mul_pos hmR hV) (sq_nonneg _)
  have hr : 0 < r := sqrt_pos.mpr hT
  have hr2 : r^2 = T := sq_sqrt hT.le
  have hD : 0 ≤ drift k := by unfold drift; positivity
  let t := (m:ℝ)/r
  have ht : 0 < t := div_pos hmR hr
  have hL : L ≤ r := by nlinarith only [hr2, mul_nonneg hmR.le hV.le, hr.le, sq_nonneg (r-L)]
  have htL : t*L ≤ m := by dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hr]; gcongr
  have htV : t^2*V ≤ m := by
    dsimp [t]; rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr), hr2]
    change _ ≤ (m:ℝ)*((m:ℝ)*V+L^2)
    nlinarith only [mul_nonneg hmR.le (sq_nonneg L)]
  let W := density k a
  let F (v : ℂ) (x : ι → ℝ) := W x * exp (t*(v*linearSum d x).re)
  have hfc (v : ℂ) : Continuous (F v) := by
    dsimp [F,W]
    exact (density_cont k a).mul (continuous_const.mul
      (Complex.continuous_re.comp (continuous_const.mul (linear_cont d)))).rexp
  have hcpt : IsCompact (cube ι) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hint (v : ℂ) : IntegrableOn (F v) (cube ι) := (hfc v).continuousOn.integrableOn_compact hcpt
  have hb (v : ℂ) (hv : v ∈ directions) :
      (∫ x in cube ι, F v x) ≤ (∏ i, mass k (a i))*exp ((m:ℝ)*(drift k + exp 1)) := by
    apply (global_mgf hk ha d (direction_norm hv) ht.le).trans
    apply mul_le_mul_of_nonneg_left _ hmasses
    apply exp_le_exp.mpr
    change drift k*t*L + exp 1*t^2*V ≤ _
    linarith only [mul_le_mul_of_nonneg_left htL hD, mul_le_mul_of_nonneg_left htV (exp_pos 1).le]
  have hcard : directions.card ≤ 4 := by
    unfold directions
    grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le]; simp
  calc
    _ ≤ ∫ x in cube ι, ((4*r)^2)^m * ∑ v ∈ directions, F v x := by
      apply integral_mono (((density_cont k a).mul ((linear_cont d).norm.pow _)).continuousOn.integrableOn_compact hcpt)
        ((continuous_const.mul (continuous_finsetSum _ (fun v _ => hfc v))).continuousOn.integrableOn_compact hcpt)
      intro x
      have H := mul_le_mul_of_nonneg_left (power_direction hm hr (linearSum d x)) (density_nn k a x)
      dsimp [F,W,t]
      rwa [← Finset.mul_sum, mul_left_comm]
    _ = ((4*r)^2)^m * ∑ v ∈ directions, ∫ x in cube ι, F v x := by
      rw [integral_const_mul, integral_finsetSum _ (fun v _ => hint v)]
    _ ≤ ((4*r)^2)^m * (4*((∏ i, mass k (a i))*exp ((m:ℝ)*(drift k + exp 1)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.sum_le_sum hb).trans
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast hcard
    _ ≤ _ := by
      rw [Real.exp_nat_mul, show (4*r)^2 = 16*T by nlinarith only [hr2]]
      have h4 : (4:ℝ) ≤ 4^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hm
      change _ ≤ _ * (momentConst k*T)^m
      unfold momentConst
      calc
        _ ≤ (16*T)^m * (4^m * ((∏ i, mass k (a i))* exp (drift k+exp 1)^m)) := by gcongr
        _ = _ := by rw [show (64:ℝ) = 16*4 by norm_num]; simp only [mul_pow]; ring

open Filter
open scoped Topology


private noncomputable def zval (s : ℝ) := (riemannZeta (s : ℂ)).re
private noncomputable def coeff (n : ℕ) := ArithmeticFunction.vonMangoldt n / Real.log n
private noncomputable def term (s : ℝ) (n : ℕ) := coeff n / (n : ℝ)^s

private lemma coeff_bounds (n : ℕ) : coeff n ∈ Icc 0 1 := by
  rcases n with _ | n
  · simp [coeff]
  have hl : 0 ≤ Real.log (n+1 : ℕ) := log_nonneg (by exact_mod_cast Nat.succ_pos n)
  constructor
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl
  · exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl

private lemma term_nn (s : ℝ) (n : ℕ) : 0 ≤ term s n :=
  div_nonneg (coeff_bounds n).1 (rpow_nonneg (Nat.cast_nonneg _) _)

private lemma term_sum {s : ℝ} (hs : 1 < s) :
    HasSum (term s) (log (zval s)) := by
  have hsumm : Summable (term s) := Summable.of_nonneg_of_le (term_nn s)
    (fun n => div_le_div_of_nonneg_right (coeff_bounds n).2 (rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.summable_one_div_nat_rpow.mpr hs)
  convert hsumm.hasSum using 1
  rw [zval, log_riemannZeta_eq hs]
  apply tsum_congr
  intro n
  simp [term, coeff, div_div, mul_comm]

private lemma term_anti {s t : ℝ} (_hs : 1 < s) (hst : s ≤ t) (n : ℕ) :
    term t n ≤ term s n := by
  cases n with
  | zero => simp [term, coeff]
  | succ n =>
    apply div_le_div_of_nonneg_left (coeff_bounds _).1 (rpow_pos_of_pos (by positivity) _)
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hst

private lemma term_prime {p : ℕ} (hp : p.Prime) (s : ℝ) :
    term s p = (p : ℝ)^(-s) := by
  rw [term, coeff, ArithmeticFunction.vonMangoldt_apply_prime hp, div_self
    (log_pos (by exact_mod_cast hp.one_lt)).ne', rpow_neg (by positivity), one_div]

private lemma zeta_near : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : ℝ, 0 < u → u ≤ 2*δ →
    1/2 ≤ u*zval (1+u) ∧ u*zval (1+u) ≤ 2 := by
  have h : Tendsto (fun s : ℝ => (s-1)*zval s) (𝓝[>] 1) (𝓝 1) := by
    apply tendsto_sub_mul_tsum_nat_rpow.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hz := zeta_eq_tsum_one_div_nat_cpow (s := (s : ℂ)) (by exact hs)
    have hh : ((∑' n : ℕ, 1/(n : ℝ)^s : ℝ) : ℂ) = riemannZeta s := by
      rw [hz, Complex.ofReal_tsum]
      congr 1
      funext n
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
        Complex.ofReal_natCast]
    rw [zval, ← hh, Complex.ofReal_re]
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num) (show (1:ℝ)<2 by norm_num)))
  change 1 < b at hb
  refine ⟨min 1 ((b-1)/2), lt_min (by norm_num) (by linarith), min_le_left .., ?_⟩
  intro u hu huv
  have H := @hb' (1+u) ⟨by linarith, by linarith [min_le_right 1 ((b-1)/2)]⟩
  change 1/2 < (1+u-1)*zval (1+u) ∧ (1+u-1)*zval (1+u) < 2 at H
  simpa using And.intro H.1.le H.2.le

private lemma prime_cutoff {s z : ℝ} (hs : 0 < s) (_hz : 2 ≤ z) (hsz : s * log z ≤ 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ (p : ℝ) ≤ z) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ log (zval (1+s)) +
      exp 1 * (log (zval (1+s)) - log (zval (1+2*s))) := by
  have hs1 : 1 < 1+s := by linarith
  have hs2 : 1 < 1+2*s := by linarith
  have hsum := (term_sum hs1).summable.sum_le_tsum P (fun n _ => term_nn _ n)
  rw [(term_sum hs1).tsum_eq] at hsum
  have hd := (term_sum hs1).sub (term_sum hs2)
  have hdiff := hd.summable.sum_le_tsum P
    (fun n _ => sub_nonneg.mpr (term_anti hs1 (by linarith) n))
  rw [hd.tsum_eq] at hdiff
  refine le_trans (Finset.sum_le_sum (g := fun p => term (1+s) p +
    exp 1 * (term (1+s) p - term (1+2*s) p)) ?_) ?_
  · intro p hp
    obtain ⟨hpp,hpz⟩ := hP p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlog := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hpp.one_le)
    let v := exp (- (log p * s))
    have hv : 0 < v := exp_pos _
    have h1 : v ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hv' : 1 ≤ exp 1*v := by
      rw [show exp 1*v = exp (1 + -(log p*s)) by rw [exp_add]]
      apply one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left (log_le_log hp0 hpz) hs.le]
    have hraw := mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr h1)
    have heq (r : ℝ) : (p:ℝ)^(-(1+r)) = (p:ℝ)⁻¹ * exp (-(log p*r)) := by
      rw [show -(1+r) = -1 + -r by ring, rpow_add hp0, rpow_neg_one, rpow_def_of_pos hp0]
      ring_nf
    have h2 : exp (-(log p*(2*s))) = v*v := by
      rw [show -(log p*(2*s)) = -(log p*s) + -(log p*s) by ring, exp_add]
    rw [term_prime hpp, term_prime hpp, heq, heq, h2]
    change _ ≤ _ * v + _ * (_ * v - _ * (v*v))
    nlinarith only [mul_nonneg (inv_nonneg.mpr hp0.le) (sub_nonneg.mpr hraw)]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add hsum (mul_le_mul_of_nonneg_left hdiff (exp_pos _).le)

private lemma prime_estimate : ∃ B : ℝ, ∀ {η z : ℝ}, 0 < η → η ≤ 1/4 → 2 ≤ z →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) →
    ∑ p ∈ P, (p:ℝ)^(-(1+2*η)) ≤ log (min η⁻¹ (1+log z)) + B := by
  obtain ⟨δ,hδ,hδ1,hζ⟩ := zeta_near
  refine ⟨log (2/δ) + exp 1 * log 8, ?_⟩
  intro η z hη hη1 hz P hP
  let L := min η⁻¹ (1+log z)
  have hlogz := log_nonneg (show 1 ≤ z by linarith)
  have hL : 1 ≤ L := le_min (by rw [le_inv_comm₀ (by norm_num) hη]; norm_num; linarith)
    (by linarith)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let s := δ / L
  have hs : 0 < s := div_pos hδ hL0
  have hsd : s ≤ δ := div_le_self hδ.le hL
  have z1 := hζ s hs (by linarith)
  have z2 := hζ (2*s) (by positivity) (by linarith)
  have hz1 := riemannZeta_re_pos_of_one_lt (show 1 < 1+s by linarith)
  have hz2 := riemannZeta_re_pos_of_one_lt (show 1 < 1+2*s by linarith)
  change 0 < zval _ at hz1 hz2
  have H1 : log (zval (1+s)) ≤ log L + log (2/δ) := by
    rw [← log_mul hL0.ne' (by positivity)]
    apply log_le_log hz1
    have h := (le_div_iff₀ hs).2 (by linarith only [z1.2] : zval (1+s)*s ≤ 2)
    convert h using 1
    dsimp [s]; field_simp
  have H2 : log (zval (1+s)) - log (zval (1+2*s)) ≤ log 8 := by
    rw [← log_div hz1.ne' hz2.ne']
    apply log_le_log (div_pos hz1 hz2)
    apply (div_le_iff₀ hz2).mpr
    apply le_of_mul_le_mul_left (a := s) _ hs
    nlinarith only [z1.2,z2.1]
  have bound (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  by_cases hmin : η⁻¹ ≤ 1+log z
  · have hsη : s ≤ 2*η := by
      simp only [s,L,min_eq_left hmin, div_inv_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hδ1 hη.le]
    have h := (term_sum (s := 1+s) (by linarith)).summable.sum_le_tsum P
      (fun n _ => term_nn _ n)
    rw [(term_sum (s := 1+s) (by linarith)).tsum_eq] at h
    have hh : (∑ p ∈ P, (p:ℝ)^(-(1+2*η))) ≤ ∑ p ∈ P, term (1+s) p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [term_prime (bound p hp)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (bound p hp).one_le) (by linarith)
    change _ ≤ log L + _
    linarith [hh.trans h, mul_nonneg (exp_pos 1).le (log_nonneg (by norm_num : (1:ℝ)≤8))]
  · have hsz : s*log z ≤ 1 := by
      dsimp [s,L]; rw [min_eq_right (le_of_not_ge hmin)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hδ1 hlogz]
    have hh : (∑ p ∈ P, (p:ℝ)^(-(1+2*η))) ≤ ∑ p ∈ P, (p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (bound p hp).one_le) (by linarith)
    change _ ≤ log L + _
    linarith only [hh.trans (prime_cutoff hs hz hsz P hP), H1,
      mul_le_mul_of_nonneg_left H2 (exp_pos 1).le]

theorem HalvingTreeTiltedHoeffding : open MeasureTheory in ∀ k : ℝ, 0 < k → ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∀ (η z : ℝ), 0 < η → η ≤ 1 / 4 → 2 ≤ z → let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime; let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η); let E (θ : P → ℝ) : ℂ := ∏ p : P, Complex.exp (((k * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) + ((k * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ))); let box : Set (P → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1); let Mz : ℝ := ∫ θ in box, ‖E θ‖ ^ 2; Mz ≤ C1 * (min η⁻¹ (1 + Real.log z)) ^ (k ^ 2) ∧ ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m → let U (θ : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)); (∫ θ in box, ‖E θ * (U θ) ^ m‖ ^ 2) ≤ Mz * (C2 * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m := by
  classical
  intro k hk
  obtain ⟨B,hB⟩ := prime_estimate
  let S := ∑' n : ℕ, (n:ℝ)^(-(3/2 : ℝ))
  have hrem : 0 ≤ remainder k := by unfold remainder; positivity
  have hmc : 0 < momentConst k := by unfold momentConst; positivity
  refine ⟨exp (k^2*B+remainder k*S), momentConst k, exp_pos _, hmc, ?_⟩
  intro η z hη hη1 hz P a E box Mz
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℝ) ≤ z := by
    obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, (Nat.le_floor_iff (by linarith : 0 ≤ z)).mp (Finset.mem_Icc.mp hi).2⟩
  have hp1 (p : P) : 1 ≤ (p.val:ℝ) := by exact_mod_cast (hP p p.property).1.one_le
  have ha (p : P) : a p ∈ unitSeg := by
    exact ⟨rpow_nonneg (Nat.cast_nonneg _) _, rpow_le_one_of_one_le_of_nonpos (hp1 p) (by linarith)⟩
  have hE (x : P → ℝ) : ‖E x‖^2 = density k (fun p : P => a p) x := by
    have hf (p : P) : factor k (a p) (x p) =
        Complex.exp (((k*a p : ℝ):ℂ) * Complex.exp (2*Real.pi*Complex.I*(x p:ℂ)) +
          ((k*(a p)^2/2 : ℝ):ℂ) * Complex.exp (4*Real.pi*Complex.I*(x p:ℂ))) := by
      simp [factor, phase]
    change ‖∏ p : P, _‖^2 = _
    simp_rw [← hf]
    rw [norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => weight_eq k (a p) (x p)
  have hM : Mz = ∏ p : P, mass k (a p) := by
    change (∫ x in cube P, ‖E x‖^2) = _
    simp_rw [hE]
    exact box_prod _
  have hmnn : 0 ≤ Mz := by
    rw [hM]; exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (mass_bounds hk.le (ha p)).1)
  constructor
  · have h2 : (∑ p : P, (a p)^2) ≤ log (min η⁻¹ (1+log z)) + B := by
      rw [P.sum_coe_sort (fun p => (a p)^2)]
      apply le_trans _ (hB hη hη1 hz P hP)
      exact Finset.sum_le_sum fun p _ => by
        dsimp [a]; rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
        norm_num; apply le_of_eq; congr 1; ring
    have h3 : (∑ p : P, (a p)^3) ≤ S := by
      rw [P.sum_coe_sort (fun p => (a p)^3)]
      have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).sum_le_tsum P
        (fun n _ => rpow_nonneg (Nat.cast_nonneg n) _)
      apply le_trans _ hs
      apply Finset.sum_le_sum
      intro p hp
      dsimp [a]
      rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
      apply rpow_le_rpow_of_exponent_le (hp1 ⟨p,hp⟩)
      norm_num; linarith
    have hL : 0 < min η⁻¹ (1+log z) := lt_min (inv_pos.mpr hη)
      (by linarith [log_nonneg (show 1 ≤ z by linarith)])
    rw [hM]
    calc
      _ ≤ ∏ p : P, exp (k^2*(a p)^2+remainder k*(a p)^3) := Finset.prod_le_prod₀
        (fun p _ => zero_le_one.trans (mass_bounds hk.le (ha p)).1)
        (fun p _ => (mass_bounds hk.le (ha p)).2)
      _ ≤ _ := by
        rw [← Real.exp_sum, rpow_def_of_pos hL, ← exp_add,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        apply exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg k), mul_le_mul_of_nonneg_left h3 hrem]
  · intro d m hm U
    have hU (x : P → ℝ) : U x = linearSum (fun p : P => d p) x := by
      simp [U,linearSum,phase]
    have hnorm (x : P → ℝ) : ‖E x*(U x)^m‖^2 =
        density k (fun p : P => a p) x * ‖linearSum (fun p : P => d p) x‖^(2*m) := by
      rw [norm_mul, norm_pow, mul_pow, hE, hU, ← pow_mul, Nat.mul_comm m 2]
    simp_rw [hnorm]
    have H := moment_bound hk.le ha (fun p : P => d p.val) hm
    rw [← hM, P.sum_coe_sort (fun p => ‖d p‖^2), P.sum_coe_sort (fun p => a p*‖d p‖)] at H
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ hmnn
    apply pow_le_pow_left₀ (mul_nonneg hmc.le (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)))
    apply mul_le_mul_of_nonneg_left _ hmc.le
    apply add_le_add le_rfl
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => mul_nonneg (ha ⟨p,hp⟩).1 (norm_nonneg _))
    apply Finset.sum_le_sum
    intro p hp
    rw [div_eq_mul_inv, mul_comm ‖d p‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [sqrt_eq_rpow, ← rpow_neg (Nat.cast_nonneg _)]
    exact rpow_le_rpow_of_exponent_le (hp1 ⟨p,hp⟩) (by linarith : -(1/2:ℝ)-η ≤ -(1/2:ℝ))

end Conjectures.NegMoments
