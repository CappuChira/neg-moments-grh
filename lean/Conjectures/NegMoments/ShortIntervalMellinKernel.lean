import Mathlib
import Conjectures.NegMoments.OscillatoryMellinKernelDecay
import Conjectures.NegMoments.ExpsumUniformGrhClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: nap.
# Short-Interval Oscillatory Mellin Kernel (`eq:interval-kernel`)

Parallels `Conjectures.NegMoments.OscillatoryMellinKernelDecay` for the sharp short-interval weight
`V(v) = w_H(v) - w_H(v / v_0)` (`H = 4 z_2`, `v_0 = z_1 / z_2`, `z_1 = ⌊x⌋ + 1/2`,
`z_2 = ⌊x + y⌋ + 1/2`), proving:
1. Exact indicator property `V(n / z_2) = 1_{x < n ≤ x + y}` including integer endpoints.
2. All four decay bounds of `eq:interval-kernel` (`Δ_y`, `(1 + Ω)^{-1/2}`,
   `(1 + dist(t, I_0))^{-1}` with `Ω / H ≤ π / 2`, and the sharp `L^1` second-derivative bound
   `(1 + H + Ω + Ω^2 Δ_y) / (1 + t^2) ≤ (1 + H + Ω)^2 / (1 + t^2)`).
3. Exact short-interval Mellin contour shift directly on `KV` from `Re s = 2` to `Re s = 1/2 + η`,
   so cancellation between `w_H(v)` and `w_H(v / v_0)` occurs inside `KV(σ + it)` before taking
   absolute values.
-/

namespace ShortIntervalKernel

open MeasureTheory Set Filter Complex Real Finset MellinBounds ExpsumKernel
open scoped BigOperators Topology

/-! ### Section 1: Parameters, geometry, and exact indicator property -/

noncomputable def z1 (x : ℝ) : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2

noncomputable def z2 (x y : ℝ) : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2

noncomputable def shortH (x y : ℝ) : ℝ := 4 * z2 x y

noncomputable def shortV0 (x y : ℝ) : ℝ := z1 x / z2 x y

noncomputable def deltaY (x y : ℝ) : ℝ := y / x

noncomputable def V (H v0 v : ℝ) : ℝ := wH H v - wH H (v / v0)

noncomputable def KV (H v0 ω : ℝ) (s : ℂ) : ℂ :=
  ∫ v in Icc (0 : ℝ) 1,
    ((V H v0 v : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) * Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))

noncomputable def distI0 (ω v0 t : ℝ) : ℝ :=
  max 0 (max (min (-ω) (-ω * v0) - t) (t - max (-ω) (-ω * v0)))

lemma distI0_nonneg (ω v0 t : ℝ) : 0 ≤ distI0 ω v0 t := le_max_left _ _

lemma distI0_le_abs_sub {ω v0 t u : ℝ}
    (hu : u ∈ Icc (min (-ω) (-ω * v0)) (max (-ω) (-ω * v0))) :
    distI0 ω v0 t ≤ |t - u| := by
  unfold distI0
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · have h1 : u - t ≤ |t - u| := by rw [abs_sub_comm]; exact le_abs_self (u - t)
    linarith [hu.1]
  · have h1 : t - u ≤ |t - u| := le_abs_self (t - u)
    linarith [hu.2]

lemma short_geom {x y : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x) :
    let H := shortH x y
    let v0 := shortV0 x y
    let a := v0 * (1 - 1 / H)
    0 < z1 x ∧
    z1 x + 2 ≤ z2 x y ∧
    16 ≤ H ∧
    1 / 3 ≤ v0 ∧
    v0 < 1 - 1 / H ∧
    1 / 4 ≤ a ∧
    a < 1 ∧
    1 - a ≤ 2 * deltaY x y ∧
    0 < deltaY x y ∧
    deltaY x y ≤ 1 := by
  intro H v0 a
  have hx0 : 0 < x := by linarith
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := by
    have : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hy2 : 2 ≤ y := hsqrt2.trans hy_lo
  have hfl_x_lo : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have hfl_x_hi : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl_xy_lo : x + y - 1 < (⌊x + y⌋₊ : ℝ) := Nat.sub_one_lt_floor (x + y)
  have hfl_xy_hi : (⌊x + y⌋₊ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
  have hfl_diff_ge : ⌊x⌋₊ + 2 ≤ ⌊x + y⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hz1_lo : x - 1 / 2 < z1 x := by unfold z1; linarith
  have hz1_hi : z1 x ≤ x + 1 / 2 := by unfold z1; linarith
  have hz2_lo : x + y - 1 / 2 < z2 x y := by unfold z2; linarith
  have hz2_hi : z2 x y ≤ x + y + 1 / 2 := by unfold z2; linarith
  have hz1_pos : 0 < z1 x := by linarith
  have hz_diff : z1 x + 2 ≤ z2 x y := by
    unfold z1 z2
    have hcast : ((⌊x⌋₊ : ℝ) + 2) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast hfl_diff_ge
    linarith
  have hz2_pos : 0 < z2 x y := by linarith
  have hH_ge : 16 ≤ H := by dsimp [H, shortH]; linarith
  have hH_pos : 0 < H := by linarith
  have hv0_lo : 1 / 3 ≤ v0 := by
    dsimp [v0, shortV0]
    rw [div_le_div_iff₀ (by norm_num) hz2_pos]
    linarith
  have hv0_lt : v0 < 1 - 1 / H := by
    dsimp [v0, shortV0, H, shortH]
    rw [lt_sub_iff_add_lt]
    have hrew : z1 x / z2 x y + 1 / (4 * z2 x y) = (z1 x + 1 / 4) / z2 x y := by
      field_simp [hz2_pos.ne']
    rw [hrew, div_lt_one hz2_pos]
    linarith
  have ha_lo : 1 / 4 ≤ a := by
    dsimp [a]
    have h1 : 15 / 16 ≤ 1 - 1 / H := by
      have : 1 / H ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hH_ge
      linarith
    nlinarith
  have ha_lt : a < 1 := by
    have h1 : 1 - 1 / H < 1 := by linarith [div_pos one_pos hH_pos]
    have hv0_le1 : v0 ≤ 1 := by
      dsimp [v0, shortV0]; rw [div_le_one hz2_pos]; linarith
    dsimp [a]
    nlinarith
  have h1ma : 1 - a ≤ 2 * deltaY x y := by
    have hnum : z2 x y - z1 x + z1 x / H ≤ 2 * y := by
      have hsub : z2 x y - z1 x ≤ y + 1 := by linarith
      have hq : z1 x / H ≤ 1 / 4 := by
        dsimp [H, shortH]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have ha_eq : 1 - a = (z2 x y - z1 x + z1 x / H) / z2 x y := by
      dsimp [a, v0, shortV0, H, shortH]
      field_simp [hz2_pos.ne']; ring
    rw [ha_eq]
    dsimp [deltaY]
    have h1 : (z2 x y - z1 x + z1 x / H) / z2 x y ≤ (2 * y) / x := by
      calc (z2 x y - z1 x + z1 x / H) / z2 x y
          ≤ (2 * y) / z2 x y := div_le_div_of_nonneg_right hnum hz2_pos.le
        _ ≤ (2 * y) / x := div_le_div_of_nonneg_left (by linarith) hx0 (by linarith)
    linarith [show (2 * y) / x = 2 * (y / x) by ring]
  have hΔ_pos : 0 < deltaY x y := div_pos (by linarith) hx0
  have hΔ_le1 : deltaY x y ≤ 1 := (div_le_one hx0).mpr hy_hi
  exact ⟨hz1_pos, hz_diff, hH_ge, hv0_lo, hv0_lt, ha_lo, ha_lt, h1ma, hΔ_pos, hΔ_le1⟩

lemma omega_div_H_le_pi_div_two {x y β : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hβ : |β| ≤ 1) :
    |2 * Real.pi * β * z2 x y| / shortH x y ≤ Real.pi / 2 := by
  have hg := short_geom hx hy_lo hy_hi
  have hz2_pos : 0 < z2 x y := by linarith [hg.1, hg.2.1]
  have hH_eq : shortH x y = 4 * z2 x y := rfl
  rw [hH_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hz2_pos]
  have hrew : 2 * Real.pi * |β| * z2 x y / (4 * z2 x y) = (Real.pi / 2) * |β| := by
    field_simp [hz2_pos.ne']; ring
  rw [hrew]
  nlinarith [Real.pi_pos]

lemma V_indicator {x y : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    V (shortH x y) (shortV0 x y) ((n : ℝ) / z2 x y) =
      if ⌊x⌋₊ < n ∧ n ≤ ⌊x + y⌋₊ then 1 else 0 := by
  have hg := short_geom hx hy_lo hy_hi
  have hz1_pos : 0 < z1 x := hg.1
  have hz2_pos : 0 < z2 x y := by linarith [hg.1, hg.2.1]
  have hH_pos : 0 < shortH x y := by linarith [hg.2.2.1]
  have h1 : wH (shortH x y) ((n : ℝ) / z2 x y) = if n ≤ ⌊x + y⌋₊ then 1 else 0 := by
    have hxy : 1 ≤ x + y := by linarith [Real.sqrt_nonneg x]
    simpa only [shortH, z2] using wH_indicator hxy hn
  have h2 : wH (shortH x y) (((n : ℝ) / z2 x y) / shortV0 x y) = if n ≤ ⌊x⌋₊ then 1 else 0 := by
    have hdiv : ((n : ℝ) / z2 x y) / shortV0 x y = (n : ℝ) / z1 x := by
      unfold shortV0; field_simp [hz1_pos.ne', hz2_pos.ne']
    rw [hdiv]
    by_cases hle : n ≤ ⌊x⌋₊
    · simp only [hle, ite_true]
      apply wH_eq_one hH_pos
      rw [div_le_iff₀ hz1_pos]
      have hn_le : (n : ℝ) ≤ z1 x - 1 / 2 := by
        have : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
        unfold z1; linarith
      have hq : z1 x / shortH x y ≤ 1 / 4 := by
        unfold shortH
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith [hg.2.1]
      have hrew : (1 - 1 / shortH x y) * z1 x = z1 x - z1 x / shortH x y := by ring
      linarith
    · simp only [hle, ite_false]
      apply wH_eq_zero hH_pos
      rw [one_le_div hz1_pos]
      have hn_ge : z1 x + 1 / 2 ≤ (n : ℝ) := by
        have : (⌊x⌋₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ n by omega)
        unfold z1; linarith
      linarith
  unfold V
  rw [h1, h2]
  have hfl_le : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith [Real.sqrt_nonneg x])
  by_cases hA : n ≤ ⌊x⌋₊
  · have hB : n ≤ ⌊x + y⌋₊ := hA.trans hfl_le
    simp [hA, hB]
  · have hgt : ⌊x⌋₊ < n := Nat.lt_of_not_ge hA
    by_cases hB : n ≤ ⌊x + y⌋₊
    · simp [hA, hB, hgt]
    · simp [hA, hB]

lemma V_bounds {H v0 : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H) :
    (∀ v : ℝ, 0 ≤ v → 0 ≤ V H v0 v ∧ V H v0 v ≤ 1) ∧
    (∀ v : ℝ, v ≤ v0 * (1 - 1 / H) → V H v0 v = 0) ∧
    (∀ v : ℝ, 1 ≤ v → V H v0 v = 0) := by
  have hv0_le1 : v0 ≤ 1 := by linarith [div_pos one_pos hH]
  have hanti : Antitone (wH H) := (wt_props f0_contDiff.continuous f0_nonneg f0_integral hH).2.2
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have hle : v ≤ v / v0 := by
      rw [le_div_iff₀ hv0]; nlinarith
    have h1 : wH H (v / v0) ≤ wH H v := hanti hle
    have h2 : 0 ≤ wH H (v / v0) := wH_nonneg hH _
    have h3 : wH H v ≤ 1 := wH_le_one hH v
    unfold V; constructor <;> linarith
  · have h1 : v / v0 ≤ 1 - 1 / H := (div_le_iff₀ hv0).mpr (by linarith)
    have h2 : v ≤ 1 - 1 / H := by
      have hpos : 0 < 1 - 1 / H := by linarith
      nlinarith
    unfold V; rw [wH_eq_one hH h2, wH_eq_one hH h1, sub_self]
  · have h1 : 1 ≤ v / v0 := (one_le_div hv0).mpr (by linarith)
    unfold V; rw [wH_eq_zero hH hv, wH_eq_zero hH h1, sub_self]

/-! ### Section 2: Derivatives and `L^1` variation / curvature bounds of `V` -/

noncomputable def V' (H v0 v : ℝ) : ℝ :=
  -H * f0 (H * (1 - v)) + (H / v0) * f0 (H * (1 - v / v0))

noncomputable def V'' (H v0 v : ℝ) : ℝ :=
  H ^ 2 * deriv f0 (H * (1 - v)) - (H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))

private lemma hasDerivAt_wH {H : ℝ} (hH : 0 < H) (v : ℝ) :
    HasDerivAt (wH H) (-H * f0 (H * (1 - v))) v := by
  have heq : wH H = smoothW f0 H := funext (wH_eq_smoothW hH)
  rw [heq]
  unfold smoothW
  have dy : HasDerivAt (fun x : ℝ => H * (1 - x)) (-H) v := by
    simpa using (((hasDerivAt_id v).const_sub 1).const_mul H)
  have h := (intervalIntegral.integral_hasDerivAt_right (a := 0)
    (f0_contDiff.continuous.intervalIntegrable _ _)
    f0_contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (f0_contDiff.continuous.continuousAt (x := H * (1 - v)))).comp v dy
  exact h.congr_deriv (by ring)

lemma hasDerivAt_V {H v0 : ℝ} (hH : 0 < H) (_hv0 : 0 < v0) (v : ℝ) :
    HasDerivAt (V H v0) (V' H v0 v) v := by
  have h1 := hasDerivAt_wH hH v
  have hdiv : HasDerivAt (fun x : ℝ => x / v0) (1 / v0) v := by
    simpa using (hasDerivAt_id v).div_const v0
  have h2 := (hasDerivAt_wH hH (v / v0)).comp v hdiv
  exact (h1.sub h2).congr_deriv (by unfold V'; ring)

lemma hasDerivAt_V' {H v0 : ℝ} (hv0 : 0 < v0) (v : ℝ) :
    HasDerivAt (V' H v0) (V'' H v0 v) v := by
  have hd1 : HasDerivAt (fun x : ℝ => H * (1 - x)) (-H) v := by
    simpa using (((hasDerivAt_id v).const_sub 1).const_mul H)
  have hd2 : HasDerivAt (fun x : ℝ => H * (1 - x / v0)) (-(H / v0)) v := by
    have h := (((hasDerivAt_id v).div_const v0).const_sub 1).const_mul H
    exact h.congr_deriv (by field_simp [hv0.ne'])
  have hf1 := ((f0_contDiff.differentiable (by decide)) (H * (1 - v))).hasDerivAt.comp v hd1
  have hf2 := ((f0_contDiff.differentiable (by decide)) (H * (1 - v / v0))).hasDerivAt.comp v hd2
  exact ((hf1.const_mul (-H)).add (hf2.const_mul (H / v0))).congr_deriv (by unfold V''; ring)

lemma continuous_V' (H v0 : ℝ) : Continuous (V' H v0) := by
  unfold V'
  have hc := f0_contDiff.continuous
  fun_prop

lemma continuous_V'' (H v0 : ℝ) : Continuous (V'' H v0) := by
  unfold V''
  have hc : Continuous (deriv f0) := f0_contDiff.continuous_deriv (by decide)
  fun_prop

lemma V'_endpoints {H v0 : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H) :
    V' H v0 1 = 0 ∧ V' H v0 (v0 * (1 - 1 / H)) = 0 := by
  have hv0_lt1 : v0 < 1 := by linarith [div_pos one_pos hH]
  constructor
  · unfold V'
    have h1 : f0 (H * (1 - 1)) = 0 := by simpa using f0_support 0 (Or.inl le_rfl)
    have h2 : f0 (H * (1 - 1 / v0)) = 0 := by
      apply f0_support; left
      have : 1 < 1 / v0 := (one_lt_div hv0).mpr hv0_lt1
      nlinarith
    rw [h1, h2]; ring
  · unfold V'
    have h1 : f0 (H * (1 - v0 * (1 - 1 / H))) = 0 := by
      apply f0_support; right
      have hpos : 0 < 1 - 1 / H := by linarith
      have : v0 * (1 - 1 / H) ≤ v0 := by nlinarith [div_pos one_pos hH]
      have hgap : 1 / H ≤ 1 - v0 * (1 - 1 / H) := by linarith
      have hm := mul_le_mul_of_nonneg_left hgap hH.le
      rwa [mul_one_div_cancel hH.ne'] at hm
    have h2 : f0 (H * (1 - v0 * (1 - 1 / H) / v0)) = 0 := by
      have heq : H * (1 - v0 * (1 - 1 / H) / v0) = 1 := by field_simp [hH.ne', hv0.ne']; ring
      rw [heq]; exact f0_support 1 (Or.inr le_rfl)
    rw [h1, h2]; ring

private lemma deriv_f0_eq_zero_of_out {u : ℝ} (hu : u < 0 ∨ 1 < u) : deriv f0 u = 0 := by
  rcases hu with h0 | h1
  · have hev : f0 =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h0] with y hy
      exact f0_support y (Or.inl hy.le)
    rw [hev.deriv_eq, deriv_const]
  · have hev : f0 =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact f0_support y (Or.inr hy.le)
    rw [hev.deriv_eq, deriv_const]

lemma integral_abs_V'_le {H v0 : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H) :
    ∫ v in (v0 * (1 - 1 / H))..1, |V' H v0 v| ≤ 2 := by
  set a : ℝ := v0 * (1 - 1 / H)
  have ha_le1 : a ≤ 1 := by
    have h1 : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH]
    have h2 : v0 ≤ 1 := by linarith [div_pos one_pos hH]
    dsimp [a]; nlinarith
  have h1 : ∀ v : ℝ, |V' H v0 v| ≤ H * f0 (H * (1 - v)) + (H / v0) * f0 (H * (1 - v / v0)) := by
    intro v
    unfold V'
    calc |-H * f0 (H * (1 - v)) + (H / v0) * f0 (H * (1 - v / v0))|
        ≤ |-H * f0 (H * (1 - v))| + |(H / v0) * f0 (H * (1 - v / v0))| := abs_add_le _ _
      _ = H * f0 (H * (1 - v)) + (H / v0) * f0 (H * (1 - v / v0)) := by
          rw [abs_mul, abs_neg, abs_of_pos hH, abs_of_nonneg (f0_nonneg _),
            abs_mul, abs_of_pos (div_pos hH hv0), abs_of_nonneg (f0_nonneg _)]
  have hc1 : Continuous (fun v : ℝ => H * f0 (H * (1 - v))) := by
    have := f0_contDiff.continuous; fun_prop
  have hc2 : Continuous (fun v : ℝ => (H / v0) * f0 (H * (1 - v / v0))) := by
    have := f0_contDiff.continuous; fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha_le1
    ((continuous_V' H v0).abs.intervalIntegrable a 1)
    ((hc1.add hc2).intervalIntegrable a 1) (fun v _ => h1 v)
  dsimp only [Pi.add_apply] at hmono
  have hd1 : ∀ v ∈ uIcc a 1, HasDerivAt (fun x => -wH H x) (H * f0 (H * (1 - v))) v := fun v _ =>
    (hasDerivAt_wH hH v).neg.congr_deriv (by ring)
  have hd2 : ∀ v ∈ uIcc a 1, HasDerivAt (fun x => -wH H (x / v0)) ((H / v0) * f0 (H * (1 - v / v0))) v :=
    fun v _ => by
      have hdiv : HasDerivAt (fun x : ℝ => x / v0) (1 / v0) v := by simpa using (hasDerivAt_id v).div_const v0
      exact (((hasDerivAt_wH hH (v / v0)).comp v hdiv).neg).congr_deriv (by ring)
  have hint1 : ∫ v in a..1, H * f0 (H * (1 - v)) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable a 1)]
    have ha_le : a ≤ 1 - 1 / H := by
      have : 0 < 1 - 1 / H := by linarith
      have : v0 ≤ 1 := by linarith [div_pos one_pos hH]
      dsimp [a]; nlinarith
    rw [wH_eq_zero hH le_rfl, wH_eq_one hH ha_le]; ring
  have hint2 : ∫ v in a..1, (H / v0) * f0 (H * (1 - v / v0)) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable a 1)]
    have hv0_lt1 : v0 < 1 := by linarith [div_pos one_pos hH]
    have h1v0 : 1 ≤ 1 / v0 := (one_le_div hv0).mpr hv0_lt1.le
    have hav0 : a / v0 = 1 - 1 / H := by dsimp [a]; field_simp [hv0.ne']
    rw [wH_eq_zero hH h1v0, hav0, wH_eq_one hH le_rfl]; ring
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable a 1) (hc2.intervalIntegrable a 1),
    hint1, hint2] at hmono
  linarith

lemma integral_abs_V''_le {H v0 : ℝ} (hH : 1 ≤ H) (hv0_lo : 1 / 4 ≤ v0) (hv0_lt : v0 < 1 - 1 / H) :
    ∫ v in (v0 * (1 - 1 / H))..1, |V'' H v0 v| ≤ 2100 * H := by
  set a : ℝ := v0 * (1 - 1 / H)
  have hH0 : 0 < H := by linarith
  have hv0 : 0 < v0 := by linarith
  have h1mH_pos : 0 < 1 - 1 / H := by linarith
  have ha_le_v0 : a ≤ v0 := by
    have : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH0]
    dsimp [a]; nlinarith
  have ha_le_1mH : a ≤ 1 - 1 / H := ha_le_v0.trans hv0_lt.le
  have h1mH_le1 : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH0]
  have ha_le1 : a ≤ 1 := ha_le_1mH.trans h1mH_le1
  have hc_df : Continuous (deriv f0) := f0_contDiff.continuous_deriv (by decide)
  have hc1 : Continuous (fun v : ℝ => |H ^ 2 * deriv f0 (H * (1 - v))|) := by fun_prop
  have hc2 : Continuous (fun v : ℝ => |(H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))|) := by fun_prop
  have htri : ∫ v in a..1, |V'' H v0 v| ≤
      (∫ v in a..1, |H ^ 2 * deriv f0 (H * (1 - v))|) +
      (∫ v in a..1, |(H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))|) := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable a 1) (hc2.intervalIntegrable a 1)]
    exact intervalIntegral.integral_mono_on ha_le1 ((continuous_V'' H v0).abs.intervalIntegrable a 1)
      ((hc1.add hc2).intervalIntegrable a 1) fun v _ => abs_sub _ _
  have hI1 : ∫ v in a..1, |H ^ 2 * deriv f0 (H * (1 - v))| ≤ 420 * H := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable a (1 - 1 / H)) (hc1.intervalIntegrable (1 - 1 / H) 1)]
    have hzero : ∫ v in a..(1 - 1 / H), |H ^ 2 * deriv f0 (H * (1 - v))| = 0 := by
      rw [intervalIntegral.integral_of_le ha_le_1mH, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have hgt1 : 1 < H * (1 - v) := by
        have : 1 / H < 1 - v := by linarith [hv.2]
        have hm := mul_lt_mul_of_pos_left this hH0
        rwa [mul_one_div_cancel hH0.ne'] at hm
      simp [deriv_f0_eq_zero_of_out (Or.inr hgt1)]
    rw [hzero, zero_add]
    have hbd : ∫ v in (1 - 1 / H)..1, |H ^ 2 * deriv f0 (H * (1 - v))| ≤
        ∫ _v in (1 - 1 / H)..1, (420 * H ^ 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on h1mH_le1 (hc1.intervalIntegrable _ _)
        (intervalIntegrable_const) fun v _ => ?_
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hH0)]
      have hd := f0_deriv_norm_le (H * (1 - v))
      rw [Real.norm_eq_abs] at hd
      nlinarith [sq_nonneg H]
    refine hbd.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hH0.ne']; ring
  have hI2 : ∫ v in a..1, |(H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))| ≤ 1680 * H := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable a v0) (hc2.intervalIntegrable v0 1)]
    have hzero : ∫ v in v0..1, |(H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))| = 0 := by
      rw [intervalIntegral.integral_of_le (hv0_lt.le.trans h1mH_le1), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have hlt0 : H * (1 - v / v0) < 0 := by
        have : 1 < v / v0 := (one_lt_div hv0).mpr hv.1
        nlinarith
      simp [deriv_f0_eq_zero_of_out (Or.inl hlt0)]
    rw [hzero, add_zero]
    have hbd : ∫ v in a..v0, |(H / v0) ^ 2 * deriv f0 (H * (1 - v / v0))| ≤
        ∫ _v in a..v0, (420 * (H / v0) ^ 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on ha_le_v0 (hc2.intervalIntegrable _ _)
        (intervalIntegrable_const) fun v _ => ?_
      rw [abs_mul, abs_of_pos (sq_pos_of_pos (div_pos hH0 hv0))]
      have hd := f0_deriv_norm_le (H * (1 - v / v0))
      rw [Real.norm_eq_abs] at hd
      nlinarith [sq_nonneg (H / v0)]
    refine hbd.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (v0 - a) * (420 * (H / v0) ^ 2) = 420 * H / v0 := by
      dsimp [a]; field_simp [hH0.ne', hv0.ne']; ring
    rw [hlen]
    rw [div_le_iff₀ hv0]
    nlinarith
  linarith

/-! ### Section 3: Change of variables `v = exp u` and all four decay bounds (`eq:interval-kernel`) -/

private lemma KV_eq_interval_a_one {H v0 ω σ t : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H)
    (hσ : 1 / 2 ≤ σ) :
    let a := v0 * (1 - 1 / H)
    KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v in a..1, ((V H v0 v : ℝ) : ℂ) * ((v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) := by
  intro a
  have h1mH : 0 < 1 - 1 / H := by linarith
  have ha0 : 0 < a := mul_pos hv0 h1mH
  have ha_le1 : a ≤ 1 := by
    have h1 : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH]
    have h2 : v0 ≤ 1 := by linarith [div_pos one_pos hH]
    dsimp [a]; nlinarith
  have hV_zero := (V_bounds hH hv0 hv0_lt).2.1
  unfold KV
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcontV : Continuous (V H v0) :=
    (continuous_wH hH).sub ((continuous_wH hH).comp (continuous_id.div_const v0))
  have hc_osc : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hint_f : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 →
      IntervalIntegrable (fun v : ℝ => ((V H v0 v : ℝ) : ℂ) *
        ((v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) volume p q := by
    intro p q hp hpq _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    refine ((intervalIntegral.intervalIntegrable_rpow' (a := p) (b := q)
      (show -1 < σ - 1 by linarith)).1).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hcontV).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.measurable.pow_const _).aestronglyMeasurable)).mul
        hc_osc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv_pos : 0 < v := lt_of_le_of_lt hp hv.1
      have hVb := (V_bounds hH hv0 hv0_lt).1 v hv_pos.le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hVb.1,
        Complex.norm_cpow_eq_rpow_re_of_pos hv_pos,
        show (Complex.I * ((ω * v : ℝ) : ℂ)) = ((ω * v : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hv_pos.le _) hVb.2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_f le_rfl ha0.le ha_le1) (hint_f ha0.le ha_le1 le_rfl)]
  have h0a : ∫ v in (0 : ℝ)..a, ((V H v0 v : ℝ) : ℂ) *
      ((v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
      Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_of_le ha0.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    rw [hV_zero v hv.2]; simp
  rw [h0a, zero_add]

lemma KV_eq_log_integral {H v0 ω σ t : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H)
    (hσ : 1 / 2 ≤ σ) :
    let a := v0 * (1 - 1 / H)
    KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ u in (Real.log a)..0,
        ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
          Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I) := by
  intro a
  have ha0 : 0 < a := mul_pos hv0 (by linarith)
  have ha_le1 : a ≤ 1 := by
    have h1 : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH]
    have h2 : v0 ≤ 1 := by linarith [div_pos one_pos hH]
    dsimp [a]; nlinarith
  rw [KV_eq_interval_a_one hH hv0 hv0_lt hσ]
  let g : ℝ → ℂ := fun v => ((V H v0 v : ℝ) : ℂ) *
    ((v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
    Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))
  have hg_cont : ContinuousOn g (Real.exp '' uIcc (Real.log a) 0) := by
    have hcontV : Continuous (V H v0) :=
      (continuous_wH hH).sub ((continuous_wH hH).comp (continuous_id.div_const v0))
    have hpos : ∀ v ∈ Real.exp '' uIcc (Real.log a) 0, 0 < v := by
      rintro _ ⟨u, _, rfl⟩; exact Real.exp_pos u
    have hc_cpow : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1))
        (Real.exp '' uIcc (Real.log a) 0) := by
      have hc_exp : ContinuousOn
          (fun v : ℝ => Complex.exp (((Real.log v : ℝ) : ℂ) * (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)))
          (Real.exp '' uIcc (Real.log a) 0) :=
        Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun v hv => (hpos v hv).ne')).mul continuousOn_const)
      refine hc_exp.congr fun v hv => ?_
      have hv0' := hpos v hv
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0'.ne'), ← Complex.ofReal_log hv0'.le]
    have hc_osc : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    exact ((Complex.continuous_ofReal.comp hcontV).continuousOn.mul hc_cpow).mul hc_osc.continuousOn
  have hcomp_re := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := 0)
    (f := Real.exp) (f' := Real.exp) (g := fun v => (g v).re)
    (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
    (Complex.continuous_re.comp_continuousOn hg_cont)
  have hcomp_im := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := 0)
    (f := Real.exp) (f' := Real.exp) (g := fun v => (g v).im)
    (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
    (Complex.continuous_im.comp_continuousOn hg_cont)
  rw [Real.exp_log ha0, Real.exp_zero] at hcomp_re hcomp_im
  have hg_int : IntervalIntegrable g volume a 1 := by
    refine ContinuousOn.intervalIntegrable (hg_cont.mono fun v hv => ?_)
    rw [Set.uIcc_of_le ha_le1] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le ha0 hv.1
    refine ⟨Real.log v, ?_, Real.exp_log hv_pos⟩
    rw [Set.uIcc_of_le (Real.log_nonpos ha0.le ha_le1)]
    exact ⟨Real.log_le_log ha0 hv.1, Real.log_nonpos hv_pos.le hv.2⟩
  let rhs : ℝ → ℂ := fun u =>
    ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
      Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I)
  have hrhs_int : IntervalIntegrable rhs volume (Real.log a) 0 := by
    have hcontV : Continuous (V H v0) :=
      (continuous_wH hH).sub ((continuous_wH hH).comp (continuous_id.div_const v0))
    have hc : Continuous rhs :=
      (Complex.continuous_ofReal.comp ((hcontV.comp Real.continuous_exp).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul Real.continuous_exp).add (continuous_const.mul continuous_id))).mul continuous_const))
    exact hc.intervalIntegrable _ _
  have hpt : ∀ u : ℝ, (g (Real.exp u)) * (Real.exp u : ℂ) = rhs u := by
    intro u
    have heu : 0 < Real.exp u := Real.exp_pos u
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) =
        ((Real.exp ((σ - 1) * u) : ℝ) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr heu.ne'),
        ← Complex.ofReal_log heu.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp_r : ((Real.exp u : ℝ) : ℂ) * ((Real.exp ((σ - 1) * u) : ℝ) : ℂ) = ((Real.exp (σ * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_i : Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * ((ω * Real.exp u : ℝ) : ℂ)) =
        Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [g, rhs]
    rw [hcpow]
    rw [show ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) =
      ((V H v0 (Real.exp u) : ℝ) : ℂ) * ((Real.exp (σ * u) : ℝ) : ℂ) from Complex.ofReal_mul _ _]
    rw [← hexp_r, ← hexp_i]
    ring
  change ∫ v in a..1, g v = ∫ u in (Real.log a)..0, rhs u
  have hre_g : (∫ v in a..1, g v).re = ∫ v in a..1, (g v).re := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hg_int).symm
  have hre_r : (∫ u in (Real.log a)..0, rhs u).re = ∫ u in (Real.log a)..0, (rhs u).re := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hrhs_int).symm
  have him_g : (∫ v in a..1, g v).im = ∫ v in a..1, (g v).im := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hg_int).symm
  have him_r : (∫ u in (Real.log a)..0, rhs u).im = ∫ u in (Real.log a)..0, (rhs u).im := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hrhs_int).symm
  apply Complex.ext
  · rw [hre_g, hre_r, ← hcomp_re]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 := congrArg Complex.re (hpt u)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    exact h1
  · rw [him_g, him_r, ← hcomp_im]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 := congrArg Complex.im (hpt u)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h1
    exact h1

/-- Bound 1 of `eq:interval-kernel`: `|K(σ + it)| ≤ 4 Δ_y`. -/
lemma norm_KV_le_deltaY {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x)
    (hσ : 1 / 2 ≤ σ) :
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * deltaY x y := by
  have hg := short_geom hx hy_lo hy_hi
  set H := shortH x y
  set v0 := shortV0 x y
  set a := v0 * (1 - 1 / H)
  have hH0 : 0 < H := by linarith [hg.2.2.1]
  have hv0_pos : 0 < v0 := by linarith [hg.2.2.2.1]
  have ha_lo : 1 / 4 ≤ a := hg.2.2.2.2.2.1
  have ha0 : 0 < a := by linarith
  have ha_lt1 : a < 1 := hg.2.2.2.2.2.2.1
  have hlog_le0 : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha_lt1.le
  rw [KV_eq_log_integral hH0 hv0_pos hg.2.2.2.2.1 hσ]
  have hbd : ‖∫ u in (Real.log a)..0,
      ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
        Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 : ℝ) * |0 - Real.log a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le hlog_le0] at hu
    have hVb := (V_bounds hH0 hv0_pos hg.2.2.2.2.1).1 (Real.exp u) (Real.exp_pos u).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg (mul_nonneg hVb.1 (Real.exp_pos _).le)]
    have heu : Real.exp (σ * u) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.2)
    nlinarith [hVb.1, hVb.2, Real.exp_pos (σ * u)]
  have hlog_len : |0 - Real.log a| ≤ 4 * (1 - a) := by
    rw [zero_sub, abs_neg, abs_of_nonpos hlog_le0, ← Real.log_inv]
    have h1 : Real.log a⁻¹ ≤ a⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    have h2 : a⁻¹ - 1 = (1 - a) / a := by field_simp [ha0.ne']
    rw [h2] at h1
    have h3 : (1 - a) / a ≤ (1 - a) / (1 / 4) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) ha_lo
    linarith
  have hΔ : 1 - a ≤ 2 * deltaY x y := hg.2.2.2.2.2.2.2.1
  -- Even tighter: directly in v, ‖KV‖ ≤ 2 * (1 - a) ≤ 4 * Δy; via log we get 8 * Δy,
  -- Wait: on [log a, 0], exp(σ u) ≤ 1 and exp(u) ≥ a, actually exp((1/2)*u) ≤ 1 gives 8*Δy,
  -- OR use exp(σ u) ≤ exp(u / 2) ≤ 1 and ∫_{log a}^0 exp(u / 2) du = 2(1 - √a) ≤ 2(1 - a) ≤ 4 Δy!
  have htight : ‖∫ u in (Real.log a)..0,
      ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
        Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ u in (Real.log a)..0, Real.exp (u / 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hlog_le0 (Eventually.of_forall fun u hu => ?_)
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).intervalIntegrable _ _)
    have hVb := (V_bounds hH0 hv0_pos hg.2.2.2.2.1).1 (Real.exp u) (Real.exp_pos u).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg (mul_nonneg hVb.1 (Real.exp_pos _).le)]
    have heu : Real.exp (σ * u) ≤ Real.exp (u / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    nlinarith [hVb.1, hVb.2, Real.exp_pos (σ * u)]
  have hint_exp : ∫ u in (Real.log a)..0, Real.exp (u / 2) = 2 * (1 - Real.sqrt a) := by
    have hd : ∀ u ∈ uIcc (Real.log a) 0, HasDerivAt (fun s => 2 * Real.exp (s / 2)) (Real.exp (u / 2)) u :=
      fun u _ => (((hasDerivAt_id u).div_const 2).exp.const_mul 2).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
    have hsq : Real.exp (Real.log a / 2) = Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]; ring_nf
    rw [zero_div, Real.exp_zero, hsq]; ring
  have h1msq : 1 - Real.sqrt a ≤ 1 - a := by
    have : a ≤ Real.sqrt a := by
      have h1 : a ^ 2 ≤ a := by nlinarith
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0.le).symm
        _ ≤ Real.sqrt a := Real.sqrt_le_sqrt h1
    linarith
  linarith [htight, hint_exp, h1msq, hΔ]

/-- Shared IBP master lemma: any uniform bound `B` on the phase antiderivative `∫_{log a}^u e^{i Φ}`
    transfers directly to `‖KV‖ ≤ 4 * B`. -/
private lemma KV_ibp_phase_bound {H v0 ω σ t B : ℝ}
    (hH : 0 < H) (hv0 : 0 < v0) (hv0_lt : v0 < 1 - 1 / H)
    (ha_lo : 1 / 4 ≤ v0 * (1 - 1 / H)) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (hB : 0 ≤ B)
    (hphase : ∀ u ∈ Icc (Real.log (v0 * (1 - 1 / H))) 0,
      ‖∫ s in (Real.log (v0 * (1 - 1 / H)))..u,
        Complex.exp (((ω * Real.exp s + t * s : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * B := by
  set a : ℝ := v0 * (1 - 1 / H)
  have ha0 : 0 < a := by linarith
  have ha_le1 : a ≤ 1 := by
    have h1 : 1 - 1 / H ≤ 1 := by linarith [div_pos one_pos hH]
    have h2 : v0 ≤ 1 := by linarith [div_pos one_pos hH]
    dsimp [a]; nlinarith
  have hlog_le0 : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha_le1
  rw [KV_eq_log_integral hH hv0 hv0_lt hσ0]
  let A : ℝ → ℂ := fun u => ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ)
  let A' : ℝ → ℂ := fun u =>
    (((V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)) * Real.exp (σ * u) : ℝ) : ℂ)
  let e : ℝ → ℂ := fun u => Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun u => ∫ s in (Real.log a)..u, e s
  have hc_e : Continuous e := by dsimp [e]; fun_prop
  have dA : ∀ u ∈ uIcc (Real.log a) 0, HasDerivAt A (A' u) u := fun u _ => by
    have h1 : HasDerivAt (fun s => V H v0 (Real.exp s)) (V' H v0 (Real.exp u) * Real.exp u) u :=
      (hasDerivAt_V hH hv0 (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have h2 : HasDerivAt (fun s => Real.exp (σ * s)) (σ * Real.exp (σ * u)) u :=
      (((hasDerivAt_id u).const_mul σ).exp).congr_deriv (by dsimp; ring)
    exact (h1.mul h2).ofReal_comp.congr_deriv (by dsimp [A']; push_cast; ring)
  have dE : ∀ u ∈ uIcc (Real.log a) 0, HasDerivAt E (e u) u := fun u _ =>
    intervalIntegral.integral_hasDerivAt_right (hc_e.intervalIntegrable _ _)
      hc_e.aestronglyMeasurable.stronglyMeasurableAtFilter hc_e.continuousAt
  have hc_A' : Continuous A' := by
    have h1 := continuous_V' H v0
    have h2 : Continuous (V H v0) :=
      (continuous_wH hH).sub ((continuous_wH hH).comp (continuous_id.div_const v0))
    dsimp [A']; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul dA dE
    (hc_A'.intervalIntegrable _ _) (hc_e.intervalIntegrable _ _)
  have hA0 : A 0 = 0 := by
    simp [A, (V_bounds hH hv0 hv0_lt).2.2 1 le_rfl]
  have hE0 : E (Real.log a) = 0 := intervalIntegral.integral_same
  rw [hA0, hE0, zero_mul, mul_zero, sub_zero, zero_sub] at hibp
  change ‖∫ u in (Real.log a)..0, A u * e u‖ ≤ 4 * B
  rw [hibp, norm_neg]
  have hnorm_le : ‖∫ u in (Real.log a)..0, A' u * E u‖ ≤
      ∫ u in (Real.log a)..0, ‖A' u‖ * B := by
    refine intervalIntegral.norm_integral_le_of_norm_le hlog_le0 (Eventually.of_forall fun u hu => ?_)
      ((hc_A'.norm.mul continuous_const).intervalIntegrable _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hphase u ⟨hu.1.le, hu.2⟩) (norm_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hnorm_le
  have hA'_int : ∫ u in (Real.log a)..0, ‖A' u‖ ≤ 4 := by
    have hpt : ∀ u ∈ Icc (Real.log a) 0,
        ‖A' u‖ ≤ |V' H v0 (Real.exp u)| * Real.exp u + (3 / 4 : ℝ) := by
      intro u hu
      have hVb := (V_bounds hH hv0 hv0_lt).1 (Real.exp u) (Real.exp_pos u).le
      have heσ : Real.exp (σ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.2)
      dsimp [A']
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)| ≤
          |V' H v0 (Real.exp u)| * Real.exp u + (3 / 4 : ℝ) := by
        calc |V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)|
            ≤ |V' H v0 (Real.exp u) * Real.exp u| + |σ * V H v0 (Real.exp u)| := abs_add_le _ _
          _ = |V' H v0 (Real.exp u)| * Real.exp u + σ * V H v0 (Real.exp u) := by
              rw [abs_mul, abs_of_pos (Real.exp_pos u), abs_mul, abs_of_pos (by linarith : 0 < σ),
                abs_of_nonneg hVb.1]
          _ ≤ |V' H v0 (Real.exp u)| * Real.exp u + 3 / 4 := by nlinarith [hVb.1, hVb.2]
      exact (mul_le_of_le_one_right (abs_nonneg _) heσ).trans htri
    have hc_rhs : Continuous (fun u : ℝ => |V' H v0 (Real.exp u)| * Real.exp u) := by
      have := continuous_V' H v0; fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hlog_le0 (hc_A'.norm.intervalIntegrable _ _)
      ((hc_rhs.add continuous_const).intervalIntegrable _ _) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hc_rhs.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hchg : ∫ u in (Real.log a)..0, |V' H v0 (Real.exp u)| * Real.exp u =
        ∫ v in a..1, |V' H v0 v| := by
      have hc := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := 0)
        (f := Real.exp) (f' := Real.exp) (g := fun v => |V' H v0 v|)
        (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
        (continuous_V' H v0).abs.continuousOn
      rw [Real.exp_log ha0, Real.exp_zero] at hc
      simpa [mul_comm] using hc
    have hlog_4 : -Real.log a ≤ 2 := by
      rw [← Real.log_inv]
      have hinv : a⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ ha0 (by norm_num : (0 : ℝ) < 4)]; linarith
      have hlog4 : Real.log 4 ≤ 2 := by
        have h1 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      exact (Real.log_le_log (inv_pos.mpr ha0) hinv).trans hlog4
    linarith [hmono, hchg, integral_abs_V'_le hH hv0 hv0_lt, hlog_4]
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right hA'_int hB)

/-- Bound 2 of `eq:interval-kernel`: `|K(σ + it)| ≤ 100 / √(1 + |ω|)`. -/
lemma norm_KV_le_inv_sqrt_omega {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) :
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      100 / Real.sqrt (1 + |ω|) := by
  have hg := short_geom hx hy_lo hy_hi
  set H := shortH x y
  set v0 := shortV0 x y
  set a := v0 * (1 - 1 / H)
  by_cases hΩ1 : |ω| < 1
  · have h1 := norm_KV_le_deltaY (ω := ω) (t := t) hx hy_lo hy_hi hσ0
    have hΔ1 : deltaY x y ≤ 1 := hg.2.2.2.2.2.2.2.2.2
    have hsq : Real.sqrt (1 + |ω|) ≤ 2 := by
      have : 1 + |ω| ≤ 4 := by linarith
      calc Real.sqrt (1 + |ω|) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos : 0 < Real.sqrt (1 + |ω|) := Real.sqrt_pos.mpr (by linarith [abs_nonneg ω])
    have hle : (4 : ℝ) ≤ 100 / Real.sqrt (1 + |ω|) := by
      rw [le_div_iff₀ hpos]; linarith
    linarith
  · have hΩ_ge1 : 1 ≤ |ω| := le_of_not_gt hΩ1
    have hH0 : 0 < H := by linarith [hg.2.2.1]
    have hv0_pos : 0 < v0 := by linarith [hg.2.2.2.1]
    have ha_lo : 1 / 4 ≤ a := hg.2.2.2.2.2.1
    have ha0 : 0 < a := by linarith
    have hibp := KV_ibp_phase_bound (ω := ω) (t := t) (B := 16 / Real.sqrt |ω|)
      hH0 hv0_pos hg.2.2.2.2.1 ha_lo hσ0 hσ1 (by positivity) fun u hu => by
        let F : ℝ → ℝ := fun s => ω * Real.exp s + t * s
        let F' : ℝ → ℝ := fun s => ω * Real.exp s + t
        let F'' : ℝ → ℝ := fun s => ω * Real.exp s
        have hF : ∀ s ∈ Icc (Real.log a) u, HasDerivAt F (F' s) s := fun s _ =>
          (((Real.hasDerivAt_exp s).const_mul ω).add ((hasDerivAt_id s).const_mul t)).congr_deriv
            (by dsimp [F']; ring)
        have hF' : ∀ s ∈ Icc (Real.log a) u, HasDerivAt F' (F'' s) s := fun s _ => by
          simpa [F', F''] using ((Real.hasDerivAt_exp s).const_mul ω).add_const t
        have hcF'' : ContinuousOn F'' (Icc (Real.log a) u) := by dsimp [F'']; fun_prop
        have hr : 0 < |ω| / 4 := by positivity
        have hvd := vanDerCorput_integral_second_deriv hu.1 hr hF hF' hcF'' fun s hs => by
          dsimp [F'']
          rw [abs_mul, abs_of_pos (Real.exp_pos s)]
          have hexp_ge : a ≤ Real.exp s := by
            have := Real.exp_le_exp.mpr hs.1; rwa [Real.exp_log ha0] at this
          nlinarith [abs_nonneg ω]
        refine hvd.trans_eq ?_
        rw [Real.sqrt_div (abs_nonneg ω), show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < |ω|)).ne']; ring
    refine hibp.trans ?_
    have hsq : Real.sqrt (1 + |ω|) ≤ Real.sqrt (2 * |ω|) := Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt (2 * |ω|) = Real.sqrt 2 * Real.sqrt |ω| := Real.sqrt_mul (by norm_num) |ω|
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt this
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hpos1 : 0 < Real.sqrt |ω| := Real.sqrt_pos.mpr (by linarith)
    have hpos2 : 0 < Real.sqrt (1 + |ω|) := Real.sqrt_pos.mpr (by linarith)
    rw [show 4 * (16 / Real.sqrt |ω|) = 64 / Real.sqrt |ω| by ring, div_le_div_iff₀ hpos1 hpos2]
    nlinarith [hsq, hsq2, hrt2]

/-- Bound 3 of `eq:interval-kernel`: `|K(σ + it)| ≤ 40 / (1 + dist(t, I_0))` under `|ω| / H ≤ π / 2`. -/
lemma norm_KV_le_inv_dist {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΩH : |ω| / shortH x y ≤ Real.pi / 2) :
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      40 / (1 + distI0 ω (shortV0 x y) t) := by
  have hg := short_geom hx hy_lo hy_hi
  set H := shortH x y
  set v0 := shortV0 x y
  set a := v0 * (1 - 1 / H)
  set d0 := distI0 ω v0 t
  have hd0_nn : 0 ≤ d0 := distI0_nonneg ω v0 t
  by_cases hd_small : d0 < 4
  · have h1 := norm_KV_le_deltaY (ω := ω) (t := t) hx hy_lo hy_hi hσ0
    have hΔ1 : deltaY x y ≤ 1 := hg.2.2.2.2.2.2.2.2.2
    have hle : (4 : ℝ) ≤ 40 / (1 + d0) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  · have hd_ge4 : 4 ≤ d0 := le_of_not_gt hd_small
    have hH0 : 0 < H := by linarith [hg.2.2.1]
    have hv0_pos : 0 < v0 := by linarith [hg.2.2.2.1]
    have hv0_le1 : v0 ≤ 1 := by linarith [hg.2.2.2.2.1, div_pos one_pos hH0]
    have ha_lo : 1 / 4 ≤ a := hg.2.2.2.2.2.1
    have ha0 : 0 < a := by linarith
    have hibp := KV_ibp_phase_bound (ω := ω) (t := t) (B := 8 / d0)
      hH0 hv0_pos hg.2.2.2.2.1 ha_lo hσ0 hσ1 (by positivity) fun u hu => by
        let F : ℝ → ℝ := fun s => ω * Real.exp s + t * s
        let F' : ℝ → ℝ := fun s => ω * Real.exp s + t
        let F'' : ℝ → ℝ := fun s => ω * Real.exp s
        have hF : ∀ s ∈ Icc (Real.log a) u, HasDerivAt F (F' s) s := fun s _ =>
          (((Real.hasDerivAt_exp s).const_mul ω).add ((hasDerivAt_id s).const_mul t)).congr_deriv
            (by dsimp [F']; ring)
        have hF' : ∀ s ∈ Icc (Real.log a) u, HasDerivAt F' (F'' s) s := fun s _ => by
          simpa [F', F''] using ((Real.hasDerivAt_exp s).const_mul ω).add_const t
        have hcF'' : ContinuousOn F'' (Icc (Real.log a) u) := by dsimp [F'']; fun_prop
        have hmono : (∀ s ∈ Icc (Real.log a) u, 0 ≤ F'' s) ∨ (∀ s ∈ Icc (Real.log a) u, F'' s ≤ 0) := by
          rcases le_total 0 ω with hω | hω
          · exact Or.inl fun s _ => mul_nonneg hω (Real.exp_pos s).le
          · exact Or.inr fun s _ => mul_nonpos_of_nonpos_of_nonneg hω (Real.exp_pos s).le
        have hbd : ∀ s ∈ Icc (Real.log a) u, d0 / 2 ≤ |F' s| := by
          intro s hs
          set v := Real.exp s
          have hv_lo : a ≤ v := by
            have := Real.exp_le_exp.mpr hs.1; rwa [Real.exp_log ha0] at this
          have hv_hi : v ≤ 1 := by
            have := Real.exp_le_exp.mpr (hs.2.trans hu.2); rwa [Real.exp_zero] at this
          have hF'_eq : |F' s| = |t - (-(ω * v))| := by
            dsimp [F']; congr 1; ring
          rw [hF'_eq]
          by_cases hvv0 : v0 ≤ v
          · have hmem : -(ω * v) ∈ Icc (min (-ω) (-ω * v0)) (max (-ω) (-ω * v0)) := by
              rcases le_total 0 ω with hω | hω
              · constructor
                · exact le_trans (min_le_left _ _) (by nlinarith)
                · exact le_trans (by nlinarith) (le_max_right _ _)
              · constructor
                · exact le_trans (min_le_right _ _) (by nlinarith)
                · exact le_trans (by nlinarith) (le_max_left _ _)
            have hdle := distI0_le_abs_sub (t := t) hmem
            linarith
          · have hv_lt : v < v0 := lt_of_not_ge hvv0
            have hmem0 : -ω * v0 ∈ Icc (min (-ω) (-ω * v0)) (max (-ω) (-ω * v0)) :=
              ⟨min_le_right _ _, le_max_right _ _⟩
            have hdle0 : d0 ≤ |t - (-ω * v0)| := distI0_le_abs_sub (t := t) hmem0
            have hshift : |(-ω * v0) - (-(ω * v))| ≤ 2 := by
              have heq : (-ω * v0) - (-(ω * v)) = -ω * (v0 - v) := by ring
              rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ v0 - v)]
              have hdiff : v0 - v ≤ v0 / H := by
                have : v0 - a = v0 / H := by dsimp [a]; ring
                linarith
              have hstep : |ω| * (v0 - v) ≤ |ω| / H := by
                have h1 : |ω| * (v0 - v) ≤ |ω| * (v0 / H) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg ω)
                have h2 : |ω| * (v0 / H) ≤ |ω| * (1 / H) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv0_le1 hH0.le) (abs_nonneg ω)
                linarith [show |ω| * (1 / H) = |ω| / H by ring]
              linarith [Real.pi_lt_four, hΩH]
            have htri := abs_sub_le t (-(ω * v)) (-ω * v0)
            rw [abs_sub_comm (-(ω * v)) (-ω * v0)] at htri
            linarith
        have hvd := vanDerCorput_integral_first_deriv hu.1 (by linarith : 0 < d0 / 2) hF hF' hcF'' hmono hbd
        refine hvd.trans_eq ?_; field_simp [(show d0 ≠ 0 by linarith)]; ring
    refine hibp.trans ?_
    rw [show 4 * (8 / d0) = 32 / d0 by ring, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Pointwise Leibniz bound on the twice-differentiated amplitude `B''(u) = (A(u) e^{iωe^u})''`. -/
private lemma KV_B''_pointwise_le {H v0 ω σ u : ℝ} (hH0 : 0 < H) (hv0_pos : 0 < v0)
    (hv0_lt : v0 < 1 - 1 / H) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) (hu : u ≤ 0) :
    let A : ℝ := V H v0 (Real.exp u) * Real.exp (σ * u)
    let A' : ℝ := (V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)) * Real.exp (σ * u)
    let A'' : ℝ := (V'' H v0 (Real.exp u) * Real.exp (2 * u) +
      (2 * σ + 1) * V' H v0 (Real.exp u) * Real.exp u +
      σ ^ 2 * V H v0 (Real.exp u)) * Real.exp (σ * u)
    let E : ℂ := Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I)
    let E' : ℂ := (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) * E
    let E'' : ℂ := ((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) +
      (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) ^ 2) * E
    ‖(A'' : ℂ) * E + 2 * (A' : ℂ) * E' + (A : ℂ) * E''‖ ≤
      |V'' H v0 (Real.exp u)| * Real.exp u +
      (5 / 2 + 2 * |ω|) * (|V' H v0 (Real.exp u)| * Real.exp u) +
      (1 + 3 * |ω| + |ω| ^ 2) := by
  intro A A' A'' E E' E''
  have hVb := (V_bounds hH0 hv0_pos hv0_lt).1 (Real.exp u) (Real.exp_pos u).le
  have heu_le1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have he2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have heσ_le1 : Real.exp (σ * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu)
  have hnormE : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnormE' : ‖E'‖ ≤ |ω| := by
    dsimp [E']; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, hnormE, mul_one, abs_mul, abs_of_pos (Real.exp_pos u)]
    nlinarith [abs_nonneg ω]
  have hnormE'' : ‖E''‖ ≤ |ω| + |ω| ^ 2 := by
    dsimp [E'']; rw [norm_mul, hnormE, mul_one]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((ω * Real.exp u : ℝ) : ℂ) * Complex.I‖ ≤ |ω| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (Real.exp_pos u)]
      nlinarith [abs_nonneg ω]
    have h2 : ‖(((ω * Real.exp u : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ |ω| ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hnormA : ‖(A : ℂ)‖ ≤ 1 := by
    dsimp [A]; rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hVb.1 (Real.exp_pos _).le)]
    nlinarith [hVb.1, hVb.2, Real.exp_pos (σ * u)]
  have hnormA' : ‖(A' : ℂ)‖ ≤ |V' H v0 (Real.exp u)| * Real.exp u + 3 / 4 := by
    dsimp [A']; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) heσ_le1).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos u), abs_mul, abs_of_pos (by linarith : 0 < σ),
      abs_of_nonneg hVb.1]
    nlinarith [hVb.1, hVb.2]
  have hnormA'' : ‖(A'' : ℂ)‖ ≤
      |V'' H v0 (Real.exp u)| * Real.exp u + (5 / 2 : ℝ) * (|V' H v0 (Real.exp u)| * Real.exp u) + 1 := by
    dsimp [A'']; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) heσ_le1).trans ?_
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · refine add_le_add ?_ ?_
      · rw [abs_mul, he2u, abs_of_pos (mul_pos (Real.exp_pos u) (Real.exp_pos u))]
        have hsqe : Real.exp u * Real.exp u ≤ Real.exp u := by nlinarith [Real.exp_pos u]
        nlinarith [abs_nonneg (V'' H v0 (Real.exp u))]
      · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * σ + 1), abs_of_pos (Real.exp_pos u)]
        have h1 : 2 * σ + 1 ≤ 5 / 2 := by linarith
        have h2 : 0 ≤ |V' H v0 (Real.exp u)| * Real.exp u := mul_nonneg (abs_nonneg _) (Real.exp_pos u).le
        nlinarith
    · rw [abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hVb.1]
      nlinarith [hVb.1, hVb.2]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, hnormE, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h2 : 2 * ‖(A' : ℂ)‖ * ‖E'‖ ≤ 2 * |ω| * (|V' H v0 (Real.exp u)| * Real.exp u + 3 / 4) := by
    nlinarith [norm_nonneg (A' : ℂ), norm_nonneg E', abs_nonneg ω]
  have h3 : ‖(A : ℂ)‖ * ‖E''‖ ≤ |ω| + |ω| ^ 2 := by
    nlinarith [norm_nonneg (A : ℂ), norm_nonneg E'', abs_nonneg ω]
  nlinarith [hnormA'', abs_nonneg ω]

/-- Twice-IBP identity for `KV` in the `u = log v` variable. -/
private lemma KV_ibp2_eq {H v0 ω σ t : ℝ} (hH0 : 0 < H) (hv0_pos : 0 < v0)
    (hv0_lt : v0 < 1 - 1 / H) (hσ0 : 1 / 2 ≤ σ) (ht0 : t ≠ 0) :
    let a : ℝ := v0 * (1 - 1 / H)
    let A : ℝ → ℝ := fun u => V H v0 (Real.exp u) * Real.exp (σ * u)
    let A' : ℝ → ℝ := fun u =>
      (V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)) * Real.exp (σ * u)
    let A'' : ℝ → ℝ := fun u =>
      (V'' H v0 (Real.exp u) * Real.exp (2 * u) +
        (2 * σ + 1) * V' H v0 (Real.exp u) * Real.exp u +
        σ ^ 2 * V H v0 (Real.exp u)) * Real.exp (σ * u)
    let E : ℝ → ℂ := fun u => Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I)
    let E' : ℝ → ℂ := fun u => (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) * E u
    let E'' : ℝ → ℂ := fun u =>
      ((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) + (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) ^ 2) * E u
    let B'' : ℝ → ℂ := fun u => (A'' u : ℂ) * E u + 2 * (A' u : ℂ) * E' u + (A u : ℂ) * E'' u
    KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (1 / (((t : ℂ) * Complex.I) ^ 2)) *
        ∫ u in (Real.log a)..0, B'' u * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
  intro a A A' A'' E E' E'' B''
  have ha0 : 0 < a := mul_pos hv0_pos (by linarith)
  rw [KV_eq_log_integral hH0 hv0_pos hv0_lt hσ0]
  let B : ℝ → ℂ := fun u => (A u : ℂ) * E u
  let B' : ℝ → ℂ := fun u => (A' u : ℂ) * E u + (A u : ℂ) * E' u
  have dA : ∀ u : ℝ, HasDerivAt A (A' u) u := fun u => by
    have h1 := (hasDerivAt_V hH0 hv0_pos (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have h2 : HasDerivAt (fun s => Real.exp (σ * s)) (σ * Real.exp (σ * u)) u :=
      (((hasDerivAt_id u).const_mul σ).exp).congr_deriv (by dsimp; ring)
    exact (h1.mul h2).congr_deriv (by dsimp [A']; ring)
  have dA' : ∀ u : ℝ, HasDerivAt A' (A'' u) u := fun u => by
    have hV' := (hasDerivAt_V' (H := H) hv0_pos (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have hV := (hasDerivAt_V hH0 hv0_pos (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have hσe : HasDerivAt (fun s => Real.exp (σ * s)) (σ * Real.exp (σ * u)) u :=
      (((hasDerivAt_id u).const_mul σ).exp).congr_deriv (by dsimp; ring)
    have h2u : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
    exact (((hV'.mul (Real.hasDerivAt_exp u)).add (hV.const_mul σ)).mul hσe).congr_deriv
      (by dsimp [A'']; rw [h2u]; ring)
  have dE : ∀ u : ℝ, HasDerivAt E (E' u) u := fun u =>
    ((((Real.hasDerivAt_exp u).const_mul ω).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
      (by dsimp [E, E']; ring)
  have dE' : ∀ u : ℝ, HasDerivAt E' (E'' u) u := fun u => by
    have h1 : HasDerivAt (fun s => ((ω * Real.exp s : ℝ) : ℂ) * Complex.I)
        (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) u :=
      ((Real.hasDerivAt_exp u).const_mul ω).ofReal_comp.mul_const Complex.I
    exact (h1.mul (dE u)).congr_deriv (by dsimp [E', E'']; ring)
  have dB : ∀ u : ℝ, HasDerivAt B (B' u) u := fun u => (dA u).ofReal_comp.mul (dE u)
  have dB' : ∀ u : ℝ, HasDerivAt B' (B'' u) u := fun u =>
    (((dA' u).ofReal_comp.mul (dE u)).add ((dA u).ofReal_comp.mul (dE' u))).congr_deriv
      (by dsimp [B'']; ring)
  have hcB' : Continuous B' := continuous_iff_continuousAt.mpr fun u => (dB' u).continuousAt
  have hcB'' : Continuous B'' := by
    have hV : Continuous (V H v0) :=
      (continuous_wH hH0).sub ((continuous_wH hH0).comp (continuous_id.div_const v0))
    have hV' := continuous_V' H v0
    have hV'' := continuous_V'' H v0
    dsimp [B'', A'', A', A, E'', E', E]; fun_prop
  have hVa0 : V H v0 a = 0 := (V_bounds hH0 hv0_pos hv0_lt).2.1 a le_rfl
  have hV10 : V H v0 1 = 0 := (V_bounds hH0 hv0_pos hv0_lt).2.2 1 le_rfl
  have hV'e := V'_endpoints hH0 hv0_pos hv0_lt
  have hV'a0 : V' H v0 a = 0 := hV'e.2
  have hB_end : B 0 = 0 ∧ B (Real.log a) = 0 := by
    constructor <;> simp [B, A, Real.exp_log ha0, hVa0, hV10]
  have hB'_end : B' 0 = 0 ∧ B' (Real.log a) = 0 := by
    constructor <;> simp [B', A', A, Real.exp_log ha0, hV'e.1, hV'a0, hVa0, hV10]
  let itc : ℂ := (t : ℂ) * Complex.I
  have hitc : itc ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) Complex.I_ne_zero
  let φ : ℝ → ℂ := fun u => Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)
  have dφ : ∀ u : ℝ, HasDerivAt (fun s => φ s / itc) (φ u) u := fun u => by
    have h : HasDerivAt φ (itc * φ u) u :=
      ((((hasDerivAt_id u).const_mul t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
        (by dsimp [φ, itc]; ring)
    exact (h.div_const itc).congr_deriv (by field_simp [hitc])
  have hcφ : Continuous φ := by dsimp [φ]; fun_prop
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := Real.log a) (b := 0) (fun u _ => dB u) (fun u _ => dφ u)
    (hcB'.intervalIntegrable _ _) (hcφ.intervalIntegrable _ _)
  rw [hB_end.1, hB_end.2, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := Real.log a) (b := 0) (fun u _ => dB' u) (fun u _ => dφ u)
    (hcB''.intervalIntegrable _ _) (hcφ.intervalIntegrable _ _)
  rw [hB'_end.1, hB'_end.2, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
  have h0 : (∫ u in (Real.log a)..0,
      ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
        Complex.exp (((ω * Real.exp u + t * u : ℝ) : ℂ) * Complex.I)) =
      ∫ u in (Real.log a)..0, B u * φ u :=
    intervalIntegral.integral_congr fun u _ => by
      dsimp [B, A, E, φ]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have h1 : (∫ u in (Real.log a)..0, B' u * (φ u / itc)) =
      (1 / itc) * ∫ u in (Real.log a)..0, B' u * φ u := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by ring
  have h2 : (∫ u in (Real.log a)..0, B'' u * (φ u / itc)) =
      (1 / itc) * ∫ u in (Real.log a)..0, B'' u * φ u := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [h0, hibp1, h1, hibp2, h2]; ring

/-- Sharp `L^1` second-derivative bound (`applications.tex` L508):
    `|t|^2 |K(σ + it)| ≤ 2400 (1 + H + |ω| + |ω|^2 Δ_y)`. -/
private lemma KV_t_sq_mul_le {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) :
    t ^ 2 * ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2400 * (1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) := by
  have hg := short_geom hx hy_lo hy_hi
  set H := shortH x y
  set v0 := shortV0 x y
  set a := v0 * (1 - 1 / H)
  have hH_ge : 16 ≤ H := hg.2.2.1
  have hH0 : 0 < H := by linarith
  have hv0_lo : 1 / 3 ≤ v0 := hg.2.2.2.1
  have hv0_pos : 0 < v0 := by linarith
  have hv0_lt : v0 < 1 - 1 / H := hg.2.2.2.2.1
  have ha_lo : 1 / 4 ≤ a := hg.2.2.2.2.2.1
  have ha0 : 0 < a := by linarith
  have ha_lt1 : a < 1 := hg.2.2.2.2.2.2.1
  have hlog_le0 : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha_lt1.le
  by_cases ht0 : t = 0
  · subst ht0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    have hΔ := hg.2.2.2.2.2.2.2.2.1; positivity
  rw [KV_ibp2_eq hH0 hv0_pos hv0_lt hσ0 ht0]
  rw [norm_mul, norm_div, norm_one, norm_pow,
    show ‖(t : ℂ) * Complex.I‖ = |t| by simp [Complex.norm_real, Real.norm_eq_abs], sq_abs,
    ← mul_assoc, show t ^ 2 * (1 / t ^ 2) = 1 by field_simp [ht0], one_mul]
  have hc_V''e : Continuous (fun u : ℝ => |V'' H v0 (Real.exp u)| * Real.exp u) := by
    have := continuous_V'' H v0; fun_prop
  have hc_V'e : Continuous (fun u : ℝ => |V' H v0 (Real.exp u)| * Real.exp u) := by
    have := continuous_V' H v0; fun_prop
  have hnorm_int : ‖∫ u in (Real.log a)..0,
        ((((V'' H v0 (Real.exp u) * Real.exp (2 * u) +
            (2 * σ + 1) * V' H v0 (Real.exp u) * Real.exp u +
            σ ^ 2 * V H v0 (Real.exp u)) * Real.exp (σ * u) : ℝ) : ℂ) *
          Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) +
          2 * (((V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)) * Real.exp (σ * u) : ℝ) : ℂ) *
            ((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) * Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I)) +
          ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
            (((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) + (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) ^ 2) *
              Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)‖ ≤
      (∫ u in (Real.log a)..0, |V'' H v0 (Real.exp u)| * Real.exp u) +
      (5 / 2 + 2 * |ω|) * (∫ u in (Real.log a)..0, |V' H v0 (Real.exp u)| * Real.exp u) +
      (1 + 3 * |ω| + |ω| ^ 2) * (-Real.log a) := by
    have hpt_bd : ∀ u ∈ Ioc (Real.log a) 0,
        ‖((((V'' H v0 (Real.exp u) * Real.exp (2 * u) +
            (2 * σ + 1) * V' H v0 (Real.exp u) * Real.exp u +
            σ ^ 2 * V H v0 (Real.exp u)) * Real.exp (σ * u) : ℝ) : ℂ) *
          Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) +
          2 * (((V' H v0 (Real.exp u) * Real.exp u + σ * V H v0 (Real.exp u)) * Real.exp (σ * u) : ℝ) : ℂ) *
            ((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) * Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I)) +
          ((V H v0 (Real.exp u) * Real.exp (σ * u) : ℝ) : ℂ) *
            (((((ω * Real.exp u : ℝ) : ℂ) * Complex.I) + (((ω * Real.exp u : ℝ) : ℂ) * Complex.I) ^ 2) *
              Complex.exp (((ω * Real.exp u : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)‖ ≤
        |V'' H v0 (Real.exp u)| * Real.exp u +
        (5 / 2 + 2 * |ω|) * (|V' H v0 (Real.exp u)| * Real.exp u) +
        (1 + 3 * |ω| + |ω| ^ 2) := fun u hu => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact KV_B''_pointwise_le (ω := ω) hH0 hv0_pos hv0_lt hσ0 hσ1 hu.2
    have hi_sum : IntervalIntegrable
        (fun u : ℝ => |V'' H v0 (Real.exp u)| * Real.exp u + (5 / 2 + 2 * |ω|) * (|V' H v0 (Real.exp u)| * Real.exp u))
        volume (Real.log a) 0 := (hc_V''e.add (continuous_const.mul hc_V'e)).intervalIntegrable _ _
    have hi_mul : IntervalIntegrable
        (fun u : ℝ => (5 / 2 + 2 * |ω|) * (|V' H v0 (Real.exp u)| * Real.exp u))
        volume (Real.log a) 0 := (continuous_const.mul hc_V'e).intervalIntegrable _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlog_le0
      (Eventually.of_forall hpt_bd)
      (hi_sum.add intervalIntegrable_const)
    rw [intervalIntegral.integral_add hi_sum intervalIntegrable_const,
      intervalIntegral.integral_add (hc_V''e.intervalIntegrable _ _) hi_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hchg'' : ∫ u in (Real.log a)..0, |V'' H v0 (Real.exp u)| * Real.exp u =
      ∫ v in a..1, |V'' H v0 v| := by
    have hc := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := 0)
      (f := Real.exp) (f' := Real.exp) (g := fun v => |V'' H v0 v|)
      (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (continuous_V'' H v0).abs.continuousOn
    rw [Real.exp_log ha0, Real.exp_zero] at hc; simpa [mul_comm] using hc
  have hchg' : ∫ u in (Real.log a)..0, |V' H v0 (Real.exp u)| * Real.exp u =
      ∫ v in a..1, |V' H v0 v| := by
    have hc := intervalIntegral.integral_comp_mul_deriv' (a := Real.log a) (b := 0)
      (f := Real.exp) (f' := Real.exp) (g := fun v => |V' H v0 v|)
      (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (continuous_V' H v0).abs.continuousOn
    rw [Real.exp_log ha0, Real.exp_zero] at hc; simpa [mul_comm] using hc
  have hlog_Δ : -Real.log a ≤ 8 * deltaY x y := by
    rw [← Real.log_inv]
    have h1 : Real.log a⁻¹ ≤ a⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    have h2 : a⁻¹ - 1 = (1 - a) / a := by field_simp [ha0.ne']
    have h3 : (1 - a) / a ≤ 4 * (1 - a) := by
      rw [div_le_iff₀ ha0]; nlinarith [ha_lo, ha_lt1]
    linarith [hg.2.2.2.2.2.2.2.1]
  have hV''_le := integral_abs_V''_le (by linarith : 1 ≤ H) (by linarith : 1 / 4 ≤ v0) hv0_lt
  have hV'_le := integral_abs_V'_le hH0 hv0_pos hv0_lt
  rw [hchg'', hchg'] at hnorm_int
  have hmul_log : (1 + 3 * |ω| + |ω| ^ 2) * (-Real.log a) ≤
      (1 + 3 * |ω| + |ω| ^ 2) * (8 * deltaY x y) :=
    mul_le_mul_of_nonneg_left hlog_Δ (by positivity)
  nlinarith [hnorm_int, hV''_le, hV'_le, hmul_log, abs_nonneg ω,
    hg.2.2.2.2.2.2.2.2.2, hg.2.2.2.2.2.2.2.2.1]

/-- Bound 4 of `eq:interval-kernel` (both sharp `L508` and `L492` forms). -/
lemma norm_KV_le_second_deriv {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) :
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2404 * (1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2) ∧
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2404 * (1 + shortH x y + |ω|) ^ 2 / (1 + t ^ 2) := by
  have hg := short_geom hx hy_lo hy_hi
  have h1 := norm_KV_le_deltaY (ω := ω) (t := t) hx hy_lo hy_hi hσ0
  have h2 := KV_t_sq_mul_le (ω := ω) (t := t) hx hy_lo hy_hi hσ0 hσ1
  have hΔ1 : deltaY x y ≤ 1 := hg.2.2.2.2.2.2.2.2.2
  have hΔ0 : 0 < deltaY x y := hg.2.2.2.2.2.2.2.2.1
  have hH0 : 0 < shortH x y := by linarith [hg.2.2.1]
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsharp : ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2404 * (1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [abs_nonneg ω, sq_nonneg |ω|]
  refine ⟨hsharp, hsharp.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hnum : 1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y ≤ (1 + shortH x y + |ω|) ^ 2 := by
    have hsq : |ω| ^ 2 * deltaY x y ≤ |ω| ^ 2 := by nlinarith [sq_nonneg |ω|]
    nlinarith [abs_nonneg ω, hH0]
  linarith

/-- Combined `eq:interval-kernel` four-way decay estimate. -/
lemma KV_four_bounds {x y ω σ t : ℝ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y)
    (hy_hi : y ≤ x) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4)
    (hΩH : |ω| / shortH x y ≤ Real.pi / 2) :
    ‖KV (shortH x y) (shortV0 x y) ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2404 * min (deltaY x y)
        (min (1 / Real.sqrt (1 + |ω|))
          (min (1 / (1 + distI0 ω (shortV0 x y) t))
            ((1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2)))) := by
  have hg := short_geom hx hy_lo hy_hi
  have h1 := norm_KV_le_deltaY (ω := ω) (t := t) hx hy_lo hy_hi hσ0
  have h2 := norm_KV_le_inv_sqrt_omega (ω := ω) (t := t) hx hy_lo hy_hi hσ0 hσ1
  have h3 := norm_KV_le_inv_dist (ω := ω) (t := t) hx hy_lo hy_hi hσ0 hσ1 hΩH
  have h4 := (norm_KV_le_second_deriv (ω := ω) (t := t) hx hy_lo hy_hi hσ0 hσ1).1
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min (by linarith [hg.2.2.2.2.2.2.2.2.1])
    (le_min ?_ (le_min ?_ ?_))
  · have hpos : 0 < Real.sqrt (1 + |ω|) := Real.sqrt_pos.mpr (by linarith [abs_nonneg ω])
    refine h2.trans ?_; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  · have hpos : 0 < 1 + distI0 ω (shortV0 x y) t := by linarith [distI0_nonneg ω (shortV0 x y) t]
    refine h3.trans ?_; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  · linarith [show 2404 * ((1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2)) =
      2404 * (1 + shortH x y + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2) by ring]

/-! ### Section 4: Exact short-interval Mellin contour shift directly on `KV` -/

lemma KV_eq_sub_Kω {H v0 ω : ℝ} {s : ℂ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_le : v0 ≤ 1)
    (hs : 0 < s.re) :
    KV H v0 ω s = Kω H ω s - ((v0 : ℂ) ^ s) * Kω H (ω * v0) s := by
  have hint_part : ∀ (w : ℝ → ℝ), (∀ v, 0 ≤ w v ∧ w v ≤ 1) → Continuous w →
      IntegrableOn (fun v : ℝ => ((w v : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) (Icc (0 : ℝ) 1) := by
    intro w hw hc
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < s.re - 1 by linarith)).1).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.measurable.pow_const _).aestronglyMeasurable)).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw v).1,
        Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
        show Complex.I * ((ω * v : ℝ) : ℂ) = ((ω * v : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [sub_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hv.1.le _) (hw v).2
  have h1 := hint_part (wH H) (fun v => ⟨wH_nonneg hH v, wH_le_one hH v⟩) (continuous_wH hH)
  have h2 := hint_part (fun v => wH H (v / v0))
    (fun v => ⟨wH_nonneg hH _, wH_le_one hH _⟩) ((continuous_wH hH).comp (continuous_id.div_const v0))
  have hsplit : KV H v0 ω s = Kω H ω s -
      ∫ v in Icc (0 : ℝ) 1, ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) := by
    unfold KV Kω
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    unfold V; push_cast; ring
  rw [hsplit]
  congr 1
  -- Change of variable v = v0 * u on [0, v0]; integrand vanishes on [v0, 1]
  have hI0 : (∫ v in Icc (0 : ℝ) 1, ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
      Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) =
      ∫ v in (0 : ℝ)..v0, ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h2_int : IntervalIntegrable (fun v : ℝ => ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact h2
    have h2_a := h2_int.mono_set (Set.uIcc_subset_uIcc_left (show v0 ∈ uIcc (0 : ℝ) 1 by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hv0.le, hv0_le⟩))
    have h2_b := h2_int.mono_set (Set.uIcc_subset_uIcc_right (show v0 ∈ uIcc (0 : ℝ) 1 by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hv0.le, hv0_le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals h2_a h2_b]
    have hzero : ∫ v in v0..1, ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_of_le hv0_le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have hge1 : 1 ≤ v / v0 := (one_le_div hv0).mpr hv.1.le
      rw [wH_eq_zero hH hge1]; simp
    rw [hzero, add_zero]
  rw [hI0]
  have hscale := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (c := v0)
    (f := fun v : ℝ => ((wH H (v / v0) : ℝ) : ℂ) * ((v : ℂ) ^ (s - 1)) *
      Complex.exp (Complex.I * ((ω * v : ℝ) : ℂ))) hv0.ne'
  rw [mul_zero, mul_one, Complex.real_smul] at hscale
  have hmul := congrArg ((v0 : ℂ) * ·) hscale
  have hcancel : (v0 : ℂ) * (((v0⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..v0,
      ((wH H (x / v0) : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1)) * Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ))) =
      ∫ x in (0 : ℝ)..v0, ((wH H (x / v0) : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv0.ne', Complex.ofReal_one, one_mul]
  rw [hcancel] at hmul
  rw [← hmul, ← intervalIntegral.integral_const_mul]
  unfold Kω
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le zero_le_one] at hu
  have hu0 : 0 < u := hu.1
  have hdiv : v0 * u / v0 = u := by field_simp [hv0.ne']
  have hcpow : ((v0 * u : ℝ) : ℂ) ^ (s - 1) = ((v0 : ℂ) ^ (s - 1)) * ((u : ℂ) ^ (s - 1)) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hv0.le hu0.le]
  have hv0_s : (v0 : ℂ) * (v0 : ℂ) ^ (s - 1) = (v0 : ℂ) ^ s := by
    calc (v0 : ℂ) * (v0 : ℂ) ^ (s - 1)
        = (v0 : ℂ) ^ (1 : ℂ) * (v0 : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
      _ = (v0 : ℂ) ^ ((1 : ℂ) + (s - 1)) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv0.ne')).symm
      _ = (v0 : ℂ) ^ s := by rw [add_sub_cancel]
  rw [hdiv, hcpow]
  have hω : ω * (v0 * u) = ω * v0 * u := by ring
  rw [hω]
  calc (v0 : ℂ) * (((wH H u : ℝ) : ℂ) * ((v0 : ℂ) ^ (s - 1) * (u : ℂ) ^ (s - 1)) *
        Complex.exp (Complex.I * ((ω * v0 * u : ℝ) : ℂ)))
      = ((v0 : ℂ) * (v0 : ℂ) ^ (s - 1)) *
          (((wH H u : ℝ) : ℂ) * (u : ℂ) ^ (s - 1) * Complex.exp (Complex.I * ((ω * v0 * u : ℝ) : ℂ))) := by ring
    _ = (v0 : ℂ) ^ s * (((wH H u : ℝ) : ℂ) * (u : ℂ) ^ (s - 1) *
          Complex.exp (Complex.I * ((ω * v0 * u : ℝ) : ℂ))) := by rw [hv0_s]

lemma KV_differentiableOn {H v0 ω : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_le : v0 ≤ 1) :
    DifferentiableOn ℂ (KV H v0 ω) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun s => Kω H ω s - ((v0 : ℂ) ^ s) * Kω H (ω * v0) s)
      {s : ℂ | 0 < s.re} := by
    refine (Kω_differentiableOn hH).sub ?_
    refine DifferentiableOn.mul ?_ (Kω_differentiableOn hH)
    intro s _
    exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hv0.ne'))).differentiableWithinAt
  exact hdiff.congr fun s hs => KV_eq_sub_Kω hH hv0 hv0_le hs

lemma KV_mellin_inversion {H v0 ω y : ℝ} (hH : 0 < H) (hv0 : 0 < v0) (hv0_le : v0 ≤ 1) (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) =
      ((V H v0 (1 / y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω / y : ℝ) : ℂ)) := by
  have hre : ∀ t : ℝ, (0 : ℝ) < ((2 : ℂ) + (t : ℂ) * Complex.I).re := fun t => by simp
  have hint_K : ∀ (y' ω' : ℝ), 0 < y' →
      Integrable (fun t : ℝ => ((y' : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro y' ω' hy'
    have hcont : Continuous (fun t : ℝ => ((y' : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc1 : Continuous (fun t : ℝ => (y' : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
        Continuous.const_cpow hline (Or.inl (Complex.ofReal_ne_zero.mpr hy'.ne'))
      have hc2 : Continuous (fun t : ℝ => Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
        (Kω_differentiableOn hH).continuousOn.comp_continuous hline fun t => hre t
      exact hc1.mul hc2
    let C : ℝ := y' ^ (2 : ℝ) * (4 + 840 * (H + |ω'|) ^ 2)
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy',
      show ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 by simp]
    by_cases ht1 : |t| ≤ 1
    · have hk := norm_Kω_le_crude (H := H) (ω := ω') (σ := 2) (t := t) hH (by norm_num)
      have h1 : (2 : ℝ) ≤ (4 + 840 * (H + |ω'|) ^ 2) * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
        nlinarith [sq_nonneg (H + |ω'|)]
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [hcast] at hk
      calc y' ^ (2 : ℝ) * ‖Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ y' ^ (2 : ℝ) * 2 := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ y' ^ (2 : ℝ) * ((4 + 840 * (H + |ω'|) ^ 2) * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (1 + t ^ 2)⁻¹ := by dsimp [C]; ring
    · have ht_gt1 : 1 < |t| := lt_of_not_ge ht1
      have ht_ne : t ≠ 0 := by intro h; subst h; norm_num at ht_gt1
      have hk := norm_Kω_le_high (H := H) (ω := ω') (σ := 2) (t := t) hH (by norm_num) ht_ne
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [hcast] at hk
      have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
      have hdiv : 420 * (H + |ω'|) ^ 2 / t ^ 2 ≤ (4 + 840 * (H + |ω'|) ^ 2) * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (H + |ω'|)]
      calc y' ^ (2 : ℝ) * ‖Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ y' ^ (2 : ℝ) * (420 * (H + |ω'|) ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ y' ^ (2 : ℝ) * ((4 + 840 * (H + |ω'|) ^ 2) * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = C * (1 + t ^ 2)⁻¹ := by dsimp [C]; ring
  have heq : ∀ t : ℝ,
      ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) =
      ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * Kω H ω ((2 : ℂ) + (t : ℂ) * Complex.I) -
      (((y * v0 : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        Kω H (ω * v0) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [KV_eq_sub_Kω hH hv0 hv0_le (hre t), mul_sub, ← mul_assoc,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le hv0.le]
  simp_rw [heq]
  rw [integral_sub (hint_K y ω hy) (hint_K (y * v0) (ω * v0) (mul_pos hy hv0)),
    mul_sub, Kω_mellin_inversion hH hy, Kω_mellin_inversion hH (mul_pos hy hv0)]
  have harg1 : 1 / (y * v0) = 1 / y / v0 := by field_simp [hy.ne', hv0.ne']
  have harg2 : ω * v0 / (y * v0) = ω / y := by field_simp [hy.ne', hv0.ne']
  rw [harg1, harg2]
  unfold V; push_cast; ring

private lemma short_interval_vertical_shift {G : ℂ → ℂ} {η C_tail : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hC_nn : 0 ≤ C_tail)
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_tail : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_tail * |t| ^ (-(7 / 4 : ℝ))) :
    Integrable (fun t : ℝ => G (SingleModulusHybrid.lineS η t)) ∧
    ∫ t : ℝ, G (SingleModulusHybrid.lineS η t) =
      ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hG_int_line : ∀ σ : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 →
      Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ hσ2
    have hcont : Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      hG_diff.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => by
          show (1 / 2 : ℝ) < ((σ : ℂ) + (t : ℂ) * Complex.I).re; simp; linarith
    have hint_mid : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Icc (-10 : ℝ) 10) :=
      hcont.integrableOn_Icc
    have hint_pos : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Ioi (10 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 10)).const_mul C_tail).mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hbd := hG_tail σ t hσ hσ2 (by rw [abs_of_pos ht_pos]; linarith [Set.mem_Ioi.mp ht])
      rwa [abs_of_pos ht_pos] at hbd
    have hint_neg : IntegrableOn (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (Iio (-10 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => C_tail * (-t) ^ (-(7 / 4 : ℝ))) (Iio (-10 : ℝ)) := by
        have h1 : Integrable (Set.indicator (Ioi (10 : ℝ)) (fun t : ℝ => C_tail * t ^ (-(7 / 4 : ℝ)))) :=
          (integrable_indicator_iff measurableSet_Ioi).mpr
            ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1)
              (by norm_num : (0 : ℝ) < 10)).const_mul C_tail)
        rw [← integrable_indicator_iff measurableSet_Iio]
        refine h1.comp_neg.congr (Eventually.of_forall fun t => ?_)
        by_cases ht : t < -10
        · simp [Set.indicator, ht, show (10 : ℝ) < -t by linarith]
        · simp [Set.indicator, ht, show ¬ (10 : ℝ) < -t by linarith]
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      have ht_neg : t < 0 := by linarith [Set.mem_Iio.mp ht]
      have hbd := hG_tail σ t hσ hσ2 (by rw [abs_of_neg ht_neg]; linarith [Set.mem_Iio.mp ht])
      rwa [abs_of_neg ht_neg] at hbd
    have hunion : (Iio (-10 : ℝ) ∪ Icc (-10 : ℝ) 10) ∪ Ioi (10 : ℝ) = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases h1 : t < -10
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t ≤ 10
        · exact Or.inl (Or.inr ⟨le_of_not_gt h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    rw [← integrableOn_univ, ← hunion]
    exact (hint_neg.union hint_mid).union hint_pos
  have hint_eta : Integrable (fun t : ℝ => G (SingleModulusHybrid.lineS η t)) :=
    hG_int_line (1 / 2 + η) le_rfl (by linarith)
  have hint_2 : Integrable (fun t : ℝ => G ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa using hG_int_line 2 (by linarith) le_rfl
  have hrect : ∀ R : ℝ, 10 ≤ R →
      ((∫ t in (-R)..R, G (SingleModulusHybrid.lineS η t)) -
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I)) := by
    intro R hR
    set w1 : ℂ := ((1 / 2 + η : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w2 : ℂ := (2 : ℂ) + (R : ℂ) * Complex.I
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G w1 w2 (by
      refine hG_diff.mono fun w hw => ?_
      have hre := hw.1
      rw [Set.uIcc_of_le (by simp [w1, w2]; linarith)] at hre
      show (1 / 2 : ℝ) < w.re; simp [w1] at hre; linarith)
    simp only [smul_eq_mul, w1, w2, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hcauchy
    unfold SingleModulusHybrid.lineS
    linear_combination -hcauchy
  have hhoriz : Tendsto (fun R : ℝ =>
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
      (∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => 4 * C_tail * R ^ (-(7 / 4 : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (10 : ℝ)] with R hR
      have hR0 : 0 < R := by linarith
      have hlen : |(2 : ℝ) - (1 / 2 + η)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (R : ℝ) * Complex.I)‖ ≤
          2 * C_tail * R ^ (-(7 / 4 : ℝ)) := by
        have hCR_nn : 0 ≤ C_tail * R ^ (-(7 / 4 : ℝ)) := mul_nonneg hC_nn (Real.rpow_pos_of_pos hR0 _).le
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_tail * R ^ (-(7 / 4 : ℝ)))
          fun σ hσ => ?_).trans (by nlinarith)
        rw [uIoc_of_le (by linarith)] at hσ
        have h := hG_tail σ R hσ.1.le hσ.2 (by rw [abs_of_pos hR0]; exact hR)
        rwa [abs_of_pos hR0] at h
      have h2 : ‖∫ σ in (1 / 2 + η)..(2 : ℝ), G ((σ : ℂ) + (-R : ℝ) * Complex.I)‖ ≤
          2 * C_tail * R ^ (-(7 / 4 : ℝ)) := by
        have hCR_nn : 0 ≤ C_tail * R ^ (-(7 / 4 : ℝ)) := mul_nonneg hC_nn (Real.rpow_pos_of_pos hR0 _).le
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_tail * R ^ (-(7 / 4 : ℝ)))
          fun σ hσ => ?_).trans (by nlinarith)
        rw [uIoc_of_le (by linarith)] at hσ
        have h := hG_tail σ (-R) hσ.1.le hσ.2 (by rw [abs_neg, abs_of_pos hR0]; exact hR)
        rwa [abs_neg, abs_of_pos hR0] at h
      exact (norm_sub_le _ _).trans (by linarith)
    · simpa [mul_assoc] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)).const_mul (4 * C_tail))
  have hlim_diff : Tendsto (fun R : ℝ =>
      ((∫ t in (-R)..R, G (SingleModulusHybrid.lineS η t)) -
        (∫ t in (-R)..R, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) atTop
      (𝓝 (((∫ t : ℝ, G (SingleModulusHybrid.lineS η t)) -
        (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)) :=
    ((intervalIntegral_tendsto_integral hint_eta tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint_2 tendsto_neg_atTop_atBot tendsto_id)).mul_const Complex.I
  have hzero := tendsto_nhds_unique hlim_diff
    (hhoriz.congr' (by filter_upwards [eventually_ge_atTop (10 : ℝ)] with R hR; exact (hrect R hR).symm))
  exact ⟨hint_eta, sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero)⟩

private lemma KV_line2_bound {H v0 ω : ℝ} (hH0 : 0 < H) (hv0_pos : 0 < v0) (hv0_le1 : v0 ≤ 1)
    (t : ℝ) :
    ‖KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (8 + 1680 * (H + |ω|) ^ 2) / (1 + t ^ 2) := by
  have hre : (0 : ℝ) < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by simp
  rw [KV_eq_sub_Kω hH0 hv0_pos hv0_le1 hre]
  have hv0_n : ‖(v0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0_pos, show ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 by simp]
    exact Real.rpow_le_one hv0_pos.le hv0_le1 (by norm_num)
  have hK_pair : ∀ ω' : ℝ, |ω'| ≤ |ω| →
      ‖Kω H ω' ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (4 + 840 * (H + |ω|) ^ 2) / (1 + t ^ 2) := by
    intro ω' hω'
    have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    by_cases ht1 : |t| ≤ 1
    · have hk := norm_Kω_le_crude (H := H) (ω := ω') (σ := 2) (t := t) hH0 (by norm_num)
      rw [hcast] at hk
      refine hk.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      nlinarith [sq_nonneg (H + |ω|)]
    · have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht1
      have hk := norm_Kω_le_high (H := H) (ω := ω') (σ := 2) (t := t) hH0 (by norm_num) ht_ne
      rw [hcast] at hk
      have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t, lt_of_not_ge ht1]
      have hsq_le : (H + |ω'|) ^ 2 ≤ (H + |ω|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      refine hk.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (H + |ω|)]
  have h1 := hK_pair ω le_rfl
  have h2 := hK_pair (ω * v0) (by rw [abs_mul, abs_of_pos hv0_pos]; nlinarith [abs_nonneg ω])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hmul : ‖(v0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖Kω H (ω * v0) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (4 + 840 * (H + |ω|) ^ 2) / (1 + t ^ 2) :=
    (mul_le_of_le_one_left (norm_nonneg _) hv0_n).trans h2
  linarith [show (8 + 1680 * (H + |ω|) ^ 2) / (1 + t ^ 2) =
    (4 + 840 * (H + |ω|) ^ 2) / (1 + t ^ 2) + (4 + 840 * (H + |ω|) ^ 2) / (1 + t ^ 2) by ring]

private lemma short_interval_line2_fubini {N : ℕ} [NeZero N] (flag : Bool)
    (ψ : DirichletCharacter ℂ N) {H v0 ω y0 : ℝ}
    (hH0 : 0 < H) (hv0_pos : 0 < v0) (hv0_le1 : v0 ≤ 1) (hy0 : 0 < y0) :
    let term (m : ℕ) (t : ℝ) : ℂ :=
      if 1 ≤ m then
        ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
            ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))))
      else 0
    (∀ m : ℕ, Integrable (term m)) ∧ Summable (fun m : ℕ => ∫ t : ℝ, ‖term m t‖) := by
  intro term
  let C_K : ℝ := 8 + 1680 * (H + |ω|) ^ 2
  have hKV_bd : ∀ t : ℝ, ‖KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_K / (1 + t ^ 2) :=
    KV_line2_bound hH0 hv0_pos hv0_le1
  have hpt : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ,
      ‖term m t‖ ≤ (y0 ^ (2 : ℝ) * C_K / (m : ℝ) ^ 2) * (1 + t ^ 2)⁻¹ := by
    intro m hm t
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    simp only [term, hm, ite_true, norm_mul]
    have hy0n : ‖(y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ = y0 ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
    have hmn : ‖(m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))‖ = ((m : ℝ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
      simp [Real.rpow_neg hm0.le]
    have hc1 : ‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ApAllModuli.abs_arithCoeff_le_one flag m
    have hprod : ‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ)‖ * ‖ψ (m : ZMod N)‖ ≤ 1 :=
      (mul_le_mul hc1 (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [hy0n, hmn]
    calc y0 ^ (2 : ℝ) * ‖KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          (‖((ApAllModuli.arithCoeff flag m : ℝ) : ℂ)‖ * ‖ψ (m : ZMod N)‖ * ((m : ℝ) ^ 2)⁻¹)
        ≤ y0 ^ (2 : ℝ) * (C_K / (1 + t ^ 2)) * (1 * ((m : ℝ) ^ 2)⁻¹) := by
          gcongr; exact hKV_bd t
      _ = y0 ^ (2 : ℝ) * C_K / (m : ℝ) ^ 2 * (1 + t ^ 2)⁻¹ := by ring
  have hint_m : ∀ m : ℕ, Integrable (term m) := by
    intro m
    by_cases hm : 1 ≤ m
    · have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcont : Continuous (term m) := by
        have h1 : Continuous (fun t : ℝ => (y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
          Continuous.const_cpow hline (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
        have h2 : Continuous (fun t : ℝ => KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
          (KV_differentiableOn hH0 hv0_pos hv0_le1).continuousOn.comp_continuous hline fun t => by simp
        have h3 : Continuous (fun t : ℝ => (m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) :=
          Continuous.const_cpow hline.neg (Or.inl (by exact_mod_cast (show m ≠ 0 by omega)))
        simp only [term, hm, ite_true]
        exact (h1.mul h2).mul (continuous_const.mul h3)
      exact (integrable_inv_one_add_sq.const_mul (y0 ^ (2 : ℝ) * C_K / (m : ℝ) ^ 2)).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall (hpt m hm))
    · simp only [term, hm, ite_false]; exact integrable_zero _ _ _
  have hsum_norm : Summable (fun m : ℕ => ∫ t : ℝ, ‖term m t‖) := by
    have hdom : Summable (fun m : ℕ => (y0 ^ (2 : ℝ) * C_K * Real.pi) * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hdom
    by_cases hm : 1 ≤ m
    · have hle : ∫ t : ℝ, ‖term m t‖ ≤
          ∫ t : ℝ, (y0 ^ (2 : ℝ) * C_K / (m : ℝ) ^ 2) * (1 + t ^ 2)⁻¹ :=
        integral_mono (hint_m m).norm (integrable_inv_one_add_sq.const_mul _) (hpt m hm)
      rw [integral_const_mul, integral_univ_inv_one_add_sq] at hle
      refine hle.trans_eq ?_; ring
    · simp only [term, hm, ite_false, norm_zero, integral_zero]; positivity
  exact ⟨hint_m, hsum_norm⟩

private lemma short_interval_line2_eq {N : ℕ} [NeZero N] (flag : Bool)
    (ψ : DirichletCharacter ℂ N) {x y β : ℝ} {d : ℕ}
    (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x) (hd : 1 ≤ d) :
    let z := z2 x y
    let H := shortH x y
    let v0 := shortV0 x y
    let ω := 2 * Real.pi * β * z
    (∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  intro z H v0 ω
  have hg := short_geom hx hy_lo hy_hi
  have hz0 : 0 < z := by linarith [hg.1, hg.2.1]
  have hH0 : 0 < H := by linarith [hg.2.2.1]
  have hv0_pos : 0 < v0 := by linarith [hg.2.2.2.1]
  have hv0_le1 : v0 ≤ 1 := by linarith [hg.2.2.2.2.1, div_pos one_pos hH0]
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set y0 : ℝ := z / (d : ℝ)
  have hy0 : 0 < y0 := div_pos hz0 hd0
  let term (m : ℕ) (t : ℝ) : ℂ :=
    if 1 ≤ m then
      ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))))
    else 0
  have hFg_tsum : ∀ t : ℝ,
      ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) = ∑' m : ℕ, term m t := by
    intro t
    have hs : (1 : ℝ) < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by simp
    rw [← ApAllModuli.Fg_series_eq flag ψ hs, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    by_cases hm : 1 ≤ m
    · simp only [term, hm, ite_true]
    · simp only [term, hm, ite_false, mul_zero]
  obtain ⟨hint_m, hsum_norm⟩ := short_interval_line2_fubini (ω := ω) flag ψ hH0 hv0_pos hv0_le1 hy0
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hint_m hsum_norm
  simp_rw [hFg_tsum]
  rw [← hswap, ← tsum_mul_left]
  have hterm_val : ∀ m : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, term m t =
      if m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d) then
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))
      else 0 := by
    intro m
    by_cases hm : 1 ≤ m
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hym0 : 0 < y0 / (m : ℝ) := div_pos hy0 hm0
      have hpull : ∫ t : ℝ, term m t =
          (((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N)) *
            ∫ t : ℝ, (((y0 / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [term, hm, ite_true]
        have hcpow : ((y0 / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) =
            ((y0 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) * ((m : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
          have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hym0.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'),
            Complex.cpow_def_of_ne_zero hm_ne,
            ← Complex.ofReal_log hym0.le, ← Complex.ofReal_log hy0.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
            Real.log_div hy0.ne' hm0.ne', ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hcpow]; ring
      rw [hpull, mul_left_comm, KV_mellin_inversion hH0 hv0_pos hv0_le1 hym0]
      have h1y : 1 / (y0 / (m : ℝ)) = ((d * m : ℕ) : ℝ) / z := by
        dsimp [y0]; push_cast; field_simp [hz0.ne', hd0.ne', hm0.ne']
      have hωy : ω / (y0 / (m : ℝ)) = 2 * Real.pi * (((d * m : ℕ) : ℝ) * β) := by
        dsimp [ω, y0]; push_cast; field_simp [hz0.ne', hd0.ne', hm0.ne']
      rw [h1y, hωy, V_indicator hx hy_lo hy_hi (show 1 ≤ d * m by nlinarith)]
      have hiff1 : d * m ≤ ⌊x + y⌋₊ ↔ m ≤ ⌊x + y⌋₊ / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d), mul_comm]
      have hiff2 : ⌊x⌋₊ < d * m ↔ ⌊x⌋₊ / d < m := by
        rw [← not_le, ← not_le, Nat.le_div_iff_mul_le (by omega : 0 < d), mul_comm]
      by_cases hmem : m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d)
      · have hc := Finset.mem_Ioc.mp hmem
        have hcond : ⌊x⌋₊ < d * m ∧ d * m ≤ ⌊x + y⌋₊ := ⟨hiff2.mpr hc.1, hiff1.mpr hc.2⟩
        rw [ite_eq_left hcond, ite_eq_left hmem, Complex.ofReal_one, one_mul]
        congr 2; push_cast; ring
      · have hnot : ¬ (⌊x⌋₊ < d * m ∧ d * m ≤ ⌊x + y⌋₊) := fun h =>
          hmem (Finset.mem_Ioc.mpr ⟨hiff2.mp h.1, hiff1.mp h.2⟩)
        rw [ite_eq_right hnot, ite_eq_right hmem, Complex.ofReal_zero, zero_mul, mul_zero]
    · have hnot : m ∉ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d) := by
        intro hmem; have hgt : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hmem).1; omega
      simp only [term, hm, hnot, ite_false, integral_zero, mul_zero]
  change _ = ∑' m : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, term m t
  simp_rw [hterm_val]
  symm
  rw [tsum_eq_sum (s := Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d)) fun m hm => by simp only [hm, ite_false]]
  exact Finset.sum_congr rfl fun m hm => by simp only [hm, ite_true]

/-- Exact short-interval Mellin contour shift directly on `KV` from `Re s = 2` to `Re s = 1/2 + η`.
    Cancellation between `w_H(v)` and `w_H(v / v_0)` happens inside `KV(σ + it)` before taking
    absolute values. -/
lemma short_interval_contour_shift_exact
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
    {x y β η : ℝ} {d : ℕ} (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x)
    (hd : 1 ≤ d) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let z := z2 x y
    let H := shortH x y
    let v0 := shortV0 x y
    let ω := 2 * Real.pi * β * z
    Integrable (fun t : ℝ =>
        (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          KV H v0 ω (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) ∧
    (∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          KV H v0 ω (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := by
  intro z H v0 ω
  have hg := short_geom hx hy_lo hy_hi
  have hz0 : 0 < z := by linarith [hg.1, hg.2.1]
  have hH0 : 0 < H := by linarith [hg.2.2.1]
  have hv0_pos : 0 < v0 := by linarith [hg.2.2.2.1]
  have hv0_le1 : v0 ≤ 1 := by linarith [hg.2.2.2.2.1, div_pos one_pos hH0]
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set y0 : ℝ := z / (d : ℝ)
  have hy0 : 0 < y0 := div_pos hz0 hd0
  set l := ψ.conductor
  have hlN : l ∣ N := ψ.conductor_dvd_level
  have : NeZero l := ⟨ψ.conductor_ne_zero⟩
  set χ : DirichletCharacter ℂ l := ψ.primitiveCharacter
  have hprim : χ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ_eq : ψ = DirichletCharacter.changeLevel hlN χ := ψ.changeLevel_primitiveCharacter.symm
  obtain ⟨M0, hM0, hpoly_χ⟩ := ApAllModuli.Fg_poly_growth_prim hGRH χ hprim flag hη0 hη_hi
  let M : ℝ := ApAllModuli.Aql N l * M0
  have hM_pos : 0 < M := mul_pos (ApAllModuli.Aql_pos N l) hM0
  have hpoly_ψ : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ (1 / 4 : ℝ) := by
    intro σ t hσ hσ2 ht10
    have hs1 : χ ≠ 1 ∨ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 :=
      Or.inr fun h => by have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10
    rw [hψ_eq]
    refine ((ApAllModuli.Fg_changeLevel_norm_le hlN flag χ (by simp; linarith) hs1).trans
      (mul_le_mul_of_nonneg_left (hpoly_χ σ t hσ hσ2 ht10) (ApAllModuli.Aql_pos N l).le)).trans_eq ?_
    dsimp [M]; ring
  let G : ℂ → ℂ := fun s => ((y0 : ℂ) ^ s) * KV H v0 ω s * ApAllModuli.FgExt flag ψ s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ => (y0 : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
    have hK_d : DifferentiableAt ℂ (KV H v0 ω) s :=
      (KV_differentiableOn hH0 hv0_pos hv0_le1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by show (0 : ℝ) < s.re; linarith [show (1 / 2 : ℝ) < s.re from hs]))
    exact ((hpow.mul hK_d).differentiableWithinAt).mul (ApAllModuli.FgExt_differentiableOn hGRH flag ψ s hs)
  let C_tail : ℝ := max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) * (840 * (H + |ω|) ^ 2) * M * 2
  have hG_tail : ∀ σ t : ℝ, 1 / 2 + η ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_tail * |t| ^ (-(7 / 4 : ℝ)) := by
    intro σ t hσ hσ2 ht10
    have ht_ne : t ≠ 0 := fun h => by subst h; norm_num at ht10
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
    have hs_ne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this] at ht10; norm_num at ht10
    have hFg_eq : ApAllModuli.FgExt flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      unfold ApAllModuli.FgExt; simp only [hs_ne1, and_false, ite_false]
    dsimp [G]
    rw [hFg_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    rw [hre]
    have hy_le : y0 ^ σ ≤ max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) := by
      by_cases hy1 : 1 ≤ y0
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ2).trans (le_max_right ..)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy0 (le_of_not_ge hy1) hσ).trans (le_max_left ..)
    have hK_le : ‖KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 840 * (H + |ω|) ^ 2 / t ^ 2 := by
      rw [KV_eq_sub_Kω hH0 hv0_pos hv0_le1 (by simp; linarith)]
      have h1 := norm_Kω_le_high (H := H) (ω := ω) (σ := σ) (t := t) hH0 (by linarith) ht_ne
      have h2 := norm_Kω_le_high (H := H) (ω := ω * v0) (σ := σ) (t := t) hH0 (by linarith) ht_ne
      have hv0_n : ‖(v0 : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0_pos, hre]
        exact Real.rpow_le_one hv0_pos.le hv0_le1 (by linarith)
      have hω_le : (H + |ω * v0|) ^ 2 ≤ (H + |ω|) ^ 2 := by
        rw [abs_mul, abs_of_pos hv0_pos]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg ω]) 2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h2' : ‖(v0 : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖Kω H (ω * v0) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 420 * (H + |ω|) ^ 2 / t ^ 2 :=
        (mul_le_of_le_one_left (norm_nonneg _) hv0_n).trans
          (h2.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)))
      linarith [show 840 * (H + |ω|) ^ 2 / t ^ 2 =
        420 * (H + |ω|) ^ 2 / t ^ 2 + 420 * (H + |ω|) ^ 2 / t ^ 2 by ring]
    have hF := hpoly_ψ σ t hσ hσ2 ht10
    have h2t : (2 + |t|) ^ (1 / 4 : ℝ) ≤ 2 * |t| ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) (show 2 + |t| ≤ 2 * |t| by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (abs_nonneg t)] at h1
      have h2p : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (abs_nonneg t) _))
    have hpow_comb : |t| ^ (1 / 4 : ℝ) / t ^ 2 = |t| ^ (-(7 / 4 : ℝ)) := by
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
        ← Real.rpow_add ht_pos]; congr 1; norm_num
    calc y0 ^ σ * ‖KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖ApAllModuli.Fg flag ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ max (y0 ^ (1 / 2 + η)) (y0 ^ (2 : ℝ)) * (840 * (H + |ω|) ^ 2 / t ^ 2) * (M * (2 * |t| ^ (1 / 4 : ℝ))) := by
          apply mul_le_mul
          · exact mul_le_mul hy_le hK_le (norm_nonneg _) (by positivity)
          · exact hF.trans (mul_le_mul_of_nonneg_left h2t hM_pos.le)
          · exact norm_nonneg _
          · positivity
      _ = C_tail * (|t| ^ (1 / 4 : ℝ) / t ^ 2) := by dsimp [C_tail]; ring
      _ = C_tail * |t| ^ (-(7 / 4 : ℝ)) := by rw [hpow_comb]
  have hFg_eq_eta : ∀ t : ℝ, G (SingleModulusHybrid.lineS η t) =
      (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
        KV H v0 ω (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := fun t => by
    have hne1 : SingleModulusHybrid.lineS η t ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [SingleModulusHybrid.lineS] at this; linarith
    simp only [G, y0, ApAllModuli.FgExt, hne1, and_false, ite_false]
  have hFg_eq_2 : ∀ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) =
      (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
        ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t => by
    have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    simp only [G, y0, ApAllModuli.FgExt, hne1, and_false, ite_false]
  obtain ⟨hint_eta_G, heq_int⟩ :=
    short_interval_vertical_shift hη0 hη_hi (by dsimp [C_tail]; positivity) hG_diff hG_tail
  refine ⟨hint_eta_G.congr (Eventually.of_forall hFg_eq_eta), ?_⟩
  rw [short_interval_line2_eq (β := β) flag ψ hx hy_lo hy_hi hd]
  refine congrArg ((1 / (2 * Real.pi : ℂ)) * ·) ?_
  have h2_eq : (∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      KV H v0 ω ((2 : ℂ) + (t : ℂ) * Complex.I) *
      ApAllModuli.Fg flag ψ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun t => (hFg_eq_2 t).symm)
  have heta_eq : (∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
      KV H v0 ω (SingleModulusHybrid.lineS η t) *
      ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) =
      ∫ t : ℝ, G (SingleModulusHybrid.lineS η t) :=
    integral_congr_ae (Eventually.of_forall fun t => (hFg_eq_eta t).symm)
  exact h2_eq.trans (heq_int.symm.trans heta_eq.symm)

end ShortIntervalKernel

/-! ### Top-level bundled theorem (`Conjectures.NegMoments.ShortIntervalMellinKernel`) -/

theorem Conjectures.NegMoments.ShortIntervalMellinKernel :
    open MeasureTheory in
    (∀ x y : ℝ, 4 ≤ x → Real.sqrt x ≤ y → y ≤ x →
      (∀ n : ℕ, 1 ≤ n →
        ShortIntervalKernel.V (ShortIntervalKernel.shortH x y) (ShortIntervalKernel.shortV0 x y)
          ((n : ℝ) / ShortIntervalKernel.z2 x y) =
          if ⌊x⌋₊ < n ∧ n ≤ ⌊x + y⌋₊ then 1 else 0) ∧
      (∀ β σ t : ℝ, |β| ≤ 1 → 1 / 2 ≤ σ → σ ≤ 3 / 4 →
        let H := ShortIntervalKernel.shortH x y
        let v0 := ShortIntervalKernel.shortV0 x y
        let ω := 2 * Real.pi * β * ShortIntervalKernel.z2 x y
        |ω| / H ≤ Real.pi / 2 ∧
        ‖ShortIntervalKernel.KV H v0 ω ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2404 * min (ShortIntervalKernel.deltaY x y)
            (min (1 / Real.sqrt (1 + |ω|))
              (min (1 / (1 + ShortIntervalKernel.distI0 ω v0 t))
                ((1 + H + |ω| + |ω| ^ 2 * ShortIntervalKernel.deltaY x y) / (1 + t ^ 2)))))) ∧
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∀ (N : ℕ) [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
        (x y β η : ℝ) (d : ℕ),
        4 ≤ x → Real.sqrt x ≤ y → y ≤ x → 1 ≤ d → 0 < η → η ≤ 1 / 4 →
        let z := ShortIntervalKernel.z2 x y
        let H := ShortIntervalKernel.shortH x y
        let v0 := ShortIntervalKernel.shortV0 x y
        let ω := 2 * Real.pi * β * z
        Integrable (fun t : ℝ =>
          (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            ShortIntervalKernel.KV H v0 ω (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) ∧
        (∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
          ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
            Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) =
          (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
            (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
              ShortIntervalKernel.KV H v0 ω (SingleModulusHybrid.lineS η t) *
              ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) := by
  refine ⟨fun x y hx hy_lo hy_hi => ⟨fun n hn => ShortIntervalKernel.V_indicator hx hy_lo hy_hi hn, ?_⟩,
    fun hGRH N _ flag ψ x y β η d hx hy_lo hy_hi hd hη0 hη_hi =>
      ShortIntervalKernel.short_interval_contour_shift_exact hGRH flag ψ hx hy_lo hy_hi hd hη0 hη_hi⟩
  intro β σ t hβ hσ0 hσ1
  have hΩH := ShortIntervalKernel.omega_div_H_le_pi_div_two hx hy_lo hy_hi hβ
  exact ⟨hΩH, ShortIntervalKernel.KV_four_bounds hx hy_lo hy_hi hσ0 hσ1 hΩH⟩
