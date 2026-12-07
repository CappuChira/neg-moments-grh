import Mathlib

/- The two van der Corput integral estimates are adapted from
   lixiang90, AnalyticNumberTheory, ExponentialSums/VanDerCorput.lean
   (Apache License 2.0). -/

noncomputable section
open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
namespace MellinBounds


private lemma vanDerCorput_integral_first_deriv_mono_pos {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hpos : ∀ t ∈ Set.Icc a b, m ≤ F' t) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 4 / m := by
  have hF'_ne : ∀ t ∈ Set.Icc a b, (F' t : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hm (hpos t ht)).ne'
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun t ht =>
    (hF' t ht).continuousAt.continuousWithinAt
  let u : ℝ → ℂ := fun t => (Complex.I * (F' t : ℂ))⁻¹
  let u' : ℝ → ℂ := fun t => -(Complex.I * (F'' t : ℂ)) / (Complex.I * (F' t : ℂ)) ^ 2
  let v : ℝ → ℂ := fun t => Complex.exp ((F t : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun t => Complex.I * (F' t : ℂ) * Complex.exp ((F t : ℂ) * Complex.I)
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun x => Complex.I * (F' x : ℂ)) (Complex.I * (F'' t : ℂ)) t :=
      (hF' t ht).ofReal_comp.const_mul Complex.I
    have hne : Complex.I * (F' t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (hF'_ne t ht)
    exact h1.inv hne
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have h1 : HasDerivAt (fun x => (F x : ℂ) * Complex.I) ((F' t : ℂ) * Complex.I) t :=
      (hF t ht).ofReal_comp.mul_const Complex.I
    convert h1.cexp using 1
    dsimp only [v']; ring
  have hu' : IntervalIntegrable u' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hnum : ContinuousOn (fun t => -(Complex.I * (F'' t : ℂ))) (Set.Icc a b) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF''_cont)).neg
    have hden : ContinuousOn (fun t => (Complex.I * (F' t : ℂ)) ^ 2) (Set.Icc a b) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).pow 2
    exact (hnum.div hden fun t ht =>
      pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero (hF'_ne t ht))).integrableOn_Icc
  have hv' : IntervalIntegrable v' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc ?_
    have hFc : ContinuousOn F (Set.Icc a b) := fun t ht =>
      (hF t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).mul
      (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hFc).mul
        continuousOn_const))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ t in a..b, u t * v' t = ∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hne : Complex.I * (F' t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (hF'_ne t ht)
    dsimp only [u, v']
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hlhs] at hibp
  rw [hibp]
  have hbd_end : ‖u b * v b - u a * v a‖ ≤ 2 / m := by
    have hua : ‖u a * v a‖ ≤ 1 / m := by
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      rw [norm_mul, show v a = Complex.exp ((F a : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hpos a ha_mem)),
        one_div]
      exact inv_anti₀ hm (hpos a ha_mem)
    have hub : ‖u b * v b‖ ≤ 1 / m := by
      have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
      rw [norm_mul, show v b = Complex.exp ((F b : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm (hpos b hb_mem)),
        one_div]
      exact inv_anti₀ hm (hpos b hb_mem)
    calc ‖u b * v b - u a * v a‖ ≤ ‖u b * v b‖ + ‖u a * v a‖ := norm_sub_le _ _
      _ ≤ 1 / m + 1 / m := add_le_add hub hua
      _ = 2 / m := by ring
  have hnorm_int : ‖∫ t in a..b, u' t * v t‖ ≤ 2 / m := by
    have hnorm_le : ‖∫ t in a..b, u' t * v t‖ ≤ ∫ t in a..b, ‖u' t * v t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hfun_eq : ∀ t ∈ Set.uIcc a b, ‖u' t * v t‖ = |F'' t| / F' t ^ 2 := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      rw [norm_mul, show v t = Complex.exp ((F t : ℝ) * Complex.I) from rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      dsimp only [u']
      rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hcongr : ∫ t in a..b, ‖u' t * v t‖ = ∫ t in a..b, |F'' t| / F' t ^ 2 :=
      intervalIntegral.integral_congr hfun_eq
    have hcalc : ∫ t in a..b, |F'' t| / F' t ^ 2 ≤ 2 / m := by
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
      rcases hmono with hnonneg | hnonpos
      · have hEq : ∀ t ∈ Set.uIcc a b, |F'' t| / F' t ^ 2 = F'' t / F' t ^ 2 := fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          rw [abs_of_nonneg (hnonneg t ht)]
        rw [intervalIntegral.integral_congr hEq]
        have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -(F' x)⁻¹) (F'' t / F' t ^ 2) t :=
          fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            have hne : F' t ≠ 0 := (lt_of_lt_of_le hm (hpos t ht)).ne'
            convert ((hF' t ht).inv hne).neg using 1
            simp [div_eq_mul_inv]
        have hint : IntervalIntegrable (fun t => F'' t / F' t ^ 2) volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
          exact (hF''_cont.div (hF'_cont.pow 2) fun t ht =>
            pow_ne_zero 2 (lt_of_lt_of_le hm (hpos t ht)).ne').integrableOn_Icc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have h1 : (F' a)⁻¹ ≤ 1 / m := one_div m ▸ inv_anti₀ hm (hpos a ha_mem)
        have h2 : 0 ≤ (F' b)⁻¹ := inv_nonneg.mpr (hm.le.trans (hpos b hb_mem))
        have h12 : 1 / m ≤ 2 / m := by
          rw [div_le_div_iff_of_pos_right hm]; norm_num
        linarith
      · have hEq : ∀ t ∈ Set.uIcc a b, |F'' t| / F' t ^ 2 = -(F'' t / F' t ^ 2) := fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          rw [abs_of_nonpos (hnonpos t ht), neg_div]
        rw [intervalIntegral.integral_congr hEq]
        have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => (F' x)⁻¹) (-(F'' t / F' t ^ 2)) t :=
          fun t ht => by
            rw [Set.uIcc_of_le hab] at ht
            have hne : F' t ≠ 0 := (lt_of_lt_of_le hm (hpos t ht)).ne'
            convert (hF' t ht).inv hne using 1
            simp [div_eq_mul_inv]
        have hint : IntervalIntegrable (fun t => -(F'' t / F' t ^ 2)) volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
          exact (hF''_cont.div (hF'_cont.pow 2) fun t ht =>
            pow_ne_zero 2 (lt_of_lt_of_le hm (hpos t ht)).ne').neg.integrableOn_Icc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have h1 : (F' b)⁻¹ ≤ 1 / m := one_div m ▸ inv_anti₀ hm (hpos b hb_mem)
        have h2 : 0 ≤ (F' a)⁻¹ := inv_nonneg.mpr (hm.le.trans (hpos a ha_mem))
        have h12 : 1 / m ≤ 2 / m := by
          rw [div_le_div_iff_of_pos_right hm]; norm_num
        linarith
    exact hnorm_le.trans (hcongr ▸ hcalc)
  calc ‖u b * v b - u a * v a - ∫ t in a..b, u' t * v t‖
      ≤ ‖u b * v b - u a * v a‖ + ‖∫ t in a..b, u' t * v t‖ := norm_sub_le _ _
    _ ≤ 2 / m + 2 / m := add_le_add hbd_end hnorm_int
    _ = 4 / m := by ring


theorem vanDerCorput_integral_first_deriv {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ |F' t|) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 4 / m := by
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun t ht =>
    (hF' t ht).continuousAt.continuousWithinAt
  have hne0 : ∀ t ∈ Set.Icc a b, F' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hm (hbd t ht))
  by_cases ha_pos : 0 < F' a
  · refine vanDerCorput_integral_first_deriv_mono_pos hab hm hF hF' hF''_cont hmono fun t ht => ?_
    have ht_pos : 0 < F' t := by
      by_contra hle
      have hlt0 : F' t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hF'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hlt0.le, ha_pos.le⟩
      exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
    simpa [abs_of_pos ht_pos] using hbd t ht
  · have ha_neg : F' a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 a (Set.left_mem_Icc.mpr hab))
    let GF : ℝ → ℝ := fun t => -F t
    let GF' : ℝ → ℝ := fun t => -F' t
    let GF'' : ℝ → ℝ := fun t => -F'' t
    have hconj :
        ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ =
          ‖∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I)‖ := by
      have h1 : ∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I) =
          starRingEnd ℂ (∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.intervalIntegral_conj]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [← Complex.exp_conj]
        simp [GF, Complex.conj_ofReal]
      rw [h1, Complex.norm_conj]
    rw [hconj]
    have hGF : ∀ t ∈ Set.Icc a b, HasDerivAt GF (GF' t) t := fun t ht => (hF t ht).neg
    have hGF' : ∀ t ∈ Set.Icc a b, HasDerivAt GF' (GF'' t) t := fun t ht => (hF' t ht).neg
    have hmono' : (∀ t ∈ Set.Icc a b, 0 ≤ GF'' t) ∨ (∀ t ∈ Set.Icc a b, GF'' t ≤ 0) :=
      hmono.symm.imp (fun h t ht => neg_nonneg.mpr (h t ht)) (fun h t ht => neg_nonpos.mpr (h t ht))
    refine vanDerCorput_integral_first_deriv_mono_pos hab hm hGF hGF' hF''_cont.neg hmono' fun t ht => ?_
    have ht_neg : F' t < 0 := by
      by_contra hle
      have hgt0 : 0 < F' t := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht).symm
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hF'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hgt0.le⟩
      exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
    simpa [GF', abs_of_neg ht_neg] using hbd t ht


theorem vanDerCorput_integral_second_deriv {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, r ≤ |F'' t|) :
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt r := by
  have hne0 : ∀ t ∈ Set.Icc a b, F'' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hr (hbd t ht))
  have hsign : (∀ t ∈ Set.Icc a b, r ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ -r) := by
    by_cases ha_pos : 0 < F'' a
    · left
      intro t ht
      have ht_pos : 0 < F'' t := by
        by_contra hle
        have hlt0 : F'' t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hF''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hlt0.le, ha_pos.le⟩
        exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
      simpa [abs_of_pos ht_pos] using hbd t ht
    · right
      intro t ht
      have ha_neg : F'' a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) (hne0 a (Set.left_mem_Icc.mpr hab))
      have ht_neg : F'' t < 0 := by
        by_contra hle
        have hgt0 : 0 < F'' t := lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht).symm
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hF''_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, hgt0.le⟩
        exact hne0 c ⟨hc.1, hc.2.trans ht.2⟩ hc0
      have h := hbd t ht
      rw [abs_of_neg ht_neg] at h
      linarith
  have hF_int : IntervalIntegrable (fun t => Complex.exp ((F t : ℂ) * Complex.I)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const)).integrableOn_Icc
  let δ : ℝ := 2 / Real.sqrt r
  have hδ : 0 < δ := by positivity
  have hδ_val : 2 * δ + 8 / (r * δ) = 8 / Real.sqrt r := by
    dsimp only [δ]
    have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [(Real.sqrt_pos.mpr hr).ne']
    nlinarith [hs]
  suffices hpos_case : ∀ {G G' G'' : ℝ → ℝ},
      (∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t) →
      (∀ t ∈ Set.Icc a b, HasDerivAt G' (G'' t) t) →
      ContinuousOn G'' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, r ≤ G'' t) →
      ‖∫ t in a..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt r by
    rcases hsign with hp | hn
    · exact hpos_case hF hF' hF''_cont hp
    · let GF : ℝ → ℝ := fun t => -F t
      let GF' : ℝ → ℝ := fun t => -F' t
      let GF'' : ℝ → ℝ := fun t => -F'' t
      have hconj :
          ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ =
            ‖∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I)‖ := by
        have h1 : ∫ t in a..b, Complex.exp ((GF t : ℂ) * Complex.I) =
            starRingEnd ℂ (∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)) := by
          rw [← intervalIntegral.intervalIntegral_conj]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Complex.exp_conj]
          simp [GF, Complex.conj_ofReal]
        rw [h1, Complex.norm_conj]
      rw [hconj]
      have hGF : ∀ t ∈ Set.Icc a b, HasDerivAt GF (GF' t) t := fun t ht => (hF t ht).neg
      have hGF' : ∀ t ∈ Set.Icc a b, HasDerivAt GF' (GF'' t) t := fun t ht => (hF' t ht).neg
      exact hpos_case hGF hGF' hF''_cont.neg (fun t ht => by dsimp only [GF'']; linarith [hn t ht])
  intro G G' G'' hG hG' hG''_cont hG''_lb
  have hG'_cont : ContinuousOn G' (Set.Icc a b) := fun t ht =>
    (hG' t ht).continuousAt.continuousWithinAt
  have hG'_mvt : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → r * (y - x) ≤ G' y - G' x := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hcont : ContinuousOn G' (Set.Icc x y) := hG'_cont.mono (Set.Icc_subset_Icc hx hy)
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope G' G'' hlt hcont
      (fun t ht => hG' t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩)
    have hlb : r ≤ (G' y - G' x) / (y - x) := hEq ▸ hG''_lb ξ ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hlb
  have hG_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun t => Complex.exp ((G t : ℂ) * Complex.I)) volume u v := by
    intro u v hu huv hv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    have hGc : ContinuousOn G (Set.Icc u v) := fun t ht =>
      (hG t ⟨hu.trans ht.1, ht.2.trans hv⟩).continuousAt.continuousWithinAt
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hGc).mul continuousOn_const)).integrableOn_Icc
  have htriv_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ v - u := by
    intro u v hu huv hv
    calc ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖
        ≤ ∫ t in u..v, ‖Complex.exp ((G t : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ _t in u..v, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show (G t : ℂ) * Complex.I = ((G t : ℝ) : ℂ) * Complex.I from rfl,
            Complex.norm_exp_ofReal_mul_I]
      _ = v - u := by simp
  have houter_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Set.Icc u v, r * δ ≤ |G' t|) →
      ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
    intro u v hu huv hv hbd'
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
    exact vanDerCorput_integral_first_deriv huv (mul_pos hr hδ) (fun t ht => hG t (hsub ht))
      (fun t ht => hG' t (hsub ht)) (hG''_cont.mono hsub)
      (Or.inl fun t ht => hr.le.trans (hG''_lb t (hsub ht))) hbd'
  by_cases hpos_a : 0 ≤ G' a
  · let u := min b (a + δ)
    have hau : a ≤ u := le_min hab (by linarith)
    have hub : u ≤ b := min_le_left _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau hub)
      (hG_int hau hub le_rfl)
    rw [← hsplit]
    have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ δ :=
      (htriv_int le_rfl hau hub).trans (by linarith [min_le_right b (a + δ)])
    have h2 : ‖∫ t in u..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
      rcases eq_or_lt_of_le hub with heq | hlt
      · simp [heq]; positivity
      · have hua : u = a + δ := by
          have : a + δ ≤ b := by
            by_contra hcon
            have : u = b := min_eq_left (not_le.mp hcon).le
            linarith
          exact min_eq_right this
        refine houter_int hau hub le_rfl fun t ht => ?_
        have hlb : r * δ ≤ G' t := by
          have hmvt := hG'_mvt le_rfl (by linarith [ht.1, hua]) ht.2
          nlinarith [ht.1, hua]
        exact hlb.trans (le_abs_self _)
    calc ‖(∫ t in a..u, _) + (∫ t in u..b, _)‖ ≤ ‖∫ t in a..u, _‖ + ‖∫ t in u..b, _‖ :=
          norm_add_le _ _
      _ ≤ δ + 4 / (r * δ) := add_le_add h1 h2
      _ ≤ 2 * δ + 8 / (r * δ) := by
          have h8 : 8 / (r * δ) = 2 * (4 / (r * δ)) := by ring
          nlinarith [hδ, show (0 : ℝ) ≤ 4 / (r * δ) by positivity]
      _ = 8 / Real.sqrt r := hδ_val
  · by_cases hneg_b : G' b ≤ 0
    · let u := max a (b - δ)
      have hau : a ≤ u := le_max_left _ _
      have hub : u ≤ b := max_le hab (by linarith)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau hub)
        (hG_int hau hub le_rfl)
      rw [← hsplit]
      have h2 : ‖∫ t in u..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ δ :=
        (htriv_int hau hub le_rfl).trans (by linarith [le_max_right a (b - δ)])
      have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hau with heq | hlt
        · simp [← heq]; positivity
        · have hub' : u = b - δ := by
            have : a ≤ b - δ := by
              by_contra hcon
              have : u = a := max_eq_left (not_le.mp hcon).le
              linarith
            exact max_eq_right this
          refine houter_int le_rfl hau hub fun t ht => ?_
          have hub_t : G' t ≤ -(r * δ) := by
            have hmvt := hG'_mvt ht.1 (by linarith [ht.2, hub']) le_rfl
            nlinarith [ht.2, hub']
          exact (by linarith : r * δ ≤ -G' t).trans (neg_le_abs _)
      calc ‖(∫ t in a..u, _) + (∫ t in u..b, _)‖ ≤ ‖∫ t in a..u, _‖ + ‖∫ t in u..b, _‖ :=
            norm_add_le _ _
        _ ≤ 4 / (r * δ) + δ := add_le_add h1 h2
        _ ≤ 2 * δ + 8 / (r * δ) := by
          have h8 : 8 / (r * δ) = 2 * (4 / (r * δ)) := by ring
          nlinarith [hδ, show (0 : ℝ) ≤ 4 / (r * δ) by positivity]
        _ = 8 / Real.sqrt r := hδ_val
    · have ha_neg : G' a < 0 := not_le.mp hpos_a
      have hb_pos : 0 < G' b := not_le.mp hneg_b
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hG'_cont ⟨ha_neg.le, hb_pos.le⟩
      let u := max a (c - δ)
      let v := min b (c + δ)
      have hau : a ≤ u := le_max_left _ _
      have huc : u ≤ c := max_le hc.1 (by linarith)
      have hcv : c ≤ v := le_min hc.2 (by linarith)
      have hvb : v ≤ b := min_le_left _ _
      have huv : u ≤ v := huc.trans hcv
      have hsplit_all :
          ∫ t in a..b, Complex.exp ((G t : ℂ) * Complex.I) =
            (∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)) +
              (∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)) +
              (∫ t in v..b, Complex.exp ((G t : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl (hau.trans huv) hvb)
          (hG_int (hau.trans huv) hvb le_rfl)]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals (hG_int le_rfl hau (huv.trans hvb))
          (hG_int hau huv hvb)).symm
      rw [hsplit_all]
      have h1 : ‖∫ t in a..u, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hau with heq | _
        · simp [← heq]; positivity
        · have hu_eq : u = c - δ := max_eq_right (by
            by_contra hcon
            have : u = a := max_eq_left (not_le.mp hcon).le
            linarith)
          refine houter_int le_rfl hau (huc.trans hc.2) fun t ht => ?_
          have hmvt := hG'_mvt ht.1 (ht.2.trans huc) hc.2
          have hle_neg : G' t ≤ -(r * δ) := by nlinarith [ht.2, hu_eq, hc0, hr]
          exact (by linarith : r * δ ≤ -G' t).trans (neg_le_abs _)
      have h2 : ‖∫ t in u..v, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 2 * δ :=
        (htriv_int hau huv hvb).trans (by linarith [le_max_right a (c - δ), min_le_right b (c + δ)])
      have h3 : ‖∫ t in v..b, Complex.exp ((G t : ℂ) * Complex.I)‖ ≤ 4 / (r * δ) := by
        rcases eq_or_lt_of_le hvb with heq | _
        · simp [heq]; positivity
        · have hv_eq : v = c + δ := min_eq_right (by
            by_contra hcon
            have : v = b := min_eq_left (not_le.mp hcon).le
            linarith)
          refine houter_int (hc.1.trans hcv) hvb le_rfl fun t ht => ?_
          have hmvt := hG'_mvt hc.1 (hcv.trans ht.1) ht.2
          have hge_pos : r * δ ≤ G' t := by nlinarith [ht.1, hv_eq, hc0, hr]
          exact hge_pos.trans (le_abs_self _)
      calc ‖(∫ t in a..u, _) + (∫ t in u..v, _) + (∫ t in v..b, _)‖
          ≤ ‖(∫ t in a..u, _) + (∫ t in u..v, _)‖ + ‖∫ t in v..b, _‖ := norm_add_le _ _
        _ ≤ (‖∫ t in a..u, _‖ + ‖∫ t in u..v, _‖) + ‖∫ t in v..b, _‖ :=
            by exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 4 / (r * δ) + 2 * δ + 4 / (r * δ) := by linarith
        _ = 2 * δ + 8 / (r * δ) := by ring
        _ = 8 / Real.sqrt r := hδ_val


end MellinBounds

end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace MellinBounds

def wt (f : ℝ → ℝ) (H v : ℝ) := ∫ u in Icc (0 : ℝ) 1, if v ≤ 1-u/H then f u else 0

theorem wt_ind (f : ℝ → ℝ) {H : ℝ} (hH : 0 < H) (v : ℝ) :
    wt f H v = ∫ u in Icc (0 : ℝ) 1, (Iic (H*(1-v))).indicator f u := by
  unfold wt
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  simp only [indicator_apply, mem_Iic]
  congr 1
  exact propext (by constructor <;> intro h
                    · have := (div_le_iff₀ hH).mp (show u/H ≤ 1-v by linarith)
                      linarith
                    · have := (div_le_iff₀ hH).mpr (show u ≤ (1-v)*H by linarith)
                      linarith)

theorem wt_props {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ u, 0 ≤ f u)
    (hn : (∫ u in Icc (0 : ℝ) 1, f u) = 1) {H : ℝ} (hH : 0 < H) :
    (∀ v, 0 ≤ wt f H v) ∧ (∀ v, wt f H v ≤ 1) ∧ Antitone (wt f H) := by
  have hi (v : ℝ) : Integrable (fun u => (Iic (H*(1-v))).indicator f u)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    hf.continuousOn.integrableOn_Icc.indicator measurableSet_Iic
  refine ⟨fun v => integral_nonneg (fun u => by split <;> simp [hp]), ?_, ?_⟩
  · intro v
    rw [wt_ind _ hH]
    apply le_trans _ hn.le
    exact integral_mono (hi v) hf.continuousOn.integrableOn_Icc fun u => by
      simp only [indicator_apply]; split <;> simp [hp]
  · intro a b hab
    rw [wt_ind _ hH, wt_ind _ hH]
    apply integral_mono (hi b) (hi a)
    intro u
    simp only [indicator_apply, mem_Iic]
    split_ifs <;> first | rfl | exact hp _ | nlinarith

def ph (ω t v : ℝ) := Complex.exp (((ω*v+t*Real.log v : ℝ) : ℂ)*Complex.I)
def kern (w : ℝ → ℝ) (σ ω t v : ℝ) : ℂ := (w v * v^(σ-1)) • ph ω t v

theorem norm_ph (ω t v : ℝ) : ‖ph ω t v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_kern {w : ℝ → ℝ} (hn : ∀ v, 0 ≤ w v) (hb : ∀ v, w v ≤ 1)
    (σ ω t : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖kern w σ ω t v‖ ≤ v^(σ-1) := by
  rw [kern, norm_smul, norm_ph, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _) (Real.rpow_nonneg hv _))]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hv _) (hb v)

theorem crude {w : ℝ → ℝ} (hn : ∀ v, 0 ≤ w v) (hb : ∀ v, w v ≤ 1)
    {σ : ℝ} (hs : 1/2 ≤ σ) (ω t : ℝ) {b : ℝ} (hb' : 0 ≤ b) :
    ‖∫ v in (0 : ℝ)..b, kern w σ ω t v‖ ≤ 2*b^σ := by
  have hs' : 0 < σ := by linarith
  calc
    _ ≤ ∫ v in (0 : ℝ)..b, v^(σ-1) :=
      intervalIntegral.norm_integral_le_of_norm_le hb' (Eventually.of_forall fun v hv =>
        norm_kern hn hb _ _ _ hv.1.le) (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    _ = b^σ / σ := by rw [integral_rpow (Or.inl (by linarith : -1 < σ-1))]; simp [hs'.ne']
    _ ≤ _ := by rw [div_le_iff₀ hs']; nlinarith [mul_nonneg (Real.rpow_nonneg hb' σ) (show 0 ≤ 2*σ-1 by linarith)]

theorem kern_int {w : ℝ → ℝ} (hm : Antitone w) (hn : ∀ v, 0 ≤ w v) (hb : ∀ v, w v ≤ 1)
    {σ : ℝ} (hs : 1/2 ≤ σ) (ω t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (kern w σ ω t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Integrable.mono' ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (show -1 < σ-1 by linarith)).1)
  · unfold kern ph
    apply Measurable.aestronglyMeasurable
    exact (hm.measurable.mul (by fun_prop)).smul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using
      norm_kern hn hb _ _ _ (ha.trans hv.1.le)

theorem shellSum {w : ℝ → ℝ} (hm : Antitone w) (hn : ∀ v, 0 ≤ w v) (hb : ∀ v, w v ≤ 1)
    {σ ω t D : ℝ} (hs : 1/2 ≤ σ) (hs' : σ ≤ 3/4) (hD : 0 ≤ D)
    (hp : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ c ∈ Icc (b/4) b,
      ‖∫ v in b/4..c, ph ω t v‖ ≤ D*b) :
    ‖∫ v in (0 : ℝ)..1, kern w σ ω t v‖ ≤ 8*D := by
  have hq : (1/4 : ℝ)^σ ≤ 1/2 := by
    calc
      _ ≤ (1/4 : ℝ)^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
      _ = _ := by rw [← Real.sqrt_eq_rpow]; norm_num
  have hshell (b : ℝ) (h0 : 0 < b) (h1 : b ≤ 1) :
      ‖∫ v in b/4..b, kern w σ ω t v‖ ≤ 4*D*b^σ := by
    have ha : 0 < b/4 := by positivity
    have hab : b/4 ≤ b := by linarith
    have he : AntitoneOn (fun v => w v*v^(σ-1)) (Icc (b/4) b) := by
      intro v hv u hu hvu
      exact mul_le_mul (hm hvu) (Real.rpow_le_rpow_of_nonpos (ha.trans_le hv.1) hvu (by linarith))
        (Real.rpow_nonneg (ha.le.trans hu.1) _) (hn _)
    have hi : IntervalIntegrable (ph ω t) volume (b/4) b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      unfold ph
      have hl : ContinuousOn Real.log (Icc (b/4) b) := Real.continuousOn_log.mono fun v hv => (ha.trans_le hv.1).ne'
      fun_prop
    obtain ⟨c,hc,h⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
      (f := fun v => w v*v^(σ-1)) hab (mul_nonneg (hn b) (Real.rpow_nonneg h0.le _)) he hi
    have ha' : (b/4)^σ ≤ b^σ := Real.rpow_le_rpow ha.le hab (by linarith)
    calc
      _ ≤ w (b/4) * (b/4)^(σ-1) * ‖∫ v in b/4..c, ph ω t v‖ := h
      _ ≤ (1 * (b/4)^(σ-1)) * (D*b) := by
        gcongr
        · exact hb _
        · exact hp b h0 h1 c hc
      _ = 4*D*(b/4)^σ := by rw [Real.rpow_sub_one ha.ne']; field_simp
      _ ≤ _ := by gcongr
  have bound (n : ℕ) (b : ℝ) (h0 : 0 < b) (h1 : b ≤ 1) :
      ‖∫ v in (0 : ℝ)..b, kern w σ ω t v‖ ≤ (2*(1/2 : ℝ)^n + 8*D)*b^σ := by
    induction n generalizing b with
    | zero =>
      apply (crude hn hb hs ω t h0.le).trans
      gcongr
      simp; linarith
    | succ n ih =>
      have ha : 0 < b/4 := by positivity
      have hab : b/4 ≤ b := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (kern_int hm hn hb hs ω t le_rfl ha.le)
        (kern_int hm hn hb hs ω t ha.le hab)]
      have hpow : (b/4)^σ ≤ (1/2)*b^σ := by
        rw [show b/4 = (1/4)*b by ring, Real.mul_rpow (by norm_num) h0.le]
        gcongr
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ (2*(1/2 : ℝ)^n + 8*D)*((1/2)*b^σ) + 4*D*b^σ :=
          by exact add_le_add ((ih _ ha (hab.trans h1)).trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (hshell _ h0 h1)
        _ = _ := by rw [pow_succ]; ring
  have hh (n : ℕ) := bound n 1 zero_lt_one le_rfl
  simp only [Real.one_rpow, mul_one] at hh
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).const_mul 2
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim.add_const (8*D)) hh

end MellinBounds

end

noncomputable section
open MeasureTheory Set Filter
namespace MellinBounds

theorem phaseShell {b c ω t : ℝ} (hb : 0 < b) (hc : c ∈ Icc (b/4) b) (ht : 0 < |t|) :
    ‖∫ v in b/4..c, ph ω t v‖ ≤ (8/Real.sqrt |t|)*b ∧
    (b ≤ 1 → 2*|ω| ≤ |t| → ‖∫ v in b/4..c, ph ω t v‖ ≤ (8/|t|)*b) := by
  let F := fun v : ℝ => ω*v+t*Real.log v
  let P := fun v : ℝ => ω+t/v
  let Q := fun v : ℝ => -t/v^2
  have hx {v : ℝ} (hv : v ∈ Icc (b/4) c) : 0 < v := lt_of_lt_of_le (by positivity : 0 < b/4) hv.1
  have dF (v : ℝ) (hv : v ∈ Icc (b/4) c) : HasDerivAt F (P v) v := by
    convert ((hasDerivAt_id v).const_mul ω).add ((Real.hasDerivAt_log (hx hv).ne').const_mul t) using 1 <;>
      simp [F,P,div_eq_mul_inv]; rfl
  have dP (v : ℝ) (hv : v ∈ Icc (b/4) c) : HasDerivAt P (Q v) v := by
    convert (((hasDerivAt_const v t).div (hasDerivAt_id v) (hx hv).ne').const_add ω) using 1 <;>
      simp [P,Q,neg_div]
  have cQ : ContinuousOn Q (Icc (b/4) c) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun v hv => pow_ne_zero 2 (hx hv).ne'
  constructor
  · have hr : 0 < |t|/b^2 := by positivity
    have h := vanDerCorput_integral_second_deriv hc.1 hr dF dP cQ (fun v hv => by
      dsimp [Q]; rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (hx hv))]
      have hpos := hx hv
      have hle := hv.2.trans hc.2
      gcongr)
    change ‖∫ v in b/4..c, ph ω t v‖ ≤ _ at h
    refine h.trans_eq ?_
    rw [Real.sqrt_div ht.le, Real.sqrt_sq hb.le]
    field_simp
  · intro h1 hω
    have hm : 0 < |t|/(2*b) := by positivity
    have h := vanDerCorput_integral_first_deriv hc.1 hm dF dP cQ (by
      rcases le_total t 0 with h|h
      · exact Or.inl fun v _ => div_nonneg (by linarith) (sq_nonneg _)
      · exact Or.inr fun v _ => div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (fun v hv => by
        have vb := hv.2.trans hc.2
        have ha := norm_sub_le (ω+t/v) ω
        simp only [Real.norm_eq_abs] at ha
        rw [add_sub_cancel_left,abs_div,abs_of_pos (hx hv)] at ha
        have hpos := hx hv
        have hbt : |t|/b ≤ |t|/v := by gcongr
        have hωb : |ω| ≤ |t|/(2*b) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg (abs_nonneg ω) (sub_nonneg.mpr h1)]
        dsimp [P]
        linarith [show |t|/b = 2*(|t|/(2*b)) by ring])
    change ‖∫ v in b/4..c, ph ω t v‖ ≤ _ at h
    exact h.trans_eq (by field_simp; norm_num)
end MellinBounds

end

noncomputable section
open MeasureTheory Set Filter Complex
namespace MellinBounds

theorem ibpPower {A A' : ℝ → ℂ} (dA : ∀ v, HasDerivAt A (A' v) v)
    (cA' : Continuous A') (eA : A 1 = 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ v in (0 : ℝ)..1, A v*(v : ℂ)^(s-1)) * s =
      -(∫ v in (0 : ℝ)..1, A' v*(v : ℂ)^s) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := A) (u' := A') (v := fun x : ℝ => (x : ℂ)^s)
    (v' := fun x : ℝ => s*(x : ℂ)^(s-1))
    (fun x _ => (dA x).continuousAt.continuousWithinAt)
    (continuous_ofReal_cpow_const hs).continuousOn (fun x _ => dA x)
    (fun x hx => hasDerivAt_ofReal_cpow_const (by simpa using (show 0 < x by simpa using hx.1).ne') hs0)
    (cA'.intervalIntegrable _ _) ((intervalIntegral.intervalIntegrable_cpow' (r := s-1) (by simpa using hs)).const_mul s)
  rw [eA,zero_mul,ofReal_zero,zero_cpow hs0,mul_zero,sub_zero,zero_sub] at h
  rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.integral_congr fun v _ => by ring).trans h

def smoothW (f : ℝ → ℝ) (H v : ℝ) := ∫ u in (0 : ℝ)..(H*(1-v)), f u

theorem smooth_eq {f : ℝ → ℝ} (hsup : ∀ u : ℝ, u ≤ 0 ∨ 1 ≤ u → f u = 0)
    {H v : ℝ} (hH : 0 < H) (hv : v ≤ 1) : wt f H v = smoothW f H v := by
  let y := H*(1-v)
  have hy : 0 ≤ y := mul_nonneg hH.le (sub_nonneg.mpr hv)
  rw [wt_ind _ hH]
  unfold smoothW
  rw [intervalIntegral.integral_of_le hy, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ u, (Iic y).indicator f u := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      simp only [indicator_apply]
      split
      · apply hsup; by_contra! h; exact hu ⟨h.1.le,h.2.le⟩
      · rfl
    _ = ∫ u in Icc (0 : ℝ) y, (Iic y).indicator f u := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      by_cases hum : u ∈ Iic y
      · rw [indicator_of_mem hum]
        exact hsup u (Or.inl (le_of_not_ge fun hh => hu ⟨hh,hum⟩))
      · exact indicator_of_notMem hum _
    _ = _ := setIntegral_congr_fun measurableSet_Icc fun u hu => indicator_of_mem hu.2 _

theorem highBound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hsup : ∀ u : ℝ, u ≤ 0 ∨ 1 ≤ u → f u = 0)
    {M : ℝ} (hM : 1 ≤ M) (hMf : ∀ u, ‖f u‖ ≤ M) (hMd : ∀ u, ‖deriv f u‖ ≤ M)
    {H : ℝ} (hH : 0 < H) (hw : ∀ v, |wt f H v| ≤ 1) {σ : ℝ} (hs : 0 < σ) (ω t : ℝ) :
    ‖∫ v in (0 : ℝ)..1, kern (wt f H) σ ω t v‖ * |t|^2 ≤ M*(H+|ω|)^2 := by
  let y := fun v : ℝ => H*(1-v)
  let W := smoothW f H
  let W' := fun v => -H*f (y v)
  let W'' := fun v => H^2*deriv f (y v)
  let E := fun v : ℝ => Complex.exp ((ω*v : ℝ)*I)
  let L : ℂ := (ω : ℂ)*I
  let A := fun v => (W v : ℂ)*E v
  let A' := fun v => (W' v : ℂ)*E v+(W v : ℂ)*(L*E v)
  let A'' := fun v => (W'' v : ℂ)*E v+(W' v : ℂ)*(L*E v)+
    ((W' v : ℂ)*(L*E v)+(W v : ℂ)*(L*(L*E v)))
  have dy (v : ℝ) : HasDerivAt y (-H) v := by
    simpa [y] using (((hasDerivAt_id v).const_sub 1).const_mul H)
  have dw (v : ℝ) : HasDerivAt W (W' v) v := by
    have h := (intervalIntegral.integral_hasDerivAt_right (a := 0)
      (hf.continuous.intervalIntegrable _ _) hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hf.continuous.continuousAt (x := y v))).comp v (dy v)
    change HasDerivAt (fun x => ∫ u in (0 : ℝ)..(H*(1-x)), f u) _ v
    simpa [W',y,Function.comp_def,mul_comm] using h
  have dw' (v : ℝ) : HasDerivAt W' (W'' v) v := by
    convert ((((hf.differentiable (by decide)) (y v)).hasDerivAt.comp v (dy v)).const_mul (-H)) using 1 <;>
      simp [W',W'']; ring
  have dE (v : ℝ) : HasDerivAt E (L*E v) v := by
    have h := (((hasDerivAt_id v).const_mul ω).ofReal_comp.mul_const I).cexp
    convert h using 1 <;> simp [E,L,mul_comm]
  have dA (v : ℝ) : HasDerivAt A (A' v) v := (dw v).ofReal_comp.mul (dE v)
  have dA' (v : ℝ) : HasDerivAt A' (A'' v) v :=
    ((dw' v).ofReal_comp.mul (dE v)).add ((dw v).ofReal_comp.mul ((dE v).const_mul L))
  have cA' : Continuous A' := continuous_iff_continuousAt.mpr fun v => (dA' v).continuousAt
  have cA'' : Continuous A'' := by
    have cw : Continuous W := continuous_iff_continuousAt.mpr fun v => (dw v).continuousAt
    have cw' : Continuous W' := continuous_iff_continuousAt.mpr fun v => (dw' v).continuousAt
    have ce : Continuous E := continuous_iff_continuousAt.mpr fun v => (dE v).continuousAt
    have cd : Continuous (deriv f) := hf.continuous_deriv (by decide)
    dsimp only [A'',W'',y]
    fun_prop
  have eA : A 1 = 0 := by simp [A,W,smoothW]
  have eA' : A' 1 = 0 := by simp [A',W,W',smoothW,y,hsup 0 (Or.inl le_rfl)]
  let s : ℂ := (σ : ℂ)+(t : ℂ)*I
  have sr : s.re = σ := by simp [s]
  have si : s.im = t := by simp [s]
  have hfirst := ibpPower dA cA' eA (s := s) (sr.symm ▸ hs)
  have hsecond := ibpPower dA' cA'' eA' (s := s+1) (by simp [sr]; linarith)
  simp only [add_sub_cancel_right] at hsecond
  have heq : (∫ v in (0 : ℝ)..1, kern (wt f H) σ ω t v) =
      ∫ v in (0 : ℝ)..1, A v*(v : ℂ)^(s-1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with v hv
    rw [uIoc_of_le zero_le_one] at hv
    have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.1.ne'
    dsimp only [A,W,E]
    rw [kern, Complex.real_smul, Complex.ofReal_mul, ph, ← smooth_eq hsup hH hv.2,
      Complex.cpow_def_of_ne_zero hv0, ← Complex.ofReal_log hv.1.le,
      Real.rpow_def_of_pos hv.1, Complex.ofReal_exp]
    push_cast
    simp only [s]
    rw [add_mul, Complex.exp_add]
    rw [show ((Real.log v : ℝ) : ℂ)*(σ+t*I-1) =
      ((Real.log v : ℝ) : ℂ)*(σ-1)+(t*Real.log v)*I by ring, Complex.exp_add]
    ring
  let J := ∫ v in (0 : ℝ)..1, kern (wt f H) σ ω t v
  have eqJ : J*s*(s+1) = ∫ v in (0 : ℝ)..1, A'' v*(v : ℂ)^(s+1) := by
    dsimp only [J]; rw [heq,hfirst,neg_mul,hsecond,neg_neg]
  have hA (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : ‖A'' v‖ ≤ M*(H+|ω|)^2 := by
    have hW : ‖(W v : ℂ)‖ ≤ 1 := by simpa [W,← smooth_eq hsup hH hv.2, Real.norm_eq_abs] using hw v
    have hW' : ‖(W' v : ℂ)‖ ≤ H*M := by
      simpa [W',norm_mul,Real.norm_eq_abs,abs_of_pos hH] using
        mul_le_mul_of_nonneg_left (hMf (y v)) hH.le
    have hW'' : ‖(W'' v : ℂ)‖ ≤ H^2*M := by
      simpa [W'',norm_mul,Real.norm_eq_abs,abs_of_pos hH] using
        mul_le_mul_of_nonneg_left (hMd (y v)) (sq_nonneg H)
    have he : ‖E v‖ = 1 := norm_exp_ofReal_mul_I _
    have hl : ‖L‖ = |ω| := by simp [L,Real.norm_eq_abs]
    have ha := (norm_add_le _ _ : ‖A'' v‖ ≤ _)
    refine ha.trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_mul,he,hl,mul_one]
    calc
      _ ≤ (H^2*M+(H*M)*|ω|)+((H*M)*|ω|+M*(|ω| * |ω|)) := by gcongr; exact hW.trans hM
      _ = _ := by ring
  have hj : ‖∫ v in (0 : ℝ)..1, A'' v*(v : ℂ)^(s+1)‖ ≤ M*(H+|ω|)^2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M*(H+|ω|)^2)
      (f := fun v => A'' v*(v : ℂ)^(s+1)) (fun v hv => by
        rw [uIoc_of_le zero_le_one] at hv
        rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hv.1]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hv.1.le hv.2 (by simp [sr]; linarith))).trans (hA v hv))
    simpa using h
  rw [← eqJ,norm_mul,norm_mul] at hj
  have h1 : |t| ≤ ‖s‖ := si ▸ abs_im_le_norm s
  have h2 : |t| ≤ ‖s+1‖ := by simpa [si] using abs_im_le_norm (s+1)
  calc
    _ = ‖J‖ * |t| * |t| := by ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (abs_nonneg _) (by positivity)).trans hj
end MellinBounds

end

noncomputable section
open Finset Set
namespace MellinBounds

def band (K : ℝ → ℂ) (k : ℕ) : Set ℝ := {y | ∃ t : ℝ, (2 : ℝ)^k ≤ |t| ∧
    |t| ≤ (2 : ℝ)^(k+1) ∧ y = ‖K t‖}

theorem band_ne (K : ℝ → ℂ) (k : ℕ) : (band K k).Nonempty := by
  refine ⟨_, (2 : ℝ)^k, ?_, ?_, rfl⟩ <;> rw [abs_of_pos (by positivity)]
  rw [pow_succ]; linarith [pow_pos (by norm_num : 0 < (2 : ℝ)) k]

theorem dyadic {K : ℝ → ℂ} {M H x ω : ℝ} (hM : 1 ≤ M) (hH : 0 ≤ H) (hh : H ≤ 6*x)
    (hx : Real.exp 2 ≤ x)
    (ha : ∀ t, 0 < |t| → ‖K t‖ ≤ 8*(8/Real.sqrt |t|))
    (hb : ∀ t, 0 < |t| → 2*|ω| ≤ |t| → ‖K t‖ ≤ 8*(8/|t|))
    (hc : ∀ t, ‖K t‖*|t|^2 ≤ M*(H+|ω|)^2) (N : ℕ) :
    ∑ k ∈ range N, (2 : ℝ)^k * sSup (band K k) ≤
      (2000+2*M)*(Real.sqrt (1+|ω|)+Real.log x) := by
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : 0 ≤ (2 : ℝ))).trans hx
  have hlog : 2 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 2) hx
  have hS : 1 ≤ 1+|ω| := by linarith [abs_nonneg ω]
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hS (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p,hp,hp'⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  let n := 2*(m+p+5)
  let U := Real.sqrt (1+|ω|)
  have hU : 1 ≤ U := by simp [U]
  have lp := Real.log_le_log (by positivity : 0 < (2 : ℝ)^p) hp
  have lm := Real.log_le_log (by positivity : 0 < (2 : ℝ)^m) hm
  rw [Real.log_pow] at lp lm
  have lU := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1+|ω|))
  rw [Real.log_sqrt (by positivity)] at lU
  have l2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have pm : (m : ℝ) ≤ 4*U := by dsimp [U]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr l2)]
  have pp : (p : ℝ) ≤ 2*Real.log x := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr l2)]
  have hn : (n : ℝ) ≤ 8*U+4*Real.log x+10 := by dsimp [n]; push_cast; linarith
  have hω : 2*|ω| ≤ (2 : ℝ)^(m+2) := by
    rw [show m+2 = (m+1)+1 by omega, pow_succ]; linarith
  have hlarge : (H+|ω|)^2 ≤ (2 : ℝ)^n := by
    have h1 : (2 : ℝ)^(p+4) ≤ 2^(m+p+4) := by apply pow_le_pow_right₀ (by norm_num); omega
    have h2 : (2 : ℝ)^(m+1) ≤ 2^(m+p+4) := by apply pow_le_pow_right₀ (by norm_num); omega
    have h3 : H ≤ (2 : ℝ)^(p+4) := by rw [pow_succ] at hp'; rw [pow_add]; norm_num; linarith
    have h4 : H+|ω| ≤ (2 : ℝ)^(m+p+5) := by
      rw [show m+p+5 = (m+p+4)+1 by omega,pow_succ]; linarith
    rw [show n = (m+p+5)*2 by dsimp [n]; omega,pow_mul]
    gcongr
  let B := fun k : ℕ => (2 : ℝ)^k * sSup (band K k)
  have supbd (k : ℕ) {D : ℝ} (hd : ∀ t : ℝ, (2 : ℝ)^k ≤ |t| → ‖K t‖ ≤ D) :
      sSup (band K k) ≤ D := by
    apply csSup_le (band_ne _ _)
    rintro y ⟨t,ht,_,rfl⟩
    exact hd t ht
  have sqrtpow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = (Real.sqrt 2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  have early (k : ℕ) : B k ≤ 64*(Real.sqrt 2)^k := by
    have he := supbd k (D := 64/Real.sqrt ((2 : ℝ)^k)) (fun t ht => by
      have h0 : 0 < |t| := lt_of_lt_of_le (by positivity) ht
      calc
        _ ≤ _ := ha t h0
        _ = 64/Real.sqrt |t| := by ring
        _ ≤ _ := by gcongr)
    have hq : 0 < Real.sqrt ((2 : ℝ)^k) := by positivity
    calc
      B k ≤ 2^k*(64/Real.sqrt ((2 : ℝ)^k)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 64*Real.sqrt ((2 : ℝ)^k) := by field_simp; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)^k)]
      _ = _ := by rw [sqrtpow]
  have mid (k : ℕ) (hk : m+2 ≤ k) : B k ≤ 64 := by
    have he := supbd k (D := 64/(2 : ℝ)^k) (fun t ht => by
      have h0 : 0 < |t| := lt_of_lt_of_le (by positivity) ht
      have hωt := hω.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans ht)
      calc
        _ ≤ _ := hb t h0 hωt
        _ = 64/|t| := by ring
        _ ≤ _ := by gcongr)
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)
  have late (j : ℕ) : B (m+2+n+j) ≤ M*(1/2 : ℝ)^j := by
    let k := m+2+n+j
    have hk : 0 < (2 : ℝ)^k := by positivity
    have he := supbd k (D := M*(2 : ℝ)^n/((2 : ℝ)^k)^2) (fun t ht => by
      rw [le_div_iff₀ (sq_pos_of_pos hk)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le ht 2) (norm_nonneg _)).trans
        ((hc t).trans (mul_le_mul_of_nonneg_left hlarge (by linarith))))
    have hl : (2 : ℝ)^n*2^j ≤ 2^k := by
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); dsimp [k]; omega
    calc
      _ ≤ 2^k*(M*2^n/(2^k)^2) := mul_le_mul_of_nonneg_left he hk.le
      _ = M*(2^n/2^k) := by field_simp
      _ ≤ M*(1/2 : ℝ)^j := by
        gcongr
        rw [one_div,inv_pow,← one_div,div_le_div_iff₀ hk (by positivity)]
        linarith
  have h0 (k : ℕ) : 0 ≤ B k := by
    have hbd : BddAbove (band K k) := by
      refine ⟨8*(8/Real.sqrt ((2 : ℝ)^k)), ?_⟩
      rintro y ⟨t,ht,_,rfl⟩
      exact (ha t (lt_of_lt_of_le (by positivity) ht)).trans (by gcongr)
    obtain ⟨y,hy⟩ := band_ne K k
    obtain ⟨t,_,_,hyt⟩ := hy
    exact mul_nonneg (by positivity) ((hyt ▸ norm_nonneg _).trans (le_csSup hbd (a := y) (by exact ⟨t,by assumption,by assumption,hyt⟩)))
  have lsum : ∑ k ∈ range (m+2), B k ≤ 384*U := by
    have hr : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
    have hr2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hr3 : 1/3 ≤ Real.sqrt 2-1 := by nlinarith [Real.sqrt_nonneg 2]
    have hpow : (Real.sqrt 2)^m ≤ U := by simpa [U,sqrtpow] using Real.sqrt_le_sqrt hm
    calc
      _ ≤ ∑ k ∈ range (m+2), 64*(Real.sqrt 2)^k := sum_le_sum fun k _ => early k
      _ = 64*(((Real.sqrt 2)^(m+2)-1)/(Real.sqrt 2-1)) := by rw [← mul_sum, geom_sum_eq hr.ne']
      _ ≤ _ := by
        rw [mul_div_assoc',div_le_iff₀ (by linarith : 0 < Real.sqrt 2-1),pow_add,hr2]
        nlinarith [mul_nonneg (show 0 ≤ U by linarith) (sub_nonneg.mpr hr3)]
  have msum : ∑ k ∈ range n, B (m+2+k) ≤ n*64 := by
    simpa using (sum_le_sum (s := range n) (g := fun _ => (64 : ℝ)) fun k _ => mid (m+2+k) (by omega))
  have tsum : ∑ j ∈ range N, B (m+2+n+j) ≤ 2*M := by
    calc
      _ ≤ ∑ j ∈ range N, M*(1/2 : ℝ)^j := sum_le_sum fun j _ => late j
      _ = M*(((1/2 : ℝ)^N-1)/(1/2-1)) := by rw [← mul_sum,geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
      _ ≤ _ := by
        rw [mul_comm 2 M]; gcongr
        apply (div_le_iff_of_neg (by norm_num : (1/2 : ℝ)-1 < 0)).2
        linarith [pow_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)) N]
  calc
    _ ≤ ∑ k ∈ range (m+2+n+N), B k := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => h0 k
    _ ≤ 384*U+n*64+2*M := by rw [sum_range_add,sum_range_add]; linarith
    _ ≤ _ := by change _ ≤ (2000+2*M)*(U+Real.log x); nlinarith [mul_nonneg (by linarith : 0 ≤ M) (show 0 ≤ U+Real.log x-1 by linarith)]

end MellinBounds

end

open MeasureTheory Set MellinBounds

theorem Conjectures.NegMoments.OscillatoryMellinKernelDecay :
open MeasureTheory in ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → (∀ u : ℝ, 0 ≤ f u) → (∀ u : ℝ, u ≤ 0 ∨ 1 ≤ u → f u = 0) → (∫ u in Set.Icc (0 : ℝ) 1, f u) = 1 → ∃ C : ℝ, 0 < C ∧ ∀ x ω σ : ℝ, Real.exp 2 ≤ x → 1 / 2 ≤ σ → σ ≤ 3 / 4 → let z : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2; let Hstar : ℝ := 4 * z; let w (v : ℝ) : ℝ := ∫ u in Set.Icc (0 : ℝ) 1, if v ≤ 1 - u / Hstar then f u else 0; let K (t : ℝ) : ℂ := ∫ v in Set.Icc (0 : ℝ) 1, ((w v * v ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω * v + t * Real.log v : ℝ) : ℂ)); (∀ t : ℝ, |t| ≤ 1 → ‖K t‖ ≤ C) ∧ (∀ N : ℕ, ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * sSup {y : ℝ | ∃ t : ℝ, (2 : ℝ) ^ k ≤ |t| ∧ |t| ≤ (2 : ℝ) ^ (k + 1) ∧ y = ‖K t‖} ≤ C * (Real.sqrt (1 + |ω|) + Real.log x)) := by
  intro f hf hpos hsup hnorm
  have hcompact : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun u hu => hsup u (by by_contra! h; exact hu ⟨h.1.le,h.2.le⟩))
  obtain ⟨M₁,hM₁⟩ := hcompact.exists_bound_of_continuous hf.continuous
  obtain ⟨M₂,hM₂⟩ := hcompact.deriv.exists_bound_of_continuous (hf.continuous_deriv (by decide))
  let M := max 1 (max M₁ M₂)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨2000+2*M, by linarith, ?_⟩
  intro x ω σ hx hs hs'
  dsimp only
  let H : ℝ := 4*((⌊x⌋₊ : ℝ)+1/2)
  have hH : 0 < H := by dsimp [H]; positivity
  have hx1 := (Real.one_le_exp (by norm_num : 0 ≤ (2 : ℝ))).trans hx
  have hHx : H ≤ 6*x := by dsimp [H]; linarith [Nat.floor_le (by linarith : 0 ≤ x)]
  let w := wt f H
  obtain ⟨hn,hb,hm⟩ := wt_props hf.continuous hpos hnorm hH
  let K := fun t : ℝ => ∫ v in (0 : ℝ)..1, kern w σ ω t v
  have heq (t : ℝ) : (∫ v in Icc (0 : ℝ) 1, ((w v*v^(σ-1) : ℝ) : ℂ) *
      Complex.exp (Complex.I*((ω*v+t*Real.log v : ℝ) : ℂ))) = K t := by
    dsimp only [K]
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v _
    simp only [kern,ph,Complex.real_smul,mul_comm Complex.I]
  let T := fun t : ℝ => ∫ v in Icc (0 : ℝ) 1, ((w v*v^(σ-1) : ℝ) : ℂ) *
    Complex.exp (Complex.I*((ω*v+t*Real.log v : ℝ) : ℂ))
  change (∀ t : ℝ, |t| ≤ 1 → ‖T t‖ ≤ _) ∧ (∀ N : ℕ, ∑ k ∈ Finset.range N,
    (2 : ℝ)^k*sSup (band T k) ≤ _)
  rw [show T = K from funext heq]
  constructor
  · intro t _
    have h := crude hn hb hs ω t (b := 1) zero_le_one
    change ‖K t‖ ≤ _ at h
    simp only [Real.one_rpow, mul_one] at h
    linarith
  · intro N
    apply dyadic (K := K) (ω := ω) hM hH.le hHx hx
    · intro t ht
      exact shellSum (ω := ω) hm hn hb hs hs' (by positivity) fun b h0 _ c hc => (phaseShell h0 hc ht).1
    · intro t ht hω
      exact shellSum (ω := ω) hm hn hb hs hs' (by positivity) fun b h0 h1 c hc => (phaseShell h0 hc ht).2 h1 hω
    · intro t
      exact highBound hf hsup hM (fun u => (hM₁ u).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (fun u => (hM₂ u).trans ((le_max_right _ _).trans (le_max_right _ _))) hH
        (fun v => by simpa [abs_of_nonneg (hn v)] using hb v) (by linarith) ω t
