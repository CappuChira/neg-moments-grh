import MertensRH.Scales
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Concavity, the exact floor loss, and high-tail margin. -/
namespace MertensRH

noncomputable def kappa (r : ℝ) : ℝ := min (r / 2) (1 / 3)

lemma kappa_pos {r : ℝ} (hr : 0 < r) : 0 < kappa r := by
  exact lt_min (by linarith only [hr]) (by norm_num)

noncomputable def qBlock (V s : ℝ) (j : ℕ) : ℕ :=
  Nat.floor ((1 - 1 / s) * V / (j + 1 : ℝ))

noncomputable def blockLog (s C : ℝ) (J j : ℕ) : ℝ :=
  s - 6 * Real.log (J - j : ℕ) - Real.log C

theorem concave_log_bound {κ d : ℝ} (hκ : 0 < κ) (hd : 0 < d) :
    6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) - 6 + κ := by
  have ht : 0 < 6 / κ := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hd ht)
  rw [Real.log_div hd.ne' ht.ne'] at h
  have he : 6 * (d / (6 / κ)) = κ * d := by field_simp
  nlinarith only [h, he]

theorem logarithmic_block_bound {r s C C' : ℝ} {J j : ℕ}
    (hr : 0 < r) (hC : 1 ≤ C) (hJ : 0 < J) (hj : j < J)
    (hCp : Real.log C + 6 * Real.log (6 / kappa r) - 6 + kappa r ≤ C')
    (hslope : kappa r ≤ (s - C') / J) :
    0 < (j + 1 : ℝ) * (s - C') / J ∧
    (j + 1 : ℝ) * (s - C') / J ≤ blockLog s C J j ∧ blockLog s C J j ≤ s := by
  have hκ := kappa_pos hr
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hd : 1 ≤ J - j := by omega
  have hdr : (1 : ℝ) ≤ (J - j : ℕ) := by exact_mod_cast hd
  have heq : (j + 1 : ℝ) + ((J - j : ℕ) - 1 : ℝ) = J := by
    rw [Nat.cast_sub hj.le]; ring
  have hlog := concave_log_bound hκ (lt_of_lt_of_le zero_lt_one hdr)
  have hm := mul_le_mul_of_nonneg_left hslope (sub_nonneg.mpr hdr)
  have hid : (j + 1 : ℝ) * (s - C') / J =
      s - C' - ((J - j : ℕ) - 1 : ℝ) * ((s - C') / J) := by
    apply (div_eq_iff hJr.ne').mpr
    field_simp
    linear_combination (s - C') * heq
  have hsc : 0 < s - C' := (div_pos_iff.mp (lt_of_lt_of_le hκ hslope)).resolve_right
    (by intro h; linarith only [h.2, hJr]) |>.1
  refine ⟨by positivity, ?_, ?_⟩
  · unfold blockLog
    rw [hid]
    linarith only [hlog, hm, hCp]
  · have hlogd := Real.log_nonneg hdr
    have hlogC := Real.log_nonneg hC
    unfold blockLog
    linarith only [hlogd, hlogC]

theorem floor_block_inequality {V s C C' : ℝ} {J j : ℕ}
    (hV : 0 ≤ V) (hs : 1 < s) (hJ : 0 < J)
    (hL : 0 ≤ blockLog s C J j)
    (hlower : (j + 1 : ℝ) * (s - C') / J ≤ blockLog s C J j)
    (hupper : blockLog s C J j ≤ s) :
    (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hfactor : 0 ≤ 1 - 1 / s := by
    have := (div_le_one (by linarith only [hs] : 0 < s)).mpr hs.le
    linarith only [this]
  have hf := (Nat.sub_one_lt_floor ((1 - 1 / s) * V / (j + 1 : ℝ))).le
  have ht : 0 ≤ (1 - 1 / s) * V / (j + 1 : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hf hL
  have hn := mul_le_mul_of_nonneg_left hlower ht
  have heq : (1 - 1 / s) * V / (j + 1 : ℝ) *
      ((j + 1 : ℝ) * (s - C') / J) = (1 - 1 / s) * (V / J) * (s - C') := by
    field_simp
  rw [heq] at hn
  change _ ≤ (qBlock V s j : ℝ) * _ at hm
  nlinarith only [hm, hn, hupper]

theorem high_tail_convergence {r V s C C' C1 : ℝ} {J j : ℕ}
    (hV : 0 < V) (hs : 1 < s) (hJ : 0 < J) (hCp : 0 ≤ C')
    (hC1 : C' + 12 ≤ C1) (hgap : C1 ≤ s - r * J)
    (hsmall : s * J / V ≤ 1)
    (hfloor : (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j) :
    8 * (V / J) ≤ (qBlock V s j : ℝ) * blockLog s C J j - r * V := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsp : 0 < s := by linarith only [hs]
  have hratio : s ≤ V / J := by
    have ht := (div_le_iff₀ hV).mp hsmall
    exact (le_div_iff₀ hJr).mpr (by nlinarith only [ht])
  have hid : (1 - 1 / s) * (s - C') = s - C' - 1 + C' / s := by
    field_simp; ring
  have hl : s - C' - 1 ≤ (1 - 1 / s) * (s - C') := by
    rw [hid]; exact le_add_of_nonneg_right (div_nonneg hCp hsp.le)
  have hm := mul_le_mul_of_nonneg_left hl (le_of_lt (div_pos hV hJr))
  have hrV : r * V = (V / J) * (r * J) := by field_simp
  rw [hrV]
  have hmargin : 10 ≤ s - C' - 1 - r * J := by linarith only [hC1, hgap]
  have hm2 := mul_le_mul_of_nonneg_left hmargin (le_of_lt (div_pos hV hJr))
  linear_combination hfloor + hm + hm2 + hratio + (div_nonneg hV.le hJr.le)

theorem z_one_add_log_inv_le_one {z : ℝ} (hz : 0 < z) (_hz1 : z ≤ 1) :
    z * (1 + Real.log (1 / z)) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)
  have hm := mul_le_mul_of_nonneg_left h hz.le
  have he : z * (1 / z) = 1 := by field_simp
  nlinarith only [hm, he]

/-- Explicit sufficient large-parameter conditions; all hold eventually. -/
structure MiddleParameters (r b C1 a : ℝ) : Prop where
  one_le : 1 ≤ a
  log_margin : (r + 1) * Real.log a + C1 ≤ r * a / 2
  scale_margin : (r + 2) * Real.log a ≤ r * a
  constant_margin : r * b + C1 ≤ r * a

theorem middle_parameters_eventually {r : ℝ} (hr : 0 < r) (b C1 : ℝ) :
    ∀ᶠ a : ℝ in Filter.atTop, MiddleParameters r b C1 a := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_linear_log (by linarith only [hr] : 0 < r / 2) (r + 1) C1,
    eventually_linear_log hr (r + 2) 0, eventually_linear_log hr 0 (r * b + C1)]
    with a ha h1 h2 h3
  exact ⟨ha, by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

theorem middle_scale_controls {r a b C1 V s : ℝ} {J : ℕ}
    (hr : 0 < r) (hV : 0 < V) (hs : s = Real.log V)
    (hp : MiddleParameters r b C1 a) (hupper : (J : ℝ) ≤ a - Real.log a + b)
    (hlower : Real.log (E r a) ≤ s) (hmiddle : s - r * J < C1) :
    a ≤ 2 * J ∧ V ≤ Real.exp (C1 + r * b) * U r a ∧
      r * J - s ≤ Real.log (U r a / V) + r * b ∧ s ≤ 2 * r * E r a := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hp.one_le
  have hloga := Real.log_nonneg hp.one_le
  have hslow : r * a - (r + 1) * Real.log a ≤ s := by simpa only [log_E] using hlower
  have hJlow : a ≤ 2 * J := by nlinarith only [hslow, hmiddle, hp.log_margin, hr]
  have hJu := mul_le_mul_of_nonneg_left hupper hr.le
  have hgap : r * J - s ≤ Real.log (U r a / V) + r * b := by
    rw [Real.log_div (U_pos r a).ne' hV.ne', log_U, ← hs]
    linarith only [hJu]
  have hVbound : V ≤ Real.exp (C1 + r * b) * U r a := by
    rw [← Real.exp_log hV, U, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hs]
    linarith only [hJu, hmiddle]
  have haE : a ≤ E r a := by
    calc
      a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ ≤ E r a := Real.exp_le_exp.mpr (by
        linarith only [hp.scale_margin])
  have hlognonneg := mul_nonneg hr.le hloga
  have hsbound : s ≤ 2 * r * a := by
    linarith only [hJu, hmiddle, hp.constant_margin, hlognonneg]
  have hm := mul_le_mul_of_nonneg_left haE (by linarith only [hr] : 0 ≤ 2 * r)
  exact ⟨hJlow, hVbound, hgap, hsbound.trans hm⟩

theorem scale_log_budget {V U0 K D : ℝ} (hV : 0 < V) (hU : 0 < U0)
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hVK : V ≤ K * U0) :
    V * (Real.log (U0 / V) + D) ≤ K * (D + 1) * U0 := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  by_cases hVU : V ≤ U0
  · have hz : 0 < V / U0 := div_pos hV hU
    have hz1 : V / U0 ≤ 1 := (div_le_one hU).mpr hVU
    have hzlog := z_one_add_log_inv_le_one hz hz1
    have he : 1 / (V / U0) = U0 / V := by field_simp
    rw [he] at hzlog
    have hm := (div_le_iff₀ hU).mp (show V * (1 + Real.log (U0 / V)) / U0 ≤ 1 by
      convert hzlog using 1; ring)
    have hVD := mul_le_mul_of_nonneg_right hVU hD
    have hKU : (D + 1) * U0 ≤ K * (D + 1) * U0 := by
      have ht := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (by linarith only [hD] : 0 ≤ D + 1) hU.le)
      nlinarith only [ht]
    nlinarith only [hm, hVD, hKU, hV]
  · have hlog : Real.log (U0 / V) ≤ 0 :=
      Real.log_nonpos (div_nonneg hU.le hV.le) ((div_le_one hV).mpr (le_of_not_ge hVU))
    have hm := mul_nonpos_of_nonneg_of_nonpos hV.le hlog
    have hVD := mul_le_mul_of_nonneg_right hVK hD
    have hKU : 0 ≤ K * U0 := mul_nonneg hK0 hU.le
    nlinarith only [hm, hVD, hKU, hV]

/-- Closed-form deficit constant, independent of a, y, V and j. -/
noncomputable def deficitConstant (r b C' C1 : ℝ) : ℝ :=
  2 * Real.exp (C1 + r * b) * (C' + 1 + r * b + 1) + 2 * r

theorem middle_band_deficit {r a b V s C C' C1 : ℝ} {J j : ℕ}
    (hr : 0 < r) (ha : 0 < a) (hV : 0 < V) (hs : 1 < s) (hJ : 0 < J)
    (hb : 0 ≤ b) (hCp : 0 ≤ C') (hC1 : 0 ≤ C1)
    (hJscale : a ≤ 2 * J) (hVscale : V ≤ Real.exp (C1 + r * b) * U r a)
    (hgap : r * J - s ≤ Real.log (U r a / V) + r * b)
    (hsscale : s ≤ 2 * r * E r a)
    (hfloor : (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j) :
    r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ deficitConstant r b C' C1 * E r a := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsp : 0 < s := by linarith only [hs]
  have hid : (1 - 1 / s) * (s - C') = s - C' - 1 + C' / s := by field_simp; ring
  have hl : s - C' - 1 ≤ (1 - 1 / s) * (s - C') := by
    rw [hid]; exact le_add_of_nonneg_right (div_nonneg hCp hsp.le)
  have hm := mul_le_mul_of_nonneg_left hl (div_nonneg hV.le hJr.le)
  have hf : r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤
      (V / J) * (r * J - s + C' + 1) + s := by
    have he : (V / J) * (r * J) = r * V := by field_simp
    linear_combination hfloor + hm - he
  let Z := Real.log (U r a / V) + (C' + 1 + r * b)
  have hfg : r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ (V / J) * Z + s := by
    have ht := mul_le_mul_of_nonneg_left hgap (div_nonneg hV.le hJr.le)
    dsimp [Z]; nlinarith only [hf, ht]
  have hK : 1 ≤ Real.exp (C1 + r * b) := Real.one_le_exp_iff.mpr (by positivity)
  have hD : 0 ≤ C' + 1 + r * b := by positivity
  have hbudget := scale_log_budget hV (U_pos r a) hK hD hVscale
  by_cases hZ : 0 ≤ Z
  · have hratio : V / J ≤ 2 * V / a := by
      apply (div_le_div_iff₀ hJr ha).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hJscale hV.le]
    have ht := mul_le_mul_of_nonneg_right hratio hZ
    have hbud := mul_le_mul_of_nonneg_left hbudget (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) ha))
    rw [E_eq_U_div ha] at hsscale ⊢
    unfold deficitConstant
    dsimp [Z] at ht hfg
    linear_combination hfg + ht + hbud + hsscale
  · have ht := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hV.le hJr.le) (le_of_not_ge hZ)
    have hpos : 0 ≤ 2 * Real.exp (C1 + r * b) * (C' + 1 + r * b + 1) * E r a :=
      mul_nonneg (by positivity) (E_pos r a).le
    unfold deficitConstant
    nlinarith only [hfg, ht, hsscale, hpos]

end MertensRH
