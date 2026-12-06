import MertensRH.MomentParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. The deficit theorem supplies a pointwise integrable envelope. -/
namespace MertensRH
open Finset

noncomputable def middleK {r : ℝ} (c : MomentConstants r) : ℝ :=
  Real.exp (c.C1 + r * momentBandwidth c)
noncomputable def middleD {r : ℝ} (c : MomentConstants r) : ℝ :=
  deficitConstant r (momentBandwidth c) c.Cp c.C1

lemma middleD_nonneg {r : ℝ} (c : MomentConstants r) : 0 ≤ middleD c := by
  have hb : 0 ≤ momentBandwidth c := le_max_left _ _
  have hr := c.r_pos
  have hcp := c.Cp_nonneg
  unfold middleD deficitConstant
  positivity

theorem block_tail_controls {r a y V : ℝ} (c : MomentConstants r)
    (hp : GoodMomentParameter c a) (hy : 0 < y) (hV : 0 < V)
    (hEV : E r a ≤ V) (hVmax : V ≤ 2 * c.C0 * y) :
    fejerEnvelope r c.B V (Real.log V) c.C (leastJ a y V hy hV) ≤
      (if V ≤ middleK c * U r a then
        c.B * (2 * a + 1) * Real.exp (middleD c * E r a) else 0) +
      2 * c.B * Real.exp (-Real.sqrt V) := by
  have hB := c.B_pos
  have ha0 : 0 ≤ a := zero_le_one.trans hp.one_le
  let J := leastJ a y V hy hV
  let s := Real.log V
  have hJ4 : 4 ≤ J := (leastJ_spec a hy hV).1
  have hJ : 0 < J := by omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJu := hp.dynamic y V hy hV hVmax
  have hslow : Real.log (E r a) ≤ s := Real.log_le_log (E_pos r a) hEV
  have hslope := hp.slope s J hJ hJu hslow
  have hV1 : 1 ≤ V := hp.one_le.trans (hp.le_scale.trans hEV)
  have hs2 : 2 ≤ s := by
    have hh := Real.log_le_log (Real.exp_pos 2) (hp.exp_two_le.trans (hp.le_scale.trans hEV))
    simpa only [Real.log_exp] using hh
  have hs : 1 < s := by linarith only [hs2]
  have hk := kappa_pos c.r_pos
  have hκJ := (le_div_iff₀ hJr).mp hslope
  have hlogroot := hp.log_sqrt V hEV
  have hJsqrt : (J : ℝ) ≤ Real.sqrt V := by
    apply (mul_le_mul_iff_of_pos_left hk).mp
    change kappa r * (J : ℝ) ≤ kappa r * Real.sqrt V
    dsimp [s] at hκJ
    linarith only [hκJ, hlogroot, c.Cp_nonneg]
  have hfloor (j : ℕ) (hj : j ∈ Ico 1 J) :
      (1 - 1 / s) * (V / J) * (s - c.Cp) - s ≤
        (qBlock V s j : ℝ) * blockLog s c.C J j := by
    have hh := logarithmic_block_bound c.r_pos c.C_one_le hJ (mem_Ico.mp hj).2 c.Cp_bound hslope
    exact floor_block_inequality hV.le hs hJ (hh.1.le.trans hh.2.1) hh.2.1 hh.2.2
  have hb : 0 ≤ momentBandwidth c := le_max_left _ _
  have hC1 : 0 ≤ c.C1 := by linarith only [c.C1_bound, c.Cp_nonneg]
  by_cases hhigh : c.C1 ≤ s - r * J
  · have hlogle : s ≤ Real.sqrt V := by
      have hκ1 : kappa r ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hκ1 (Real.sqrt_nonneg V)
      linarith only [hlogroot, hm]
    have hsmall : s * J / V ≤ 1 := by
      apply (div_le_one hV).mpr
      have hm := mul_le_mul hlogle hJsqrt hJr.le (Real.sqrt_nonneg V)
      nlinarith only [hm, Real.sq_sqrt hV.le]
    have hh := high_fejer_envelope c.B_pos.le hV1 hJ hJsqrt (fun j hj =>
      high_tail_convergence hV hs hJ c.Cp_nonneg c.C1_bound hhigh hsmall (hfloor j hj))
    have hmid : 0 ≤ (if V ≤ middleK c * U r a then
        c.B * (2 * a + 1) * Real.exp (middleD c * E r a) else 0) := by
      split_ifs <;> positivity
    exact hh.trans (le_add_of_nonneg_left hmid)
  · have hm := middle_scale_controls c.r_pos hV rfl hp.middle hJu hslow (lt_of_not_ge hhigh)
    have hblocks (j : ℕ) (hj : j ∈ Ico 1 J) :
        r * V - (qBlock V s j : ℝ) * blockLog s c.C J j ≤ middleD c * E r a :=
      middle_band_deficit c.r_pos (lt_of_lt_of_le zero_lt_one hp.one_le) hV hs hJ hb
        c.Cp_nonneg hC1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (hfloor j hj)
    have hJ2a : (J : ℝ) ≤ 2 * a := by
      have hlog := Real.log_nonneg hp.one_le
      linarith only [hJu, hp.bandwidth_le, hlog]
    have hh := fejer_envelope_le c.B_pos.le
      (show -2 * V ≤ middleD c * E r a by
        have ht := mul_nonneg (middleD_nonneg c) (E_pos r a).le
        linarith only [ht, hV]) hblocks
    have hscale : V ≤ middleK c * U r a := hm.2.1
    rw [ite_eq_left hscale]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hJ2a 1) c.B_pos.le)
      (Real.exp_nonneg (middleD c * E r a))
    have ht : 0 ≤ 2 * c.B * Real.exp (-Real.sqrt V) := by positivity
    linarith only [hh, hmul, ht]

end MertensRH
