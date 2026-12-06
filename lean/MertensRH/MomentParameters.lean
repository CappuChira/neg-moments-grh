import MertensRH.TailBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. All large-parameter requirements are eventually satisfied. -/
namespace MertensRH
open Filter

structure MomentConstants (r : ℝ) where
  C0 : ℝ
  B : ℝ
  C : ℝ
  Cp : ℝ
  C1 : ℝ
  r_pos : 0 < r
  C0_pos : 0 < C0
  B_pos : 0 < B
  C_one_le : 1 ≤ C
  Cp_nonneg : 0 ≤ Cp
  Cp_bound : Real.log C + 6 * Real.log (6 / kappa r) - 6 + kappa r ≤ Cp
  C1_bound : Cp + 12 ≤ C1

noncomputable def momentBandwidth {r : ℝ} (c : MomentConstants r) : ℝ :=
  max 0 (Real.log (2 * bandwidthConstant c.C0))

structure GoodMomentParameter {r : ℝ} (c : MomentConstants r) (a : ℝ) : Prop where
  one_le : 1 ≤ a
  exp_two_le : Real.exp 2 ≤ a
  bandwidth_le : momentBandwidth c ≤ a
  le_scale : a ≤ E r a
  middle : MiddleParameters r (momentBandwidth c) c.C1 a
  dynamic : ∀ y V : ℝ, ∀ hy : 0 < y, ∀ hV : 0 < V, V ≤ 2 * c.C0 * y →
    (leastJ a y V hy hV : ℝ) ≤ a - Real.log a + momentBandwidth c
  slope : ∀ s : ℝ, ∀ J : ℕ, 0 < J → (J : ℝ) ≤ a - Real.log a + momentBandwidth c →
    Real.log (E r a) ≤ s → kappa r ≤ (s - c.Cp) / J
  log_sqrt : ∀ V ≥ E r a, Real.log V ≤ kappa r * Real.sqrt V

theorem exists_log_sqrt_threshold {κ : ℝ} (hκ : 0 < κ) :
    ∃ V0 : ℝ, ∀ V ≥ V0, 1 ≤ V → Real.log V ≤ κ * Real.sqrt V := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hκ
  obtain ⟨V0, h0⟩ := eventually_atTop.mp h
  refine ⟨V0, ?_⟩
  intro V hV hV1
  have ht := h0 V hV
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hV1),
    abs_of_pos (Real.rpow_pos_of_pos hVp (1 / 2 : ℝ)), ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg V)] using ht

theorem good_moment_eventually {r : ℝ} (c : MomentConstants r) :
    ∀ᶠ a : ℝ in atTop, GoodMomentParameter c a := by
  obtain ⟨a1, _, h1⟩ := exists_dynamic_log_threshold c.C0_pos
  obtain ⟨a2, _, h2⟩ := exists_uniform_slope_threshold c.r_pos (momentBandwidth c) c.Cp
  obtain ⟨V0, hV0⟩ := exists_log_sqrt_threshold (kappa_pos c.r_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 2),
    eventually_ge_atTop (momentBandwidth c), eventually_ge_atTop a1,
    eventually_ge_atTop a2, eventually_ge_atTop V0,
    middle_parameters_eventually c.r_pos (momentBandwidth c) c.C1,
    eventually_linear_log c.r_pos (r + 2) 0] with a ha haexp hab ha1 ha2 haV hm hl
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haE : a ≤ E r a := by
    calc
      a = Real.exp (Real.log a) := (Real.exp_log hap).symm
      _ ≤ E r a := Real.exp_le_exp.mpr (by linarith only [hl])
  refine ⟨ha, haexp, hab, haE, hm, ?_, ?_, ?_⟩
  · intro y V hy hV hmax
    exact (h1 a ha1 y V hy hV hmax).trans
      (by dsimp [momentBandwidth]; linarith only [le_max_right 0 (Real.log (2 * bandwidthConstant c.C0))])
  · intro s J hJ hu hs
    exact h2 a ha2 s J hJ hu (by simpa only [log_E] using hs)
  · intro V hV
    exact hV0 V (haV.trans (haE.trans hV)) (ha.trans (haE.trans hV))

noncomputable def goodThreshold {r : ℝ} (c : MomentConstants r) : ℝ :=
  Classical.choose (eventually_atTop.mp (good_moment_eventually c))

theorem goodThreshold_spec {r : ℝ} (c : MomentConstants r) {a : ℝ}
    (ha : goodThreshold c ≤ a) : GoodMomentParameter c a :=
  Classical.choose_spec (eventually_atTop.mp (good_moment_eventually c)) a ha

theorem good_parameter_witness {r : ℝ} (c : MomentConstants r) :
    ∃ a : ℝ, goodThreshold c < a ∧ GoodMomentParameter c a :=
  ⟨goodThreshold c + 1, by linarith, goodThreshold_spec c (by linarith)⟩

end MertensRH
