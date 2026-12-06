import MertensRH.PerronAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. An explicit finite start proves all top-level domains nonempty. -/
namespace MertensRH

theorem exists_perron_start {r : ℝ} (p : PerronMertensInputs r) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, 1 < x ∧ 1 < Real.log x ∧
      1 ≤ Real.log (Real.log x) ∧
      goodThreshold p.moment.constants ≤ optimalA r (Real.log x) := by
  let A := goodThreshold p.moment.constants
  let L := max 2 ((r + 1) * max 1 A) + 1
  let X0 := Real.exp L
  let x0 := Real.exp X0
  have hr := p.moment.constants.r_pos
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hL2 : 2 < L := by dsimp [L]; linarith only [le_max_left 2 ((r + 1) * max 1 A)]
  have hLA : (r + 1) * A ≤ L := by
    have ht := mul_le_mul_of_nonneg_left (le_max_right 1 A) hr1.le
    have hu := le_max_right 2 ((r + 1) * max 1 A)
    dsimp [L]; linarith only [ht, hu]
  have hX1 : 1 < X0 := Real.one_lt_exp_iff.mpr (by linarith only [hL2])
  have hx1 : 1 < x0 := Real.one_lt_exp_iff.mpr (Real.exp_pos L)
  refine ⟨x0, hx1, ?_⟩
  intro x hx
  have hxp : 1 < x := hx1.trans_le hx
  have hlog : X0 ≤ Real.log x := by
    have ht := Real.log_le_log (Real.exp_pos X0) hx
    simpa only [x0, Real.log_exp] using ht
  have hlog1 : 1 < Real.log x := hX1.trans_le hlog
  have hloglog : L ≤ Real.log (Real.log x) := by
    have ht := Real.log_le_log (Real.exp_pos L) hlog
    simpa only [X0, Real.log_exp] using ht
  have hll1 : 1 ≤ Real.log (Real.log x) := by linarith only [hloglog, hL2]
  refine ⟨hxp, hlog1, hll1, ?_⟩
  have hdiv : A ≤ Real.log (Real.log x) / (r + 1) :=
    (le_div_iff₀ hr1).mpr (by nlinarith only [hLA, hloglog])
  unfold optimalA
  have hnonneg := Real.log_nonneg hll1
  linarith only [hdiv, hnonneg]

end MertensRH
