import MertensRH.CurvedContourCeiling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. An explicit common rare set of the required positive measure. -/
namespace MertensRH
open Set MeasureTheory

noncomputable def commonRareSet (T W : ℝ) : Set ℝ :=
  Icc T (T + T * Real.exp (-W) / 4)

theorem commonRareSet_measurable (T W : ℝ) : MeasurableSet (commonRareSet T W) :=
  measurableSet_Icc

theorem commonRareSet_subset {T W : ℝ} (hT : 0 < T) (hW : 0 ≤ W) :
    commonRareSet T W ⊆ Icc T (2 * T) := by
  have he : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW)
  have hm := mul_le_mul_of_nonneg_left he hT.le
  intro t ht
  exact ⟨ht.1, by linarith only [ht.2, hm, hT]⟩

theorem commonRareSet_volume (T W : ℝ) :
    volume (commonRareSet T W) = ENNReal.ofReal (T * Real.exp (-W) / 4) := by
  unfold commonRareSet
  rw [Real.volume_Icc]
  congr 1
  ring

theorem commonRareSet_volume_pos {T W : ℝ} (hT : 0 < T) :
    0 < volume (commonRareSet T W) := by
  rw [commonRareSet_volume]
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- The simultaneous rare-set construction is nonempty for every admissible block. -/
theorem exists_common_rare_set {T W : ℝ} (hT : 0 < T) (hW : 0 ≤ W) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc T (2 * T) ∧
      volume S = ENNReal.ofReal (T * Real.exp (-W) / 4) ∧ 0 < volume S :=
  ⟨commonRareSet T W, commonRareSet_measurable T W, commonRareSet_subset hT hW,
    commonRareSet_volume T W, commonRareSet_volume_pos hT⟩

end MertensRH
