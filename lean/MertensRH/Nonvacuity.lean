import MertensRH.MainTheorems

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Genuine parameter witnesses and constant-function analytic models.
These models do not instantiate the interfaces with the Riemann zeta function. -/
namespace MertensRH
open MeasureTheory Set Finset

noncomputable def modelConstants (r : ℝ) (hr : 0 < r) : MomentConstants r where
  C0 := 1
  B := 1
  C := 1
  Cp := max 0 (6 * Real.log (6 / kappa r) - 6 + kappa r)
  C1 := max 0 (6 * Real.log (6 / kappa r) - 6 + kappa r) + 12
  r_pos := hr
  C0_pos := by norm_num
  B_pos := by norm_num
  C_one_le := le_rfl
  Cp_nonneg := le_max_left _ _
  Cp_bound := by
    simpa only [Real.log_one, zero_add] using
      (le_max_right 0 (6 * Real.log (6 / kappa r) - 6 + kappa r))
  C1_bound := le_rfl

theorem negativeMoment_one {r a T : ℝ} (hT : 0 < T) :
    negativeMoment (fun _ => 1) r a T = 1 := by
  unfold negativeMoment
  simp only [norm_one, Real.one_rpow]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith only [hT])]
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

theorem weightedProbability_one (r a T V : ℝ) :
    weightedProbability (fun _ => 1) r a T V = 0 := by
  unfold weightedProbability
  split_ifs with hV
  · have hVp : 0 < V := (E_pos r a).trans_le hV
    have he : {t : ℝ | t ∈ Icc T (2 * T) ∧ V < -Real.log ‖(1 : ℂ)‖} = ∅ := by
      ext t
      simp only [norm_one, Real.log_one, neg_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_and]
      intro _ hv
      linarith only [hv, hVp]
    rw [he]
    simp
  · rfl

noncomputable def singleLineModel (r : ℝ) (hr : 0 < r) : SingleLineMomentInputs r where
  constants := modelConstants r hr
  zeta := fun _ => 1
  zero_free := by intros; exact one_ne_zero
  weightedTail := fun _ _ _ => 0
  identification := by intros; exact (weightedProbability_one _ _ _ _).symm
  integrable := by intros; exact integrable_zero _ _ _
  nonneg := by intros; exact le_rfl
  cutoff := by intros; rfl
  fejer := by
    intros
    exact fejerEnvelope_nonneg (modelConstants r hr).B_pos.le
  layered := by
    intro a _ T hT _
    rw [negativeMoment_one (by linarith only [hT] : 0 < T)]
    simp only [integral_zero, mul_zero, add_zero]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hr.le (E_pos r a).le)

noncomputable def perronModel (r : ℝ) (hr : 0 < r) : PerronMertensInputs r where
  moment := singleLineModel r hr
  coeff := fun _ => 0
  hankelKernel := fun _ => 0
  C0 := 1
  K := 0
  numeratorCost := 0
  C0_pos := by norm_num
  K_nonneg := le_rfl
  numeratorCost_nonneg := le_rfl
  numerator := fun _ _ => 1
  numerator_bound := by intros; simp
  truncation := fun _ _ => 0
  vertical := fun _ _ => 0
  top := fun _ _ => 0
  hankelError := fun _ _ => 0
  assembly := by intros; simp [summatory, hankelMain]
  truncation_bound := by intros; positivity
  top_bound := by intros; positivity
  hankel_bound := by intros; positivity
  vertical_bound := by intros; positivity

theorem singleLine_inputs_inhabited {r : ℝ} (hr : 0 < r) : Nonempty (SingleLineMomentInputs r) :=
  ⟨singleLineModel r hr⟩
theorem perron_inputs_inhabited {r : ℝ} (hr : 0 < r) : Nonempty (PerronMertensInputs r) :=
  ⟨perronModel r hr⟩

theorem model_parameters_nonempty {r : ℝ} (hr : 0 < r) :
    ∃ a T : ℝ, goodThreshold (modelConstants r hr) < a ∧ 10 ≤ T ∧
      E r a ≤ Real.log T ∧ GoodMomentParameter (modelConstants r hr) a := by
  obtain ⟨a, ha, hp⟩ := good_parameter_witness (modelConstants r hr)
  refine ⟨a, Real.exp (E r a + 10), ha, ?_, ?_, hp⟩
  · have h := Real.add_one_le_exp (E r a + 10)
    have he := E_pos r a
    linarith only [h, he]
  · rw [Real.log_exp]; linarith

end MertensRH
