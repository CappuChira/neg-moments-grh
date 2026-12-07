import Mathlib

namespace Conjectures.NegMoments.ShortWindowStoppingAlgebra_aux

private lemma part1 (D Db : ℝ) (hDb : Real.exp 100 ≤ Db) (hle : Db ≤ D) :
    (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D) := by
  have hDb_pos : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb
  have hD_pos : 0 < D := lt_of_lt_of_le hDb_pos hle
  have hlogDb_ge : 100 ≤ Real.log Db := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log Db := Real.log_le_log (Real.exp_pos 100) hDb
  have hlogD_ge : 100 ≤ Real.log D := le_trans hlogDb_ge (Real.log_le_log hDb_pos hle)
  have hlogDb_pos : 0 < Real.log Db := by linarith
  have hlogD_pos : 0 < Real.log D := by linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4D_eq : Real.log (4 * D) = Real.log 4 + Real.log D :=
    Real.log_mul (by norm_num) hD_pos.ne'
  have hlog4D_pos : 0 < Real.log (4 * D) := by linarith
  have hmono : Db / Real.log Db ≤ D / Real.log D := by
    rw [div_le_div_iff₀ hlogDb_pos hlogD_pos]
    have h1 : Real.log (D / Db) ≤ D / Db - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hD_pos hDb_pos)
    rw [Real.log_div hD_pos.ne' hDb_pos.ne'] at h1
    have h2 : Real.log D - Real.log Db ≤ (D / Db - 1) * Real.log Db := by
      have hsub_nonneg : 0 ≤ D / Db - 1 := by
        have : 1 ≤ D / Db := (one_le_div hDb_pos).mpr hle
        linarith
      nlinarith
    have h3 : Db * (Real.log D - Real.log Db) ≤ Db * ((D / Db - 1) * Real.log Db) :=
      mul_le_mul_of_nonneg_left h2 hDb_pos.le
    have h4 : Db * ((D / Db - 1) * Real.log Db) = (D - Db) * Real.log Db := by
      field_simp [hDb_pos.ne']
    linarith
  have hlog4_le : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hratio : (8 / 10 : ℝ) * D / Real.log D ≤ (9 / 10 : ℝ) * D / Real.log (4 * D) := by
    rw [div_le_div_iff₀ hlogD_pos hlog4D_pos, hlog4D_eq]
    nlinarith
  have hstep1 : (8 / 10 : ℝ) * Db / Real.log Db ≤ (8 / 10 : ℝ) * D / Real.log D := by
    calc (8 / 10 : ℝ) * Db / Real.log Db
        = (8 / 10 : ℝ) * (Db / Real.log Db) := by ring
      _ ≤ (8 / 10 : ℝ) * (D / Real.log D) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = (8 / 10 : ℝ) * D / Real.log D := by ring
  exact le_trans hstep1 hratio

private lemma log_V_lower_of_ge_five {A V : ℝ} {J : ℕ}
    (hA : 0 < A) (hV : 0 < V) (hJ5 : 5 ≤ J)
    (hprev : ¬ (4 ≤ J - 1 ∧
      (2 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) - (-Real.log (1 - Real.exp (-(A * ((J - 1 : ℕ) : ℝ) / V)))))) :
    Real.log A + Real.log ((J - 1 : ℕ) : ℝ) + (J : ℝ) - Real.log (2 * Real.exp 3) < Real.log V := by
  have hJm1_ge4 : 4 ≤ J - 1 := by omega
  have hnot_ineq :
      ((J - 1 : ℕ) : ℝ) - (-Real.log (1 - Real.exp (-(A * ((J - 1 : ℕ) : ℝ) / V)))) < (2 : ℝ) :=
    lt_of_not_ge (fun h => hprev ⟨hJm1_ge4, h⟩)
  have hJm1_cast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
  have hJm1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by positivity
  set x : ℝ := A * ((J - 1 : ℕ) : ℝ) / V
  have hx_pos : 0 < x := div_pos (mul_pos hA hJm1_pos) hV
  have hexp_neg_lt_one : Real.exp (-x) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1sub_pos : 0 < 1 - Real.exp (-x) := by linarith
  have hlog_lt : Real.log (1 - Real.exp (-x)) < 3 - (J : ℝ) := by
    change ((J - 1 : ℕ) : ℝ) - -Real.log (1 - Real.exp (-x)) < 2 at hnot_ineq
    rw [hJm1_cast] at hnot_ineq
    linarith
  have h1sub_lt : 1 - Real.exp (-x) < Real.exp (3 - (J : ℝ)) := by
    have := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log h1sub_pos] at this
  have hJ_ge5_real : (5 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ5
  have hexp3J_lt_half : Real.exp (3 - (J : ℝ)) < 1 / 2 := by
    have hle1 : Real.exp (3 - (J : ℝ)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2_ge : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hexp_neg2 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg]
      have hpos2 : 0 < Real.exp 2 := Real.exp_pos 2
      rw [inv_lt_comm₀ hpos2 (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      linarith
    exact lt_of_le_of_lt hle1 hexp_neg2
  have hdenom_pos : 0 < 1 - Real.exp (3 - (J : ℝ)) := by linarith
  have hexp_neg_gt : 1 - Real.exp (3 - (J : ℝ)) < Real.exp (-x) := by linarith
  have hexp_x_lt : Real.exp x < (1 - Real.exp (3 - (J : ℝ)))⁻¹ := by
    have h := inv_strictAnti₀ hdenom_pos hexp_neg_gt
    rwa [← Real.exp_neg, neg_neg] at h
  have hx_lt : x < 2 * Real.exp (3 - (J : ℝ)) := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : (1 - Real.exp (3 - (J : ℝ)))⁻¹ - 1 < 2 * Real.exp (3 - (J : ℝ)) := by
      have hdiff : (1 - Real.exp (3 - (J : ℝ)))⁻¹ - 1 =
          Real.exp (3 - (J : ℝ)) / (1 - Real.exp (3 - (J : ℝ))) := by
        field_simp [hdenom_pos.ne']
        ring
      rw [hdiff, div_lt_iff₀ hdenom_pos]
      have hpos3J : 0 < Real.exp (3 - (J : ℝ)) := Real.exp_pos _
      nlinarith
    linarith
  have hprod_lt : A * ((J - 1 : ℕ) : ℝ) < 2 * Real.exp 3 * Real.exp (-(J : ℝ)) * V := by
    have hmul : x * V < (2 * Real.exp (3 - (J : ℝ))) * V :=
      mul_lt_mul_of_pos_right hx_lt hV
    have hxV : x * V = A * ((J - 1 : ℕ) : ℝ) := by
      dsimp only [x]
      field_simp [hV.ne']
    rw [hxV] at hmul
    have hexp_split : Real.exp (3 - (J : ℝ)) = Real.exp 3 * Real.exp (-(J : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hexp_split] at hmul
    linarith
  have hlhs_pos : 0 < A * ((J - 1 : ℕ) : ℝ) := mul_pos hA hJm1_pos
  have hrhs_pos : 0 < 2 * Real.exp 3 * Real.exp (-(J : ℝ)) * V := by positivity
  have hlog := Real.log_lt_log hlhs_pos hprod_lt
  rw [Real.log_mul hA.ne' hJm1_pos.ne',
      Real.log_mul (by positivity) hV.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp] at hlog
  linarith

private lemma part2_le_one (r θ c C1 : ℝ) (hr : 0 < r) (hθ : 0 < θ) (hc : 0 < c)
    (hρ : r / θ ≤ 1) :
    ∃ V0 : ℝ, 1 ≤ V0 ∧
      ∀ (D η V : ℝ) (J : ℕ),
        10 ≤ D → c / D ≤ η → η ≤ 1 / 4 → V0 ≤ V → V ≤ 4 * D →
        (4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(η * D * (J : ℝ) / V))))) →
        (∀ k : ℕ, k < J → ¬ (4 ≤ k ∧ (2 : ℝ) ≤ (k : ℝ) - (-Real.log (1 - Real.exp (-(η * D * (k : ℝ) / V)))))) →
        C1 ≤ Real.log V - (r / θ) * (J : ℝ) := by
  set ρ : ℝ := r / θ
  have hρ_pos : 0 < ρ := div_pos hr hθ
  set M_real : ℝ := Real.exp (C1 - Real.log c + Real.log (2 * Real.exp 3))
  set M : ℕ := max 5 (Nat.ceil M_real + 2)
  have hM_ge5 : 5 ≤ M := le_max_left _ _
  have hM_gt : M_real < ((M - 1 : ℕ) : ℝ) := by
    have h1 : Nat.ceil M_real + 2 ≤ M := le_max_right _ _
    have h2 : M_real ≤ (Nat.ceil M_real : ℝ) := Nat.le_ceil M_real
    have h3 : ((Nat.ceil M_real : ℕ) : ℝ) + 1 ≤ ((M - 1 : ℕ) : ℝ) := by
      have : Nat.ceil M_real + 1 ≤ M - 1 := by omega
      exact_mod_cast this
    linarith
  set V0 : ℝ := max 1 (Real.exp (C1 + ρ * (M : ℝ)))
  refine ⟨V0, le_max_left _ _, ?_⟩
  intro D η V J hD hη_lo _hη_hi hV_lo _hV_hi hcrit hmin
  have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hV_lo)
  have hD_pos : 0 < D := by linarith
  have hA_ge : c ≤ η * D := by
    have := mul_le_mul_of_nonneg_right hη_lo hD_pos.le
    rwa [div_mul_cancel₀ _ hD_pos.ne'] at this
  have hA_pos : 0 < η * D := lt_of_lt_of_le hc hA_ge
  by_cases hJM : J ≤ M
  · have hV_ge_exp : Real.exp (C1 + ρ * (M : ℝ)) ≤ V := le_trans (le_max_right _ _) hV_lo
    have hlogV : C1 + ρ * (M : ℝ) ≤ Real.log V := by
      calc C1 + ρ * (M : ℝ) = Real.log (Real.exp (C1 + ρ * (M : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log V := Real.log_le_log (Real.exp_pos _) hV_ge_exp
    have hJM_real : (J : ℝ) ≤ (M : ℝ) := by exact_mod_cast hJM
    have hρJ : ρ * (J : ℝ) ≤ ρ * (M : ℝ) := mul_le_mul_of_nonneg_left hJM_real hρ_pos.le
    linarith
  · have hJM_gt : M < J := lt_of_not_ge hJM
    have hJ5 : 5 ≤ J := by omega
    have hlogV := log_V_lower_of_ge_five hA_pos hV_pos hJ5 (hmin (J - 1) (by omega))
    have hlogA : Real.log c ≤ Real.log (η * D) := Real.log_le_log hc hA_ge
    have hJm1_ge : ((M - 1 : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by
      have : M - 1 ≤ J - 1 := by omega
      exact_mod_cast this
    have hlogJm1 : C1 - Real.log c + Real.log (2 * Real.exp 3) ≤ Real.log ((J - 1 : ℕ) : ℝ) := by
      calc C1 - Real.log c + Real.log (2 * Real.exp 3)
          = Real.log M_real := (Real.log_exp _).symm
        _ ≤ Real.log ((J - 1 : ℕ) : ℝ) :=
            Real.log_le_log (Real.exp_pos _) (le_trans hM_gt.le hJm1_ge)
    have hρJ_le : ρ * (J : ℝ) ≤ (J : ℝ) := by
      have hJ_nonneg : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      nlinarith
    linarith

private lemma part2_gt_one (r θ C1 : ℝ) (hρ : 1 < r / θ) :
    ∃ K D0 V0 : ℝ, 1 ≤ K ∧ Real.exp 2 ≤ D0 ∧ 1 ≤ V0 ∧
      ∀ (D η V : ℝ) (J : ℕ),
        D0 ≤ D → K * D ^ (-1 / (r / θ)) / Real.log D ≤ η → η ≤ 1 / 4 → V0 ≤ V → V ≤ 4 * D →
        (4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(η * D * (J : ℝ) / V))))) →
        (∀ k : ℕ, k < J → ¬ (4 ≤ k ∧ (2 : ℝ) ≤ (k : ℝ) - (-Real.log (1 - Real.exp (-(η * D * (k : ℝ) / V)))))) →
        C1 ≤ Real.log V - (r / θ) * (J : ℝ) := by
  set ρ : ℝ := r / θ
  have hρ_pos : 0 < ρ := by linarith
  set δ : ℝ := (ρ - 1) / (2 * ρ)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  set B1 : ℝ := C1 - 1 - Real.log δ + (ρ - 1) + Real.log (2 * Real.exp 3)
  set B2 : ℝ := C1 - (1 - ρ) * Real.log 4 - ρ * Real.log (1 / (2 * ρ)) + ρ * Real.log (2 * Real.exp 3)
  set K : ℝ := max 1 (max (Real.exp B1) (Real.exp (B2 / ρ)))
  set D0 : ℝ := Real.exp 2
  set V0 : ℝ := max 1 (Real.exp (C1 + 4 * ρ))
  refine ⟨K, D0, V0, le_max_left _ _, le_rfl, le_max_left _ _, ?_⟩
  intro D η V J hD hη_lo _hη_hi hV_lo hV_hi hcrit hmin
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 2) hD
  have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hV_lo)
  have hlogD_ge2 : 2 ≤ Real.log D := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 2) hD
  have hlogD_pos : 0 < Real.log D := by linarith
  by_cases hJ4 : J = 4
  · subst hJ4
    have hV_ge : Real.exp (C1 + 4 * ρ) ≤ V := le_trans (le_max_right _ _) hV_lo
    have hlogV : C1 + 4 * ρ ≤ Real.log V := by
      calc C1 + 4 * ρ = Real.log (Real.exp (C1 + 4 * ρ)) := (Real.log_exp _).symm
        _ ≤ Real.log V := Real.log_le_log (Real.exp_pos _) hV_ge
    push_cast
    linarith
  · have hJ5 : 5 ≤ J := by have := hcrit.1; omega
    have hA_lo : K * D ^ (1 - 1 / ρ) / Real.log D ≤ η * D := by
      have h1 := mul_le_mul_of_nonneg_right hη_lo hD_pos.le
      have hpow : D ^ (-1 / ρ) * D = D ^ (1 - 1 / ρ) := by
        calc D ^ (-1 / ρ) * D = D ^ (-1 / ρ) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = D ^ (-1 / ρ + 1) := (Real.rpow_add hD_pos _ _).symm
          _ = D ^ (1 - 1 / ρ) := by congr 1; ring
      have heq : K * D ^ (-1 / ρ) / Real.log D * D = K * D ^ (1 - 1 / ρ) / Real.log D := by
        calc K * D ^ (-1 / ρ) / Real.log D * D
            = K * (D ^ (-1 / ρ) * D) / Real.log D := by ring
          _ = K * D ^ (1 - 1 / ρ) / Real.log D := by rw [hpow]
      rwa [heq] at h1
    have hA_lo_pos : 0 < K * D ^ (1 - 1 / ρ) / Real.log D :=
      div_pos (mul_pos hK_pos (Real.rpow_pos_of_pos hD_pos _)) hlogD_pos
    have hA_pos : 0 < η * D := lt_of_lt_of_le hA_lo_pos hA_lo
    have hlogA : Real.log K + (1 - 1 / ρ) * Real.log D - Real.log (Real.log D) ≤ Real.log (η * D) := by
      have h1 := Real.log_le_log hA_lo_pos hA_lo
      rw [Real.log_div (mul_pos hK_pos (Real.rpow_pos_of_pos hD_pos _)).ne' hlogD_pos.ne',
          Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne',
          Real.log_rpow hD_pos] at h1
      exact h1
    have hlogV := log_V_lower_of_ge_five hA_pos hV_pos hJ5 (hmin (J - 1) (by omega))
    have hJm1_cast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
    have hJm1_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by
      have : 1 ≤ J - 1 := by omega
      exact_mod_cast this
    by_cases hJsplit : ((J - 1 : ℕ) : ℝ) < (1 / (2 * ρ)) * Real.log D
    · have hlogJm1_nonneg : 0 ≤ Real.log ((J - 1 : ℕ) : ℝ) := Real.log_nonneg hJm1_ge1
      have hlogδD : Real.log (δ * Real.log D) ≤ δ * Real.log D - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos hδ_pos hlogD_pos)
      rw [Real.log_mul hδ_pos.ne' hlogD_pos.ne'] at hlogδD
      have hlogK_B1 : B1 ≤ Real.log K := by
        have hK_ge : Real.exp B1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
        calc B1 = Real.log (Real.exp B1) := (Real.log_exp B1).symm
          _ ≤ Real.log K := Real.log_le_log (Real.exp_pos _) hK_ge
      have hJ_upper : (J : ℝ) < (1 / (2 * ρ)) * Real.log D + 1 := by linarith
      have hcoef : (1 - 1 / ρ) - (ρ - 1) * (1 / (2 * ρ)) = δ := by
        dsimp only [δ]
        field_simp [hρ_pos.ne']
        ring
      have hmul_J : (ρ - 1) * (J : ℝ) ≤ (ρ - 1) * ((1 / (2 * ρ)) * Real.log D + 1) := by
        have : 0 ≤ ρ - 1 := by linarith
        nlinarith
      have hstep : (1 - 1 / ρ) * Real.log D - (ρ - 1) * (J : ℝ) ≥
          δ * Real.log D - (ρ - 1) := by
        have : (1 - 1 / ρ) * Real.log D - (ρ - 1) * ((1 / (2 * ρ)) * Real.log D + 1) =
            ((1 - 1 / ρ) - (ρ - 1) * (1 / (2 * ρ))) * Real.log D - (ρ - 1) := by ring
        rw [hcoef] at this
        linarith
      dsimp only [B1] at hlogK_B1
      linarith
    · have hJsplit_ge : (1 / (2 * ρ)) * Real.log D ≤ ((J - 1 : ℕ) : ℝ) := le_of_not_gt hJsplit
      have hlogV_le : Real.log V ≤ Real.log 4 + Real.log D := by
        calc Real.log V ≤ Real.log (4 * D) := Real.log_le_log hV_pos hV_hi
          _ = Real.log 4 + Real.log D := Real.log_mul (by norm_num) hD_pos.ne'
      have hlogJm1_ge : Real.log (1 / (2 * ρ)) + Real.log (Real.log D) ≤ Real.log ((J - 1 : ℕ) : ℝ) := by
        have hpos_lhs : 0 < 1 / (2 * ρ) * Real.log D := by positivity
        have h1 := Real.log_le_log hpos_lhs hJsplit_ge
        rwa [Real.log_mul (by positivity) hlogD_pos.ne'] at h1
      have hlogK_B2 : B2 / ρ ≤ Real.log K := by
        have hK_ge : Real.exp (B2 / ρ) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
        calc B2 / ρ = Real.log (Real.exp (B2 / ρ)) := (Real.log_exp _).symm
          _ ≤ Real.log K := Real.log_le_log (Real.exp_pos _) hK_ge
      have hρlogK_B2 : B2 ≤ ρ * Real.log K := by
        have := mul_le_mul_of_nonneg_left hlogK_B2 hρ_pos.le
        rwa [mul_div_cancel₀ _ hρ_pos.ne'] at this
      have hρ_J_upper : ρ * (J : ℝ) <
          ρ * Real.log V - ρ * Real.log (η * D) - ρ * Real.log ((J - 1 : ℕ) : ℝ) +
          ρ * Real.log (2 * Real.exp 3) := by
        nlinarith
      have hρ_logA : ρ * Real.log K + (ρ - 1) * Real.log D - ρ * Real.log (Real.log D) ≤
          ρ * Real.log (η * D) := by
        have h1 := mul_le_mul_of_nonneg_left hlogA hρ_pos.le
        have h2 : ρ * (1 - 1 / ρ) = ρ - 1 := by field_simp [hρ_pos.ne']
        have h3 : ρ * (Real.log K + (1 - 1 / ρ) * Real.log D - Real.log (Real.log D)) =
            ρ * Real.log K + (ρ - 1) * Real.log D - ρ * Real.log (Real.log D) := by
          calc ρ * (Real.log K + (1 - 1 / ρ) * Real.log D - Real.log (Real.log D))
              = ρ * Real.log K + (ρ * (1 - 1 / ρ)) * Real.log D - ρ * Real.log (Real.log D) := by ring
            _ = ρ * Real.log K + (ρ - 1) * Real.log D - ρ * Real.log (Real.log D) := by rw [h2]
        linarith
      have h1mρ_logV : (1 - ρ) * (Real.log 4 + Real.log D) ≤ (1 - ρ) * Real.log V := by
        nlinarith
      have hρ_logJm1 : ρ * Real.log (1 / (2 * ρ)) + ρ * Real.log (Real.log D) ≤
          ρ * Real.log ((J - 1 : ℕ) : ℝ) := by
        nlinarith
      dsimp only [B2] at hρlogK_B2
      linarith

end Conjectures.NegMoments.ShortWindowStoppingAlgebra_aux

theorem Conjectures.NegMoments.ShortWindowStoppingAlgebra :
    (∀ D Db : ℝ, Real.exp 100 ≤ Db → Db ≤ D → (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D)) ∧ (∀ (r θ c C1 : ℝ), 0 < r → 0 < θ → θ ≤ 1 → 0 < c → let ρ : ℝ := r / θ; let crit (A V : ℝ) (J : ℕ) : Prop := 4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(A * (J : ℝ) / V)))); (ρ ≤ 1 → ∃ V0 : ℝ, 1 ≤ V0 ∧ ∀ (D η V : ℝ) (J : ℕ), 10 ≤ D → c / D ≤ η → η ≤ 1 / 4 → V0 ≤ V → V ≤ 4 * D → crit (η * D) V J → (∀ k : ℕ, k < J → ¬ crit (η * D) V k) → C1 ≤ Real.log V - ρ * (J : ℝ)) ∧ (1 < ρ → ∃ K D0 V0 : ℝ, 1 ≤ K ∧ Real.exp 2 ≤ D0 ∧ 1 ≤ V0 ∧ ∀ (D η V : ℝ) (J : ℕ), D0 ≤ D → K * D ^ (-1 / ρ) / Real.log D ≤ η → η ≤ 1 / 4 → V0 ≤ V → V ≤ 4 * D → crit (η * D) V J → (∀ k : ℕ, k < J → ¬ crit (η * D) V k) → C1 ≤ Real.log V - ρ * (J : ℝ))) := by
  refine ⟨fun D Db hDb hle => Conjectures.NegMoments.ShortWindowStoppingAlgebra_aux.part1 D Db hDb hle, ?_⟩
  intro r θ c C1 hr hθ _hθ1 hc
  dsimp only
  refine ⟨fun hρ => Conjectures.NegMoments.ShortWindowStoppingAlgebra_aux.part2_le_one r θ c C1 hr hθ hc hρ,
          fun hρ => Conjectures.NegMoments.ShortWindowStoppingAlgebra_aux.part2_gt_one r θ C1 hρ⟩
