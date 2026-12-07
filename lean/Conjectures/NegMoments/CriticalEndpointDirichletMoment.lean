import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Conjectures.NegMoments.DirichletGuinandWeilInequality
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import Conjectures.NegMoments.ShortWindowStoppingAlgebra

open scoped Classical
open Real Complex MeasureTheory Set Finset ArithmeticFunction

namespace Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux

/-! ## Section 1: Elementary lower bound on the number of primitive characters -/

noncomputable def prims (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)

noncomputable def primCard (Q : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ((prims q).card : ℝ)

lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h1 : (∑ χ : DirichletCharacter ℂ q, χ (1 : ZMod q)⁻¹ * χ (1 : ZMod q)) = (q.totient : ℂ) := by
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod q)) (1 : ZMod q)
    simpa using this
  have h2 : (∑ χ : DirichletCharacter ℂ q, χ (1 : ZMod q)⁻¹ * χ (1 : ZMod q)) =
      (Fintype.card (DirichletCharacter ℂ q) : ℂ) := by
    simp
  rw [h2] at h1
  exact_mod_cast h1

lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg hfa0 hsum0]

lemma totient_lower_union (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) - ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤ (q.totient : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hformula : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hrat := Nat.totient_eq_mul_prod_factors q
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hrat
    push_cast at hcast
    exact hcast
  rw [hformula]
  have hprod : 1 - ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    apply one_sub_sum_le_prod_one_sub
    · intro p _; positivity
    · intro p hp
      have hp2 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact inv_le_one_of_one_le₀ hp2
  have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg q)
  calc (q : ℝ) - ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)
      = (q : ℝ) * (1 - ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹) := by
        rw [mul_sub, mul_one, Finset.mul_sum]
        simp [div_eq_mul_inv]
    _ ≤ (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := hmul

lemma prims_card_ge_union (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) - 2 * ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤ ((prims q).card : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have himprim_sub :
      (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ.IsPrimitive) ⊆
        q.primeFactors.biUnion (fun p =>
          if hp : q / p ∣ q then
            (Finset.univ : Finset (DirichletCharacter ℂ (q / p))).image
              (DirichletCharacter.changeLevel hp)
          else ∅) := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    have hne : χ.conductor ≠ q := by
      intro heq
      exact hχ.2 (by rwa [DirichletCharacter.isPrimitive_def])
    have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
    obtain ⟨m, hm⟩ := hdvd
    have hm_ne1 : m ≠ 1 := by
      intro hm1; subst hm1; exact hne (by simpa using hm.symm)
    have hm_ne0 : m ≠ 0 := by
      intro hm0; subst hm0; simp at hm; omega
    obtain ⟨p, hp_prime, hp_dvd_m⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hp_dvd_q : p ∣ q := hm ▸ dvd_mul_of_dvd_right hp_dvd_m _
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_q, by omega⟩
    have hqp_dvd : q / p ∣ q := Nat.div_dvd_of_dvd hp_dvd_q
    have hcond_dvd_qp : χ.conductor ∣ q / p := by
      obtain ⟨r, hr⟩ := hp_dvd_m
      have hq_eq : q = (χ.conductor * r) * p :=
        calc q = χ.conductor * m := hm
          _ = χ.conductor * (p * r) := by rw [hr]
          _ = (χ.conductor * r) * p := by ring
      have hdiv_eq : q / p = χ.conductor * r := by
        calc q / p = ((χ.conductor * r) * p) / p := by rw [← hq_eq]
          _ = χ.conductor * r := Nat.mul_div_cancel _ hp_prime.pos
      rw [hdiv_eq]
      exact dvd_mul_right _ _
    rw [Finset.mem_biUnion]
    refine ⟨p, hp_mem, ?_⟩
    simp only [hqp_dvd, ↓reduceDIte, Finset.mem_image]
    refine ⟨DirichletCharacter.changeLevel hcond_dvd_qp χ.primitiveCharacter, Finset.mem_univ _, ?_⟩
    rw [← DirichletCharacter.changeLevel_trans]
    exact χ.changeLevel_primitiveCharacter
  have himprim_card :
      (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ.IsPrimitive)).card : ℝ) ≤
        ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) := by
    have h1 := Finset.card_le_card himprim_sub
    have h2 := h1.trans Finset.card_biUnion_le
    have h3 : ((∑ p ∈ q.primeFactors,
        (if hp : q / p ∣ q then
          (Finset.univ : Finset (DirichletCharacter ℂ (q / p))).image
            (DirichletCharacter.changeLevel hp)
        else ∅).card : ℕ) : ℝ) ≤ ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hqp_dvd : q / p ∣ q := Nat.div_dvd_of_dvd hp_dvd
      have hqp_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
      have : NeZero (q / p) := ⟨hqp_pos.ne'⟩
      simp only [hqp_dvd, ↓reduceDIte]
      have hcard_le : ((Finset.univ : Finset (DirichletCharacter ℂ (q / p))).image
          (DirichletCharacter.changeLevel hqp_dvd)).card ≤ q / p := by
        calc _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ (q / p))).card := Finset.card_image_le
          _ = (q / p).totient := by rw [Finset.card_univ, card_dirichletCharacter_eq_totient]
          _ ≤ q / p := Nat.totient_le _
      have hcast : ((q / p : ℕ) : ℝ) = (q : ℝ) / (p : ℝ) :=
        Nat.cast_div hp_dvd (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
      exact (Nat.cast_le.mpr hcard_le).trans_eq hcast
    exact (Nat.cast_le.mpr h2).trans h3
  have hsplit : (prims q).card +
      ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ.IsPrimitive)).card =
      q.totient := by
    rw [prims, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      card_dirichletCharacter_eq_totient]
  have hsplitR : ((prims q).card : ℝ) +
      (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬ χ.IsPrimitive)).card : ℝ) =
      (q.totient : ℝ) := by exact_mod_cast hsplit
  linarith [totient_lower_union q hq, himprim_card, hsplitR]

private lemma odd_ge7_inv_sq_sum (N : ℕ) :
    ∑ n ∈ (Finset.Icc 7 N).filter (fun n => n % 2 = 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 0.085 := by
  let S := (Finset.Icc 7 N).filter (fun n => n % 2 = 1)
  let S1 := S.filter (· < 15)
  let S2 := S.filter (fun n => ¬ n < 15)
  have hpart : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2 =
      ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ^ 2 + ∑ n ∈ S2, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < 15)]
  rw [hpart]
  have hS1_sub : S1 ⊆ {7, 9, 11, 13} := by
    intro n hn
    simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 0.048 := by
    calc ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ ({7, 9, 11, 13} : Finset ℕ), (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ => by positivity)
      _ ≤ 0.048 := by norm_num
  have h2 : ∑ n ∈ S2, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 28 := by
    have htele : ∀ n ∈ S2, (1 : ℝ) / (n : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) := by
      intro n hn
      simp only [S2, S, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
      have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn.2
      have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hdiff : (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) =
          1 / ((n : ℝ) ^ 2 - 1) := by
        have hsq : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hpos1.ne', hpos2.ne', hsq]
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
    calc ∑ n ∈ S2, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ S2, (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) :=
          Finset.sum_le_sum htele
      _ ≤ ∑ k ∈ Finset.Ico 7 (N + 1), (1 / 2 : ℝ) * (1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
          let img : Finset ℕ := (Finset.Ico 7 (N + 1)).image (fun k => 2 * k + 1)
          have hsub : S2 ⊆ img := by
            intro n hn
            simp only [S2, S, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
            exact Finset.mem_image.mpr ⟨n / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          have hle_img : ∑ n ∈ S2, (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) ≤
              ∑ n ∈ img, (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro n hn _
            rw [Finset.mem_image] at hn
            obtain ⟨k, hk, rfl⟩ := hn
            have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
            have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
            have hle : ((2 * k + 1 : ℕ) : ℝ) - 1 ≤ ((2 * k + 1 : ℕ) : ℝ) + 1 := by linarith
            exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hle))
          have heq_img : ∑ n ∈ img, (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + 1)) =
              ∑ k ∈ Finset.Ico 7 (N + 1),
                (1 / 2 : ℝ) * (1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
            dsimp only [img]
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
            apply Finset.sum_congr rfl
            intro k _
            push_cast; ring_nf
          exact hle_img.trans_eq heq_img
      _ ≤ 1 / 28 := by
          by_cases hN : 7 ≤ N + 1
          · rw [← Finset.mul_sum]
            have hsum_tele : ∑ k ∈ Finset.Ico 7 (N + 1),
                (1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
                1 / (2 * (7 : ℝ)) - 1 / (2 * ((N + 1 : ℕ) : ℝ)) := by
              have h := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 / (2 * (k : ℝ)))) hN
              have heq : ∑ k ∈ Finset.Ico 7 (N + 1),
                  (1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
                  ∑ k ∈ Finset.Ico 7 (N + 1),
                  (-(1 / (2 * ((k + 1 : ℕ) : ℝ))) - -(1 / (2 * (k : ℝ)))) := by
                apply Finset.sum_congr rfl; intro k _; ring
              rw [heq, h]; ring
            rw [hsum_tele]
            have hpos : (0 : ℝ) ≤ 1 / (2 * ((N + 1 : ℕ) : ℝ)) := by positivity
            linarith
          · have : Finset.Ico 7 (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            rw [this]; norm_num
  linarith

private lemma coprime30_block_sum (k : ℕ) :
    ∑ r ∈ (Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30),
      ((30 * k + r : ℕ) : ℝ) ≥ 240 * (k : ℝ) := by
  have hsub : ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ⊆
      (Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range]
    have hcop_iff : Nat.Coprime (30 * k + r) 30 ↔ Nat.Coprime r 30 := by
      have hcomm : 30 * k + r = r + k * 30 := by ring
      rw [hcomm, Nat.coprime_comm, Nat.coprime_add_mul_right_right, Nat.coprime_comm]
    rw [hcop_iff]
    fin_cases hr <;> decide
  calc (240 : ℝ) * (k : ℝ)
      = ∑ _r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (30 * (k : ℝ)) := by norm_num; ring
    _ ≤ ∑ r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), ((30 * k + r : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro r _; push_cast; linarith
    _ ≤ ∑ r ∈ (Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30),
          ((30 * k + r : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem primCard_lower {Q : ℝ} (hQ : 1000000 ≤ Q) :
    (0.01 : ℝ) * Q ^ 2 ≤ primCard Q := by
  let A := (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).filter (fun q => Nat.Coprime q 30)
  have hA_sub : A ⊆ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊ := Finset.filter_subset _ _
  have h1 : ∑ q ∈ A, ((prims q).card : ℝ) ≤ primCard Q :=
    Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => Nat.cast_nonneg _)
  have h2 : ∑ q ∈ A, ((q : ℝ) - 2 * ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)) ≤
      ∑ q ∈ A, ((prims q).card : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq_mem := (Finset.mem_filter.mp hq).1
    have hq_gt : ⌊Q / 2⌋₊ < q := (Finset.mem_Ioc.mp hq_mem).1
    have hq1 : 1 ≤ q := by omega
    exact prims_card_ge_union q hq1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  -- Lower bound on ∑ q ∈ A, q
  let k1 := ⌊Q / 2⌋₊ / 30 + 1
  let k2 := ⌊Q⌋₊ / 30
  have hQ_floor : Q - 1 ≤ (⌊Q⌋₊ : ℝ) := (Nat.sub_one_lt_floor Q).le
  have hQ2_floor : (⌊Q / 2⌋₊ : ℝ) ≤ Q / 2 := Nat.floor_le (by linarith)
  have hk1_le : (k1 : ℝ) ≤ Q / 60 + 1 := by
    have hdiv : ((⌊Q / 2⌋₊ / 30 : ℕ) : ℝ) ≤ (⌊Q / 2⌋₊ : ℝ) / 30 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self ⌊Q / 2⌋₊ 30
    dsimp [k1]; push_cast; linarith
  have hk2_ge : Q / 30 - 2 ≤ (k2 : ℝ) := by
    have hdiv : (⌊Q⌋₊ : ℝ) - 30 < 30 * (k2 : ℝ) := by
      have : ⌊Q⌋₊ < 30 * (⌊Q⌋₊ / 30 + 1) := by omega
      have hcast : (⌊Q⌋₊ : ℝ) < 30 * ((k2 : ℝ) + 1) := by exact_mod_cast this
      linarith
    linarith
  have hblocks_sub : (Finset.Ico k1 k2).biUnion
      (fun k => ((Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30)).image
        (fun r => 30 * k + r)) ⊆ A := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨k, hk, hq'⟩ := hq
    rw [Finset.mem_image] at hq'
    obtain ⟨r, hr, rfl⟩ := hq'
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hr.2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico k1 k2) : Set ℕ)
      (fun k => ((Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30)).image
        (fun r => 30 * k + r)) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_image] at hxa hxb
    obtain ⟨ra, hra, rfl⟩ := hxa
    obtain ⟨rb, hrb, heq⟩ := hxb
    rw [Finset.mem_filter, Finset.mem_range] at hra hrb
    omega
  have hmain_sum : (0.1 : ℝ) * Q ^ 2 - 40 * Q ≤ ∑ q ∈ A, (q : ℝ) := by
    have hle1 : ∑ x ∈ (Finset.Ico k1 k2).biUnion
        (fun k => ((Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30)).image
          (fun r => 30 * k + r)), (x : ℝ) ≤ ∑ q ∈ A, (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hblocks_sub (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_biUnion hdisj] at hle1
    have hle2 : ∑ k ∈ Finset.Ico k1 k2, (240 * (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico k1 k2, ∑ x ∈ ((Finset.range 30).filter (fun r => Nat.Coprime (30 * k + r) 30)).image
          (fun r => 30 * k + r), (x : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_image (fun r1 _ r2 _ h => by omega)]
      exact coprime30_block_sum k
    have hk_le : k1 ≤ k2 := by
      have : (k1 : ℝ) ≤ (k2 : ℝ) := by linarith
      exact_mod_cast this
    have harith : ∑ k ∈ Finset.Ico k1 k2, (240 * (k : ℝ)) =
        120 * (((k2 : ℝ) * ((k2 : ℝ) - 1)) - ((k1 : ℝ) * ((k1 : ℝ) - 1))) := by
      have hsum_nat : 2 * ∑ k ∈ Finset.Ico k1 k2, k = k2 * (k2 - 1) - k1 * (k1 - 1) := by
        have hI : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            cases n
            · simp
            · simp; ring
        have hsplit : ∑ k ∈ Finset.range k1, k + ∑ k ∈ Finset.Ico k1 k2, k =
            ∑ k ∈ Finset.range k2, k := by
          simp only [Finset.range_eq_Ico]
          exact Finset.sum_Ico_consecutive _ (Nat.zero_le k1) hk_le
        have h1 := hI k1
        have h2 := hI k2
        omega
      have hk1_pos : 1 ≤ k1 := by dsimp [k1]; omega
      have hk2_pos : 1 ≤ k2 := by omega
      have hcast : (2 : ℝ) * ∑ k ∈ Finset.Ico k1 k2, (k : ℝ) =
          (k2 : ℝ) * ((k2 : ℝ) - 1) - (k1 : ℝ) * ((k1 : ℝ) - 1) := by
        have hle_prod : k1 * (k1 - 1) ≤ k2 * (k2 - 1) :=
          Nat.mul_le_mul hk_le (Nat.sub_le_sub_right hk_le 1)
        have h := congrArg (fun x : ℕ => (x : ℝ)) hsum_nat
        rw [Nat.cast_sub hle_prod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
          Nat.cast_sub hk1_pos, Nat.cast_sub hk2_pos] at h
        push_cast at h; linarith
      rw [← Finset.mul_sum]
      linarith
    have hquad : (0.1 : ℝ) * Q ^ 2 - 40 * Q ≤
        120 * (((k2 : ℝ) * ((k2 : ℝ) - 1)) - ((k1 : ℝ) * ((k1 : ℝ) - 1))) := by
      have hk2_sq : (Q / 30 - 2) * (Q / 30 - 3) ≤ (k2 : ℝ) * ((k2 : ℝ) - 1) := by
        nlinarith [hk2_ge]
      have hk1_sq : (k1 : ℝ) * ((k1 : ℝ) - 1) ≤ (Q / 60 + 1) * (Q / 60) := by
        have hk1_ge0 : (0 : ℝ) ≤ (k1 : ℝ) := Nat.cast_nonneg _
        nlinarith [hk1_le]
      nlinarith
    linarith
  -- Upper bound on 2 * ∑ q ∈ A, ∑ p ∈ q.primeFactors, q / p
  let N := ⌊Q⌋₊
  let Pset := (Finset.Icc 7 N).filter (fun p => p % 2 = 1)
  have herr_sum : 2 * ∑ q ∈ A, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤
      0.085 * Q ^ 2 + 2 * Q * Real.sqrt Q := by
    have hrearrange : ∑ q ∈ A, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Pset, ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) := by
      have hinner : ∀ q ∈ A, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ) ≤
          ∑ p ∈ Pset, if p ∣ q then ((q / p : ℕ) : ℝ) else 0 := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Ioc] at hq
        rw [← Finset.sum_filter]
        have hsub : q.primeFactors ⊆ Pset.filter (· ∣ q) := by
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          have hp_le : p ≤ N := (Nat.le_of_dvd (by omega) hp_dvd).trans hq.1.2
          have hcop30 : Nat.Coprime p 30 := hq.2.coprime_dvd_left hp_dvd
          have hp_ne2 : p ≠ 2 := by intro h; subst h; exact absurd hcop30 (by decide)
          have hp_ne3 : p ≠ 3 := by intro h; subst h; exact absurd hcop30 (by decide)
          have hp_ne5 : p ≠ 5 := by intro h; subst h; exact absurd hcop30 (by decide)
          have hp_odd : p % 2 = 1 := by
            have := hp_pr.eq_two_or_odd; omega
          have hp_ge7 : 7 ≤ p := by
            have := hp_pr.two_le
            have h4 : p ≠ 4 := by intro h; subst h; exact absurd hp_pr (by decide)
            have h6 : p ≠ 6 := by intro h; subst h; exact absurd hp_pr (by decide)
            omega
          simp only [Pset, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨hp_ge7, hp_le⟩, hp_odd⟩, hp_dvd⟩
        calc ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)
            = ∑ p ∈ q.primeFactors, ((q / p : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl; intro p hp
              have hp_dvd := Nat.dvd_of_mem_primeFactors hp
              have hp_ne0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
              exact_mod_cast (Nat.cast_div hp_dvd hp_ne0).symm
          _ ≤ ∑ p ∈ Pset.filter (· ∣ q), ((q / p : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      calc ∑ q ∈ A, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)
          ≤ ∑ q ∈ A, ∑ p ∈ Pset, (if p ∣ q then ((q / p : ℕ) : ℝ) else 0) := Finset.sum_le_sum hinner
        _ = ∑ p ∈ Pset, ∑ q ∈ A, (if p ∣ q then ((q / p : ℕ) : ℝ) else 0) := Finset.sum_comm
        _ ≤ ∑ p ∈ Pset, ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp_pos : 0 < p := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
            rw [← Finset.sum_filter]
            have hinj : Set.InjOn (fun q => q / p) (↑(A.filter (p ∣ ·)) : Set ℕ) := by
              intro a ha b hb heq
              have had := (Finset.mem_filter.mp ha).2
              have hbd := (Finset.mem_filter.mp hb).2
              have h1 := Nat.mul_div_cancel' had
              have h2 := Nat.mul_div_cancel' hbd
              dsimp only at heq
              rw [← h1, ← h2, heq]
            have hmaps : (A.filter (p ∣ ·)).image (fun q => q / p) ⊆ Finset.Icc 1 (N / p) := by
              intro m hm
              rw [Finset.mem_image] at hm
              obtain ⟨q, hq, rfl⟩ := hm
              rw [Finset.mem_filter] at hq
              have hq_mem := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq.1).1)
              have hq_pos : 0 < q := by omega
              rw [Finset.mem_Icc]
              exact ⟨Nat.div_pos (Nat.le_of_dvd hq_pos hq.2) hp_pos, Nat.div_le_div_right hq_mem.2⟩
            calc ∑ q ∈ A.filter (p ∣ ·), ((q / p : ℕ) : ℝ)
                = ∑ m ∈ (A.filter (p ∣ ·)).image (fun q => q / p), (m : ℝ) := by
                  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
              _ ≤ ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.cast_nonneg _)
    have hinner_tri : ∀ p ∈ Pset,
        2 * ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) ≤ Q ^ 2 * (1 / (p : ℝ) ^ 2) + Q / (p : ℝ) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; positivity
      have htri_nat : 2 * ∑ m ∈ Finset.Icc 1 (N / p), m = (N / p) * (N / p + 1) := by
        have hI : ∀ k : ℕ, 2 * ∑ m ∈ Finset.Icc 1 k, m = k * (k + 1) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp), mul_add, ih]; ring
        exact hI (N / p)
      have htri : (2 : ℝ) * ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) =
          ((N / p : ℕ) : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by
        have h := congrArg (fun x : ℕ => (x : ℝ)) htri_nat
        push_cast at h
        exact h
      rw [htri]
      have hNp : ((N / p : ℕ) : ℝ) ≤ Q / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : ((N / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N p
        exact h1.trans (Nat.floor_le (by linarith))
      have hNp0 : (0 : ℝ) ≤ ((N / p : ℕ) : ℝ) := Nat.cast_nonneg _
      have hQp0 : (0 : ℝ) ≤ Q / (p : ℝ) := by positivity
      calc ((N / p : ℕ) : ℝ) * (((N / p : ℕ) : ℝ) + 1)
          ≤ (Q / (p : ℝ)) * (Q / (p : ℝ) + 1) := by nlinarith
        _ = Q ^ 2 * (1 / (p : ℝ) ^ 2) + Q / (p : ℝ) := by ring
    have hinv_sum : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.sqrt Q := by
      let M := ⌊Real.sqrt Q⌋₊
      have hsplit : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) =
          ∑ p ∈ Pset.filter (· ≤ M), (1 : ℝ) / (p : ℝ) +
          ∑ p ∈ Pset.filter (fun p => ¬ p ≤ M), (1 : ℝ) / (p : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Pset (· ≤ M)]
      rw [hsplit]
      have hpart1 : ∑ p ∈ Pset.filter (· ≤ M), (1 : ℝ) / (p : ℝ) ≤ Real.sqrt Q := by
        have hsub : Pset.filter (· ≤ M) ⊆ Finset.Icc 1 M := by
          intro p hp
          rw [Finset.mem_filter] at hp
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
          exact Finset.mem_Icc.mpr ⟨by omega, hp.2⟩
        calc ∑ p ∈ Pset.filter (· ≤ M), (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Pset.filter (· ≤ M), (1 : ℝ) := by
              apply Finset.sum_le_sum; intro p hp
              have h1 : (1 : ℝ) ≤ (p : ℝ) := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                exact_mod_cast (by omega : 1 ≤ p)
              exact div_le_one_of_le₀ h1 (by linarith)
          _ = ((Pset.filter (· ≤ M)).card : ℝ) := by simp
          _ ≤ ((Finset.Icc 1 M).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ = (M : ℝ) := by simp
          _ ≤ Real.sqrt Q := Nat.floor_le (Real.sqrt_nonneg Q)
      have hpart2 : ∑ p ∈ Pset.filter (fun p => ¬ p ≤ M), (1 : ℝ) / (p : ℝ) ≤ Real.sqrt Q := by
        have hsq_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
        have hsub : Pset.filter (fun p => ¬ p ≤ M) ⊆ Finset.Icc 1 N := by
          intro p hp
          have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          exact Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩
        calc ∑ p ∈ Pset.filter (fun p => ¬ p ≤ M), (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Pset.filter (fun p => ¬ p ≤ M), (1 : ℝ) / Real.sqrt Q := by
              apply Finset.sum_le_sum; intro p hp
              have hgt : M < p := not_le.mp (Finset.mem_filter.mp hp).2
              have hlt : Real.sqrt Q < (p : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
              exact one_div_le_one_div_of_le hsq_pos hlt.le
          _ = ((Pset.filter (fun p => ¬ p ≤ M)).card : ℝ) * (1 / Real.sqrt Q) := by simp
          _ ≤ (N : ℝ) * (1 / Real.sqrt Q) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hc : (Pset.filter (fun p => ¬ p ≤ M)).card ≤ N := by
                simpa using Finset.card_le_card hsub
              exact_mod_cast hc
          _ ≤ Q * (1 / Real.sqrt Q) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
          _ = Real.sqrt Q := by
              field_simp [hsq_pos.ne']
              exact (Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Q)).symm
      linarith
    calc 2 * ∑ q ∈ A, ∑ p ∈ q.primeFactors, (q : ℝ) / (p : ℝ)
        ≤ 2 * ∑ p ∈ Pset, ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) := by linarith
      _ = ∑ p ∈ Pset, 2 * ∑ m ∈ Finset.Icc 1 (N / p), (m : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ Pset, (Q ^ 2 * (1 / (p : ℝ) ^ 2) + Q / (p : ℝ)) := Finset.sum_le_sum hinner_tri
      _ = Q ^ 2 * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 + Q * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ Q ^ 2 * 0.085 + Q * (2 * Real.sqrt Q) := by
          have hsq_le := odd_ge7_inv_sq_sum N
          nlinarith [sq_nonneg Q]
      _ = 0.085 * Q ^ 2 + 2 * Q * Real.sqrt Q := by ring
  have hsqrt_le : 2 * Q * Real.sqrt Q ≤ 0.002 * Q ^ 2 := by
    have h1000 : (1000 : ℝ) ≤ Real.sqrt Q := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
    nlinarith
  nlinarith

/-! ## Section 2: Weight estimates, Chebyshev prime sums, and clean Guinand-Weil -/

noncomputable def H (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))

lemma H_pos {x : ℝ} (hx : 0 < x) : 0 < H x := by
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : 0 < 1 - Real.exp (-x) := by linarith
  exact neg_pos.mpr (Real.log_neg h0 (by linarith [Real.exp_pos (-x)]))

lemma H_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : H y ≤ H x := by
  have hy : 0 < y := hx.trans_le hxy
  have he : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have h0 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hl := Real.log_le_log h0 (show 1 - Real.exp (-x) ≤ 1 - Real.exp (-y) by linarith)
  unfold H; linarith

lemma H_le_log_one_add_inv {x : ℝ} (hx : 0 < x) : H x ≤ Real.log (1 + 1 / x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hexp
  have hsub : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
    linarith
  have hpos : 0 < x / (1 + x) := by positivity
  have hl := Real.log_le_log hpos hsub
  have hinv_eq : (x / (1 + x))⁻¹ = 1 + 1 / x := by field_simp; ring
  unfold H
  rw [← hinv_eq, Real.log_inv]
  linarith

noncomputable def gwWeight (η h y : ℝ) : ℝ :=
  y * ∫ u in Set.Icc η 2, Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1)

private lemma ratio_eq (z x : ℝ) :
    Real.sinh (z - x) / (Real.cosh z - 1) =
      Real.exp (-x) * (1 - Real.exp (-(2 * (z - x)))) / (1 - Real.exp (-z)) ^ 2 := by
  have hc : Real.cosh z - 1 = Real.exp z / 2 * (1 - Real.exp (-z)) ^ 2 := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring
  have hs : Real.sinh (z - x) = Real.exp z / 2 * (Real.exp (-x) * (1 - Real.exp (-(2 * (z - x))))) := by
    rw [Real.sinh_eq, show -(2 * (z - x)) = -(z - x) + -(z - x) by ring]
    simp only [Real.exp_add, Real.exp_neg, Real.exp_sub]
    field_simp
  rw [hc, hs, mul_div_mul_left _ _ (by positivity)]

private lemma ratio_bound {z v : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sinh (z - v * z) / (Real.cosh z - 1) ≤ 4 * Real.exp (-(v * z)) + 18 * (1 - v) / (Real.exp z - 1) := by
  rw [ratio_eq]
  let A := Real.exp z
  have hA : 1 < A := Real.one_lt_exp_iff.mpr hz
  have hzA : z ≤ A - 1 := by linarith [Real.add_one_le_exp z]
  have ht : 0 ≤ z - v * z := by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hz.le]
  have hn : 0 ≤ 1 - Real.exp (-(2 * (z - v * z))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1 : 1 - Real.exp (-(2 * (z - v * z))) ≤ 1 := by linarith [Real.exp_pos (-(2 * (z - v * z)))]
  have h2 : 1 - Real.exp (-(2 * (z - v * z))) ≤ 2 * (z - v * z) := by
    linarith [Real.add_one_le_exp (-(2 * (z - v * z)))]
  have h3 : Real.exp (-(v * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos : 0 < Real.exp z - 1 := sub_pos.mpr hA
  by_cases hz1 : 1 ≤ z
  · have hA2 : 2 ≤ A := by linarith
    have he : Real.exp (-z) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hA2
    have hd : 1 / 4 ≤ (1 - Real.exp (-z)) ^ 2 := by
      nlinarith [Real.exp_pos (-z)]
    apply le_trans _ (le_add_of_nonneg_right (div_nonneg (by linarith) hpos.le))
    apply (div_le_iff₀ (by linarith : 0 < (1 - Real.exp (-z)) ^ 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(v * z))).le,
      mul_le_mul_of_nonneg_left hd (Real.exp_pos (-(v * z))).le]
  · have hA3 : A ≤ 3 := (Real.exp_le_exp.mpr (le_of_not_ge hz1)).trans Real.exp_one_lt_three.le
    have he : (1 - Real.exp (-z)) ^ 2 = (A - 1) ^ 2 / A ^ 2 := by
      rw [Real.exp_neg]; dsimp [A]; field_simp
    rw [he, div_div_eq_mul_div]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    change _ ≤ 18 * (1 - v) / (A - 1)
    have hd : 0 < A - 1 := by linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) hd]
    have hn2 := (mul_le_of_le_one_left hn h3).trans h2
    have hA9 : A ^ 2 ≤ 9 := by nlinarith
    have hh := mul_le_mul hn2 hA9 (sq_nonneg A) (by linarith : 0 ≤ 2 * (z - v * z))
    have hy := mul_le_mul_of_nonneg_left hzA (by linarith : 0 ≤ 18 * (1 - v))
    nlinarith [mul_le_mul_of_nonneg_right hh hd.le, mul_le_mul_of_nonneg_right hy hd.le]

private lemma ratio_sub_exp_abs {z v : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |Real.sinh (z - v * z) / (Real.cosh z - 1) - Real.exp (-(v * z))| ≤ 18 / (Real.exp z - 1) := by
  have hA : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have hpos : 0 < Real.exp z - 1 := sub_pos.mpr hA
  by_cases hz1 : 1 ≤ z
  · rw [ratio_eq]
    have hden_pos : 0 < (1 - Real.exp (-z)) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hdiff : Real.exp (-(v * z)) * (1 - Real.exp (-(2 * (z - v * z)))) / (1 - Real.exp (-z)) ^ 2 -
        Real.exp (-(v * z)) =
        Real.exp (-(v * z)) * (2 * Real.exp (-z) - Real.exp (-(2 * z)) - Real.exp (-(2 * (z - v * z)))) /
          (1 - Real.exp (-z)) ^ 2 := by
      have hsq : Real.exp (-z) ^ 2 = Real.exp (-(2 * z)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hsq, div_sub' hden_pos.ne']
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    have hd : 1 / 4 ≤ (1 - Real.exp (-z)) ^ 2 := by
      have hA2 : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      have he : Real.exp (-z) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hA2
      nlinarith [Real.exp_pos (-z)]
    have hnum : |Real.exp (-(v * z)) * (2 * Real.exp (-z) - Real.exp (-(2 * z)) - Real.exp (-(2 * (z - v * z))))| ≤
        3 * Real.exp (-z) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hterm1 : 0 ≤ 2 * Real.exp (-z) - Real.exp (-(2 * z)) := by
        have : Real.exp (-(2 * z)) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-z)]
      have hterm2 : 0 ≤ Real.exp (-(2 * (z - v * z))) := Real.exp_nonneg _
      have habs : |2 * Real.exp (-z) - Real.exp (-(2 * z)) - Real.exp (-(2 * (z - v * z)))| ≤
          2 * Real.exp (-z) + Real.exp (-(2 * (z - v * z))) := by
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-(2 * z))]
      calc Real.exp (-(v * z)) * |2 * Real.exp (-z) - Real.exp (-(2 * z)) - Real.exp (-(2 * (z - v * z)))|
          ≤ Real.exp (-(v * z)) * (2 * Real.exp (-z) + Real.exp (-(2 * (z - v * z)))) :=
            mul_le_mul_of_nonneg_left habs (Real.exp_nonneg _)
        _ = 2 * Real.exp (-(v * z) + -z) + Real.exp (-(v * z) + -(2 * (z - v * z))) := by
            rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(v * z))) 2, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        _ ≤ 2 * Real.exp (-z) + Real.exp (-z) := by
            have h1 : -(v * z) + -z ≤ -z := by nlinarith
            have h2 : -(v * z) + -(2 * (z - v * z)) ≤ -z := by nlinarith
            linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
        _ = 3 * Real.exp (-z) := by ring
    have hdiv_le : 3 * Real.exp (-z) / (1 - Real.exp (-z)) ^ 2 ≤ 12 * Real.exp (-z) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [Real.exp_pos (-z)]
    have hexp_le : 12 * Real.exp (-z) ≤ 18 / (Real.exp z - 1) := by
      rw [Real.exp_neg, le_div_iff₀ hpos]
      have hmul : (Real.exp z)⁻¹ * Real.exp z = 1 := inv_mul_cancel₀ (Real.exp_pos z).ne'
      have hinv_pos : 0 < (Real.exp z)⁻¹ := inv_pos.mpr (Real.exp_pos z)
      nlinarith
    exact ((div_le_div_of_nonneg_right hnum hden_pos.le).trans hdiv_le).trans hexp_le
  · have hnonneg1 : 0 ≤ Real.sinh (z - v * z) / (Real.cosh z - 1) :=
      div_nonneg (Real.sinh_nonneg_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hz.le]))
        (sub_nonneg.mpr (Real.one_le_cosh z))
    have hnonneg2 : 0 ≤ Real.exp (-(v * z)) := Real.exp_nonneg _
    have hlt1 : z < 1 := lt_of_not_ge hz1
    have hA3 : Real.exp z ≤ 3 := (Real.exp_le_exp.mpr hlt1.le).trans Real.exp_one_lt_three.le
    have hbound1 : Real.sinh (z - v * z) / (Real.cosh z - 1) ≤ 18 / (Real.exp z - 1) := by
      rw [ratio_eq]
      have he : (1 - Real.exp (-z)) ^ 2 = (Real.exp z - 1) ^ 2 / (Real.exp z) ^ 2 := by
        rw [Real.exp_neg]; field_simp
      rw [he, div_div_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      have ht : 0 ≤ z - v * z := by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hz.le]
      have hn : 0 ≤ 1 - Real.exp (-(2 * (z - v * z))) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h2 : 1 - Real.exp (-(2 * (z - v * z))) ≤ 2 * (z - v * z) := by
        linarith [Real.add_one_le_exp (-(2 * (z - v * z)))]
      have h3 : Real.exp (-(v * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hzA : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
      have hA9 : (Real.exp z) ^ 2 ≤ 9 := by nlinarith
      have hzv : 2 * (z - v * z) ≤ 2 * z := by nlinarith
      have hn2 : Real.exp (-(v * z)) * (1 - Real.exp (-(2 * (z - v * z)))) ≤ 2 * z :=
        ((mul_le_of_le_one_left hn h3).trans h2).trans hzv
      nlinarith [mul_le_mul hn2 hA9 (sq_nonneg (Real.exp z)) (by linarith : 0 ≤ 2 * z)]
    have hbound2 : Real.exp (-(v * z)) ≤ 18 / (Real.exp z - 1) := by
      have h1 : Real.exp (-(v * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [le_div_iff₀ hpos]; nlinarith
    rw [abs_le]; constructor <;> linarith

private lemma deriv_negH (h u : ℝ) (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => -H (h * u) / h) (1 / (Real.exp (h * u) - 1)) u := by
  have hpos := mul_pos hh hu
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
  have hex := Real.one_lt_exp_iff.mpr hpos
  have hd := (((((hasDerivAt_id u).const_mul h).neg.exp).const_sub 1).log hn.ne' |>.div_const h)
  unfold H
  simp only [neg_neg]
  apply hd.congr_deriv
  dsimp
  rw [Real.exp_neg]
  field_simp

lemma gwWeight_nonneg {η h y : ℝ} (hy : 0 ≤ y) (hyh : y ≤ h) (hη : 0 < η) :
    0 ≤ gwWeight η h y := by
  apply mul_nonneg hy
  apply setIntegral_nonneg measurableSet_Icc
  intro u hu
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr hyh) (hη.le.trans hu.1)))
    (sub_nonneg.mpr (Real.one_le_cosh _))

lemma gwWeight_bound {η h y : ℝ} (hh : 0 < h) (hy : 0 < y) (hyh : y ≤ h)
    (hη : 0 < η) (hη2 : η ≤ 2) :
    gwWeight η h y ≤ 4 * Real.exp (-(η * y)) + 18 * (y / h) * (1 - y / h) * H (η * h) := by
  let a := 18 * (1 - y / h)
  let A := fun u : ℝ => -4 * Real.exp (-(y * u)) / y + a * (-H (h * u) / h)
  let f := fun u : ℝ => 4 * Real.exp (-(y * u)) + a / (Real.exp (h * u) - 1)
  have hA (u : ℝ) (hu : 0 < u) : HasDerivAt A (f u) u := by
    have hd := ((((((hasDerivAt_id u).const_mul y).neg.exp).const_mul (-4)).div_const y).add
      ((deriv_negH h u hh hu).const_mul a))
    apply hd.congr_deriv
    dsimp [f]
    field_simp
  have hd (u : ℝ) (hu : u ∈ Set.Icc η 2) : 0 < Real.cosh (h * u) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh (hη.trans_le hu.1)).ne')
  have hint : IntegrableOn (fun u : ℝ => Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1)) (Set.Icc η 2) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu => (hd u hu).ne')).integrableOn_Icc
  have hepos (u : ℝ) (hu : u ∈ Set.Icc η 2) : 0 < Real.exp (h * u) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hh (hη.trans_le hu.1)))
  have hf : ContinuousOn f (Set.Icc η 2) := by
    intro u hu
    have hn := (hepos u hu).ne'
    unfold f
    fun_prop
  have hm : (∫ u in Set.Icc η 2, Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1)) ≤
      ∫ u in Set.Icc η 2, f u := by
    apply setIntegral_mono_on hint hf.integrableOn_Icc measurableSet_Icc
    intro u hu
    have hh' := ratio_bound (mul_pos hh (hη.trans_le hu.1)) (div_nonneg hy.le hh.le)
      ((div_le_one hh).mpr hyh)
    rw [show y / h * (h * u) = y * u by field_simp] at hh'
    simpa [f, a, sub_mul] using hh'
  have hval : (∫ u in Set.Icc η 2, f u) = A 2 - A η := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hA u (hη.trans_le ((Set.uIcc_of_le hη2 ▸ hu).1)))
        (hf.intervalIntegrable_of_Icc hη2)]
  rw [hval] at hm
  have hposH : 0 ≤ H (h * 2) := (H_pos (by positivity)).le
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hh).mpr hyh))
  unfold gwWeight
  apply (mul_le_mul_of_nonneg_left hm hy.le).trans
  dsimp [A]
  rw [mul_comm η y, mul_comm η h]
  have ht := mul_nonneg (div_nonneg (mul_nonneg hy.le ha) hh.le) hposH
  dsimp [a] at *
  field_simp at ht ⊢
  nlinarith [Real.exp_pos (-(y * 2))]

lemma gwWeight_sub_exp_abs {η h y : ℝ} (hh : 0 < h) (hy : 0 < y) (hyh : y ≤ h)
    (hη : 0 < η) (hη2 : η ≤ 2) :
    |gwWeight η h y - Real.exp (-(η * y))| ≤ Real.exp (-(2 * y)) + 18 * (y / h) * H (η * h) := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc η 2) : 0 < Real.cosh (h * u) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh (hη.trans_le hu.1)).ne')
  have hepos (u : ℝ) (hu : u ∈ Set.Icc η 2) : 0 < Real.exp (h * u) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hh (hη.trans_le hu.1)))
  have hint1 : IntegrableOn (fun u : ℝ => Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1)) (Set.Icc η 2) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu => (hd u hu).ne')).integrableOn_Icc
  have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-(y * u))) (Set.Icc η 2) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(y * u)))).continuousOn.integrableOn_Icc
  have hint3 : IntegrableOn (fun u : ℝ => 18 / (Real.exp (h * u) - 1)) (Set.Icc η 2) := by
    apply ContinuousOn.integrableOn_Icc
    intro u hu; have hn := (hepos u hu).ne'; fun_prop
  have hexp_int : y * ∫ u in Set.Icc η 2, Real.exp (-(y * u)) = Real.exp (-(η * y)) - Real.exp (-(2 * y)) := by
    have hA (u : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-(y * u)) / y) (Real.exp (-(y * u))) u := by
      have hd' : HasDerivAt (fun u : ℝ => -(y * u)) (-y) u := by
        simpa [neg_mul] using (hasDerivAt_id u).const_mul (-y)
      have hd'' := (hd'.exp.neg).div_const y
      apply hd''.congr_deriv
      field_simp
    have hval : (∫ u in Set.Icc η 2, Real.exp (-(y * u))) =
        (-Real.exp (-(y * 2)) / y) - (-Real.exp (-(y * η)) / y) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hA u)
          ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(y * u)))).continuousOn.intervalIntegrable_of_Icc hη2)]
    rw [hval]; field_simp; ring
  have h18_int : ∫ u in Set.Icc η 2, 18 / (Real.exp (h * u) - 1) =
      18 * (H (η * h) - H (2 * h)) / h := by
    have hA (u : ℝ) (hu : 0 < u) : HasDerivAt (fun u : ℝ => 18 * (-H (h * u) / h)) (18 / (Real.exp (h * u) - 1)) u := by
      have hd' := (deriv_negH h u hh hu).const_mul 18
      apply hd'.congr_deriv; ring
    have hf : ContinuousOn (fun u : ℝ => 18 / (Real.exp (h * u) - 1)) (Set.Icc η 2) := by
      intro u hu; have hn := (hepos u hu).ne'; fun_prop
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hA u (hη.trans_le ((Set.uIcc_of_le hη2 ▸ hu).1)))
        (hf.intervalIntegrable_of_Icc hη2)]
    rw [mul_comm h 2, mul_comm h η]; ring
  have hrew : gwWeight η h y - Real.exp (-(η * y)) =
      -Real.exp (-(2 * y)) + y * ∫ u in Set.Icc η 2,
        (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u))) := by
    unfold gwWeight
    rw [integral_sub hint1 hint2, mul_sub, hexp_int]
    ring
  rw [hrew]
  have habs_int : |∫ u in Set.Icc η 2,
      (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u)))| ≤
      ∫ u in Set.Icc η 2, 18 / (Real.exp (h * u) - 1) := by
    calc |∫ u in Set.Icc η 2,
            (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u)))|
        ≤ ∫ u in Set.Icc η 2,
            |Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Icc η 2, 18 / (Real.exp (h * u) - 1) := by
          apply setIntegral_mono_on (hint1.sub hint2).abs hint3 measurableSet_Icc
          intro u hu
          have hh' := ratio_sub_exp_abs (mul_pos hh (hη.trans_le hu.1)) (div_nonneg hy.le hh.le)
            ((div_le_one hh).mpr hyh)
          rw [show y / h * (h * u) = y * u by field_simp] at hh'
          simpa [sub_mul] using hh'
  have hH2 : 0 ≤ H (2 * h) := (H_pos (by positivity)).le
  calc |-Real.exp (-(2 * y)) + y * ∫ u in Set.Icc η 2,
          (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u)))|
      ≤ |-Real.exp (-(2 * y))| + |y * ∫ u in Set.Icc η 2,
          (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u)))| :=
        abs_add_le _ _
    _ = Real.exp (-(2 * y)) + y * |∫ u in Set.Icc η 2,
          (Real.sinh ((h - y) * u) / (Real.cosh (h * u) - 1) - Real.exp (-(y * u)))| := by
        rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hy]
    _ ≤ Real.exp (-(2 * y)) + y * (18 * (H (η * h) - H (2 * h)) / h) := by
        rw [← h18_int]; gcongr
    _ ≤ Real.exp (-(2 * y)) + 18 * (y / h) * H (η * h) := by
        have : y * (18 * (H (η * h) - H (2 * h)) / h) = 18 * (y / h) * H (η * h) - 18 * (y / h) * H (2 * h) := by ring
        rw [this]
        have : 0 ≤ 18 * (y / h) * H (2 * h) := by positivity
        linarith

/-! ### Chebyshev prime sums -/

noncomputable def primeIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime

lemma mem_primeIoc {a b : ℝ} {p : ℕ} :
    p ∈ primeIoc a b ↔ p.Prime ∧ a < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b := by
  simp only [primeIoc, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have he1 : Real.exp a < (p : ℝ) := (Nat.floor_lt (Real.exp_pos a).le).mp h1
    have he2 : (p : ℝ) ≤ Real.exp b := (Nat.le_floor_iff (Real.exp_pos b).le).mp h2
    exact ⟨hp, (Real.lt_log_iff_exp_lt hp0).mpr he1, (Real.log_le_iff_le_exp hp0).mpr he2⟩
  · rintro ⟨hp, h1, h2⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have he1 : Real.exp a < (p : ℝ) := (Real.lt_log_iff_exp_lt hp0).mp h1
    have he2 : (p : ℝ) ≤ Real.exp b := (Real.log_le_iff_le_exp hp0).mp h2
    exact ⟨⟨(Nat.floor_lt (Real.exp_pos a).le).mpr he1, (Nat.le_floor_iff (Real.exp_pos b).le).mpr he2⟩, hp⟩

private lemma theta_int {A B : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t => (t ^ 2)⁻¹ * Chebyshev.theta t) (Set.Icc A B) := by
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : Chebyshev.theta t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp_rw [he]
  apply integrableOn_mul_sum_Icc
  · positivity
  · apply ContinuousOn.integrableOn_Icc
    intro t ht
    have hn : t ≠ 0 := (hA.trans_le ht.1).ne'
    fun_prop (disch := positivity)

lemma sum_log_div_prime {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ primeIoc a b, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 4 * (1 + b - a) := by
  let A := Real.exp a
  let B := Real.exp b
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hAB : A ≤ B := Real.exp_le_exp.mpr hab
  let c := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  let f := fun t : ℝ => t⁻¹
  have hd (t : ℝ) (ht : t ∈ Set.Icc A B) : HasDerivAt f (-(t ^ 2)⁻¹) t := by
    simpa [f] using hasDerivAt_inv (hA.trans_le ht.1).ne'
  have hi : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc A B) := by
    intro t ht; have hn : t ≠ 0 := (hA.trans_le ht.1).ne'; fun_prop (disch := positivity)
  have ha := sum_mul_eq_sub_sub_integral_mul c hA.le hAB (f := f)
    (fun t ht => (hd t ht).differentiableAt)
    ((hi.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc)
  simp_rw [he] at ha
  have ee : (∫ t in Set.Ioc A B, deriv f t * Chebyshev.theta t) =
      -(∫ t in Set.Ioc A B, (t ^ 2)⁻¹ * Chebyshev.theta t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht; dsimp only; rw [(hd t (Set.Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [ee, sub_neg_eq_add] at ha
  have hsum : (∑ p ∈ primeIoc a b, Real.log (p : ℝ) / (p : ℝ)) =
      ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k := by
    unfold primeIoc; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun p _ => by by_cases hp : Nat.Prime p <;> simp [hp, c, f, div_eq_mul_inv, mul_comm])
  have hθ := Chebyshev.theta_le_log4_mul_x hB.le
  have hθB : f B * Chebyshev.theta B ≤ Real.log 4 := by
    simpa [f, ← mul_assoc, hB.ne', mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr hB.le)
  have hθA : 0 ≤ f A * Chebyshev.theta A :=
    mul_nonneg (inv_nonneg.mpr hA.le) (Chebyshev.theta_nonneg _)
  have hir : ContinuousOn (fun t : ℝ => Real.log 4 * t⁻¹) (Set.Icc A B) := by
    intro t ht; have hn : t ≠ 0 := (hA.trans_le ht.1).ne'; fun_prop (disch := positivity)
  have hcomp : (∫ t in Set.Ioc A B, (t ^ 2)⁻¹ * Chebyshev.theta t) ≤
      ∫ t in Set.Ioc A B, Real.log 4 * t⁻¹ := by
    apply setIntegral_mono_on ((theta_int hA).mono_set Set.Ioc_subset_Icc_self)
      (hir.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    have hp := hA.trans ht.1
    have hm := Chebyshev.theta_le_log4_mul_x hp.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]
  have ei : (∫ t in Set.Ioc A B, Real.log 4 * t⁻¹) = Real.log 4 * (b - a) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_inv (by rw [Set.uIcc_of_le hAB]; exact fun h => (not_le.mpr hA) h.1),
      Real.log_div hB.ne' hA.ne']
    simp [A, B]
  rw [hsum, ha]
  linarith [ei]

lemma sum_inv_prime {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ p ∈ primeIoc a b, (p : ℝ)⁻¹ ≤ Real.log 4 * (1 + b - a) / a := by
  rw [le_div_iff₀ ha, Finset.sum_mul]
  apply le_trans _ (sum_log_div_prime hab)
  apply Finset.sum_le_sum
  intro p hp
  have hl := (mem_primeIoc.mp hp).2.1.le
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hl (by positivity)

lemma sum_log_sq_div_prime {h : ℝ} (hh : 0 < h) :
    ∑ p ∈ primeIoc 0 h, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ Real.log 4 * h * (1 + h) := by
  calc ∑ p ∈ primeIoc 0 h, (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeIoc 0 h, h * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum; intro p hp
        have hmem := mem_primeIoc.mp hp
        have hl0 : 0 ≤ Real.log (p : ℝ) := hmem.2.1.le
        have hlh : Real.log (p : ℝ) ≤ h := hmem.2.2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hlh (div_nonneg hl0 hp0.le)
    _ = h * ∑ p ∈ primeIoc 0 h, Real.log (p : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ h * (Real.log 4 * (1 + h - 0)) :=
        mul_le_mul_of_nonneg_left (sum_log_div_prime hh.le) hh.le
    _ = Real.log 4 * h * (1 + h) := by ring

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

lemma sum_damped_inv_prime {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤ 4 * Real.log (1 / η) + 12 := by
  let S0 : Finset ℕ := S.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1)
  let S1 : Finset ℕ := S.filter (fun p : ℕ => 1 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 1 / η)
  let S2 : Finset ℕ := S.filter (fun p : ℕ => 1 / η < Real.log (p : ℝ))
  have hpart : ∑ p ∈ S, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) =
      ∑ p ∈ S0, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) +
      ∑ p ∈ S1, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) +
      ∑ p ∈ S2, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => Real.log (p : ℝ) ≤ 1)
      (f := fun p : ℕ => Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1))
      (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)
      (f := fun p : ℕ => Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ))).symm
    have hS1_eq : (S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1)).filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) = S1 := by
      ext p; simp [S1, not_le, and_assoc]
    have hS2_eq : (S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1)).filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1 / η) = S2 := by
      ext p; simp only [S2, Finset.mem_filter, not_le]
      have h1η : (1 : ℝ) ≤ 1 / η := (one_le_div hη).mpr hη1
      constructor
      · rintro ⟨⟨hp, _⟩, hgt⟩; exact ⟨hp, hgt⟩
      · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, lt_of_le_of_lt h1η hgt⟩, hgt⟩
    rw [h1, h2, hS1_eq, hS2_eq, add_assoc]
  rw [hpart]
  -- S0: only p = 2
  have hS0_sub : S0 ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpr := hS p hp.1
    have hlt3 : (p : ℝ) < 3 := by
      have hle : (p : ℝ) ≤ Real.exp 1 := (Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hp.2
      exact hle.trans_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
    have hp_lt3 : p < 3 := by exact_mod_cast hlt3
    have hp2 := hpr.two_le
    simp only [Finset.mem_singleton]; omega
  have hS0_bound : ∑ p ∈ S0, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤ 1 := by
    calc ∑ p ∈ S0, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ), Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS0_sub (fun _ _ _ => by positivity)
      _ = Real.exp (-(η * Real.log 2)) / 2 := by simp
      _ ≤ 1 / 2 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
      _ ≤ 1 := by norm_num
  -- S1: dyadic shells (2^k, 2^(k+1)] using Nat.find for strict left endpoint
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  let K := ⌊Real.log (1 / η) / Real.log 2⌋₊ + 1
  have h2K : 1 / η ≤ (2 : ℝ) ^ K := by
    have hlt : Real.log (1 / η) / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : Real.log (1 / η) < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp := Real.exp_le_exp.mpr hmul.le
    rw [Real.exp_log (by positivity : (0 : ℝ) < 1 / η)] at hexp
    have hpow : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [← hpow] at hexp
  have hS1_sub : S1 ⊆ (Finset.range K).biUnion (fun k => primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpr := hS p hp.1
    have hgt1 : 1 < Real.log (p : ℝ) := hp.2.1
    have hleη : Real.log (p : ℝ) ≤ 1 / η := hp.2.2
    have hex : ∃ k : ℕ, Real.log (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      refine ⟨K, hleη.trans (h2K.trans ?_)⟩
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
    let k := Nat.find hex
    have hk_spec : Real.log (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_gt : (2 : ℝ) ^ k < Real.log (p : ℝ) := by
      cases hk : k with
      | zero => simpa using hgt1
      | succ j =>
        have hnot := Nat.find_min hex (show j < k by omega)
        exact lt_of_not_ge hnot
    have hk_lt : k < K := by
      by_contra hge
      push Not at hge
      have hpow_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
      linarith
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_range.mpr hk_lt, mem_primeIoc.mpr ⟨hpr, hk_gt, hk_spec⟩⟩
  have hS1_bound : ∑ p ∈ S1, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤
      4 * Real.log (1 / η) + 4 := by
    have h1 : ∑ p ∈ S1, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤
        ∑ p ∈ S1, (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum; intro p hp
      rw [div_eq_mul_inv]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith [(Finset.mem_filter.mp hp).2.1])
    have h2 : ∑ p ∈ S1, (p : ℝ)⁻¹ ≤
        ∑ k ∈ Finset.range K, ∑ p ∈ primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (p : ℝ)⁻¹ := by
      calc ∑ p ∈ S1, (p : ℝ)⁻¹
          ≤ ∑ p ∈ (Finset.range K).biUnion (fun k => primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))), (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ k ∈ Finset.range K, ∑ p ∈ primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (p : ℝ)⁻¹ :=
            sum_biUnion_le_sum _ _ _ (fun _ => by positivity)
    have h3 : ∀ k ∈ Finset.range K,
        ∑ p ∈ primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (p : ℝ)⁻¹ ≤ 2 * Real.log 4 := by
      intro k _
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
      apply (sum_inv_prime h2k_pos hle).trans
      rw [div_le_iff₀ h2k_pos, pow_succ]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have h4 : ∑ k ∈ Finset.range K, ∑ p ∈ primeIoc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (p : ℝ)⁻¹ ≤
        (K : ℝ) * (2 * Real.log 4) := by
      calc _ ≤ ∑ _k ∈ Finset.range K, (2 * Real.log 4) := Finset.sum_le_sum h3
        _ = (K : ℝ) * (2 * Real.log 4) := by simp
    have hK_le : (K : ℝ) ≤ Real.log (1 / η) / Real.log 2 + 1 := by
      dsimp [K]; push_cast
      have hnonneg : 0 ≤ Real.log (1 / η) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div hη).mpr hη1)) hlog2_pos.le
      linarith [Nat.floor_le hnonneg]
    have hprod : (K : ℝ) * (2 * Real.log 4) ≤ 4 * Real.log (1 / η) + 4 := by
      have hlog4_pos : (0 : ℝ) < Real.log 4 := by rw [hlog4_eq]; linarith
      calc (K : ℝ) * (2 * Real.log 4)
          ≤ (Real.log (1 / η) / Real.log 2 + 1) * (2 * Real.log 4) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 4 * Real.log (1 / η) + 4 * Real.log 2 := by
            rw [hlog4_eq]; field_simp [hlog2_pos.ne']; ring
        _ ≤ 4 * Real.log (1 / η) + 4 := by linarith
    linarith
  -- S2: dyadic shells (2^m / η, 2^(m+1) / η]
  let M := S2.sup id + 1
  have hS2_sub : S2 ⊆ (Finset.range M).biUnion (fun m => primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpr := hS p hp.1
    have hgt : 1 / η < Real.log (p : ℝ) := hp.2
    have hp_le_M : p < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_filter.mpr hp))
    have hlog_le : Real.log (p : ℝ) ≤ (2 : ℝ) ^ M / η := by
      have h1 : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by exact_mod_cast hpr.pos)).trans (by linarith)
      have h2 : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M.le
      have h3 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have h4 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ M / η := (le_div_iff₀ hη).mpr (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M])
      linarith
    have hex : ∃ m : ℕ, Real.log (p : ℝ) ≤ (2 : ℝ) ^ (m + 1) / η :=
      ⟨M, hlog_le.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ M)) hη.le)⟩
    let m := Nat.find hex
    have hm_spec : Real.log (p : ℝ) ≤ (2 : ℝ) ^ (m + 1) / η := Nat.find_spec hex
    have hm_gt : (2 : ℝ) ^ m / η < Real.log (p : ℝ) := by
      cases hm : m with
      | zero => simpa using hgt
      | succ j =>
        have hnot := Nat.find_min hex (show j < m by omega)
        exact lt_of_not_ge hnot
    have hm_lt : m < M := by
      by_contra hge
      push Not at hge
      have hpow_le : (2 : ℝ) ^ M / η ≤ (2 : ℝ) ^ m / η :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hge) hη.le
      linarith
    rw [Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr hm_lt, mem_primeIoc.mpr ⟨hpr, hm_gt, hm_spec⟩⟩
  have hS2_bound : ∑ p ∈ S2, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤ 7 := by
    have hbi : ∑ p ∈ S2, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤
        ∑ m ∈ Finset.range M, ∑ p ∈ primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η),
          Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by
      calc _ ≤ ∑ p ∈ (Finset.range M).biUnion (fun m => primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η)),
              Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
        _ ≤ _ := sum_biUnion_le_sum _ _ _ (fun _ => by positivity)
    have hshell : ∀ m ∈ Finset.range M,
        ∑ p ∈ primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η),
          Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) ≤ (1 / 2 : ℝ) ^ m * (2 * Real.log 4) := by
      intro m _
      have ha_pos : (0 : ℝ) < (2 : ℝ) ^ m / η := by positivity
      have ha_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m / η := by
        rw [one_le_div hη]
        exact hη1.trans (one_le_pow₀ (by norm_num))
      have hab : (2 : ℝ) ^ m / η ≤ (2 : ℝ) ^ (m + 1) / η :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) hη.le
      have hexp_le : Real.exp (-((2 : ℝ) ^ m)) ≤ (1 / 2 : ℝ) ^ m := by
        have h2m : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.lt_two_pow_self (n := m))
        have h1 : Real.exp (-((2 : ℝ) ^ m)) ≤ Real.exp (-((m : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-((m : ℝ))) = (Real.exp (-1)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_nonneg _) h3 m)
      calc ∑ p ∈ primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η),
              Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)
          ≤ ∑ p ∈ primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η),
              (1 / 2 : ℝ) ^ m * (p : ℝ)⁻¹ := by
            apply Finset.sum_le_sum; intro p hp
            have hgt := (mem_primeIoc.mp hp).2.1
            have hmul : (2 : ℝ) ^ m ≤ η * Real.log (p : ℝ) := by
              have := (div_lt_iff₀ hη).mp hgt; linarith
            have he := (Real.exp_le_exp.mpr (neg_le_neg hmul)).trans hexp_le
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right he (by positivity)
        _ = (1 / 2 : ℝ) ^ m * ∑ p ∈ primeIoc ((2 : ℝ) ^ m / η) ((2 : ℝ) ^ (m + 1) / η), (p : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) ^ m * (2 * Real.log 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply (sum_inv_prime ha_pos hab).trans
            rw [div_le_iff₀ ha_pos, pow_succ]
            have hsub : (2 : ℝ) ^ m * 2 / η - (2 : ℝ) ^ m / η = (2 : ℝ) ^ m / η := by ring
            rw [add_sub_assoc, hsub]
            nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hgeom : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 := by
      have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum
        (Finset.range M) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at H
      linarith
    calc ∑ p ∈ S2, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)
        ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * (2 * Real.log 4) :=
          hbi.trans (Finset.sum_le_sum hshell)
      _ = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * (2 * Real.log 4) := by rw [← Finset.sum_mul]
      _ ≤ 2 * (2 * Real.log 4) := mul_le_mul_of_nonneg_right hgeom (by rw [hlog4_eq]; positivity)
      _ ≤ 7 := by rw [hlog4_eq]; linarith
  linarith

/-! ### Prime-power deterministic costs -/

noncomputable def gwTerm (η h : ℝ) (n : ℕ) : ℝ :=
  gwWeight η h (Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) /
    (Real.log (n : ℝ) * Real.sqrt (n : ℝ))

private lemma gwTerm_prime_pow_le {η h : ℝ} {p r : ℕ} (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h)
    (hp : p.Prime) (hz : Real.log ((p : ℝ) ^ (r + 2)) ≤ h) :
    gwTerm η h (p ^ (r + 2)) ≤
      ((4 * Real.exp (-(η * Real.log (p : ℝ))) + 18 * (Real.log (p : ℝ) / h) * H (η * h)) / (p : ℝ)) *
        (3 / 4 : ℝ) ^ r := by
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh)).le
  let l := Real.log (p : ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  let m := (r : ℝ) + 2
  have hm : 1 ≤ m := by dsimp [m]; linarith [show (0 : ℝ) ≤ r by positivity]
  have hm0 : 0 < m := by linarith
  have hpm : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have he : Real.log ((p : ℝ) ^ (r + 2)) = m * l := by simp [Real.log_pow, m, l]
  rw [he] at hz
  have hv := div_nonneg (mul_pos hm0 hl).le hh.le
  have hle : Real.exp (-(η * (m * l))) ≤ Real.exp (-(η * l)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hη.le hl.le)])
  have hcoef : gwWeight η h (m * l) ≤ m * (4 * Real.exp (-(η * l)) + 18 * (l / h) * H (η * h)) := by
    have hg := gwWeight_bound hh (mul_pos hm0 hl) hz hη hη2
    have hsub : 1 - m * l / h ≤ 1 := by linarith
    have hcor := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hv) hH
    have heb := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-(η * l))).le
    linear_combination hg + 18 * hcor + 4 * hle + 4 * heb
  have hs : Real.sqrt (p : ℝ) ≥ 4 / 3 := by nlinarith [Real.sq_sqrt hp0.le, Real.sqrt_nonneg (p : ℝ)]
  have hroot := Real.sqrt_pos.mpr hp0
  have hr : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hroot (by norm_num)]; norm_num; linarith
  have hk := pow_le_pow_left₀ (inv_nonneg.mpr hroot.le) hr r
  let B := 4 * Real.exp (-(η * l)) + 18 * (l / h) * H (η * h)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsp : Real.sqrt ((p : ℝ) ^ (r + 2)) = (Real.sqrt (p : ℝ)) ^ (r + 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp0.le,
      ← Real.rpow_mul_natCast hp0.le, mul_comm]
  calc gwTerm η h (p ^ (r + 2))
      = gwWeight η h (m * l) / m / (Real.sqrt p ^ (r + 2)) := by
        unfold gwTerm
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, Nat.cast_pow, he, hsp]
        dsimp [l] at *
        field_simp
    _ ≤ B / (Real.sqrt p ^ (r + 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hm0).mpr (by simpa [B, mul_comm] using hcoef)
    _ = B / (p : ℝ) * ((Real.sqrt p)⁻¹) ^ r := by
        rw [pow_add, Real.sq_sqrt hp0.le, inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (div_nonneg hB hp0.le)

lemma powers_ge2_cost {η h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hh : 1 ≤ h) :
    ∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter (fun n => ¬ n.Prime), gwTerm η h n ≤
      64 * Real.log (1 / η) + 200 + 250 * H (η * h) := by
  have hh0 : 0 < h := by linarith
  have hη2 : η ≤ 2 := by linarith
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  let S := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter (fun n => ¬ n.Prime)
  let A := S.filter IsPrimePow
  let P := primeIoc 0 h
  let N := ⌊Real.exp h⌋₊
  have hrepr (n : ℕ) (hn : n ∈ A) : ∃ z : ℕ × ℕ, z ∈ P ×ˢ Finset.range (N + 1) ∧ z.1 ^ (z.2 + 2) = n := by
    obtain ⟨hnS, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hnS
    obtain ⟨p, hpn, k, hkn, hp, hkp, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have : k = 1 := by omega
      simp [this] at hpk
      exact hnP (hpk ▸ hp)
    refine ⟨(p, k - 2), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · apply mem_primeIoc.mpr
      refine ⟨hp, Real.log_pos (by exact_mod_cast hp.one_lt),
        (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr ?_⟩
      exact (Nat.cast_le.mpr (hpn.trans (Finset.mem_Icc.mp hnI).2)).trans (Nat.floor_le (Real.exp_pos _).le)
    · have hb : n ≤ N := (Finset.mem_Icc.mp hnI).2
      exact Finset.mem_range.mpr (by omega)
    · simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) : g' n ∈ P ×ˢ Finset.range (N + 1) := by simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 2) = n := by simpa [g', hn] using hg2 n hn
  let B (p : ℕ) := (4 * Real.exp (-(η * Real.log (p : ℝ))) + 18 * (Real.log (p : ℝ) / h) * H (η * h)) / (p : ℝ)
  have hb {p : ℕ} (hp : p ∈ P) : 0 ≤ B p := by
    have hl := (mem_primeIoc.mp hp).2.1
    dsimp [B]; positivity
  let G (z : ℕ × ℕ) := B z.1 * (3 / 4 : ℝ) ^ z.2
  have hg {z : ℕ × ℕ} (hz : z ∈ P ×ˢ Finset.range (N + 1)) : 0 ≤ G z :=
    mul_nonneg (hb (Finset.mem_product.mp hz).1) (by positivity)
  have hgeo : ∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r ≤ 4 := by
    have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum
      (Finset.range (N + 1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at H
    linarith
  have hS_eq_A : ∑ n ∈ S, gwTerm η h n = ∑ n ∈ A, gwTerm η h n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hnpp : ¬ IsPrimePow n := fun hpp => hnot (Finset.mem_filter.mpr ⟨hn, hpp⟩)
    simp [gwTerm, vonMangoldt_eq_zero_iff.mpr hnpp]
  have hA_le : ∑ n ∈ A, gwTerm η h n ≤ ∑ z ∈ P ×ˢ Finset.range (N + 1), G z := by
    have hinj : Set.InjOn g' (↑A : Set ℕ) := by
      intro a ha b hb heq
      rw [← hid ha, ← hid hb, heq]
    calc ∑ n ∈ A, gwTerm η h n
        ≤ ∑ n ∈ A, G (g' n) := by
          apply Finset.sum_le_sum; intro n hn
          have hmem' := hmem hn
          have hpr := (mem_primeIoc.mp (Finset.mem_product.mp hmem').1).1
          have hle_exp : (n : ℝ) ≤ Real.exp h :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2).trans
              (Nat.floor_le (Real.exp_pos _).le)
          have hlog_le : Real.log (((g' n).1 : ℝ) ^ ((g' n).2 + 2)) ≤ h := by
            have hcast : (((g' n).1 : ℝ) ^ ((g' n).2 + 2)) = (n : ℝ) := by exact_mod_cast hid hn
            rw [hcast]
            have hn0 : (0 : ℝ) < n := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1; positivity
            exact (Real.log_le_iff_le_exp hn0).mpr hle_exp
          have hpow := gwTerm_prime_pow_le hη hη2 hh0 hpr hlog_le
          rwa [hid hn] at hpow
      _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ z ∈ P ×ˢ Finset.range (N + 1), G z := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z hz _ => hg hz)
          intro z hz; rw [Finset.mem_image] at hz; obtain ⟨n, hn, rfl⟩ := hz; exact hmem hn
  have hprod_sum : ∑ z ∈ P ×ˢ Finset.range (N + 1), G z =
      (∑ p ∈ P, B p) * (∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
  have hB_sum : ∑ p ∈ P, B p ≤ 4 * (4 * Real.log (1 / η) + 12) + 18 * H (η * h) / h * (Real.log 4 * (1 + h)) := by
    have hsplit : ∑ p ∈ P, B p =
        4 * ∑ p ∈ P, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) +
        (18 * H (η * h) / h) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; dsimp [B]; ring
    rw [hsplit]
    have h1 := sum_damped_inv_prime hη hη1 P (fun p hp => (mem_primeIoc.mp hp).1)
    have h2 := sum_log_div_prime (a := 0) (b := h) hh0.le
    have h2' : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 4 * (1 + h) := by
      simpa [P] using h2
    have hcoef_nn : 0 ≤ 18 * H (η * h) / h := by positivity
    nlinarith
  have hlog4_lt : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h1h : (1 + h) / h ≤ 2 := by rw [div_le_iff₀ hh0]; linarith
  have hH_term : 18 * H (η * h) / h * (Real.log 4 * (1 + h)) ≤ 60 * H (η * h) := by
    have : 18 * H (η * h) / h * (Real.log 4 * (1 + h)) = 18 * Real.log 4 * ((1 + h) / h) * H (η * h) := by ring
    rw [this]
    have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hprod : 18 * Real.log 4 * ((1 + h) / h) ≤ 60 := by nlinarith
    nlinarith
  rw [hS_eq_A]
  calc ∑ n ∈ A, gwTerm η h n
      ≤ (∑ p ∈ P, B p) * (∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r) := hA_le.trans_eq hprod_sum
    _ ≤ (∑ p ∈ P, B p) * 4 := mul_le_mul_of_nonneg_left hgeo (Finset.sum_nonneg fun p hp => hb hp)
    _ ≤ 64 * Real.log (1 / η) + 200 + 250 * H (η * h) := by linarith

private lemma gwTerm_prime_pow_ge3_le {η h : ℝ} {p r : ℕ} (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h)
    (hp : p.Prime) (hz : Real.log ((p : ℝ) ^ (r + 3)) ≤ h) :
    gwTerm η h (p ^ (r + 3)) ≤
      ((4 + 18 * H (η * h)) / (p : ℝ) ^ (3 / 2 : ℝ)) * (3 / 4 : ℝ) ^ r := by
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh)).le
  let l := Real.log (p : ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast hp.one_lt)
  let m := (r : ℝ) + 3
  have hm : 1 ≤ m := by dsimp [m]; linarith [show (0 : ℝ) ≤ r by positivity]
  have hm0 : 0 < m := by linarith
  have hpm : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have he : Real.log ((p : ℝ) ^ (r + 3)) = m * l := by simp [Real.log_pow, m, l]
  rw [he] at hz
  have hle1 : Real.exp (-(η * (m * l))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le (mul_nonneg hm0.le hl.le)))
  have hv1 : m * l / h ≤ 1 := (div_le_one hh).mpr hz
  have hcoef : gwWeight η h (m * l) ≤ m * (4 + 18 * H (η * h)) := by
    have hg := gwWeight_bound hh (mul_pos hm0 hl) hz hη hη2
    have hsub : 1 - m * l / h ≤ 1 := by linarith [div_nonneg (mul_pos hm0 hl).le hh.le]
    have hprod1 : (m * l / h) * (1 - m * l / h) ≤ 1 := by
      nlinarith [div_nonneg (mul_pos hm0 hl).le hh.le]
    have hterm : 18 * (m * l / h) * (1 - m * l / h) * H (η * h) ≤ 18 * H (η * h) := by
      have : 18 * (m * l / h) * (1 - m * l / h) * H (η * h) = 18 * ((m * l / h) * (1 - m * l / h)) * H (η * h) := by ring
      rw [this]; nlinarith
    have h1 : 4 + 18 * H (η * h) ≤ m * (4 + 18 * H (η * h)) := by nlinarith
    linarith
  have hs : Real.sqrt (p : ℝ) ≥ 4 / 3 := by nlinarith [Real.sq_sqrt hp0.le, Real.sqrt_nonneg (p : ℝ)]
  have hroot := Real.sqrt_pos.mpr hp0
  have hr : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hroot (by norm_num)]; norm_num; linarith
  have hk := pow_le_pow_left₀ (inv_nonneg.mpr hroot.le) hr r
  have hsp : Real.sqrt ((p : ℝ) ^ (r + 3)) = (Real.sqrt (p : ℝ)) ^ (r + 3) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp0.le,
      ← Real.rpow_mul_natCast hp0.le, mul_comm]
  have hp32 : (Real.sqrt (p : ℝ)) ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp0.le]
    congr 1; norm_num
  calc gwTerm η h (p ^ (r + 3))
      = gwWeight η h (m * l) / m / (Real.sqrt p ^ (r + 3)) := by
        unfold gwTerm
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, Nat.cast_pow, he, hsp]
        dsimp [l] at *
        field_simp
    _ ≤ (4 + 18 * H (η * h)) / (Real.sqrt p ^ (r + 3)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hm0).mpr (by linarith)
    _ = (4 + 18 * H (η * h)) / (p : ℝ) ^ (3 / 2 : ℝ) * ((Real.sqrt p)⁻¹) ^ r := by
        rw [pow_add, hp32, inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

private lemma sum_inv_rpow_3_2 (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
  let N := P.sup id + 1
  have hsub : P ⊆ Finset.Icc 2 N := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hP p hp, Nat.le_succ_of_le (Finset.le_sup (f := id) hp)⟩
  have htele : ∀ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hposn : (0 : ℝ) < (n : ℝ) := by linarith
    have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hpos1
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hposn
    have hsq1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hpos1.le
    have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hposn.le
    have hle_s : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiff_id : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
      nlinarith [hsq1, hsqn]
    have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hdiff_ge : 1 / (2 * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hdiff_id, hsum_le, Real.sqrt_le_sqrt (show (n : ℝ) - 1 ≤ n by linarith)]
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hposn, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hcomb : 2 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
        2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)) := by
      field_simp [hs1.ne', hsn.ne']
    rw [hcomb, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      nlinarith [hsqn, hle_s, hs1, hsn]
    have hmul2 : 1 ≤ 2 * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))).mp hdiff_ge
      linarith
    nlinarith [mul_le_mul hmul1 hmul2 (by norm_num) hposn.le]
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)
      ≤ ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 2 N, 2 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum htele
    _ ≤ 2 := by
        rw [← Finset.mul_sum]
        have hIcc_eq : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by ext n; simp
        rw [hIcc_eq]
        by_cases hN : 2 ≤ N + 1
        · have hsum_tele : ∑ n ∈ Finset.Ico 2 (N + 1),
              (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
              1 / Real.sqrt ((2 : ℝ) - 1) - 1 / Real.sqrt ((N + 1 : ℕ) - 1) := by
            have h := Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / Real.sqrt ((n : ℝ) - 1))) hN
            have heq : ∑ n ∈ Finset.Ico 2 (N + 1),
                (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
                ∑ n ∈ Finset.Ico 2 (N + 1),
                (-(1 / Real.sqrt (((n + 1 : ℕ) : ℝ) - 1)) - -(1 / Real.sqrt ((n : ℝ) - 1))) := by
              apply Finset.sum_congr rfl; intro n _
              have hadd : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
              rw [hadd]; ring
            rw [heq, h]
            push_cast; ring
          rw [hsum_tele]
          have h1 : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
          rw [h1]
          have hnn : 0 ≤ 1 / Real.sqrt (((N + 1 : ℕ) : ℝ) - 1) := by positivity
          linarith
        · have : Finset.Ico 2 (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [this]; norm_num
    _ ≤ 4 := by norm_num

lemma powers_ge3_cost {η h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hh : 1 ≤ h) :
    ∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2),
      gwTerm η h n ≤ 100 + 300 * H (η * h) := by
  have hh0 : 0 < h := by linarith
  have hη2 : η ≤ 2 := by linarith
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  let S := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)
  let A := S.filter IsPrimePow
  let P := primeIoc 0 h
  let N := ⌊Real.exp h⌋₊
  have hrepr (n : ℕ) (hn : n ∈ A) : ∃ z : ℕ × ℕ, z ∈ P ×ˢ Finset.range (N + 1) ∧ z.1 ^ (z.2 + 3) = n := by
    obtain ⟨hnS, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnP, hnSq⟩ := Finset.mem_filter.mp hnS
    obtain ⟨p, hpn, k, hkn, hp, hkp, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 3 ≤ k := by
      by_contra hlt; push Not at hlt
      interval_cases k
      · simp at hpk; exact hnP (hpk ▸ hp)
      · exact hnSq ⟨p, hp, hpk.symm⟩
    refine ⟨(p, k - 3), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · apply mem_primeIoc.mpr
      refine ⟨hp, Real.log_pos (by exact_mod_cast hp.one_lt),
        (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr ?_⟩
      exact (Nat.cast_le.mpr (hpn.trans (Finset.mem_Icc.mp hnI).2)).trans (Nat.floor_le (Real.exp_pos _).le)
    · have hb : n ≤ N := (Finset.mem_Icc.mp hnI).2
      exact Finset.mem_range.mpr (by omega)
    · simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) : g' n ∈ P ×ˢ Finset.range (N + 1) := by simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 3) = n := by simpa [g', hn] using hg2 n hn
  let G (z : ℕ × ℕ) := ((4 + 18 * H (η * h)) / (z.1 : ℝ) ^ (3 / 2 : ℝ)) * (3 / 4 : ℝ) ^ z.2
  have hg {z : ℕ × ℕ} (hz : z ∈ P ×ˢ Finset.range (N + 1)) : 0 ≤ G z := by
    dsimp [G]; positivity
  have hgeo : ∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r ≤ 4 := by
    have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum
      (Finset.range (N + 1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at H
    linarith
  have hS_eq_A : ∑ n ∈ S, gwTerm η h n = ∑ n ∈ A, gwTerm η h n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hnpp : ¬ IsPrimePow n := fun hpp => hnot (Finset.mem_filter.mpr ⟨hn, hpp⟩)
    simp [gwTerm, vonMangoldt_eq_zero_iff.mpr hnpp]
  have hA_le : ∑ n ∈ A, gwTerm η h n ≤ ∑ z ∈ P ×ˢ Finset.range (N + 1), G z := by
    have hinj : Set.InjOn g' (↑A : Set ℕ) := by
      intro a ha b hb heq
      rw [← hid ha, ← hid hb, heq]
    calc ∑ n ∈ A, gwTerm η h n
        ≤ ∑ n ∈ A, G (g' n) := by
          apply Finset.sum_le_sum; intro n hn
          have hmem' := hmem hn
          have hpr := (mem_primeIoc.mp (Finset.mem_product.mp hmem').1).1
          have hle_exp : (n : ℝ) ≤ Real.exp h :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2).trans
              (Nat.floor_le (Real.exp_pos _).le)
          have hlog_le : Real.log (((g' n).1 : ℝ) ^ ((g' n).2 + 3)) ≤ h := by
            have hcast : (((g' n).1 : ℝ) ^ ((g' n).2 + 3)) = (n : ℝ) := by exact_mod_cast hid hn
            rw [hcast]
            have hn0 : (0 : ℝ) < n := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1; positivity
            exact (Real.log_le_iff_le_exp hn0).mpr hle_exp
          have hpow := gwTerm_prime_pow_ge3_le hη hη2 hh0 hpr hlog_le
          rwa [hid hn] at hpow
      _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ z ∈ P ×ˢ Finset.range (N + 1), G z := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z hz _ => hg hz)
          intro z hz; rw [Finset.mem_image] at hz; obtain ⟨n, hn, rfl⟩ := hz; exact hmem hn
  have hprod_sum : ∑ z ∈ P ×ˢ Finset.range (N + 1), G z =
      (4 + 18 * H (η * h)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)) *
        (∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r) := by
    rw [Finset.sum_product]
    simp_rw [G, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  have hp32 := sum_inv_rpow_3_2 P (fun p hp => (mem_primeIoc.mp hp).1.two_le)
  rw [hS_eq_A]
  calc ∑ n ∈ A, gwTerm η h n
      ≤ (4 + 18 * H (η * h)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)) *
          (∑ r ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ r) := hA_le.trans_eq hprod_sum
    _ ≤ (4 + 18 * H (η * h)) * 4 * 4 := by gcongr
    _ ≤ 100 + 300 * H (η * h) := by linarith

lemma sq_diff_cost {η h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hh : 1 ≤ h) :
    ∑ p ∈ primeIoc 0 (h / 2), |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ)) ≤
      2 + 50 * H (η * h) := by
  have hh0 : 0 < h := by linarith
  have hη2 : η ≤ 2 := by linarith
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  have hterm : ∀ p ∈ primeIoc 0 (h / 2),
      |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ)) ≤
      (1 / 2 : ℝ) * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) + (18 * H (η * h) / h) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hmem := mem_primeIoc.mp hp
    have hl0 : 0 < Real.log (p : ℝ) := hmem.2.1
    have hle : 2 * Real.log (p : ℝ) ≤ h := by linarith [hmem.2.2]
    have hsub := gwWeight_sub_exp_abs hh0 (by linarith) hle hη hη2
    have heq : -(η * (2 * Real.log (p : ℝ))) = -(2 * η * Real.log (p : ℝ)) := by ring
    rw [heq] at hsub
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hmem.1.one_le
    have hexp_le : Real.exp (-(2 * (2 * Real.log (p : ℝ)))) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have : Real.exp (-(2 * (2 * Real.log (p : ℝ)))) = (p : ℝ) ^ (-4 : ℝ) := by
        rw [Real.rpow_def_of_pos hp0]; congr 1; ring
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hp32 : (p : ℝ) ^ (-(1 / 2 : ℝ)) / (2 * (p : ℝ)) = (1 / 2 : ℝ) * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hp0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
      field_simp
    calc |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ))
        ≤ (Real.exp (-(2 * (2 * Real.log (p : ℝ)))) + 18 * (2 * Real.log (p : ℝ) / h) * H (η * h)) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right hsub (by positivity)
      _ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)) + 18 * (2 * Real.log (p : ℝ) / h) * H (η * h)) / (2 * (p : ℝ)) := by
          gcongr
      _ = (p : ℝ) ^ (-(1 / 2 : ℝ)) / (2 * (p : ℝ)) + (18 * H (η * h) / h) * (Real.log (p : ℝ) / (p : ℝ)) := by
          field_simp
      _ = _ := by rw [hp32]
  calc ∑ p ∈ primeIoc 0 (h / 2),
          |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ))
      ≤ ∑ p ∈ primeIoc 0 (h / 2),
          ((1 / 2 : ℝ) * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) + (18 * H (η * h) / h) * (Real.log (p : ℝ) / (p : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * ∑ p ∈ primeIoc 0 (h / 2), (1 / (p : ℝ) ^ (3 / 2 : ℝ)) +
        (18 * H (η * h) / h) * ∑ p ∈ primeIoc 0 (h / 2), Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * 4 + (18 * H (η * h) / h) * (Real.log 4 * (1 + h / 2 - 0)) := by
        have h1 := sum_inv_rpow_3_2 (primeIoc 0 (h / 2)) (fun p hp => (mem_primeIoc.mp hp).1.two_le)
        have h2 := sum_log_div_prime (a := 0) (b := h / 2) (by linarith)
        have hnn : 0 ≤ 18 * H (η * h) / h := by positivity
        nlinarith
    _ ≤ 2 + 50 * H (η * h) := by
        have hlog4_lt : Real.log 4 < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
        have h1h : (1 + h / 2) / h ≤ 3 / 2 := by rw [div_le_iff₀ hh0]; linarith
        have hrew : (18 * H (η * h) / h) * (Real.log 4 * (1 + h / 2 - 0)) =
            18 * Real.log 4 * ((1 + h / 2) / h) * H (η * h) := by ring
        rw [hrew]
        have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hprod : 18 * Real.log 4 * ((1 + h / 2) / h) ≤ 50 := by nlinarith
        nlinarith

/-! ## Section 3: Large sieve and torus Bessel bridge -/

lemma large_sieve_dyadic {Q : ℝ} (hQ : 1000000 ≤ Q) (L : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2) / primCard Q ≤
      100 * ((L : ℝ) / Q ^ 2 + 1) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by
  have hpc : (0.01 : ℝ) * Q ^ 2 ≤ primCard Q := primCard_lower hQ
  have hpc_pos : 0 < primCard Q := by nlinarith
  have hQ_pos : 0 < Q := by linarith
  have hsub : Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊ ⊆ Finset.Icc 1 ⌊Q⌋₊ := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    exact ⟨by omega, hq.2⟩
  have hls := Conjectures.Goldbach.SharpMultiplicativeLargeSieve 0 L ⌊Q⌋₊ a
  simp only [zero_add, ← Finset.range_eq_Ico] at hls
  have hstep1 : ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 := by
    calc ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2
        ≤ ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
          have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
            (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
          have hsum_nn : 0 ≤ ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          nlinarith
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro q _ _
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQfl : ((⌊Q⌋₊ : ℕ) : ℝ) ^ 2 ≤ Q ^ 2 := by
    have h1 : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊Q⌋₊]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnum : ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 ≤
      ((L : ℝ) + Q ^ 2) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by
    have h2 : ((L : ℝ) + ((⌊Q⌋₊ : ℕ) : ℝ) ^ 2) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 ≤
        ((L : ℝ) + Q ^ 2) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by nlinarith
    exact (hstep1.trans hls).trans h2
  rw [div_le_iff₀ hpc_pos]
  have hrhs : 100 * ((L : ℝ) / Q ^ 2 + 1) * (∑ n ∈ Finset.range L, ‖a n‖ ^ 2) * (0.01 * Q ^ 2) =
      ((L : ℝ) + Q ^ 2) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by
    field_simp [hQ_pos.ne']; ring
  have hfac_nn : 0 ≤ 100 * ((L : ℝ) / Q ^ 2 + 1) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := by positivity
  calc ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2
      ≤ ((L : ℝ) + Q ^ 2) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := hnum
    _ = 100 * ((L : ℝ) / Q ^ 2 + 1) * (∑ n ∈ Finset.range L, ‖a n‖ ^ 2) * (0.01 * Q ^ 2) := hrhs.symm
    _ ≤ 100 * ((L : ℝ) / Q ^ 2 + 1) * (∑ n ∈ Finset.range L, ‖a n‖ ^ 2) * primCard Q :=
        mul_le_mul_of_nonneg_left hpc hfac_nn

/-! ### Untilted prime-block moment via multinomial expansion -/

private noncomputable def pFreq (S : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ e p
private noncomputable def pCoeff (S : Finset ℕ) (c : ℕ → ℂ) (e : ℕ → ℕ) : ℂ :=
  (Nat.multinomial S e : ℂ) * ∏ p ∈ S, c p ^ e p

private lemma pFreq_factorization {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ)
    (n : ℕ) (hn : n ∈ S) : (pFreq S e).factorization n = e n := by
  unfold pFreq
  rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  trans ∑ p ∈ S, if p = n then e n else 0
  · apply Finset.sum_congr rfl; intro p h
    rw [Nat.Prime.factorization_pow (hp p h)]
    by_cases hpn : p = n <;> simp [hpn]
  · simp [hn]

private lemma pFreq_inj {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    Set.InjOn (pFreq S) (Finset.piAntidiag S m : Set (ℕ → ℕ)) := by
  intro e1 he1 e2 he2 heq
  funext p
  by_cases h : p ∈ S
  · rw [← pFreq_factorization hp e1 p h, heq, pFreq_factorization hp e2 p h]
  · rw [show e1 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp he1).2 p) h,
      show e2 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp he2).2 p) h]

private lemma pCoeff_sq_sum (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ) :
    ∑ e ∈ Finset.piAntidiag S m, ‖pCoeff S c e‖ ^ 2 ≤
      (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hm : Nat.multinomial S e ≤ m.factorial := by
    unfold Nat.multinomial
    rw [(Finset.mem_piAntidiag.mp he).1]
    exact Nat.div_le_self _ _
  have hm' : (Nat.multinomial S e : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast hm
  have hprod : (∏ p ∈ S, ‖c p‖ ^ e p) ^ 2 = ∏ p ∈ S, (‖c p‖ ^ 2) ^ e p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [pCoeff, norm_mul, Complex.norm_natCast, norm_prod, norm_pow, mul_pow, hprod]
  rw [sq, mul_assoc]
  gcongr

private lemma eval_pow_pFreq {S : Finset ℕ} (c : ℕ → ℂ) (m : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ p ∈ S, c p * χ (p : ZMod q)) ^ m =
      ∑ e ∈ Finset.piAntidiag S m, pCoeff S c e * χ ((pFreq S e : ℕ) : ZMod q) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hχ_prod : χ ((pFreq S e : ℕ) : ZMod q) = ∏ p ∈ S, (χ (p : ZMod q)) ^ e p := by
    unfold pFreq
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => by rw [map_pow]
  simp only [pCoeff, hχ_prod, mul_pow, Finset.prod_mul_distrib, mul_assoc]

lemma untilted_block_moment {Q X : ℝ} (hQ : 1000000 ≤ Q) (_hX : 1 ≤ X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ X) (c : ℕ → ℂ) (m : ℕ)
    (hlen : X ^ m ≤ Q ^ 2) :
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, ‖∑ p ∈ S, c p * χ (p : ZMod q)‖ ^ (2 * m)) / primCard Q ≤
      300 * (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by
  let L : ℕ := ⌊Q ^ 2⌋₊ + 1
  have hL_le : (L : ℝ) ≤ 2 * Q ^ 2 := by
    have hfl : (⌊Q ^ 2⌋₊ : ℝ) ≤ Q ^ 2 := Nat.floor_le (by positivity)
    dsimp [L]; push_cast; nlinarith
  let img := (Finset.piAntidiag S m).image (pFreq S)
  let a : ℕ → ℂ := fun n =>
    if h : ∃ e ∈ Finset.piAntidiag S m, pFreq S e = n then pCoeff S c h.choose else 0
  have ha_eq : ∀ e ∈ Finset.piAntidiag S m, a (pFreq S e) = pCoeff S c e := by
    intro e he
    have hex : ∃ e' ∈ Finset.piAntidiag S m, pFreq S e' = pFreq S e := ⟨e, he, rfl⟩
    simp only [a, hex, ↓reduceDIte]
    have heq := pFreq_inj (fun p hp => (hS p hp).1) m hex.choose_spec.1 he hex.choose_spec.2
    rw [heq]
  have himg_sub : img ⊆ Finset.range L := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨e, he, rfl⟩ := hn
    rw [Finset.mem_range]
    have hfr_le : (pFreq S e : ℝ) ≤ X ^ m := by
      unfold pFreq
      push_cast
      calc ∏ p ∈ S, (p : ℝ) ^ e p
          ≤ ∏ p ∈ S, X ^ e p := Finset.prod_le_prod₀ (fun p _ => by positivity)
              (fun p hp => pow_le_pow_left₀ (by positivity) (hS p hp).2 (e p))
        _ = X ^ (∑ p ∈ S, e p) := Finset.prod_pow_eq_pow_sum S e X
        _ = X ^ m := by rw [(Finset.mem_piAntidiag.mp he).1]
    have hle_Q2 : (pFreq S e : ℝ) ≤ Q ^ 2 := hfr_le.trans hlen
    have hfl : pFreq S e ≤ ⌊Q ^ 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hle_Q2
    dsimp [L]; omega
  have hsum_eq : ∀ q (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Finset.range L, a n * χ (n : ZMod q) = (∑ p ∈ S, c p * χ (p : ZMod q)) ^ m := by
    intro q χ
    rw [eval_pow_pFreq c m χ]
    have hzero : ∀ n ∈ Finset.range L, n ∉ img → a n * χ (n : ZMod q) = 0 := by
      intro n _ hnot
      have hnex : ¬ ∃ e ∈ Finset.piAntidiag S m, pFreq S e = n := fun ⟨e, he, h⟩ =>
        hnot (Finset.mem_image.mpr ⟨e, he, h⟩)
      simp only [a, hnex, ↓reduceDIte, zero_mul]
    rw [← Finset.sum_subset himg_sub hzero]
    rw [Finset.sum_image (fun e1 he1 e2 he2 h => pFreq_inj (fun p hp => (hS p hp).1) m he1 he2 h)]
    apply Finset.sum_congr rfl; intro e he
    rw [ha_eq e he]
  have ha_sq : ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 ≤ (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by
    have hzero : ∀ n ∈ Finset.range L, n ∉ img → ‖a n‖ ^ 2 = 0 := by
      intro n _ hnot
      have hnex : ¬ ∃ e ∈ Finset.piAntidiag S m, pFreq S e = n := fun ⟨e, he, h⟩ =>
        hnot (Finset.mem_image.mpr ⟨e, he, h⟩)
      simp only [a, hnex, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← Finset.sum_subset himg_sub hzero]
    rw [Finset.sum_image (fun e1 he1 e2 he2 h => pFreq_inj (fun p hp => (hS p hp).1) m he1 he2 h)]
    have heq : ∑ e ∈ Finset.piAntidiag S m, ‖a (pFreq S e)‖ ^ 2 =
        ∑ e ∈ Finset.piAntidiag S m, ‖pCoeff S c e‖ ^ 2 :=
      Finset.sum_congr rfl fun e he => by rw [ha_eq e he]
    rw [heq]
    exact pCoeff_sq_sum S c m
  have hls := large_sieve_dyadic hQ L a
  have hnorm_eq : ∀ q (χ : DirichletCharacter ℂ q),
      ‖∑ n ∈ Finset.range L, a n * χ (n : ZMod q)‖ ^ 2 = ‖∑ p ∈ S, c p * χ (p : ZMod q)‖ ^ (2 * m) := by
    intro q χ
    rw [hsum_eq q χ, norm_pow, ← pow_mul, Nat.mul_comm m 2]
  simp_rw [hnorm_eq] at hls
  have hfac : 100 * ((L : ℝ) / Q ^ 2 + 1) ≤ 300 := by
    have hdiv : (L : ℝ) / Q ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr hL_le
    linarith
  calc (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, ‖∑ p ∈ S, c p * χ (p : ZMod q)‖ ^ (2 * m)) / primCard Q
      ≤ 100 * ((L : ℝ) / Q ^ 2 + 1) * ∑ n ∈ Finset.range L, ‖a n‖ ^ 2 := hls
    _ ≤ 300 * ((m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m) :=
        mul_le_mul hfac ha_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = 300 * (m.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := by ring

/-! ### Torus orthogonality, Bessel inequality, and Dirichlet polynomial convolution -/

noncomputable def torusBox (P : Finset ℕ) : Set (P → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)

noncomputable def torusChar (P : Finset ℕ) (n : ℕ) (θ : P → ℝ) : ℂ :=
  ∏ p : P, Complex.exp (2 * Real.pi * Complex.I * ((n.factorization p.1 : ℝ) : ℂ) * (θ p : ℂ))

def IsSmooth (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p ∈ n.primeFactors → p ∈ P

lemma isSmooth_one (P : Finset ℕ) : IsSmooth P 1 := ⟨one_pos, by simp⟩

lemma isSmooth_mul {P : Finset ℕ} {a b : ℕ} (ha : IsSmooth P a) (hb : IsSmooth P b) :
    IsSmooth P (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul ha.1.ne' hb.1.ne', Finset.mem_union] at hp
  rcases hp with h | h
  · exact ha.2 p h
  · exact hb.2 p h

lemma isSmooth_prime {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) : IsSmooth P p := by
  refine ⟨hp.pos, fun q hq => ?_⟩
  rw [hp.primeFactors, Finset.mem_singleton] at hq
  exact hq ▸ hpP

lemma torusChar_one (P : Finset ℕ) (θ : P → ℝ) : torusChar P 1 θ = 1 := by
  simp [torusChar]

lemma torusChar_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (θ : P → ℝ) :
    torusChar P (a * b) θ = torusChar P a θ * torusChar P b θ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p _
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma torusChar_prime {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (θ : P → ℝ) :
    torusChar P p θ = Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hpP⟩ : ℂ)) := by
  unfold torusChar
  rw [Finset.prod_eq_single ⟨p, hpP⟩]
  · rw [hp.factorization_self]; simp
  · intro q _ hne
    have hqp : p ≠ q.1 := fun h => hne (Subtype.ext h.symm)
    rw [Nat.Prime.factorization hp, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hqp)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma torusChar_prime_sq {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (θ : P → ℝ) :
    torusChar P (p ^ 2) θ = Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hpP⟩ : ℂ)) := by
  rw [sq, torusChar_mul P hp.ne_zero hp.ne_zero θ, torusChar_prime hp hpP θ, ← Complex.exp_add]
  congr 1; ring

lemma torusChar_continuous (P : Finset ℕ) (n : ℕ) : Continuous (torusChar P n) := by
  unfold torusChar; fun_prop

lemma isSmooth_eq_iff_factorization {P : Finset ℕ} {a b : ℕ}
    (ha : IsSmooth P a) (hb : IsSmooth P b) :
    a = b ↔ ∀ p : P, a.factorization p.1 = b.factorization p.1 := by
  constructor
  · intro h _; rw [h]
  · intro h
    apply Nat.eq_of_factorization_eq ha.1.ne' hb.1.ne'
    intro p
    by_cases hpP : p ∈ P
    · exact h ⟨p, hpP⟩
    · have ha0 : a.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ a.primeFactors := by
          rw [← Nat.support_factorization a, Finsupp.mem_support_iff]; exact hne
        exact hpP (ha.2 p hmem)
      have hb0 : b.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ b.primeFactors := by
          rw [← Nat.support_factorization b, Finsupp.mem_support_iff]; exact hne
        exact hpP (hb.2 p hmem)
      rw [ha0, hb0]

private lemma exp_int_unit_integral (k : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
          (2 * Real.pi * Complex.I * (k : ℂ)))
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (x : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (2 * Real.pi * Complex.I * (k : ℂ))
      apply h2.congr_deriv
      field_simp [hc]
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
    have he1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [he1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

lemma torus_ortho {P : Finset ℕ} {a b : ℕ} (ha : IsSmooth P a) (hb : IsSmooth P b) :
    (∫ θ in torusBox P, torusChar P a θ * star (torusChar P b θ)) = if a = b then 1 else 0 := by
  have hprod_fn : ∀ θ : P → ℝ,
      torusChar P a θ * star (torusChar P b θ) =
        ∏ p : P, Complex.exp (2 * Real.pi * Complex.I * (((a.factorization p.1 : ℤ) - (b.factorization p.1 : ℤ) : ℤ) : ℂ) * (θ p : ℂ)) := by
    intro θ
    unfold torusChar
    rw [star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro p _
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp_rw [hprod_fn]
  unfold torusBox
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (p : P) (t : ℝ) =>
    Complex.exp (2 * Real.pi * Complex.I * (((a.factorization p.1 : ℤ) - (b.factorization p.1 : ℤ) : ℤ) : ℂ) * (t : ℂ)))]
  simp_rw [exp_int_unit_integral]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    have hne : ∃ p : P, a.factorization p.1 ≠ b.factorization p.1 := by
      by_contra hall; push Not at hall
      exact hab ((isSmooth_eq_iff_factorization ha hb).mpr hall)
    obtain ⟨p0, hp0⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ p0)
    have hsub : ((a.factorization p0.1 : ℤ) - (b.factorization p0.1 : ℤ)) ≠ 0 := by omega
    simp [hsub]

lemma torusBox_measure_one (P : Finset ℕ) : (volume (torusBox P)) = 1 := by
  unfold torusBox
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp [Real.volume_Icc]

lemma torusBox_compact (P : Finset ℕ) : IsCompact (torusBox P) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma bessel_torus {P : Finset ℕ} (H : (P → ℝ) → ℂ) (hH : Continuous H)
    (F : Finset ℕ) (hF : ∀ n ∈ F, IsSmooth P n) :
    ∑ n ∈ F, ‖∫ θ in torusBox P, H θ * star (torusChar P n θ)‖ ^ 2 ≤
      ∫ θ in torusBox P, ‖H θ‖ ^ 2 := by
  let c : ℕ → ℂ := fun n => ∫ θ in torusBox P, H θ * star (torusChar P n θ)
  let G : (P → ℝ) → ℂ := fun θ => ∑ n ∈ F, c n * torusChar P n θ
  have hG_cont : Continuous G := by
    unfold G torusChar; fun_prop
  have hnn : 0 ≤ ∫ θ in torusBox P, ‖H θ - G θ‖ ^ 2 :=
    setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (fun _ _ => sq_nonneg _)
  have hexp : ∀ θ : P → ℝ,
      ‖H θ - G θ‖ ^ 2 =
        ‖H θ‖ ^ 2 - 2 * (H θ * star (G θ)).re + ‖G θ‖ ^ 2 := by
    intro θ
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      have := congrArg Complex.re (Complex.mul_conj z)
      simpa [Complex.normSq_eq_norm_sq, sq] using this.symm
    rw [hsq (H θ - G θ), hsq (H θ), hsq (G θ)]
    have hconj : (G θ * star (H θ)).re = (H θ * star (G θ)).re := by
      have := Complex.conj_re (H θ * star (G θ))
      simp only [map_mul, Complex.star_def, starRingEnd_self_apply] at this ⊢
      rw [mul_comm]; exact this
    have halg : (H θ - G θ) * star (H θ - G θ) =
        H θ * star (H θ) - H θ * star (G θ) - G θ * star (H θ) + G θ * star (G θ) := by
      rw [star_sub]; ring
    rw [halg]
    simp only [Complex.add_re, Complex.sub_re]
    linarith
  have hiH : IntegrableOn (fun θ => ‖H θ‖ ^ 2) (torusBox P) :=
    (by fun_prop : Continuous (fun θ => ‖H θ‖ ^ 2)).continuousOn.integrableOn_compact (torusBox_compact P)
  have hiG : IntegrableOn (fun θ => ‖G θ‖ ^ 2) (torusBox P) :=
    (by fun_prop : Continuous (fun θ => ‖G θ‖ ^ 2)).continuousOn.integrableOn_compact (torusBox_compact P)
  have hiHG : IntegrableOn (fun θ => (H θ * star (G θ)).re) (torusBox P) :=
    (by fun_prop : Continuous (fun θ => (H θ * star (G θ)).re)).continuousOn.integrableOn_compact (torusBox_compact P)
  have hcross : (∫ θ in torusBox P, (H θ * star (G θ)).re) = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    have hrew : (fun θ => (H θ * star (G θ)).re) = fun θ => ∑ n ∈ F, (star (c n) * (H θ * star (torusChar P n θ))).re := by
      funext θ
      dsimp only [G]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [star_mul']; congr 1; ring
    rw [hrew, integral_finsetSum]
    · apply Finset.sum_congr rfl; intro n _
      have hint_n : IntegrableOn (fun θ => star (c n) * (H θ * star (torusChar P n θ))) (torusBox P) :=
        (continuous_const.mul (hH.mul (torusChar_continuous P n).star)).continuousOn.integrableOn_compact (torusBox_compact P)
      rw [show (∫ θ in torusBox P, (star (c n) * (H θ * star (torusChar P n θ))).re) =
          (∫ θ in torusBox P, star (c n) * (H θ * star (torusChar P n θ))).re from by
          simpa using (Complex.reCLM.integral_comp_comm hint_n)]
      rw [integral_const_mul]
      have hsq : ‖c n‖ ^ 2 = (star (c n) * c n).re := by
        have := congrArg Complex.re (Complex.mul_conj (c n))
        simpa [Complex.normSq_eq_norm_sq, sq, mul_comm] using this.symm
      exact hsq.symm
    · intro n _
      exact (Complex.continuous_re.comp (continuous_const.mul (hH.mul (torusChar_continuous P n).star))).continuousOn.integrableOn_compact (torusBox_compact P)
  have hGsq : (∫ θ in torusBox P, ‖G θ‖ ^ 2) = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    have hrew : (fun θ => ‖G θ‖ ^ 2) = fun θ =>
        ∑ m ∈ F, ∑ n ∈ F, (c m * star (c n) * (torusChar P m θ * star (torusChar P n θ))).re := by
      funext θ
      have hsq : ‖G θ‖ ^ 2 = (G θ * star (G θ)).re := by
        have := congrArg Complex.re (Complex.mul_conj (G θ))
        simpa [Complex.normSq_eq_norm_sq, sq] using this.symm
      rw [hsq]; dsimp only [G]
      rw [star_sum, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [star_mul']; congr 1; ring
    rw [hrew, integral_finsetSum]
    · apply Finset.sum_congr rfl; intro m hm
      rw [integral_finsetSum]
      · trans ∑ n ∈ F, (if m = n then ‖c m‖ ^ 2 else 0)
        · apply Finset.sum_congr rfl; intro n hn
          have hint_mn : IntegrableOn (fun θ => c m * star (c n) * (torusChar P m θ * star (torusChar P n θ))) (torusBox P) :=
            (continuous_const.mul ((torusChar_continuous P m).mul (torusChar_continuous P n).star)).continuousOn.integrableOn_compact (torusBox_compact P)
          rw [show (∫ θ in torusBox P, (c m * star (c n) * (torusChar P m θ * star (torusChar P n θ))).re) =
              (∫ θ in torusBox P, c m * star (c n) * (torusChar P m θ * star (torusChar P n θ))).re from by
              simpa using (Complex.reCLM.integral_comp_comm hint_mn)]
          rw [integral_const_mul, torus_ortho (hF m hm) (hF n hn)]
          split_ifs with hmn
          · subst hmn
            have := congrArg Complex.re (Complex.mul_conj (c m))
            simpa [Complex.normSq_eq_norm_sq, sq] using this
          · simp
        · simp [hm]
      · intro n _
        exact (Complex.continuous_re.comp (continuous_const.mul ((torusChar_continuous P m).mul (torusChar_continuous P n).star))).continuousOn.integrableOn_compact (torusBox_compact P)
    · intro m _
      exact (by unfold torusChar; fun_prop : Continuous fun θ => ∑ n ∈ F,
        (c m * star (c n) * (torusChar P m θ * star (torusChar P n θ))).re).continuousOn.integrableOn_compact (torusBox_compact P)
  simp_rw [hexp] at hnn
  have hi2HG : IntegrableOn (fun θ => 2 * (H θ * star (G θ)).re) (torusBox P) := hiHG.const_mul 2
  have hiSub : IntegrableOn (fun θ => ‖H θ‖ ^ 2 - 2 * (H θ * star (G θ)).re) (torusBox P) := hiH.sub hi2HG
  have hsub_int : (∫ θ in torusBox P, (‖H θ‖ ^ 2 - 2 * (H θ * star (G θ)).re + ‖G θ‖ ^ 2)) =
      (∫ θ in torusBox P, ‖H θ‖ ^ 2) - 2 * (∫ θ in torusBox P, (H θ * star (G θ)).re) +
      (∫ θ in torusBox P, ‖G θ‖ ^ 2) := by
    rw [integral_add hiSub hiG, integral_sub hiH hi2HG, integral_const_mul]
  rw [hsub_int, hcross, hGsq] at hnn
  linarith

/-! ### Dirichlet polynomial convolution and majorization -/

structure DirPoly (P : Finset ℕ) where
  supp : Finset ℕ
  coeff : ℕ → ℂ
  smooth : ∀ n ∈ supp, IsSmooth P n

noncomputable def DirPoly.eval {P : Finset ℕ} (A : DirPoly P) (Z : ℕ → ℂ) : ℂ :=
  ∑ n ∈ A.supp, A.coeff n * Z n

noncomputable def DirPoly.one (P : Finset ℕ) : DirPoly P :=
  ⟨{1}, fun n => if n = 1 then 1 else 0, fun n hn => by rw [Finset.mem_singleton] at hn; exact hn ▸ isSmooth_one P⟩

lemma DirPoly.eval_one {P : Finset ℕ} {Z : ℕ → ℂ} (h1 : Z 1 = 1) :
    (DirPoly.one P).eval Z = 1 := by simp [DirPoly.eval, DirPoly.one, h1]

noncomputable def DirPoly.add {P : Finset ℕ} (A B : DirPoly P) : DirPoly P :=
  ⟨A.supp ∪ B.supp,
    fun n => (if n ∈ A.supp then A.coeff n else 0) + (if n ∈ B.supp then B.coeff n else 0),
    fun n hn => by
      rw [Finset.mem_union] at hn
      rcases hn with h | h
      · exact A.smooth n h
      · exact B.smooth n h⟩

lemma DirPoly.eval_add {P : Finset ℕ} (A B : DirPoly P) (Z : ℕ → ℂ) :
    (A.add B).eval Z = A.eval Z + B.eval Z := by
  unfold DirPoly.eval DirPoly.add
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun n _ h => by simp [h])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun n _ h => by simp [h])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]

noncomputable def DirPoly.smul {P : Finset ℕ} (c : ℂ) (A : DirPoly P) : DirPoly P :=
  ⟨A.supp, fun n => c * A.coeff n, A.smooth⟩

lemma DirPoly.eval_smul {P : Finset ℕ} (c : ℂ) (A : DirPoly P) (Z : ℕ → ℂ) :
    (A.smul c).eval Z = c * A.eval Z := by
  unfold DirPoly.eval DirPoly.smul
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring

noncomputable def DirPoly.mul {P : Finset ℕ} (A B : DirPoly P) : DirPoly P :=
  ⟨Finset.image₂ (· * ·) A.supp B.supp,
    fun n => ∑ a ∈ A.supp, ∑ b ∈ B.supp, if a * b = n then A.coeff a * B.coeff b else 0,
    fun n hn => by
      rw [Finset.mem_image₂] at hn
      obtain ⟨a, ha, b, hb, rfl⟩ := hn
      exact isSmooth_mul (A.smooth a ha) (B.smooth b hb)⟩

lemma DirPoly.eval_mul {P : Finset ℕ} (A B : DirPoly P) {Z : ℕ → ℂ}
    (hZ : ∀ a b, a ≠ 0 → b ≠ 0 → Z (a * b) = Z a * Z b) :
    (A.mul B).eval Z = A.eval Z * B.eval Z := by
  unfold DirPoly.eval DirPoly.mul
  calc ∑ n ∈ Finset.image₂ (· * ·) A.supp B.supp,
          (∑ a ∈ A.supp, ∑ b ∈ B.supp, if a * b = n then A.coeff a * B.coeff b else 0) * Z n
      = ∑ n ∈ Finset.image₂ (· * ·) A.supp B.supp,
          ∑ a ∈ A.supp, ∑ b ∈ B.supp, if a * b = n then A.coeff a * B.coeff b * Z n else 0 := by
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        split_ifs <;> simp
    _ = ∑ a ∈ A.supp, ∑ b ∈ B.supp,
          ∑ n ∈ Finset.image₂ (· * ·) A.supp B.supp, if a * b = n then A.coeff a * B.coeff b * Z n else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ a ∈ A.supp, ∑ b ∈ B.supp, A.coeff a * B.coeff b * Z (a * b) := by
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        have hmem : a * b ∈ Finset.image₂ (· * ·) A.supp B.supp := Finset.mem_image₂.mpr ⟨a, ha, b, hb, rfl⟩
        rw [Finset.sum_eq_single (a * b)]
        · simp
        · intro n _ hne; simp [hne.symm]
        · intro h; exact absurd hmem h
    _ = (∑ a ∈ A.supp, A.coeff a * Z a) * (∑ b ∈ B.supp, B.coeff b * Z b) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b hb
        rw [hZ a b (A.smooth a ha).1.ne' (B.smooth b hb).1.ne']; ring

noncomputable def DirPoly.pow {P : Finset ℕ} (A : DirPoly P) : ℕ → DirPoly P
  | 0 => DirPoly.one P
  | n + 1 => (A.pow n).mul A

lemma DirPoly.eval_pow {P : Finset ℕ} (A : DirPoly P) (m : ℕ) {Z : ℕ → ℂ}
    (h1 : Z 1 = 1) (hZ : ∀ a b, a ≠ 0 → b ≠ 0 → Z (a * b) = Z a * Z b) :
    (A.pow m).eval Z = (A.eval Z) ^ m := by
  induction m with
  | zero => simp [DirPoly.pow, DirPoly.eval_one h1]
  | succ m ih => rw [DirPoly.pow, DirPoly.eval_mul _ _ hZ, ih, pow_succ]

noncomputable def DirPoly.truncExp {P : Finset ℕ} (A : DirPoly P) : ℕ → DirPoly P
  | 0 => DirPoly.one P
  | M + 1 => (A.truncExp M).add ((A.pow (M + 1)).smul ((M + 1).factorial : ℂ)⁻¹)

lemma DirPoly.eval_truncExp {P : Finset ℕ} (A : DirPoly P) (M : ℕ) {Z : ℕ → ℂ}
    (h1 : Z 1 = 1) (hZ : ∀ a b, a ≠ 0 → b ≠ 0 → Z (a * b) = Z a * Z b) :
    (A.truncExp M).eval Z = ∑ r ∈ Finset.range (M + 1), (A.eval Z) ^ r / (r.factorial : ℂ) := by
  induction M with
  | zero => simp [DirPoly.truncExp, DirPoly.eval_one h1]
  | succ M ih =>
    rw [DirPoly.truncExp, DirPoly.eval_add, ih, DirPoly.eval_smul, DirPoly.eval_pow A (M + 1) h1 hZ]
    rw [Finset.sum_range_succ (n := M + 1), div_eq_inv_mul]

/-- Majorization relation: `A ≼ B` means every coefficient of `B` is nonnegative real and dominates `‖A.coeff n‖`. -/
def DirPoly.Maj {P : Finset ℕ} (A B : DirPoly P) : Prop :=
  (∀ n ∈ B.supp, (B.coeff n).im = 0 ∧ 0 ≤ (B.coeff n).re) ∧
  ∀ n, (if n ∈ A.supp then ‖A.coeff n‖ else 0) ≤ (if n ∈ B.supp then (B.coeff n).re else 0)

lemma DirPoly.maj_one (P : Finset ℕ) : (DirPoly.one P).Maj (DirPoly.one P) := by
  refine ⟨fun n hn => by rw [DirPoly.one, Finset.mem_singleton] at hn; subst hn; simp [DirPoly.one], fun n => ?_⟩
  by_cases h : n = 1 <;> simp [DirPoly.one, h]

lemma DirPoly.maj_add {P : Finset ℕ} {A1 B1 A2 B2 : DirPoly P}
    (h1 : A1.Maj B1) (h2 : A2.Maj B2) : (A1.add A2).Maj (B1.add B2) := by
  constructor
  · intro n _
    change ((if n ∈ B1.supp then B1.coeff n else 0) + (if n ∈ B2.supp then B2.coeff n else 0)).im = 0 ∧
      0 ≤ ((if n ∈ B1.supp then B1.coeff n else 0) + (if n ∈ B2.supp then B2.coeff n else 0)).re
    have hb1 : (if n ∈ B1.supp then B1.coeff n else 0).im = 0 ∧ 0 ≤ (if n ∈ B1.supp then B1.coeff n else 0).re := by
      split_ifs with h; exact h1.1 n h; simp
    have hb2 : (if n ∈ B2.supp then B2.coeff n else 0).im = 0 ∧ 0 ≤ (if n ∈ B2.supp then B2.coeff n else 0).re := by
      split_ifs with h; exact h2.1 n h; simp
    exact ⟨by simp [hb1.1, hb2.1], by simp only [Complex.add_re]; linarith [hb1.2, hb2.2]⟩
  · intro n
    have h1n := h1.2 n
    have h2n := h2.2 n
    change (if n ∈ A1.supp ∪ A2.supp then ‖(if n ∈ A1.supp then A1.coeff n else 0) + (if n ∈ A2.supp then A2.coeff n else 0)‖ else 0) ≤
      (if n ∈ B1.supp ∪ B2.supp then ((if n ∈ B1.supp then B1.coeff n else 0) + (if n ∈ B2.supp then B2.coeff n else 0)).re else 0)
    have htri : ‖(if n ∈ A1.supp then A1.coeff n else 0) + (if n ∈ A2.supp then A2.coeff n else 0)‖ ≤
        (if n ∈ A1.supp then ‖A1.coeff n‖ else 0) + (if n ∈ A2.supp then ‖A2.coeff n‖ else 0) := by
      apply (norm_add_le _ _).trans
      have ha1 : ‖if n ∈ A1.supp then A1.coeff n else 0‖ = if n ∈ A1.supp then ‖A1.coeff n‖ else 0 := by
        split_ifs <;> simp
      have ha2 : ‖if n ∈ A2.supp then A2.coeff n else 0‖ = if n ∈ A2.supp then ‖A2.coeff n‖ else 0 := by
        split_ifs <;> simp
      rw [ha1, ha2]
    have hr1 : (if n ∈ B1.supp then B1.coeff n else 0).re = if n ∈ B1.supp then (B1.coeff n).re else 0 := by
      split_ifs <;> simp
    have hr2 : (if n ∈ B2.supp then B2.coeff n else 0).re = if n ∈ B2.supp then (B2.coeff n).re else 0 := by
      split_ifs <;> simp
    by_cases hA : n ∈ A1.supp ∪ A2.supp
    · simp only [hA, ↓reduceIte]
      by_cases hB : n ∈ B1.supp ∪ B2.supp
      · simp only [hB, ↓reduceIte, Complex.add_re, hr1, hr2]; linarith
      · simp only [hB, ↓reduceIte]
        have hnb1 : n ∉ B1.supp := fun h => hB (Finset.mem_union_left _ h)
        have hnb2 : n ∉ B2.supp := fun h => hB (Finset.mem_union_right _ h)
        simp only [hnb1, ↓reduceIte] at h1n; simp only [hnb2, ↓reduceIte] at h2n
        linarith
    · simp only [hA, ↓reduceIte]
      by_cases hB : n ∈ B1.supp ∪ B2.supp
      · simp only [hB, ↓reduceIte, Complex.add_re]
        have hb1 : 0 ≤ (if n ∈ B1.supp then B1.coeff n else 0).re := by
          by_cases h : n ∈ B1.supp
          · simp only [h, ↓reduceIte]; exact (h1.1 n h).2
          · simp [h]
        have hb2 : 0 ≤ (if n ∈ B2.supp then B2.coeff n else 0).re := by
          by_cases h : n ∈ B2.supp
          · simp only [h, ↓reduceIte]; exact (h2.1 n h).2
          · simp [h]
        linarith
      · simp only [hB, ↓reduceIte, le_rfl]

lemma DirPoly.maj_add_right {P : Finset ℕ} {A B C : DirPoly P}
    (hAB : A.Maj B) (hC : ∀ n ∈ C.supp, (C.coeff n).im = 0 ∧ 0 ≤ (C.coeff n).re) :
    A.Maj (B.add C) := by
  constructor
  · intro n _
    change ((if n ∈ B.supp then B.coeff n else 0) + (if n ∈ C.supp then C.coeff n else 0)).im = 0 ∧
      0 ≤ ((if n ∈ B.supp then B.coeff n else 0) + (if n ∈ C.supp then C.coeff n else 0)).re
    have hb : (if n ∈ B.supp then B.coeff n else 0).im = 0 ∧ 0 ≤ (if n ∈ B.supp then B.coeff n else 0).re := by
      split_ifs with h; exact hAB.1 n h; simp
    have hc : (if n ∈ C.supp then C.coeff n else 0).im = 0 ∧ 0 ≤ (if n ∈ C.supp then C.coeff n else 0).re := by
      split_ifs with h; exact hC n h; simp
    exact ⟨by simp [hb.1, hc.1], by simp only [Complex.add_re]; linarith [hb.2, hc.2]⟩
  · intro n
    have h1 := hAB.2 n
    change (if n ∈ A.supp then ‖A.coeff n‖ else 0) ≤
      (if n ∈ B.supp ∪ C.supp then ((if n ∈ B.supp then B.coeff n else 0) + (if n ∈ C.supp then C.coeff n else 0)).re else 0)
    by_cases hB : n ∈ B.supp
    · have hBC : n ∈ B.supp ∪ C.supp := Finset.mem_union_left _ hB
      simp only [hB, ↓reduceIte] at h1
      simp only [hBC, hB, ↓reduceIte, Complex.add_re]
      have hc0 : 0 ≤ (if n ∈ C.supp then C.coeff n else 0).re := by
        split_ifs with h; exact (hC n h).2; simp
      linarith
    · simp only [hB, ↓reduceIte] at h1
      have hA0 : (if n ∈ A.supp then ‖A.coeff n‖ else 0) = 0 :=
        le_antisymm h1 (by split_ifs; exact norm_nonneg _; exact le_rfl)
      rw [hA0]
      by_cases hBC : n ∈ B.supp ∪ C.supp
      · simp only [hBC, hB, ↓reduceIte, zero_add]
        by_cases hC' : n ∈ C.supp
        · simp only [hC', ↓reduceIte]; exact (hC n hC').2
        · simp [hC']
      · simp only [hBC, ↓reduceIte, le_rfl]

lemma DirPoly.maj_smul {P : Finset ℕ} {A B : DirPoly P} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hcr : ‖c‖ ≤ r) (hAB : A.Maj B) :
    (A.smul c).Maj (B.smul (r : ℂ)) := by
  constructor
  · intro n hn
    change ((r : ℂ) * B.coeff n).im = 0 ∧ 0 ≤ ((r : ℂ) * B.coeff n).re
    have hb := hAB.1 n hn
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hb.1]
    exact ⟨by ring, by nlinarith⟩
  · intro n
    have h1 := hAB.2 n
    change (if n ∈ A.supp then ‖c * A.coeff n‖ else 0) ≤ (if n ∈ B.supp then ((r : ℂ) * B.coeff n).re else 0)
    by_cases hA : n ∈ A.supp
    · simp only [hA, ↓reduceIte] at h1 ⊢
      rw [norm_mul]
      by_cases hB : n ∈ B.supp
      · simp only [hB, ↓reduceIte] at h1 ⊢
        have hb := hAB.1 n hB
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hb.1, zero_mul, sub_zero]
        exact mul_le_mul hcr h1 (norm_nonneg _) hr
      · simp only [hB, ↓reduceIte] at h1 ⊢
        have h0 : ‖A.coeff n‖ = 0 := le_antisymm h1 (norm_nonneg _)
        rw [h0, mul_zero]
    · simp only [hA, ↓reduceIte]
      split_ifs with hB
      · have hb := hAB.1 n hB
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hb.1, zero_mul, sub_zero]
        exact mul_nonneg hr hb.2
      · exact le_rfl

lemma DirPoly.maj_mul {P : Finset ℕ} {A1 B1 A2 B2 : DirPoly P}
    (h1 : A1.Maj B1) (h2 : A2.Maj B2) : (A1.mul A2).Maj (B1.mul B2) := by
  have hre_mul : ∀ a ∈ B1.supp, ∀ b ∈ B2.supp,
      (B1.coeff a * B2.coeff b).im = 0 ∧ (B1.coeff a * B2.coeff b).re = (B1.coeff a).re * (B2.coeff b).re ∧
      0 ≤ (B1.coeff a * B2.coeff b).re := by
    intro a ha b hb
    have h1a := h1.1 a ha
    have h2b := h2.1 b hb
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.mul_im, h1a.1, h2b.1]; ring
    · rw [Complex.mul_re, h1a.1, h2b.1]; ring
    · rw [Complex.mul_re, h1a.1, h2b.1]; nlinarith
  constructor
  · intro n _
    change (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).im = 0 ∧
      0 ≤ (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).re
    rw [Complex.im_sum, Complex.re_sum]
    constructor
    · apply Finset.sum_eq_zero; intro a ha
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero; intro b hb
      split_ifs; exact (hre_mul a ha b hb).1; simp
    · apply Finset.sum_nonneg; intro a ha
      rw [Complex.re_sum]
      apply Finset.sum_nonneg; intro b hb
      split_ifs; exact (hre_mul a ha b hb).2.2; simp
  · intro n
    change (if n ∈ Finset.image₂ (· * ·) A1.supp A2.supp then
        ‖∑ a ∈ A1.supp, ∑ b ∈ A2.supp, if a * b = n then A1.coeff a * A2.coeff b else 0‖ else 0) ≤
      (if n ∈ Finset.image₂ (· * ·) B1.supp B2.supp then
        (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).re else 0)
    have hstep : ‖∑ a ∈ A1.supp, ∑ b ∈ A2.supp, if a * b = n then A1.coeff a * A2.coeff b else 0‖ ≤
        (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).re := by
      have hterm_nn : ∀ a b,
          0 ≤ (if a * b = n then (if a ∈ B1.supp then (B1.coeff a).re else 0) *
                (if b ∈ B2.supp then (B2.coeff b).re else 0) else 0) := by
        intro a b
        by_cases hab : a * b = n
        · simp only [hab, ↓reduceIte]
          have ha0 : 0 ≤ (if a ∈ B1.supp then (B1.coeff a).re else 0) := by
            by_cases h : a ∈ B1.supp
            · simp only [h, ↓reduceIte]; exact (h1.1 a h).2
            · simp [h]
          have hb0 : 0 ≤ (if b ∈ B2.supp then (B2.coeff b).re else 0) := by
            by_cases h : b ∈ B2.supp
            · simp only [h, ↓reduceIte]; exact (h2.1 b h).2
            · simp [h]
          exact mul_nonneg ha0 hb0
        · simp [hab]
      calc ‖∑ a ∈ A1.supp, ∑ b ∈ A2.supp, if a * b = n then A1.coeff a * A2.coeff b else 0‖
          ≤ ∑ a ∈ A1.supp, ∑ b ∈ A2.supp, if a * b = n then ‖A1.coeff a‖ * ‖A2.coeff b‖ else 0 := by
            apply (norm_sum_le _ _).trans
            apply Finset.sum_le_sum; intro a _
            apply (norm_sum_le _ _).trans
            apply Finset.sum_le_sum; intro b _
            split_ifs; rw [norm_mul]; simp
        _ ≤ ∑ a ∈ A1.supp, ∑ b ∈ A2.supp ∪ B2.supp,
              if a * b = n then (if a ∈ B1.supp then (B1.coeff a).re else 0) *
                (if b ∈ B2.supp then (B2.coeff b).re else 0) else 0 := by
            apply Finset.sum_le_sum; intro a ha
            have hle1 : ∑ b ∈ A2.supp, (if a * b = n then ‖A1.coeff a‖ * ‖A2.coeff b‖ else 0) ≤
                ∑ b ∈ A2.supp, (if a * b = n then (if a ∈ B1.supp then (B1.coeff a).re else 0) *
                  (if b ∈ B2.supp then (B2.coeff b).re else 0) else 0) := by
              apply Finset.sum_le_sum; intro b hb
              by_cases hab : a * b = n
              · simp only [hab, ↓reduceIte]
                have ha' := h1.2 a; simp only [ha, ↓reduceIte] at ha'
                have hb' := h2.2 b; simp only [hb, ↓reduceIte] at hb'
                have ha0 : 0 ≤ (if a ∈ B1.supp then (B1.coeff a).re else 0) := (norm_nonneg _).trans ha'
                exact mul_le_mul ha' hb' (norm_nonneg _) ha0
              · simp [hab]
            exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun b _ _ => hterm_nn a b))
        _ ≤ ∑ a ∈ A1.supp ∪ B1.supp, ∑ b ∈ A2.supp ∪ B2.supp,
              if a * b = n then (if a ∈ B1.supp then (B1.coeff a).re else 0) *
                (if b ∈ B2.supp then (B2.coeff b).re else 0) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun a _ _ => Finset.sum_nonneg fun b _ => hterm_nn a b)
        _ = (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).re := by
            rw [Complex.re_sum]
            rw [← Finset.sum_subset Finset.subset_union_right (fun a _ hna => by
              apply Finset.sum_eq_zero; intro b _; simp [hna])]
            apply Finset.sum_congr rfl; intro a ha
            rw [Complex.re_sum]
            rw [← Finset.sum_subset Finset.subset_union_right (fun b _ hnb => by simp [hnb])]
            apply Finset.sum_congr rfl; intro b hb
            by_cases hab : a * b = n
            · simp only [hab, ha, hb, ↓reduceIte]; exact (hre_mul a ha b hb).2.1.symm
            · simp [hab]
    by_cases hA : n ∈ Finset.image₂ (· * ·) A1.supp A2.supp
    · simp only [hA, ↓reduceIte]
      by_cases hB : n ∈ Finset.image₂ (· * ·) B1.supp B2.supp
      · simp only [hB, ↓reduceIte]; exact hstep
      · simp only [hB, ↓reduceIte]
        have hzero : (∑ a ∈ B1.supp, ∑ b ∈ B2.supp, if a * b = n then B1.coeff a * B2.coeff b else 0).re = 0 := by
          rw [Complex.re_sum]
          apply Finset.sum_eq_zero; intro a ha
          rw [Complex.re_sum]
          apply Finset.sum_eq_zero; intro b hb
          have hne : a * b ≠ n := fun heq => hB (Finset.mem_image₂.mpr ⟨a, ha, b, hb, heq⟩)
          simp [hne]
        linarith
    · simp only [hA, ↓reduceIte]
      split_ifs with hB
      · rw [Complex.re_sum]
        apply Finset.sum_nonneg; intro a ha
        rw [Complex.re_sum]
        apply Finset.sum_nonneg; intro b hb
        split_ifs; exact (hre_mul a ha b hb).2.2; simp
      · exact le_rfl

lemma DirPoly.maj_pow {P : Finset ℕ} {A B : DirPoly P} (hAB : A.Maj B) (m : ℕ) :
    (A.pow m).Maj (B.pow m) := by
  induction m with
  | zero => exact DirPoly.maj_one P
  | succ m ih => exact DirPoly.maj_mul ih hAB

lemma DirPoly.maj_truncExp {P : Finset ℕ} {A B : DirPoly P} (hAB : A.Maj B) {M N : ℕ} (hMN : M ≤ N) :
    (A.truncExp M).Maj (B.truncExp N) := by
  induction hMN with
  | refl =>
    induction M with
    | zero => exact DirPoly.maj_one P
    | succ M ih =>
      apply DirPoly.maj_add ih
      have hfac : (0 : ℝ) ≤ ((M + 1).factorial : ℝ)⁻¹ := by positivity
      have hnorm : ‖(((M + 1).factorial : ℂ)⁻¹)‖ ≤ ((M + 1).factorial : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      simpa using DirPoly.maj_smul hfac hnorm (DirPoly.maj_pow hAB (M + 1))
  | @step K hMK ih =>
    apply DirPoly.maj_add_right ih
    have hpow := (DirPoly.maj_pow hAB (K + 1)).1
    intro n hn
    dsimp [DirPoly.smul]
    have hp := hpow n hn
    have hinv_im : (((K + 1).factorial : ℂ)⁻¹).im = 0 := by
      have : (((K + 1).factorial : ℂ)⁻¹) = ((((K + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have hinv_re : 0 ≤ (((K + 1).factorial : ℂ)⁻¹).re := by
      have : (((K + 1).factorial : ℂ)⁻¹) = ((((K + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]; positivity
    rw [Complex.mul_im, Complex.mul_re, hinv_im, hp.1]
    exact ⟨by ring, by nlinarith⟩

lemma DirPoly.fourier_coeff {P : Finset ℕ} (A : DirPoly P) {n : ℕ} (hn : IsSmooth P n) :
    (∫ θ in torusBox P, A.eval (fun m => torusChar P m θ) * star (torusChar P n θ)) =
      if n ∈ A.supp then A.coeff n else 0 := by
  unfold DirPoly.eval
  have hrew : (fun θ : P → ℝ => (∑ m ∈ A.supp, A.coeff m * torusChar P m θ) * star (torusChar P n θ)) =
      fun θ => ∑ m ∈ A.supp, A.coeff m * (torusChar P m θ * star (torusChar P n θ)) := by
    funext θ; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
  rw [hrew, integral_finsetSum]
  · trans ∑ m ∈ A.supp, if m = n then A.coeff m else 0
    · apply Finset.sum_congr rfl; intro m hm
      rw [integral_const_mul, torus_ortho (A.smooth m hm) hn]
      split_ifs <;> simp
    · simp [eq_comm]
  · intro m _
    exact (continuous_const.mul ((torusChar_continuous P m).mul (torusChar_continuous P n).star)).continuousOn.integrableOn_compact (torusBox_compact P)

/-- Build a linear+quadratic prime block polynomial `∑ p ∈ I, (α p * Z p + β p * Z (p^2))`. -/
noncomputable def blockDirPoly {P : Finset ℕ} (I : Finset ℕ) (hI : I ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (α β : ℕ → ℂ) : DirPoly P :=
  ⟨I ∪ I.image (· ^ 2),
    fun n => (if n ∈ I then α n else 0) + (if h : ∃ p ∈ I, p ^ 2 = n then β h.choose else 0),
    fun n hn => by
      rw [Finset.mem_union] at hn
      rcases hn with h | h
      · exact isSmooth_prime (hP n (hI h)) (hI h)
      · rw [Finset.mem_image] at h
        obtain ⟨p, hp, rfl⟩ := h
        rw [sq]; exact isSmooth_mul (isSmooth_prime (hP p (hI hp)) (hI hp)) (isSmooth_prime (hP p (hI hp)) (hI hp))⟩

lemma blockDirPoly_eval {P : Finset ℕ} (I : Finset ℕ) (hI : I ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (α β : ℕ → ℂ) (Z : ℕ → ℂ) :
    (blockDirPoly I hI hP α β).eval Z = ∑ p ∈ I, (α p * Z p + β p * Z (p ^ 2)) := by
  unfold DirPoly.eval blockDirPoly
  simp only [add_mul, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ I ∪ I.image (· ^ 2), (if n ∈ I then α n else 0) * Z n = ∑ p ∈ I, α p * Z p := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun n _ h => by simp [h])]
    exact Finset.sum_congr rfl fun p hp => by simp [hp]
  have h2 : ∑ n ∈ I ∪ I.image (· ^ 2), (if h : ∃ p ∈ I, p ^ 2 = n then β h.choose else 0) * Z n =
      ∑ p ∈ I, β p * Z (p ^ 2) := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun n _ h => by
      have hnex : ¬ ∃ p ∈ I, p ^ 2 = n := fun ⟨p, hp, heq⟩ => h (Finset.mem_image.mpr ⟨p, hp, heq⟩)
      simp only [hnex, ↓reduceDIte, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => by nlinarith)]
    apply Finset.sum_congr rfl; intro p hp
    have hex : ∃ q ∈ I, q ^ 2 = p ^ 2 := ⟨p, hp, rfl⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = p := by nlinarith [hex.choose_spec.2]
    rw [heq]
  rw [h1, h2, ← Finset.sum_add_distrib]

lemma blockDirPoly_maj {P : Finset ℕ} (I : Finset ℕ) (hI : I ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    {α β : ℕ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ p ∈ I, ‖α p‖ ≤ a p) (hb : ∀ p ∈ I, ‖β p‖ ≤ b p) :
    (blockDirPoly I hI hP α β).Maj (blockDirPoly I hI hP (fun p => (a p : ℂ)) (fun p => (b p : ℂ))) := by
  have ha0 : ∀ p ∈ I, 0 ≤ a p := fun p hp => (norm_nonneg _).trans (ha p hp)
  have hb0 : ∀ p ∈ I, 0 ≤ b p := fun p hp => (norm_nonneg _).trans (hb p hp)
  constructor
  · intro n _
    change ((if n ∈ I then (a n : ℂ) else 0) + (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0)).im = 0 ∧
      0 ≤ ((if n ∈ I then (a n : ℂ) else 0) + (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0)).re
    have h1 : (if n ∈ I then (a n : ℂ) else 0).im = 0 ∧ 0 ≤ (if n ∈ I then (a n : ℂ) else 0).re := by
      split_ifs with h; exact ⟨Complex.ofReal_im _, ha0 n h⟩; simp
    have h2 : (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0).im = 0 ∧
        0 ≤ (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0).re := by
      split_ifs with h; exact ⟨Complex.ofReal_im _, hb0 _ h.choose_spec.1⟩; simp
    exact ⟨by simp [h1.1, h2.1], by simp only [Complex.add_re]; linarith [h1.2, h2.2]⟩
  · intro n
    change (if n ∈ I ∪ I.image (· ^ 2) then
        ‖(if n ∈ I then α n else 0) + (if h : ∃ p ∈ I, p ^ 2 = n then β h.choose else 0)‖ else 0) ≤
      (if n ∈ I ∪ I.image (· ^ 2) then
        ((if n ∈ I then (a n : ℂ) else 0) + (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0)).re else 0)
    by_cases hn : n ∈ I ∪ I.image (· ^ 2)
    · simp only [hn, ↓reduceIte, Complex.add_re]
      apply (norm_add_le _ _).trans
      have h1 : ‖if n ∈ I then α n else 0‖ ≤ (if n ∈ I then (a n : ℂ) else 0).re := by
        split_ifs with h; simpa using ha n h; simp
      have h2 : ‖if h : ∃ p ∈ I, p ^ 2 = n then β h.choose else 0‖ ≤
          (if h : ∃ p ∈ I, p ^ 2 = n then (b h.choose : ℂ) else 0).re := by
        split_ifs with h; simpa using hb _ h.choose_spec.1; simp
      linarith
    · simp only [hn, ↓reduceIte, le_rfl]

/-- Build a linear prime polynomial `∑ p ∈ P, d p * Z p`. -/
noncomputable def linDirPoly {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (d : ℕ → ℂ) : DirPoly P :=
  ⟨P, d, fun p hp => isSmooth_prime (hP p hp) hp⟩

lemma linDirPoly_eval {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (d : ℕ → ℂ) (Z : ℕ → ℂ) :
    (linDirPoly hP d).eval Z = ∑ p ∈ P, d p * Z p := rfl

lemma linDirPoly_maj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (d : ℕ → ℂ) :
    (linDirPoly hP d).Maj (linDirPoly hP (fun p => (‖d p‖ : ℂ))) := by
  constructor
  · intro p _; change ((‖d p‖ : ℂ)).im = 0 ∧ 0 ≤ ((‖d p‖ : ℂ)).re
    exact ⟨Complex.ofReal_im _, norm_nonneg _⟩
  · intro n
    change (if n ∈ P then ‖d n‖ else 0) ≤ (if n ∈ P then ((‖d n‖ : ℂ)).re else 0)
    split_ifs <;> simp

/-- Product of a list of `DirPoly P`. -/
noncomputable def dirPolyProd {P : Finset ℕ} : List (DirPoly P) → DirPoly P
  | [] => DirPoly.one P
  | A :: L => A.mul (dirPolyProd L)

lemma dirPolyProd_eval {P : Finset ℕ} (L : List (DirPoly P)) {Z : ℕ → ℂ}
    (h1 : Z 1 = 1) (hZ : ∀ a b, a ≠ 0 → b ≠ 0 → Z (a * b) = Z a * Z b) :
    (dirPolyProd L).eval Z = (L.map (fun A => A.eval Z)).prod := by
  induction L with
  | nil => simp [dirPolyProd, DirPoly.eval_one h1]
  | cons A L ih => simp [dirPolyProd, DirPoly.eval_mul _ _ hZ, ih]

lemma dirPolyProd_maj {P : Finset ℕ} :
    ∀ {L1 L2 : List (DirPoly P)}, List.Forall₂ DirPoly.Maj L1 L2 →
      (dirPolyProd L1).Maj (dirPolyProd L2)
  | [], [], .nil => DirPoly.maj_one P
  | _ :: _, _ :: _, .cons h hl => DirPoly.maj_mul h (dirPolyProd_maj hl)

lemma dirPoly_supp_bound_mul {P : Finset ℕ} {A B : DirPoly P} {X Y : ℝ}
    (hX : 0 ≤ X) (_hY : 0 ≤ Y)
    (hA : ∀ n ∈ A.supp, (n : ℝ) ≤ X) (hB : ∀ n ∈ B.supp, (n : ℝ) ≤ Y) :
    ∀ n ∈ (A.mul B).supp, (n : ℝ) ≤ X * Y := by
  intro n hn
  dsimp [DirPoly.mul] at hn
  rw [Finset.mem_image₂] at hn
  obtain ⟨a, ha, b, hb, rfl⟩ := hn
  push_cast
  exact mul_le_mul (hA a ha) (hB b hb) (Nat.cast_nonneg _) hX

lemma dirPoly_supp_bound_pow {P : Finset ℕ} {A : DirPoly P} {X : ℝ} (hX : 1 ≤ X)
    (hA : ∀ n ∈ A.supp, (n : ℝ) ≤ X) (m : ℕ) :
    ∀ n ∈ (A.pow m).supp, (n : ℝ) ≤ X ^ m := by
  induction m with
  | zero =>
    intro n hn; dsimp [DirPoly.pow, DirPoly.one] at hn
    rw [Finset.mem_singleton] at hn; subst hn; norm_num
  | succ m ih =>
    intro n hn
    rw [pow_succ]
    exact dirPoly_supp_bound_mul (by positivity) (by linarith) ih hA n hn

lemma dirPoly_supp_bound_truncExp {P : Finset ℕ} {A : DirPoly P} {X : ℝ} (hX : 1 ≤ X)
    (hA : ∀ n ∈ A.supp, (n : ℝ) ≤ X) (M : ℕ) :
    ∀ n ∈ (A.truncExp M).supp, (n : ℝ) ≤ X ^ M := by
  induction M with
  | zero =>
    intro n hn; dsimp [DirPoly.truncExp, DirPoly.one] at hn
    rw [Finset.mem_singleton] at hn; subst hn; norm_num
  | succ M ih =>
    intro n hn
    dsimp [DirPoly.truncExp, DirPoly.add, DirPoly.smul] at hn
    rw [Finset.mem_union] at hn
    rcases hn with h | h
    · exact (ih n h).trans (pow_le_pow_right₀ hX (Nat.le_succ M))
    · exact dirPoly_supp_bound_pow hX hA (M + 1) n h

/-- Key torus-domination theorem: for any `A : DirPoly P` that is majorized by
`(∏_{j} truncExp(B_j^+, M_j)) * (U_+)^m`, the `L^2` norm of `A`'s coefficients is bounded by
`∫_{torusBox P} ‖E^+(θ) * U_+(θ)^m‖^2 dθ`. -/
lemma dirPoly_l2_le_torus_tilted {k η z : ℝ} (hk : 0 < k) (_hη : 0 < η) (_hz : 2 ≤ z)
    (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
    (hI_sub : ∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime)
    (hI_disj : Ilist.Pairwise Disjoint)
    (α β d : ℕ → ℂ) (m : ℕ)
    (hα : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η))
    (hβ : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2) :
    let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    let hP : ∀ p ∈ P, p.Prime := fun _p hp => (Finset.mem_filter.mp hp).2
    let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
    let E (θ : P → ℝ) : ℂ := ∏ p : P, Complex.exp (((k * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
      ((k * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))
    let Uplus (θ : P → ℝ) : ℂ := ∑ p : P, (‖d p.1‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ))
    let A : DirPoly P :=
      (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
        (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
        (fun _ h => h))).mul ((linDirPoly hP d).pow m)
    ∑ n ∈ A.supp, ‖A.coeff n‖ ^ 2 ≤ ∫ θ in torusBox P, ‖E θ * (Uplus θ) ^ m‖ ^ 2 := by
  intro P hP a E Uplus A
  -- Build the complementary prime set P_rem = P \ ⋃ Ilist
  let used : Finset ℕ := Ilist.foldr (· ∪ ·) ∅
  let Prem : Finset ℕ := P \ used
  have hPrem_sub : Prem ⊆ P := Finset.sdiff_subset
  let ap : ℕ → ℝ := fun p => k * a p
  let bp : ℕ → ℝ := fun p => k * (a p) ^ 2 / 2
  let Brem : DirPoly P := blockDirPoly Prem hPrem_sub hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))
  let Upos : DirPoly P := linDirPoly hP (fun p => (‖d p‖ : ℂ))
  -- For every N ≥ max Mlist, build the majorant polynomial B_N
  let Mmax : ℕ := Mlist.foldr max 0
  let B_of : ℕ → DirPoly P := fun N =>
    ((dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
      (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).truncExp N)
      (fun _ h => h))).mul (Brem.truncExp N)).mul (Upos.pow m)
  have hMaj : ∀ N, Mmax ≤ N → A.Maj (B_of N) := by
    intro N hN
    have hzip_le : ∀ IM ∈ Ilist.zip Mlist, IM.2 ≤ N := by
      intro IM hIM
      have hM : IM.2 ∈ Mlist := (List.of_mem_zip hIM).2
      have hle_max : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.foldr max 0 := by
        intro L x hx
        induction L with
        | nil => simp at hx
        | cons y L ih =>
          simp only [List.mem_cons] at hx
          rcases hx with rfl | h'
          · exact le_max_left _ _
          · exact (ih h').trans (le_max_right _ _)
      exact (hle_max Mlist IM.2 hM).trans hN
    have hprod_maj :
        (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
          (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
          (fun _ h => h))).Maj
        (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
          (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).truncExp N)
          (fun _ h => h))) := by
      apply dirPolyProd_maj
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i hi1 hi2 => ?_⟩
      have hi_zip : i < (Ilist.zip Mlist).length := by simpa using hi1
      simp only [List.get_eq_getElem, List.getElem_pmap]
      have hmem := List.getElem_mem hi_zip
      have hIsub := hI_sub ((Ilist.zip Mlist)[i]'hi_zip).1 (List.of_mem_zip hmem).1
      apply DirPoly.maj_truncExp _ (hzip_le _ hmem)
      exact blockDirPoly_maj _ hIsub hP (fun p hp => hα p (hIsub hp)) (fun p hp => hβ p (hIsub hp))
    have hrem_maj : (DirPoly.one P).Maj (Brem.truncExp N) := by
      have hBrem_nn : Brem.Maj Brem := by
        apply blockDirPoly_maj Prem hPrem_sub hP
        · intro p _; simp only [Complex.norm_real, Real.norm_eq_abs]
          exact le_of_eq (abs_of_nonneg (by dsimp [ap, a]; positivity))
        · intro p _; simp only [Complex.norm_real, Real.norm_eq_abs]
          exact le_of_eq (abs_of_nonneg (by dsimp [bp, a]; positivity))
      have h0 := DirPoly.maj_truncExp hBrem_nn (Nat.zero_le N)
      simpa [DirPoly.truncExp] using h0
    have hmul1 : (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
        (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
        (fun _ h => h))).Maj
      ((dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
        (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).truncExp N)
        (fun _ h => h))).mul (Brem.truncExp N)) := by
      have hmul_one : ∀ (X : DirPoly P),
          (∀ n, (if n ∈ X.supp then ‖X.coeff n‖ else 0) = if n ∈ (X.mul (DirPoly.one P)).supp then ‖(X.mul (DirPoly.one P)).coeff n‖ else 0) := by
        intro X n
        have hsupp : (X.mul (DirPoly.one P)).supp = X.supp := by
          ext m; simp [DirPoly.mul, DirPoly.one]
        rw [hsupp]
        by_cases hm : n ∈ X.supp
        · simp only [hm, ↓reduceIte, DirPoly.mul, DirPoly.one]
          simp [hm]
        · simp only [hm, ↓reduceIte]
      have hM := DirPoly.maj_mul hprod_maj hrem_maj
      refine ⟨hM.1, fun n => ?_⟩
      rw [hmul_one]
      exact hM.2 n
    exact DirPoly.maj_mul hmul1 (DirPoly.maj_pow (linDirPoly_maj hP d) m)
  -- Show E(θ) = (∏ I ∈ Ilist, exp(B_I(θ))) * exp(B_rem(θ))
  have hsum_part : ∀ θ : P → ℝ,
      (∑ p : P, (((ap p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
        ((bp p.1 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))) =
      (Ilist.map (fun I => ∑ p ∈ I,
        if hp : p ∈ P then
          (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
           ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
        else 0)).sum +
      ∑ p ∈ Prem,
        if hp : p ∈ P then
          (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
           ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
        else 0 := by
    intro θ
    let f : ℕ → ℂ := fun p =>
      if hp : p ∈ P then
        (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
         ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
      else 0
    have hP_sum : (∑ p : P, (((ap p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
        ((bp p.1 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))) = ∑ p ∈ P, f p := by
      rw [← Finset.sum_attach P]
      apply Finset.sum_congr rfl; intro p _; simp [f, p.2]
    rw [hP_sum]
    have hfold_sub : ∀ (L : List (Finset ℕ)), (∀ I ∈ L, I ⊆ P) → L.foldr (· ∪ ·) ∅ ⊆ P := by
      intro L hL
      induction L with
      | nil => exact Finset.empty_subset P
      | cons I L ih =>
        exact Finset.union_subset (hL I (by simp)) (ih fun J hJ => hL J (by simp [hJ]))
    have hused_sub : used ⊆ P := hfold_sub Ilist hI_sub
    have hsplit_P : ∑ p ∈ P, f p = ∑ p ∈ used, f p + ∑ p ∈ Prem, f p := by
      dsimp [Prem]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hused_sub]
    rw [hsplit_P]
    congr 1
    have hfold_sum : ∀ (L : List (Finset ℕ)), L.Pairwise Disjoint →
        ∑ p ∈ L.foldr (· ∪ ·) ∅, f p = (L.map (fun I => ∑ p ∈ I, f p)).sum := by
      intro L hLd
      induction L with
      | nil => simp
      | cons I L ih =>
        have hcons := List.pairwise_cons.mp hLd
        have hdisj_I : Disjoint I (L.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxI hxL
          have hmem_fold : ∀ (L' : List (Finset ℕ)), x ∈ L'.foldr (· ∪ ·) ∅ → ∃ J ∈ L', x ∈ J := by
            intro L' hx'
            induction L' with
            | nil => simp at hx'
            | cons J L'' ih' =>
              simp only [List.foldr_cons, Finset.mem_union] at hx'
              rcases hx' with h | h
              · exact ⟨J, by simp, h⟩
              · obtain ⟨K, hK, hxK⟩ := ih' h; exact ⟨K, by simp [hK], hxK⟩
          obtain ⟨J, hJ, hxJ⟩ := hmem_fold L hxL
          exact Finset.disjoint_left.mp (hcons.1 J hJ) hxI hxJ
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [Finset.sum_union hdisj_I, ih hcons.2]
    exact hfold_sum Ilist hI_disj
  -- Evaluate B_of N on torusChar and prove pointwise convergence to E(θ) * Uplus(θ)^m
  have hB_eval : ∀ N (θ : P → ℝ),
      (B_of N).eval (fun n => torusChar P n θ) =
      (((Ilist.zip Mlist).pmap (fun IM hIM =>
        ∑ r ∈ Finset.range (N + 1),
          ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
            (fun n => torusChar P n θ)) ^ r / (r.factorial : ℂ))
        (fun _ h => h)).prod *
      (∑ r ∈ Finset.range (N + 1), (Brem.eval (fun n => torusChar P n θ)) ^ r / (r.factorial : ℂ))) *
      (Uplus θ) ^ m := by
    intro N θ
    have hZ1 : torusChar P 1 θ = 1 := torusChar_one P θ
    have hZmul : ∀ a b, a ≠ 0 → b ≠ 0 → torusChar P (a * b) θ = torusChar P a θ * torusChar P b θ :=
      fun a b ha hb => torusChar_mul P ha hb θ
    dsimp only [B_of]
    rw [DirPoly.eval_mul _ _ hZmul, DirPoly.eval_mul _ _ hZmul,
      dirPolyProd_eval _ hZ1 hZmul, DirPoly.eval_truncExp _ N hZ1 hZmul,
      DirPoly.eval_pow _ m hZ1 hZmul]
    congr 1
    · congr 1
      · congr 1
        rw [List.map_pmap]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_pmap]
          exact DirPoly.eval_truncExp _ N hZ1 hZmul
    · congr 1
      unfold Upos linDirPoly DirPoly.eval Uplus
      rw [← Finset.sum_attach P]
      apply Finset.sum_congr rfl; intro p _
      dsimp only
      rw [torusChar_prime (hP p.1 p.2) p.2 θ]
  -- Pointwise convergence + uniform bound for dominated convergence on torusBox P
  have hE_eq : ∀ θ : P → ℝ,
      E θ = ((Ilist.zip Mlist).pmap (fun IM hIM =>
        Complex.exp ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
          (fun n => torusChar P n θ))) (fun _ h => h)).prod *
        Complex.exp (Brem.eval (fun n => torusChar P n θ)) := by
    intro θ
    have hI_zip : (Ilist.zip Mlist).map Prod.fst = Ilist := List.map_fst_zip (by omega)
    have hblock_eq : ∀ (I : Finset ℕ) (hI : I ⊆ P),
        (blockDirPoly I hI hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval (fun n => torusChar P n θ) =
        ∑ p ∈ I, if hp : p ∈ P then
          (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
           ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
        else 0 := by
      intro I hI
      rw [blockDirPoly_eval]
      apply Finset.sum_congr rfl; intro p hp
      have hpP : p ∈ P := hI hp
      simp only [hpP, ↓reduceDIte]
      rw [torusChar_prime (hP p hpP) hpP θ, torusChar_prime_sq (hP p hpP) hpP θ]
    have hprod_exp :
        ((Ilist.zip Mlist).pmap (fun IM hIM =>
          Complex.exp ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
            (fun n => torusChar P n θ))) (fun _ h => h)).prod =
        Complex.exp ((Ilist.map (fun I => ∑ p ∈ I,
          if hp : p ∈ P then
            (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
             ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
          else 0)).sum) := by
      have hlist_eq : (Ilist.zip Mlist).pmap (fun IM hIM =>
          Complex.exp ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
            (fun n => torusChar P n θ))) (fun _ h => h) =
          Ilist.map (fun I => Complex.exp (∑ p ∈ I,
            if hp : p ∈ P then
              (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
               ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
            else 0)) := by
        apply List.ext_getElem
        · simp [hlen_eq]
        · intro i hi1 hi2
          simp only [List.getElem_pmap, List.getElem_map, List.getElem_zip]
          rw [hblock_eq]
      rw [hlist_eq]
      have hmap_exp : ∀ (L : List ℂ), (L.map Complex.exp).prod = Complex.exp L.sum := by
        intro L; induction L with
        | nil => simp
        | cons x L ih => simp [ih, Complex.exp_add]
      have hcomp := hmap_exp (Ilist.map (fun I => ∑ p ∈ I,
        if hp : p ∈ P then
          (((ap p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)) +
           ((bp p : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θ ⟨p, hp⟩ : ℂ)))
        else 0))
      rw [List.map_map] at hcomp
      exact hcomp
    dsimp only [E]
    rw [← Complex.exp_sum, hsum_part θ, Complex.exp_add, hprod_exp, hblock_eq Prem hPrem_sub]
  -- Now prove for every n ∈ A.supp, ‖A.coeff n‖ ≤ ‖∫ θ in torusBox P, E θ * Uplus θ ^ m * star (torusChar P n θ)‖
  have hcoeff_le : ∀ n ∈ A.supp,
      ‖A.coeff n‖ ≤ ‖∫ θ in torusBox P, (E θ * (Uplus θ) ^ m) * star (torusChar P n θ)‖ := by
    intro n hn
    have hn_sm : IsSmooth P n := A.smooth n hn
    have hle_N : ∀ N, Mmax ≤ N →
        ‖A.coeff n‖ ≤ (∫ θ in torusBox P, (B_of N).eval (fun m => torusChar P m θ) * star (torusChar P n θ)).re := by
      intro N hN
      rw [DirPoly.fourier_coeff (B_of N) hn_sm]
      have hM := (hMaj N hN).2 n
      simp only [hn, ↓reduceIte] at hM
      exact hM.trans_eq (by split_ifs <;> simp)
    -- Show ∫ (B_of N).eval * star(φ_n) → ∫ E * Uplus^m * star(φ_n) by dominated convergence
    have htend : Filter.Tendsto
        (fun N : ℕ => ∫ θ in torusBox P, (B_of N).eval (fun m => torusChar P m θ) * star (torusChar P n θ))
        Filter.atTop
        (nhds (∫ θ in torusBox P, (E θ * (Uplus θ) ^ m) * star (torusChar P n θ))) := by
      -- Uniform bound C_dom on ‖(B_of N).eval * star(φ_n)‖
      let K_bnd : ℝ := ∑ p ∈ P, (ap p + bp p)
      let U_bnd : ℝ := ∑ p ∈ P, ‖d p‖
      have hK_nn : 0 ≤ K_bnd := Finset.sum_nonneg fun p _ => by dsimp [ap, bp, a]; positivity
      have hU_nn : 0 ≤ U_bnd := Finset.sum_nonneg fun p _ => norm_nonneg _
      let C_dom : ℝ := (Real.exp K_bnd) ^ (Ilist.length + 1) * U_bnd ^ m
      have hnorm_char : ∀ (q : ℕ) (θ : P → ℝ), ‖torusChar P q θ‖ = 1 := by
        intro q θ; unfold torusChar
        rw [norm_prod]; apply Finset.prod_eq_one; intro p _
        have : 2 * Real.pi * Complex.I * ((q.factorization p.1 : ℝ) : ℂ) * (θ p : ℂ) =
            ((2 * Real.pi * (q.factorization p.1 : ℝ) * θ p : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hblock_bnd : ∀ (I : Finset ℕ) (hI : I ⊆ P) (θ : P → ℝ),
          ‖(blockDirPoly I hI hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval (fun q => torusChar P q θ)‖ ≤ K_bnd := by
        intro I hI θ
        rw [blockDirPoly_eval]
        calc ‖∑ p ∈ I, (((ap p : ℝ) : ℂ) * torusChar P p θ + ((bp p : ℝ) : ℂ) * torusChar P (p ^ 2) θ)‖
            ≤ ∑ p ∈ I, ‖(((ap p : ℝ) : ℂ) * torusChar P p θ + ((bp p : ℝ) : ℂ) * torusChar P (p ^ 2) θ)‖ := norm_sum_le _ _
          _ ≤ ∑ p ∈ I, (ap p + bp p) := by
              apply Finset.sum_le_sum; intro p _
              apply (norm_add_le _ _).trans
              rw [norm_mul, norm_mul, hnorm_char p θ, hnorm_char (p ^ 2) θ, mul_one, mul_one,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by dsimp [ap, a]; positivity), abs_of_nonneg (by dsimp [bp, a]; positivity)]
          _ ≤ ∑ p ∈ P, (ap p + bp p) :=
              Finset.sum_le_sum_of_subset_of_nonneg hI (fun p _ _ => by dsimp [ap, bp, a]; positivity)
      have htrunc_bnd : ∀ (z : ℂ) (N : ℕ), ‖z‖ ≤ K_bnd →
          ‖∑ r ∈ Finset.range (N + 1), z ^ r / (r.factorial : ℂ)‖ ≤ Real.exp K_bnd := by
        intro z N hz
        calc ‖∑ r ∈ Finset.range (N + 1), z ^ r / (r.factorial : ℂ)‖
            ≤ ∑ r ∈ Finset.range (N + 1), ‖z ^ r / (r.factorial : ℂ)‖ := norm_sum_le _ _
          _ = ∑ r ∈ Finset.range (N + 1), ‖z‖ ^ r / (r.factorial : ℝ) := by
              apply Finset.sum_congr rfl; intro r _
              rw [norm_div, norm_pow, Complex.norm_natCast]
          _ ≤ ∑ r ∈ Finset.range (N + 1), K_bnd ^ r / (r.factorial : ℝ) := by
              apply Finset.sum_le_sum; intro r _
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz r) (by positivity)
          _ ≤ Real.exp K_bnd := Real.sum_le_exp_of_nonneg hK_nn (N + 1)
      have hU_bnd : ∀ θ : P → ℝ, ‖Uplus θ‖ ≤ U_bnd := by
        intro θ; dsimp only [Uplus, U_bnd]
        rw [← Finset.sum_attach P]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum; intro p _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have : 2 * Real.pi * Complex.I * (θ p : ℂ) = ((2 * Real.pi * θ p : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
      apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C_dom)
      · intro N
        exact (Continuous.aestronglyMeasurable (by
          unfold DirPoly.eval
          have hc1 : Continuous (fun θ : P → ℝ => ∑ q ∈ (B_of N).supp, (B_of N).coeff q * torusChar P q θ) := by
            unfold torusChar; fun_prop
          exact hc1.mul (torusChar_continuous P n).star))
      · exact integrableOn_const (hs := by rw [torusBox_measure_one]; exact ENNReal.one_ne_top)
      · intro N
        filter_upwards with θ
        rw [hB_eval N θ, norm_mul, norm_star, hnorm_char n θ, mul_one, norm_mul, norm_mul, norm_pow]
        have h1 : ‖((Ilist.zip Mlist).pmap (fun IM hIM =>
            ∑ r ∈ Finset.range (N + 1),
              ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
                (fun q => torusChar P q θ)) ^ r / (r.factorial : ℂ)) (fun _ h => h)).prod‖ ≤
            (Real.exp K_bnd) ^ Ilist.length := by
          have hlen_p : ((Ilist.zip Mlist).pmap (fun IM hIM =>
              ∑ r ∈ Finset.range (N + 1),
                ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
                  (fun q => torusChar P q θ)) ^ r / (r.factorial : ℂ)) (fun _ h => h)).length = Ilist.length := by
            simp [hlen_eq]
          rw [← hlen_p]
          have hlist_prod : ∀ (L : List ℂ) (B : ℝ), 0 ≤ B → (∀ x ∈ L, ‖x‖ ≤ B) → ‖L.prod‖ ≤ B ^ L.length := by
            intro L B hB hL
            induction L with
            | nil => simp
            | cons x L ih =>
              simp only [List.prod_cons, List.length_cons, pow_succ', norm_mul]
              exact mul_le_mul (hL x (by simp)) (ih fun y hy => hL y (by simp [hy])) (norm_nonneg _) hB
          apply hlist_prod _ (Real.exp K_bnd) (Real.exp_nonneg _)
          intro x hx
          rw [List.mem_pmap] at hx
          obtain ⟨IM, hIM, rfl⟩ := hx
          exact htrunc_bnd _ N (hblock_bnd IM.1 _ θ)
        have h2 : ‖∑ r ∈ Finset.range (N + 1), (Brem.eval (fun q => torusChar P q θ)) ^ r / (r.factorial : ℂ)‖ ≤
            Real.exp K_bnd := htrunc_bnd _ N (hblock_bnd Prem hPrem_sub θ)
        have h3 : ‖Uplus θ‖ ^ m ≤ U_bnd ^ m := pow_le_pow_left₀ (norm_nonneg _) (hU_bnd θ) m
        dsimp only [C_dom]
        rw [pow_succ]
        exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (by positivity) (by positivity)
      · filter_upwards with θ
        rw [hE_eq θ]
        simp_rw [hB_eval _ θ]
        have hexp_lim : ∀ (z : ℂ), Filter.Tendsto (fun N : ℕ => ∑ r ∈ Finset.range (N + 1), z ^ r / (r.factorial : ℂ))
            Filter.atTop (nhds (Complex.exp z)) := by
          intro z
          have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z).tendsto_sum_nat
          rw [← Complex.exp_eq_exp_ℂ] at h
          exact h.comp (Filter.tendsto_add_atTop_nat 1)
        have hprod_lim : ∀ (L : List ℂ),
            Filter.Tendsto (fun N : ℕ => (L.map (fun z => ∑ r ∈ Finset.range (N + 1), z ^ r / (r.factorial : ℂ))).prod)
              Filter.atTop (nhds ((L.map Complex.exp).prod)) := by
          intro L
          induction L with
          | nil => simp
          | cons z L ih =>
            simp only [List.map_cons, List.prod_cons]
            exact (hexp_lim z).mul ih
        let Lz : List ℂ := (Ilist.zip Mlist).pmap (fun IM hIM =>
          (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
            (fun q => torusChar P q θ)) (fun _ h => h)
        have hrew1 : ∀ N, ((Ilist.zip Mlist).pmap (fun IM hIM =>
            ∑ r ∈ Finset.range (N + 1),
              ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
                (fun q => torusChar P q θ)) ^ r / (r.factorial : ℂ)) (fun _ h => h)) =
            Lz.map (fun z => ∑ r ∈ Finset.range (N + 1), z ^ r / (r.factorial : ℂ)) := by
          intro N; dsimp only [Lz]; rw [List.map_pmap]
        have hrew2 : ((Ilist.zip Mlist).pmap (fun IM hIM =>
            Complex.exp ((blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP (fun p => (ap p : ℂ)) (fun p => (bp p : ℂ))).eval
              (fun q => torusChar P q θ))) (fun _ h => h)) = Lz.map Complex.exp := by
          dsimp only [Lz]; rw [List.map_pmap]
        simp_rw [hrew1, hrew2]
        exact (((hprod_lim Lz).mul (hexp_lim _)).mul tendsto_const_nhds).mul tendsto_const_nhds
    have hre_tend := (Complex.continuous_re.tendsto _).comp htend
    have hre_le : ‖A.coeff n‖ ≤ (∫ θ in torusBox P, (E θ * (Uplus θ) ^ m) * star (torusChar P n θ)).re :=
      ge_of_tendsto hre_tend (Filter.eventually_atTop.mpr ⟨Mmax, hle_N⟩)
    exact hre_le.trans (Complex.re_le_norm _)
  have hcont_EU : Continuous (fun θ : P → ℝ => E θ * (Uplus θ) ^ m) := by
    dsimp only [E, Uplus]
    fun_prop
  calc ∑ n ∈ A.supp, ‖A.coeff n‖ ^ 2
      ≤ ∑ n ∈ A.supp, ‖∫ θ in torusBox P, (E θ * (Uplus θ) ^ m) * star (torusChar P n θ)‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hcoeff_le n hn) 2
    _ ≤ ∫ θ in torusBox P, ‖E θ * (Uplus θ) ^ m‖ ^ 2 :=
        bessel_torus (fun θ => E θ * (Uplus θ) ^ m) hcont_EU A.supp A.smooth

private lemma dirPoly_coeff_eq_zero_of_gt_mul {P : Finset ℕ} {A B : DirPoly P} {X Y : ℝ}
    (hX : 0 ≤ X) (_hY : 0 ≤ Y)
    (hA : ∀ n ∈ A.supp, X < (n : ℝ) → A.coeff n = 0)
    (hB : ∀ n ∈ B.supp, Y < (n : ℝ) → B.coeff n = 0) :
    ∀ n ∈ (A.mul B).supp, X * Y < (n : ℝ) → (A.mul B).coeff n = 0 := by
  intro n _ hgt
  unfold DirPoly.mul
  dsimp only
  apply Finset.sum_eq_zero; intro a ha
  apply Finset.sum_eq_zero; intro b hb
  split_ifs with hmul
  · by_cases haX : X < (a : ℝ)
    · rw [hA a ha haX, zero_mul]
    · push Not at haX
      by_cases hbY : Y < (b : ℝ)
      · rw [hB b hb hbY, mul_zero]
      · push Not at hbY
        exfalso
        have hprod : (a : ℝ) * (b : ℝ) ≤ X * Y := mul_le_mul haX hbY (Nat.cast_nonneg _) hX
        have hcast : (a : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast hmul
        linarith
  · rfl

private lemma dirPoly_coeff_eq_zero_of_gt_pow {P : Finset ℕ} {A : DirPoly P} {X : ℝ} (hX : 1 ≤ X)
    (hA : ∀ n ∈ A.supp, X < (n : ℝ) → A.coeff n = 0) (m : ℕ) :
    ∀ n ∈ (A.pow m).supp, X ^ m < (n : ℝ) → (A.pow m).coeff n = 0 := by
  induction m with
  | zero =>
    intro n hn hgt
    dsimp [DirPoly.pow, DirPoly.one] at hn hgt
    rw [Finset.mem_singleton] at hn; subst hn
    norm_num at hgt
  | succ m ih =>
    intro n hn hgt
    rw [pow_succ] at hgt
    exact dirPoly_coeff_eq_zero_of_gt_mul (pow_nonneg (by linarith) m) (by linarith) ih hA n hn hgt

/-- Main tilted large-sieve moment theorem combining `SharpMultiplicativeLargeSieve`,
`dirPoly_l2_le_torus_tilted`, and `HalvingTreeTiltedHoeffding`. Supports a tighter cutoff `zU`
on the support of `d` so sub-blocks with `zU < z` still use the exact length `zU ^ m`. -/
theorem tilted_block_moment {k : ℝ} (hk : 0 < k) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
    ∀ {Q η z zU : ℝ} (hQ : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hz : 2 ≤ z) (hzU : 1 ≤ zU)
      (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
      (hI_sub : ∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime)
      (hI_disj : Ilist.Pairwise Disjoint)
      (Xlist : List ℝ) (hX_len : Xlist.length = Ilist.length)
      (hX_ge1 : ∀ X ∈ Xlist, 1 ≤ X)
      (hI_bnd : ∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len ▸ hi))
      (α β d : ℕ → ℂ) (m : ℕ)
      (hα : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η))
      (hβ : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2)
      (hd_supp : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, zU < (p : ℝ) → d p = 0)
      (hsupp_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU ^ m ≤ Q ^ 2),
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q ≤
          300 * C1 * η ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q ≤
          300 * C1 * η ^ (-(k ^ 2)) *
            (C2 * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) := by
  obtain ⟨C1, C2, hC1, hC2, hHTH⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding k hk
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro Q η z zU hQ hη hη4 hz hzU Ilist Mlist hlen_eq hI_sub hI_disj Xlist hX_len hX_ge1 hI_bnd
    α β d m hα hβ hd_supp hsupp_len P Eprod U
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let A : DirPoly P :=
    (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
      (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
      (fun _ h => h))).mul ((linDirPoly hP d).pow m)
  -- Vanishing bound on A: every n ∈ A.supp with (n : ℝ) > Q^2 has A.coeff n = 0
  have hA_zero : ∀ n ∈ A.supp, Q ^ 2 < (n : ℝ) → A.coeff n = 0 := by
    have hprod_bnd : ∀ n ∈ (dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
        (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
        (fun _ h => h))).supp,
        (n : ℝ) ≤ ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod := by
      have hgen : ∀ (L1 : List (DirPoly P)) (B : List ℝ) (hlen : L1.length = B.length),
          (∀ x ∈ B, 0 ≤ x) →
          (∀ (i : ℕ) (hi : i < L1.length), ∀ n ∈ L1[i].supp, (n : ℝ) ≤ B[i]'(hlen ▸ hi)) →
          ∀ n ∈ (dirPolyProd L1).supp, (n : ℝ) ≤ B.prod := by
        intro L1
        induction L1 with
        | nil =>
          intro B hlen _ _ n hn
          cases B with
          | nil =>
            dsimp [dirPolyProd, DirPoly.one] at hn
            rw [Finset.mem_singleton] at hn; subst hn; norm_num
          | cons _ _ => simp at hlen
        | cons A1 L1 ih =>
          intro B hlen hB0 hBd n hn
          cases B with
          | nil => simp at hlen
          | cons b1 B1 =>
            have hlen' : L1.length = B1.length := by simpa using hlen
            simp only [dirPolyProd, List.prod_cons] at hn ⊢
            have hb1 : 0 ≤ b1 := hB0 b1 (by simp)
            have hB1_0 : ∀ x ∈ B1, 0 ≤ x := fun x hx => hB0 x (by simp [hx])
            have hB1_prod0 : 0 ≤ B1.prod := List.prod_nonneg hB1_0
            exact dirPoly_supp_bound_mul hb1 hB1_prod0
              (hBd 0 (by simp))
              (ih B1 hlen' hB1_0 (fun i hi => hBd (i + 1) (by simpa using hi))) n hn
      intro n hn
      refine hgen _ _ ?_ ?_ ?_ n hn
      · simp [hlen_eq, hX_len]
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨XM, hXM, rfl⟩ := hx
        have hX1 : 1 ≤ XM.1 := hX_ge1 XM.1 (List.of_mem_zip hXM).1
        positivity
      · intro i hi n hn
        have hiI : i < Ilist.length := by simpa [hlen_eq] using hi
        have hiM : i < Mlist.length := by omega
        have hiX : i < Xlist.length := by omega
        simp only [List.getElem_pmap, List.getElem_zip, List.getElem_map] at hn ⊢
        have hXi1 : 1 ≤ Xlist[i] := hX_ge1 _ (List.getElem_mem hiX)
        have hXsq1 : 1 ≤ Xlist[i] ^ 2 := one_le_pow₀ hXi1
        have hblk : ∀ q ∈ (blockDirPoly Ilist[i] (hI_sub Ilist[i] (List.getElem_mem hiI)) hP α β).supp,
            (q : ℝ) ≤ Xlist[i] ^ 2 := by
          intro q hq
          dsimp [blockDirPoly] at hq
          rw [Finset.mem_union] at hq
          rcases hq with hq | hq
          · have h1 := hI_bnd i hiI q hq
            nlinarith
          · rw [Finset.mem_image] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            have h1 := hI_bnd i hiI p hp
            push_cast
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        have ht := dirPoly_supp_bound_truncExp hXsq1 hblk Mlist[i] n hn
        rwa [← pow_mul] at ht
    have hU_zero : ∀ n ∈ ((linDirPoly hP d).pow m).supp, zU ^ m < (n : ℝ) → ((linDirPoly hP d).pow m).coeff n = 0 := by
      apply dirPoly_coeff_eq_zero_of_gt_pow hzU
      intro p hp hgt
      dsimp [linDirPoly] at hp ⊢
      exact hd_supp p hp hgt
    have hprod_nn : 0 ≤ ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod :=
      List.prod_nonneg (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨XM, hXM, rfl⟩ := hx
        have := hX_ge1 XM.1 (List.of_mem_zip hXM).1; positivity)
    intro n hn hgt
    exact dirPoly_coeff_eq_zero_of_gt_mul hprod_nn (by positivity)
      (fun a ha ha_gt => absurd (hprod_bnd a ha) (not_le.mpr ha_gt))
      hU_zero n hn (lt_of_le_of_lt hsupp_len hgt)
  -- Apply large_sieve_dyadic to A
  let L : ℕ := ⌊Q ^ 2⌋₊ + 1
  have hL_le : (L : ℝ) ≤ 2 * Q ^ 2 := by
    have hfl : (⌊Q ^ 2⌋₊ : ℝ) ≤ Q ^ 2 := Nat.floor_le (by positivity)
    dsimp [L]; push_cast; nlinarith
  let coeffL : ℕ → ℂ := fun n => if n ∈ A.supp then A.coeff n else 0
  have hA_out : ∀ n ∈ A.supp, n ∉ Finset.range L → A.coeff n = 0 := by
    intro n hn hnot
    apply hA_zero n hn
    rw [Finset.mem_range] at hnot
    have hge : ⌊Q ^ 2⌋₊ < n := by dsimp [L] at hnot; omega
    exact (Nat.floor_lt (by positivity)).mp hge
  have heval_eq : ∀ q (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Finset.range L, coeffL n * χ (n : ZMod q) = Eprod χ * (U χ) ^ m := by
    intro q χ
    have h1 : ∑ n ∈ Finset.range L, coeffL n * χ (n : ZMod q) =
        ∑ n ∈ A.supp ∩ Finset.range L, A.coeff n * χ (n : ZMod q) := by
      rw [← Finset.sum_subset Finset.inter_subset_right
        (fun n hn hnot => by
          have hna : n ∉ A.supp := fun ha => hnot (Finset.mem_inter.mpr ⟨ha, hn⟩)
          simp [coeffL, hna])]
      exact Finset.sum_congr rfl fun n hn => by simp [coeffL, (Finset.mem_inter.mp hn).1]
    have h2 : ∑ n ∈ A.supp ∩ Finset.range L, A.coeff n * χ (n : ZMod q) = A.eval (fun n => χ (n : ZMod q)) := by
      unfold DirPoly.eval
      exact Finset.sum_subset Finset.inter_subset_left fun n hn hnot => by
        have hnl : n ∉ Finset.range L := fun hl => hnot (Finset.mem_inter.mpr ⟨hn, hl⟩)
        rw [hA_out n hn hnl, zero_mul]
    rw [h1, h2]
    have hZ1 : χ ((1 : ℕ) : ZMod q) = 1 := by simp
    have hZmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ ((a * b : ℕ) : ZMod q) = χ (a : ZMod q) * χ (b : ZMod q) := by
      intro a b _ _; push_cast; rw [map_mul]
    dsimp only [A]
    rw [DirPoly.eval_mul _ _ hZmul, dirPolyProd_eval _ hZ1 hZmul, DirPoly.eval_pow _ m hZ1 hZmul]
    congr 1
    congr 1
    rw [List.map_pmap]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_pmap, List.getElem_map]
      rw [DirPoly.eval_truncExp _ _ hZ1 hZmul]
      apply Finset.sum_congr rfl; intro r _
      rw [blockDirPoly_eval]
  have hl2_coeff : ∑ n ∈ Finset.range L, ‖coeffL n‖ ^ 2 ≤ ∑ n ∈ A.supp, ‖A.coeff n‖ ^ 2 := by
    have h1 : ∑ n ∈ Finset.range L, ‖coeffL n‖ ^ 2 = ∑ n ∈ A.supp ∩ Finset.range L, ‖A.coeff n‖ ^ 2 := by
      rw [← Finset.sum_subset Finset.inter_subset_right
        (fun n hn hnot => by
          have hna : n ∉ A.supp := fun ha => hnot (Finset.mem_inter.mpr ⟨ha, hn⟩)
          simp [coeffL, hna])]
      exact Finset.sum_congr rfl fun n hn => by simp [coeffL, (Finset.mem_inter.mp hn).1]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)
  have hls := large_sieve_dyadic hQ L coeffL
  simp_rw [heval_eq] at hls
  have hfac : 100 * ((L : ℝ) / Q ^ 2 + 1) ≤ 300 := by
    have hdiv : (L : ℝ) / Q ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr hL_le
    linarith
  have htorus := dirPoly_l2_le_torus_tilted hk hη hz Ilist Mlist hlen_eq hI_sub hI_disj α β d m hα hβ
  obtain ⟨hMz_le, hU_mom⟩ := hHTH η z hη hη4 hz
  have hmin_le : (min η⁻¹ (1 + Real.log z)) ^ (k ^ 2) ≤ η ^ (-(k ^ 2)) := by
    have hpos : 0 < min η⁻¹ (1 + Real.log z) :=
      lt_min (inv_pos.mpr hη) (by linarith [Real.log_nonneg (show 1 ≤ z by linarith)])
    rw [Real.rpow_neg hη.le, ← Real.inv_rpow hη.le]
    exact Real.rpow_le_rpow hpos.le (min_le_left _ _) (sq_nonneg k)
  have hMz_eta : (∫ θ in torusBox P,
      ‖∏ p : P, Complex.exp (((k * ((p.1 : ℝ) ^ (-(1 / 2 : ℝ) - η)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
        ((k * ((p.1 : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 : ℝ) : ℂ) *
          Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))‖ ^ 2) ≤ C1 * η ^ (-(k ^ 2)) :=
    hMz_le.trans (mul_le_mul_of_nonneg_left hmin_le hC1.le)
  have hls300 : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q ≤
      300 * ∫ θ in torusBox P,
        ‖(∏ p : P, Complex.exp (((k * ((p.1 : ℝ) ^ (-(1 / 2 : ℝ) - η)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) +
          ((k * ((p.1 : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 : ℝ) : ℂ) *
            Complex.exp (4 * Real.pi * Complex.I * (θ p : ℂ)))) *
          (∑ p : P, (‖d p.1‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ))) ^ m‖ ^ 2 := by
    calc _ ≤ 100 * ((L : ℝ) / Q ^ 2 + 1) * ∑ n ∈ Finset.range L, ‖coeffL n‖ ^ 2 := hls
      _ ≤ 300 * ∑ n ∈ A.supp, ‖A.coeff n‖ ^ 2 :=
          mul_le_mul hfac hl2_coeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left htorus (by norm_num)
  constructor
  · intro hm0
    subst hm0
    simp only [pow_zero, mul_one] at hls300 ⊢
    exact hls300.trans (by linarith)
  · intro hm1
    have hU := hU_mom (fun p => (‖d p‖ : ℂ)) m hm1
    have hnorm_d : ∀ p, ‖((‖d p‖ : ℝ) : ℂ)‖ = ‖d p‖ := fun p => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simp_rw [hnorm_d] at hU
    have hfac_nn : 0 ≤ (C2 * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m := by
      positivity
    calc (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q
        ≤ 300 * _ := hls300
      _ ≤ 300 * ((C1 * η ^ (-(k ^ 2))) *
            (C2 * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hU.trans (mul_le_mul_of_nonneg_right hMz_eta hfac_nn)
      _ = _ := by ring

/-! ## Section 4: Guinand-Weil decomposition, deterministic cap, and HighTailBound -/

noncomputable def Yval (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η t : ℝ) : ℝ :=
  -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖

lemma LFunction_ne_zero_of_GRH
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η t : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hz
  have hre : (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 + η := by simp
  have heq := hGRH q χ _ (by rw [hre]; linarith) (by rw [hre]; linarith) hz
  linarith

lemma norm_LFunction_rpow_eq_exp
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {k η t : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      Real.exp (2 * k * Yval q χ η t) := by
  have hpos : 0 < ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (LFunction_ne_zero_of_GRH hGRH χ hη hη4)
  rw [Real.rpow_def_of_pos hpos]
  unfold Yval
  congr 1; ring

lemma fact_le_pow (m : ℕ) : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
  have hnat : m.factorial ≤ m ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))
  exact_mod_cast hnat

lemma sum_inv_sq_Icc (J : ℕ) : ∑ u ∈ Finset.Icc 1 J, (1 : ℝ) / (u : ℝ) ^ 2 ≤ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    by_cases hJ : J = 0
    · subst hJ; norm_num
    · have hsub : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Better: telescope 1/u^2 ≤ 1/(u-1) - 1/u for u ≥ 2!
      have htele : ∀ u ∈ Finset.Icc 2 (J + 1),
          (1 : ℝ) / (u : ℝ) ^ 2 ≤ 1 / ((u : ℝ) - 1) - 1 / (u : ℝ) := by
        intro u hu
        have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
        have hpos1 : (0 : ℝ) < (u : ℝ) - 1 := by linarith
        have hpos2 : (0 : ℝ) < (u : ℝ) := by linarith
        have hdiff : 1 / ((u : ℝ) - 1) - 1 / (u : ℝ) = 1 / (((u : ℝ) - 1) * (u : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hsplit : Finset.Icc 1 (J + 1) = insert 1 (Finset.Icc 2 (J + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hsum2 : ∑ u ∈ Finset.Icc 2 (J + 1), (1 : ℝ) / (u : ℝ) ^ 2 ≤ 1 := by
        calc ∑ u ∈ Finset.Icc 2 (J + 1), (1 : ℝ) / (u : ℝ) ^ 2
            ≤ ∑ u ∈ Finset.Icc 2 (J + 1), (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) := Finset.sum_le_sum htele
          _ = 1 - 1 / ((J + 1 : ℕ) : ℝ) := by
              have hIco : Finset.Icc 2 (J + 1) = Finset.Ico 2 (J + 2) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
              rw [hIco]
              have h2 : 2 ≤ J + 2 := by omega
              have h := Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / ((n : ℝ) - 1))) h2
              have heq : ∑ u ∈ Finset.Ico 2 (J + 2), (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) =
                  ∑ u ∈ Finset.Ico 2 (J + 2), (-(1 / (((u + 1 : ℕ) : ℝ) - 1)) - -(1 / ((u : ℝ) - 1))) := by
                apply Finset.sum_congr rfl; intro u _
                have hu : ((u + 1 : ℕ) : ℝ) - 1 = (u : ℝ) := by push_cast; ring
                rw [hu]; ring
              rw [heq, h]; push_cast; ring
          _ ≤ 1 := by
              have hpos : (0 : ℝ) ≤ 1 / ((J + 1 : ℕ) : ℝ) := by positivity
              linarith
      have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      linarith

/-- Stopping criterion and minimal `J` matching `ShortWindowStoppingAlgebra`. -/
def stopCrit (A V : ℝ) (J : ℕ) : Prop :=
  4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - H (A * (J : ℝ) / V)

lemma exists_stopCrit {A V : ℝ} (hA : 0 < A) (hV : 0 < V) : ∃ J : ℕ, stopCrit A V J := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 4 (2 + H (A * 4 / V)))
  have h4 : (4 : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
  have ht : 2 + H (A * 4 / V) < J := lt_of_le_of_lt (le_max_right _ _) hJ
  refine ⟨J, by exact_mod_cast h4.le, ?_⟩
  have hle : H (A * (J : ℝ) / V) ≤ H (A * 4 / V) :=
    H_anti (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4.le hA.le) hV.le)
  linarith

noncomputable def minJ (A V : ℝ) (hA : 0 < A) (hV : 0 < V) : ℕ :=
  Nat.find (exists_stopCrit hA hV)

lemma minJ_spec {A V : ℝ} (hA : 0 < A) (hV : 0 < V) : stopCrit A V (minJ A V hA hV) :=
  Nat.find_spec (exists_stopCrit hA hV)

lemma minJ_min {A V : ℝ} (hA : 0 < A) (hV : 0 < V) {j : ℕ} (hj : j < minJ A V hA hV) :
    ¬ stopCrit A V j :=
  Nat.find_min (exists_stopCrit hA hV) hj

lemma gw_primes_only {Cgw : ℝ} (hCgw : 0 < Cgw)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    {Q η h t : ℝ} (hQ : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hh : 1 ≤ h)
    (ht : |t| ≤ 100 * Real.log Q)
    {q : ℕ} (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prims q) :
    haveI : NeZero q := ⟨by
      have := (Finset.mem_Ioc.mp hq).1; omega⟩
    let D0 : ℝ := Real.log Q + Real.log (2 + 100 * Real.log Q)
    Yval q χ η t ≤ D0 * H (η * h) / h +
      (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re +
      64 * Real.log (1 / η) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * H (η * h) := by
  have hq_gt : ⌊Q / 2⌋₊ < q := (Finset.mem_Ioc.mp hq).1
  have hq_le : q ≤ ⌊Q⌋₊ := (Finset.mem_Ioc.mp hq).2
  have hq3 : 3 ≤ q := by
    have : 500000 ≤ ⌊Q / 2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
    omega
  have : NeZero q := ⟨by omega⟩
  have hχ_prim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
  have hh0 : 0 < h := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  have hraw := hgw q χ η h t hq3 hχ_prim hη hη1 hh0
  dsimp only at hraw
  -- Bound Dt ≤ D0
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ Real.log Q + Real.log (2 + 100 * Real.log Q) := by
    have hqR : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq_le).trans (Nat.floor_le (by linarith))
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hQ_pos : (0 : ℝ) < Q := by linarith
    have ht_pos : (0 : ℝ) < 2 + |t| := by positivity
    rw [Real.log_mul hq_pos.ne' ht_pos.ne']
    exact add_le_add (Real.log_le_log hq_pos hqR) (Real.log_le_log ht_pos (by linarith))
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h ≤
      (Real.log Q + Real.log (2 + 100 * Real.log Q)) * H (η * h) / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDt_le hH) hh0.le
  -- Bound Cgw error
  have hCgw_term : Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) ≤
      2 * Cgw + 2 * Cgw * H (η * h) := by
    have h1 : H (η * h) / h ≤ H (η * h) := div_le_self hH hh
    have h2 : (1 + H (η * h)) / h ^ 2 ≤ 1 + H (η * h) := div_le_self (by linarith) (by nlinarith)
    nlinarith
  -- Split the sum over Icc 2 ⌊exp h⌋₊ into primes and non-primes
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hP_eq : S.filter Nat.Prime = primeIoc 0 h := by
    ext n; simp only [S, primeIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  let f : ℕ → ℂ := fun n =>
    (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
      ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))
  have hsplit : ∑ n ∈ S, f n = ∑ n ∈ S.filter Nat.Prime, f n + ∑ n ∈ S.filter (fun n => ¬ n.Prime), f n :=
    (Finset.sum_filter_add_sum_filter_not S Nat.Prime f).symm
  have hprime_eq : ∑ n ∈ S.filter Nat.Prime, f n =
      ∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q) := by
    rw [hP_eq]
    apply Finset.sum_congr rfl; intro p hp
    have hmem := mem_primeIoc.mp hp
    have hl0 : 0 < Real.log (p : ℝ) := hmem.2.1
    have hle : Real.log (p : ℝ) ≤ h := hmem.2.2
    have habs : |Real.log (p : ℝ)| = Real.log (p : ℝ) := abs_of_pos hl0
    dsimp only [f]
    rw [habs, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot), vonMangoldt_apply_prime hmem.1]
    have hcoef : (Real.log (p : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - Real.log (p : ℝ)) * u) / (Real.cosh (h * u) - 1)) *
        Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
      unfold gwWeight; field_simp [hl0.ne']
    rw [hcoef]; ring
  have hnonprime_le : (-(∑ n ∈ S.filter (fun n => ¬ n.Prime), f n)).re ≤
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), gwTerm η h n := by
    rw [Complex.neg_re, Complex.re_sum]
    calc -(∑ n ∈ S.filter (fun n => ¬ n.Prime), (f n).re)
        ≤ |∑ n ∈ S.filter (fun n => ¬ n.Prime), (f n).re| := neg_le_abs _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), |(f n).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), gwTerm η h n := by
          apply Finset.sum_le_sum; intro n hn
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hnI.1
          have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
          have hle : Real.log (n : ℝ) ≤ h :=
            (Real.log_le_iff_le_exp (by linarith)).mpr ((Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (Real.exp_pos _).le))
          have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) := abs_of_pos hl0
          apply (Complex.abs_re_le_norm (f n)).trans
          dsimp only [f]
          rw [norm_mul, norm_mul, habs, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot)]
          have hphase : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)), ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by linarith)]
            have : ((Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hterm_nn : 0 ≤ gwTerm η h n := by
            unfold gwTerm
            exact div_nonneg (mul_nonneg (gwWeight_nonneg hl0.le hle hη) vonMangoldt_nonneg) (by positivity)
          rw [hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          change |gwTerm η h n| * ‖χ (n : ZMod q)‖ ≤ gwTerm η h n
          rw [abs_of_nonneg hterm_nn]
          exact mul_le_of_le_one_right hterm_nn hχ1
  have hpow2 := powers_ge2_cost hη hη1 hh
  have hre_split : (-(∑ n ∈ S, f n)).re =
      (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re +
      (-(∑ n ∈ S.filter (fun n => ¬ n.Prime), f n)).re := by
    rw [hsplit, hprime_eq, neg_add, Complex.add_re]
  have hraw' : Yval q χ η t ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h +
      (-(∑ n ∈ S, f n)).re + Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) := by
    unfold Yval H
    have hneg : -(∑ n ∈ S, f n).re = (-(∑ n ∈ S, f n)).re := by simp
    linarith [hraw]
  rw [hre_split] at hraw'
  linarith [hDt_term, hCgw_term, hnonprime_le, hpow2]

lemma Yval_le_four_log {Cgw c : ℝ} (hCgw : 0 < Cgw) (hc : 0 < c)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2)) :
    ∃ Q_det : ℝ, 1000000 ≤ Q_det ∧ ∀ Q η t : ℝ,
      Q_det ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 → |t| ≤ 100 * Real.log Q →
      ∀ q (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) (χ : DirichletCharacter ℂ q) (_hχ : χ ∈ prims q),
        haveI : NeZero q := ⟨by have := (Finset.mem_Ioc.mp hq).1; omega⟩
        Yval q χ η t ≤ 4 * Real.log Q := by
  -- Use Tendsto for D = log Q → ∞ with h = log D
  have ht1 : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) / D) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlin : Filter.Tendsto (fun D : ℝ => 2 + 100 * D) Filter.atTop Filter.atTop := by
      simpa [add_comm] using
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) Filter.tendsto_id).atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))
    have hcomp : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) / (2 + 100 * D)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, pow_one, one_mul, add_zero] using hlog.comp hlin
    have heq : Filter.Tendsto (fun D : ℝ => (Real.log (2 + 100 * D) / (2 + 100 * D)) * ((2 + 100 * D) / D))
        Filter.atTop (nhds (0 * 100)) := by
      refine hcomp.mul ?_
      have hrat : (fun D : ℝ => (2 + 100 * D) / D) =ᶠ[Filter.atTop] fun D => 2 / D + 100 := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
        field_simp [hD.ne']
      exact Filter.Tendsto.congr' hrat.symm
        (by simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Filter.tendsto_id).add (tendsto_const_nhds (x := (100 : ℝ))))
    rw [zero_mul] at heq
    refine Filter.Tendsto.congr' ?_ heq
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    have h2 : 2 + 100 * D ≠ 0 := by linarith
    field_simp [hD.ne', h2]
  have ht2 : Filter.Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hlog.comp Real.tendsto_sqrt_atTop
    have hsc := hcomp.const_mul 2
    rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
    rw [Real.log_sqrt hD.le]; ring
  have ht3 : Filter.Tendsto (fun D : ℝ => (Real.log (1 + 1 / c) + 2) / Real.log D) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have ht4 : Filter.Tendsto (fun D : ℝ => (64 * Real.log (D / c) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * (Real.log D + Real.log (1 + 1 / c) + 1)) / D)
      Filter.atTop (nhds 0) := by
    have hld : Filter.Tendsto (fun D : ℝ => Real.log D / D) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hconst : ∀ A : ℝ, Filter.Tendsto (fun D : ℝ => A / D) Filter.atTop (nhds 0) :=
      fun A => tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hcomb := (((hld.const_mul (64 + 250 + 2 * Cgw)).add
      (hconst (64 * (-Real.log c) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * (Real.log (1 + 1 / c) + 1)))))
    rw [mul_zero, add_zero] at hcomb
    refine Filter.Tendsto.congr' ?_ hcomb
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    rw [Real.log_div hD.ne' hc.ne']
    ring
  have ht5 : Filter.Tendsto (fun D : ℝ => (8 + 36 * (Real.log D + Real.log (1 + 1 / c) + 1)) / Real.sqrt D)
      Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun D : ℝ => (1 : ℝ) / Real.sqrt D) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have hcomb := (ht2.const_mul 36).add (hs.const_mul (8 + 36 * (Real.log (1 + 1 / c) + 1)))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine Filter.Tendsto.congr' ?_ hcomb
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D _
    ring
  have hev := (((((ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
    (ht5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
    (Filter.eventually_ge_atTop (Real.exp 10)))
  obtain ⟨D_det, hD_det⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1000000 (Real.exp D_det), le_max_left _ _, ?_⟩
  intro Q η t hQ hηc hη4 ht q hq χ hχ
  have hQ1 : 1000000 ≤ Q := (le_max_left _ _).trans hQ
  have hD_ge : D_det ≤ Real.log Q := by
    have := Real.log_le_log (Real.exp_pos D_det) ((le_max_right _ _).trans hQ)
    rwa [Real.log_exp] at this
  obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, hD10⟩ := hD_det (Real.log Q) hD_ge
  set D := Real.log Q
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 10) hD10
  have hlogD_ge10 : 10 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos 10) hD10; rwa [Real.log_exp] at this
  have hh1 : 1 ≤ Real.log D := by linarith
  have hη : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hηc
  have hη1 : η ≤ 1 := by linarith
  have hgw' := gw_primes_only hCgw hgw hQ1 hη hη4 hh1 ht hq χ hχ
  dsimp only at hgw'
  -- Bound H (η * log D) ≤ log D + log(1 + 1/c) + 1
  have hH_bnd : H (η * Real.log D) ≤ Real.log D + Real.log (1 + 1 / c) + 1 := by
    have hx_le : c / D ≤ η * Real.log D := by
      have : c / D * 1 ≤ η * Real.log D := mul_le_mul hηc hh1 zero_le_one hη.le
      linarith
    have hH1 := H_anti (div_pos hc hD_pos) hx_le
    have hH2 := H_le_log_one_add_inv (div_pos hc hD_pos)
    have h1 : 1 + 1 / (c / D) ≤ D * (1 + 1 / c) := by
      have hD1 : 1 ≤ D := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hrew1 : 1 + 1 / (c / D) = 1 + D / c := by field_simp [hc.ne', hD_pos.ne']
      have hrew2 : D * (1 + 1 / c) = D + D / c := by ring
      rw [hrew1, hrew2]; linarith
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hD_pos.ne' (by positivity)] at hlog
    linarith
  have hD0_le : D + Real.log (2 + 100 * D) ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp h1; linarith
  have hH_div_logD : H (η * Real.log D) / Real.log D ≤ 5 / 4 := by
    have hlogD_pos : 0 < Real.log D := by linarith
    rw [div_le_iff₀ hlogD_pos]
    have h3' := (div_lt_iff₀ hlogD_pos).mp h3
    linarith
  have hterm1 : (D + Real.log (2 + 100 * D)) * H (η * Real.log D) / Real.log D ≤ 2 * D := by
    have hH_nn : 0 ≤ H (η * Real.log D) := (H_pos (by positivity)).le
    have hrew : (D + Real.log (2 + 100 * D)) * H (η * Real.log D) / Real.log D =
        (D + Real.log (2 + 100 * D)) * (H (η * Real.log D) / Real.log D) := by ring
    rw [hrew]
    nlinarith [mul_le_mul hD0_le hH_div_logD (div_nonneg hH_nn (by linarith)) (by linarith)]
  -- Bound prime sum deterministically: ∑_{p ≤ D} b / √p ≤ (4 + 18 H) * 2 √D ≤ D / 2
  have hsum_inv_sqrt : ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt D := by
    have hsub : primeIoc 0 (Real.log D) ⊆ Finset.Icc 1 ⌊D⌋₊ := by
      intro p hp
      have hmem := mem_primeIoc.mp hp
      have hp_le : (p : ℝ) ≤ D := by
        have := (Real.log_le_iff_le_exp (by exact_mod_cast hmem.1.pos)).mp hmem.2.2
        rwa [Real.exp_log hD_pos] at this
      exact Finset.mem_Icc.mpr ⟨hmem.1.one_le, (Nat.le_floor_iff hD_pos.le).mpr hp_le⟩
    have htele : ∀ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) ≤
        2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hs1 : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
      have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
      rw [div_le_iff₀ hsn]
      nlinarith
    calc ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊D⌋₊, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) :=
          Finset.sum_le_sum htele
      _ = 2 * Real.sqrt (⌊D⌋₊ : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          have hIco : Finset.Icc 1 ⌊D⌋₊ = Finset.Ico 1 (⌊D⌋₊ + 1) := by ext n; simp
          rw [hIco]
          have h1le : 1 ≤ ⌊D⌋₊ + 1 := by omega
          have h := Finset.sum_Ico_sub (f := fun n : ℕ => Real.sqrt ((n : ℝ) - 1)) h1le
          have heq : ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) =
              ∑ n ∈ Finset.Ico 1 (⌊D⌋₊ + 1), (Real.sqrt (((n + 1 : ℕ) : ℝ) - 1) - Real.sqrt ((n : ℝ) - 1)) := by
            apply Finset.sum_congr rfl; intro n _
            have hn' : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
            rw [hn']
          rw [heq, h]
          have h0 : Real.sqrt ((1 : ℝ) - 1) = 0 := by norm_num
          have htop : (((⌊D⌋₊ + 1 : ℕ) : ℝ) - 1) = (⌊D⌋₊ : ℝ) := by push_cast; ring
          rw [htop]; push_cast; rw [h0]; ring
      _ ≤ 2 * Real.sqrt D := by
          gcongr; exact Nat.floor_le hD_pos.le
  have hprime_term :
      (-(∑ p ∈ primeIoc 0 (Real.log D),
        ((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤ D / 2 := by
    have hH_nn : 0 ≤ H (η * Real.log D) := (H_pos (by positivity)).le
    have hsum_le :
        (-(∑ p ∈ primeIoc 0 (Real.log D),
          ((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤
        (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) := by
      rw [Complex.neg_re, Complex.re_sum]
      let g : ℕ → ℝ := fun p =>
        (((gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)).re
      calc -(∑ p ∈ primeIoc 0 (Real.log D), g p)
          ≤ |∑ p ∈ primeIoc 0 (Real.log D), g p| := neg_le_abs _
        _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), |g p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primeIoc 0 (Real.log D), (4 + 18 * H (η * Real.log D)) * (1 / Real.sqrt (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            have hmem := mem_primeIoc.mp hp
            dsimp only [g]
            apply (Complex.abs_re_le_norm _).trans
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hphase : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmem.1.ne_zero), ← Complex.ofReal_natCast,
                ← Complex.ofReal_log (by exact_mod_cast hmem.1.pos.le)]
              have : ((Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hphase, mul_one]
            have hwnn : 0 ≤ gwWeight η (Real.log D) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) :=
              div_nonneg (gwWeight_nonneg hmem.2.1.le hmem.2.2 hη) (Real.sqrt_nonneg _)
            rw [abs_of_nonneg hwnn]
            apply (mul_le_of_le_one_right hwnn (χ.norm_le_one _)).trans
            have hwb := gwWeight_bound (by linarith) hmem.2.1 hmem.2.2 hη (by linarith)
            have hexp1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith only [hη, hmem.2.1])
            have hv0 : 0 ≤ Real.log (p : ℝ) / Real.log D := div_nonneg hmem.2.1.le (by linarith)
            have hv1 : Real.log (p : ℝ) / Real.log D ≤ 1 := (div_le_one (by linarith)).mpr hmem.2.2
            have hprod1 : (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) ≤ 1 := by
              nlinarith only [hv0, hv1]
            have hwb' : gwWeight η (Real.log D) (Real.log (p : ℝ)) ≤ 4 + 18 * H (η * Real.log D) := by
              have hre : 18 * (Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D) * H (η * Real.log D) =
                  18 * ((Real.log (p : ℝ) / Real.log D) * (1 - Real.log (p : ℝ) / Real.log D)) * H (η * Real.log D) := by ring
              rw [hre] at hwb
              nlinarith only [hwb, hexp1, hprod1, hH_nn]
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hwb' (Real.sqrt_nonneg _)
        _ = (4 + 18 * H (η * Real.log D)) * ∑ p ∈ primeIoc 0 (Real.log D), (1 : ℝ) / Real.sqrt (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hsum_inv_sqrt (by linarith only [hH_nn])
    have h5' := (div_lt_iff₀ (Real.sqrt_pos.mpr hD_pos)).mp h5
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    have h1 : (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) ≤
        (8 + 36 * (Real.log D + Real.log (1 + 1 / c) + 1)) * Real.sqrt D := by
      have hre : (4 + 18 * H (η * Real.log D)) * (2 * Real.sqrt D) = (8 + 36 * H (η * Real.log D)) * Real.sqrt D := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (by linarith only [hH_bnd]) (Real.sqrt_nonneg D)
    have h2 := mul_le_mul_of_nonneg_right h5'.le (Real.sqrt_nonneg D)
    have h3 : 1 / 2 * Real.sqrt D * Real.sqrt D = D / 2 := by rw [mul_assoc, hsq]; ring
    linarith only [hsum_le, h1, h2, h3]
  have herr_term : 64 * Real.log (1 / η) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * H (η * Real.log D) ≤ D / 2 := by
    have hlog_inv : Real.log (1 / η) ≤ Real.log (D / c) := by
      apply Real.log_le_log (by positivity)
      have : 1 / η ≤ D / c := by
        rw [div_le_div_iff₀ hη hc]
        have := (div_le_iff₀ hD_pos).mp hηc; linarith
      exact this
    have h4' := (div_lt_iff₀ hD_pos).mp h4
    nlinarith only [h4', hlog_inv, hH_bnd, hCgw]
  dsimp only [D] at hgw' hterm1 hprime_term herr_term hD_pos ⊢
  linarith only [hgw', hterm1, hprime_term, herr_term, hD_pos]

/-! ### Prime-block variance bounds and HighTailBound -/

lemma elem_k_sub_seven_log {k u : ℝ} (hk : 0 < k) (hu : 1 ≤ u) :
    -(7 * (Real.log (7 / k) + 1) + k) ≤ k * (u - 1) - 7 * Real.log u := by
  have hpos : 0 < (k / 7) * u := by positivity
  have hlog : Real.log ((k / 7) * u) ≤ (k / 7) * u - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by linarith)] at hlog
  have hinv : Real.log (k / 7) = -Real.log (7 / k) := by
    rw [Real.log_div hk.ne' (by norm_num), Real.log_div (by norm_num) hk.ne']; ring
  rw [hinv] at hlog
  nlinarith

lemma block_var_j {η w : ℝ} {J j : ℕ} (hη : 0 < η) (_hη4 : η ≤ 1 / 4)
    (hw : 1 / 4 ≤ w) (hJ : 4 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hH : H (η * ((J : ℝ) * w)) ≤ (J : ℝ))
    (c : ℕ → ℂ)
    (hc : ∀ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
      ‖c p‖ ≤ (5 + 18 * (Real.log (p : ℝ) / ((J : ℝ) * w)) * (1 - Real.log (p : ℝ) / ((J : ℝ) * w)) *
        H (η * ((J : ℝ) * w))) / Real.sqrt (p : ℝ)) :
    (∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c p‖ ^ 2 ≤
      25000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ))) ∧
    (∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c p‖ / Real.sqrt (p : ℝ) ≤
      400 * (((J - j : ℕ) : ℝ) / (j : ℝ))) := by
  let h := (J : ℝ) * w
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hJR : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hju_eq : ((J - j : ℕ) : ℝ) = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ.le
  have hju1 : (1 : ℝ) ≤ ((J - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J - j by omega)
  have hH0 : 0 ≤ H (η * h) := (H_pos (by positivity)).le
  have hrecip : ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), (p : ℝ)⁻¹ ≤ 8 / (j : ℝ) := by
    have ha0 : 0 < (j : ℝ) * w := by positivity
    have hab : (j : ℝ) * w ≤ ((j + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
    apply (sum_inv_prime ha0 hab).trans
    have hlog4_lt : Real.log 4 < 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsub : 1 + ((j + 1 : ℕ) : ℝ) * w - (j : ℝ) * w = 1 + w := by push_cast; ring
    rw [hsub, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  let M : ℝ := 5 + 18 * (((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ))
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hpt : ∀ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c p‖ ≤ M / Real.sqrt (p : ℝ) := by
    intro p hp
    apply (hc p hp).trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hmem := mem_primeIoc.mp hp
    have hv_lo : (j : ℝ) / (J : ℝ) ≤ Real.log (p : ℝ) / h := by
      dsimp [h]; rw [div_le_div_iff₀ (by positivity) hh0]; nlinarith [hmem.2.1]
    have hv_hi : Real.log (p : ℝ) / h ≤ ((j + 1 : ℕ) : ℝ) / (J : ℝ) := by
      dsimp [h]; rw [div_le_div_iff₀ hh0 (by positivity)]; nlinarith [hmem.2.2]
    have h1mv : 1 - Real.log (p : ℝ) / h ≤ ((J - j : ℕ) : ℝ) / (J : ℝ) := by
      rw [hju_eq, sub_div, div_self (by positivity)]; linarith
    have hv0 : 0 ≤ Real.log (p : ℝ) / h := le_trans (by positivity) hv_lo
    have h1mv0 : 0 ≤ 1 - Real.log (p : ℝ) / h := by
      have hle1 : Real.log (p : ℝ) / h ≤ 1 := by
        apply hv_hi.trans
        rw [div_le_one (by positivity)]; exact_mod_cast hjJ
      linarith
    have hprod : (Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h) ≤
        (((j + 1 : ℕ) : ℝ) / (J : ℝ)) * (((J - j : ℕ) : ℝ) / (J : ℝ)) :=
      mul_le_mul hv_hi h1mv h1mv0 (by positivity)
    have hmulH : 18 * (Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h) * H (η * h) ≤
        18 * (((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)) := by
      calc 18 * (Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h) * H (η * h)
          = 18 * ((Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h)) * H (η * h) := by ring
        _ ≤ 18 * ((((j + 1 : ℕ) : ℝ) / (J : ℝ)) * (((J - j : ℕ) : ℝ) / (J : ℝ))) * (J : ℝ) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hH hH0 (by positivity)
        _ = 18 * (((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)) := by
            field_simp [show (J : ℝ) ≠ 0 by positivity]
    dsimp [M]; linarith
  have hJ_le : (J : ℝ) ≤ 2 * (j : ℝ) * ((J - j : ℕ) : ℝ) ^ 2 := by
    by_cases hhalf : (J : ℝ) ≤ 2 * (j : ℝ)
    · nlinarith [sq_nonneg (((J - j : ℕ) : ℝ) - 1)]
    · push Not at hhalf
      have hju_gt : (J : ℝ) / 2 < ((J - j : ℕ) : ℝ) := by rw [hju_eq]; linarith
      nlinarith [sq_nonneg (((J - j : ℕ) : ℝ) - (J : ℝ) / 2)]
  constructor
  · calc ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c p‖ ^ 2
        ≤ ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), M ^ 2 * (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum; intro p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeIoc.mp hp).1.pos
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt p hp) 2
          rw [div_pow, Real.sq_sqrt hp0.le, div_eq_mul_inv] at h1
          exact h1
      _ = M ^ 2 * ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ M ^ 2 * (8 / (j : ℝ)) := mul_le_mul_of_nonneg_left hrecip (sq_nonneg _)
      _ ≤ 25000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) := by
          have hMsq : M ^ 2 ≤ 50 + 648 * ((((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)) ^ 2) := by
            dsimp [M]; nlinarith [sq_nonneg (5 - 18 * (((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)))]
          have hterm1 : 50 * (8 / (j : ℝ)) ≤ 800 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hJ_le]
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by push_cast; linarith
          have hj_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
          have hterm2 : 648 * ((((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)) ^ 2) * (8 / (j : ℝ)) ≤
              24000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) := by
            have hfrac : (((j + 1 : ℕ) : ℝ) ^ 2 / (J : ℝ)) / (j : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
              nlinarith
            have hrew : 648 * ((((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ)) ^ 2) * (8 / (j : ℝ)) =
                5184 * ((((j + 1 : ℕ) : ℝ) ^ 2 / (J : ℝ)) / (j : ℝ)) * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) := by
              field_simp [show (J : ℝ) ≠ 0 by positivity, show (j : ℝ) ≠ 0 by positivity]; ring
            rw [hrew]
            nlinarith [div_nonneg (sq_nonneg ((J - j : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ (J : ℝ))]
          nlinarith [mul_le_mul_of_nonneg_right hMsq (by positivity : (0 : ℝ) ≤ 8 / (j : ℝ))]
  · calc ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c p‖ / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), M * (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum; intro p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeIoc.mp hp).1.pos
          have h1 := div_le_div_of_nonneg_right (hpt p hp) (Real.sqrt_nonneg (p : ℝ))
          rw [div_div, Real.mul_self_sqrt hp0.le, div_eq_mul_inv] at h1
          exact h1
      _ = M * ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ M * (8 / (j : ℝ)) := mul_le_mul_of_nonneg_left hrecip hM0
      _ ≤ 400 * (((J - j : ℕ) : ℝ) / (j : ℝ)) := by
          have hj_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
          have hM_le : M ≤ 23 * ((J - j : ℕ) : ℝ) := by
            have hdiv1 : ((j + 1 : ℕ) : ℝ) / (J : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hj_le_J
            have hrew : ((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) / (J : ℝ) =
                (((j + 1 : ℕ) : ℝ) / (J : ℝ)) * ((J - j : ℕ) : ℝ) := by ring
            dsimp [M]; rw [hrew]; nlinarith
          have hmul := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 8 / (j : ℝ))
          have hrew2 : 23 * ((J - j : ℕ) : ℝ) * (8 / (j : ℝ)) = 184 * (((J - j : ℕ) : ℝ) / (j : ℝ)) := by ring
          rw [hrew2] at hmul
          nlinarith [div_nonneg (show (0 : ℝ) ≤ ((J - j : ℕ) : ℝ) by positivity) (by positivity : (0 : ℝ) ≤ (j : ℝ))]

lemma block0_var_untilt {η w : ℝ} {J : ℕ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hw : 1 / 4 ≤ w) (hJ : 4 ≤ J) (hH : H (η * ((J : ℝ) * w)) ≤ (J : ℝ)) :
    ∑ p ∈ primeIoc 0 w, (gwWeight η ((J : ℝ) * w) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 ≤
      128 * Real.log (1 / η) + 5000 := by
  let h := (J : ℝ) * w
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hw0 : 0 < w := by linarith
  have hH0 : 0 ≤ H (η * h) := (H_pos (by positivity)).le
  have hpt : ∀ p ∈ primeIoc 0 w,
      (gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 ≤
      32 * (Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)) +
      (648 / w ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
    intro p hp
    have hmem := mem_primeIoc.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
    have hle_h : Real.log (p : ℝ) ≤ h := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
      dsimp [h]; nlinarith [hmem.2.2]
    have hwb := gwWeight_bound hh0 hmem.2.1 hle_h hη (by linarith)
    have hwnn := gwWeight_nonneg hmem.2.1.le hle_h hη
    have h1mv : 1 - Real.log (p : ℝ) / h ≤ 1 := by linarith [div_nonneg hmem.2.1.le hh0.le]
    have hH_div : H (η * h) / h ≤ 1 / w := by
      dsimp [h]; rw [div_le_div_iff₀ (by positivity) hw0]; nlinarith
    have hlin : gwWeight η h (Real.log (p : ℝ)) ≤
        4 * Real.exp (-(η * Real.log (p : ℝ))) + 18 * (Real.log (p : ℝ) / w) := by
      have h2 : 18 * (Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h) * H (η * h) ≤
          18 * (Real.log (p : ℝ) / w) := by
        have : 18 * (Real.log (p : ℝ) / h) * (1 - Real.log (p : ℝ) / h) * H (η * h) =
            18 * Real.log (p : ℝ) * (H (η * h) / h) * (1 - Real.log (p : ℝ) / h) := by ring
        rw [this]
        have hpos1 : 0 ≤ 18 * Real.log (p : ℝ) * (H (η * h) / h) := by positivity
        calc 18 * Real.log (p : ℝ) * (H (η * h) / h) * (1 - Real.log (p : ℝ) / h)
            ≤ 18 * Real.log (p : ℝ) * (H (η * h) / h) * 1 := mul_le_mul_of_nonneg_left h1mv hpos1
          _ ≤ 18 * Real.log (p : ℝ) * (1 / w) * 1 := by gcongr
          _ = 18 * (Real.log (p : ℝ) / w) := by ring
      linarith
    have hsq : (gwWeight η h (Real.log (p : ℝ))) ^ 2 ≤
        32 * (Real.exp (-(η * Real.log (p : ℝ)))) ^ 2 + 648 * (Real.log (p : ℝ) / w) ^ 2 := by
      have h1 := pow_le_pow_left₀ hwnn hlin 2
      nlinarith [sq_nonneg (4 * Real.exp (-(η * Real.log (p : ℝ))) - 18 * (Real.log (p : ℝ) / w))]
    have hexp_sq : (Real.exp (-(η * Real.log (p : ℝ)))) ^ 2 ≤ Real.exp (-(η * Real.log (p : ℝ))) := by
      have hle1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hmem.2.1])
      nlinarith [Real.exp_nonneg (-(η * Real.log (p : ℝ)))]
    have hsq2 : (gwWeight η h (Real.log (p : ℝ))) ^ 2 ≤
        32 * Real.exp (-(η * Real.log (p : ℝ))) + 648 * (Real.log (p : ℝ) / w) ^ 2 := by
      linarith only [hsq, hexp_sq]
    rw [div_pow, Real.sq_sqrt hp0.le]
    have hdiv := div_le_div_of_nonneg_right hsq2 hp0.le
    calc (gwWeight η h (Real.log (p : ℝ))) ^ 2 / (p : ℝ)
        ≤ (32 * Real.exp (-(η * Real.log (p : ℝ))) + 648 * (Real.log (p : ℝ) / w) ^ 2) / (p : ℝ) := hdiv
      _ = 32 * (Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)) +
          (648 / w ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by field_simp
  calc ∑ p ∈ primeIoc 0 w, (gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2
      ≤ ∑ p ∈ primeIoc 0 w, (32 * (Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)) +
          (648 / w ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ))) := Finset.sum_le_sum hpt
    _ = 32 * ∑ p ∈ primeIoc 0 w, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) +
        (648 / w ^ 2) * ∑ p ∈ primeIoc 0 w, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 32 * (4 * Real.log (1 / η) + 12) + (648 / w ^ 2) * (Real.log 4 * w * (1 + w)) := by
        have h1 := sum_damped_inv_prime hη (by linarith) (primeIoc 0 w) (fun p hp => (mem_primeIoc.mp hp).1)
        have h2 := sum_log_sq_div_prime hw0
        have hnn : 0 ≤ 648 / w ^ 2 := by positivity
        nlinarith
    _ ≤ 128 * Real.log (1 / η) + 5000 := by
        have hlog4_lt : Real.log 4 < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
        have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have h1w : (1 + w) / w ≤ 5 := by rw [div_le_iff₀ hw0]; linarith
        have hrew : (648 / w ^ 2) * (Real.log 4 * w * (1 + w)) = 648 * Real.log 4 * ((1 + w) / w) := by
          field_simp [hw0.ne']
        rw [hrew]
        nlinarith

lemma sum_primeIoc_split {w : ℝ} (hw : 0 < w) (J : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ primeIoc 0 ((J : ℝ) * w), f p =
      ∑ j ∈ Finset.range J, ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), f p := by
  induction J with
  | zero => simp [primeIoc]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hdisj : Disjoint (primeIoc 0 ((J : ℝ) * w)) (primeIoc ((J : ℝ) * w) (((J + 1 : ℕ) : ℝ) * w)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_primeIoc.mp hp1).2.2
      have h2 := (mem_primeIoc.mp hp2).2.1
      linarith
    have hunion : primeIoc 0 (((J + 1 : ℕ) : ℝ) * w) =
        primeIoc 0 ((J : ℝ) * w) ∪ primeIoc ((J : ℝ) * w) (((J + 1 : ℕ) : ℝ) * w) := by
      ext p; simp only [Finset.mem_union, mem_primeIoc]
      constructor
      · rintro ⟨hp, h0, hhi⟩
        by_cases hmid : Real.log (p : ℝ) ≤ (J : ℝ) * w
        · exact Or.inl ⟨hp, h0, hmid⟩
        · exact Or.inr ⟨hp, lt_of_not_ge hmid, hhi⟩
      · rintro (⟨hp, h0, hle⟩ | ⟨hp, hgt, hhi⟩)
        · exact ⟨hp, h0, hle.trans (by push_cast; nlinarith)⟩
        · exact ⟨hp, lt_of_le_of_lt (by positivity) hgt, hhi⟩
    rw [hunion, Finset.sum_union hdisj]

lemma exp_neg_two_sqrt_le (W : ℕ) (hW : 1 ≤ W) :
    (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) ≤ 720 / (W : ℝ) ^ 2 := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * Real.sqrt (W : ℝ) by positivity) 7
  have hterm6 : (2 * Real.sqrt (W : ℝ)) ^ 6 / (Nat.factorial 6 : ℝ) ≤
      ∑ i ∈ Finset.range 7, (2 * Real.sqrt (W : ℝ)) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (2 * Real.sqrt (W : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hexp_ge : 64 * (W : ℝ) ^ 3 / 720 ≤ Real.exp (2 * Real.sqrt (W : ℝ)) := by
    have h6 : (2 * Real.sqrt (W : ℝ)) ^ 6 = 64 * (W : ℝ) ^ 3 := by
      have hsq : Real.sqrt (W : ℝ) ^ 2 = (W : ℝ) := Real.sq_sqrt hW0.le
      calc (2 * Real.sqrt (W : ℝ)) ^ 6 = 64 * (Real.sqrt (W : ℝ) ^ 2) ^ 3 := by ring
        _ = 64 * (W : ℝ) ^ 3 := by rw [hsq]
    have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6, hfac6] at hterm6
    exact hterm6.trans hsum
  have hinv : Real.exp (-2 * Real.sqrt (W : ℝ)) ≤ 720 / (64 * (W : ℝ) ^ 3) := by
    rw [show -2 * Real.sqrt (W : ℝ) = -(2 * Real.sqrt (W : ℝ)) by ring, Real.exp_neg]
    have h := inv_anti₀ (by positivity : (0 : ℝ) < 64 * (W : ℝ) ^ 3 / 720) hexp_ge
    rwa [inv_div] at h
  calc (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ))
      ≤ (W : ℝ) * (720 / (64 * (W : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hinv hW0.le
    _ = 720 / (64 * (W : ℝ) ^ 2) := by field_simp [hW0.ne']
    _ ≤ 720 / (W : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hW0) (by nlinarith [sq_nonneg (W : ℝ)])

/-- Single integer shell bound for the high tail `W ≤ Yval`, factored out to keep
checking fast and modular. -/
private lemma high_tail_shell
    {Cgw k Q η t : ℝ} (hCgw : 0 < Cgw) (hk : 0 < k) (hk1 : k ≤ 1)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ht : |t| ≤ 100 * Real.log Q)
    (hD100 : 100 ≤ Real.log Q)
    (hD_log2 : Real.log (2 + 100 * Real.log Q) * Real.log (4 * Real.log Q) / Real.log Q < 1 / 4)
    (hD_log1 : Real.log (2 + 100 * Real.log Q) / Real.log Q < 1 / 4)
    {W J : ℕ}
    (hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ))
    (hW_le_4D : (W : ℝ) ≤ 4 * Real.log Q)
    (hW_log6 : (Real.log (W : ℝ)) ^ 6 / Real.sqrt (W : ℝ) < k ^ 6 / (160000 * Real.exp 4))
    (hW_log2 : (Real.log (W : ℝ)) ^ 2 / (W : ℝ) < k ^ 2 / (10 * (250 + 2 * Cgw + 1)))
    (hW_log1 : Real.log (W : ℝ) / Real.sqrt (W : ℝ) < k / 4)
    (hW_c : (200 + 2 * Cgw + 64) ^ 2 * 100 ≤ (W : ℝ))
    (hLη_le : Real.log (1 / η) + 2 ≤ Real.sqrt (W : ℝ) / 128)
    (hJ4 : 4 ≤ J)
    (hJ_H : H (η * (Real.log Q + Real.log (2 + 100 * Real.log Q)) * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2)
    (hSWA_W : max 1 (Real.log 800000 + (7 * (Real.log (7 / k) + 1) + k) + 10) ≤ Real.log (W : ℝ) - k * (J : ℝ)) :
    Real.exp (2 * k * (W : ℝ)) *
      ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) / primCard Q) ≤
    300 * (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set D := Real.log Q
  set D0 := D + Real.log (2 + 100 * D)
  have hD_pos : 0 < D := by linarith only [hD100]
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith only [hD100])
    dsimp [D0]; linarith only [this]
  have hD0_pos : 0 < D0 := by linarith only [hD_pos, hD0_ge_D]
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; dsimp [D0]; linarith only [this]
  have hD_div_D0 : (3 / 4 : ℝ) ≤ D / D0 := by
    rw [le_div_iff₀ (by linarith only [hD_pos, hD0_ge_D])]; linarith only [hD0_le, hD_pos]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith only [hW_ge_1000]
  have hJ_le_log : (J : ℝ) ≤ Real.log (W : ℝ) / k := by
    rw [le_div_iff₀ hk]
    have h1 : (1 : ℝ) ≤ max 1 (Real.log 800000 + (7 * (Real.log (7 / k) + 1) + k) + 10) := le_max_left _ _
    linarith only [h1, hSWA_W]
  have hJ_rt : (J : ℝ) < Real.sqrt (W : ℝ) / 4 := by
    have hlog1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hW_pos)).mp hW_log1
    have hmul := mul_le_mul_of_nonneg_left hJ_le_log hk.le
    rw [mul_div_cancel₀ _ hk.ne'] at hmul
    nlinarith only [hmul, hlog1, hk]
  have hJ_le_W : (J : ℝ) ≤ (W : ℝ) := by
    have hsq_le : Real.sqrt (W : ℝ) ≤ (W : ℝ) := by
      nlinarith only [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W : ℝ), hW_ge_1000]
    linarith only [hJ_rt, hsq_le, Real.sqrt_nonneg (W : ℝ)]
  let w : ℝ := D0 / (W : ℝ)
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hW_pos]; linarith only [hW_le_4D, hD0_ge_D]
  have hw0 : 0 < w := by linarith only [hw_ge]
  let h : ℝ := (J : ℝ) * w
  have hh1 : 1 ≤ h := by
    have hJ4R : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
    dsimp [h]; nlinarith only [hJ4R, hw_ge]
  have hηh_eq : η * h = η * D0 * (J : ℝ) / (W : ℝ) := by dsimp [h, w]; ring
  have hH_le_Jm2 : H (η * h) ≤ (J : ℝ) - 2 := by rwa [hηh_eq]
  have hH_le_J : H (η * h) ≤ (J : ℝ) := by linarith only [hH_le_Jm2]
  let cut : ℕ → ℝ := fun j => (W : ℝ) / (4 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)
  let Sblk : ℕ → ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ := fun j {q} χ =>
    ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
      ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)
  have hcover : ∀ q (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prims q),
      haveI : NeZero q := ⟨by have := (Finset.mem_Ioc.mp hq).1; omega⟩
      (W : ℝ) ≤ Yval q χ η t → ∃ j ∈ Finset.range J, cut j < ‖Sblk j χ‖ := by
    intro q hq χ hχ hY
    have hgw' := gw_primes_only hCgw hgw hQ1 hη hη4 hh1 ht hq χ hχ
    dsimp only at hgw'
    have hDt_part : D0 * H (η * h) / h ≤ (W : ℝ) - 2 * (W : ℝ) / (J : ℝ) := by
      have hrew : D0 * H (η * h) / h = (W : ℝ) * H (η * h) / (J : ℝ) := by
        dsimp [h, w]; field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity, show D0 ≠ 0 by linarith only [hD_pos, hD0_ge_D]]
      rw [hrew, show (W : ℝ) - 2 * (W : ℝ) / (J : ℝ) = (W : ℝ) * ((J : ℝ) - 2) / (J : ℝ) by
        field_simp [show (J : ℝ) ≠ 0 by positivity]]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le_Jm2 hW_pos.le) (by positivity)
    have herr_small : 64 * Real.log (1 / η) + (200 + 2 * Cgw) + (250 + 2 * Cgw) * H (η * h) < (W : ℝ) / (J : ℝ) := by
      have h1 : (250 + 2 * Cgw) * H (η * h) ≤ (250 + 2 * Cgw) * (J : ℝ) :=
        mul_le_mul_of_nonneg_left hH_le_J (by positivity)
      have hKpos : (0 : ℝ) < 10 * (250 + 2 * Cgw + 1) := by positivity
      have hJsq : (J : ℝ) ^ 2 < (W : ℝ) / (10 * (250 + 2 * Cgw + 1)) := by
        have hJ2 : (J : ℝ) ^ 2 ≤ (Real.log (W : ℝ)) ^ 2 / k ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hJ_le_log 2; rwa [div_pow] at this
        have hlt : (Real.log (W : ℝ)) ^ 2 / k ^ 2 < (W : ℝ) / (10 * (250 + 2 * Cgw + 1)) := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hk) hKpos]
          have hcross := (div_lt_div_iff₀ hW_pos hKpos).mp hW_log2
          linarith only [hcross]
        exact hJ2.trans_lt hlt
      have htermH : (250 + 2 * Cgw) * (J : ℝ) < (W : ℝ) / (10 * (J : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (J : ℝ))]
        have hmul := (lt_div_iff₀ hKpos).mp hJsq
        nlinarith only [hmul, sq_nonneg (J : ℝ)]
      have hconst_le : 200 + 2 * Cgw ≤ Real.sqrt (W : ℝ) / 10 := by
        have h1 := Real.sqrt_le_sqrt hW_c
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          show Real.sqrt 100 = 10 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
        linarith only [h1]
      have hsqrt_lt : Real.sqrt (W : ℝ) < (W : ℝ) / (4 * (J : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (J : ℝ))]
        have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
        nlinarith only [hJ_rt, hsqW, Real.sqrt_pos.mpr hW_pos]
      have hWJ_pos : 0 < (W : ℝ) / (J : ℝ) := by positivity
      have hdiv4 : (W : ℝ) / (4 * (J : ℝ)) = (1 / 4) * ((W : ℝ) / (J : ℝ)) := by ring
      have hdiv10 : (W : ℝ) / (10 * (J : ℝ)) = (1 / 10) * ((W : ℝ) / (J : ℝ)) := by ring
      linarith only [h1, htermH, hLη_le, hconst_le, hsqrt_lt, hWJ_pos, hdiv4, hdiv10]
    by_contra hall; push Not at hall
    have hsum_cut : ∑ j ∈ Finset.range J, cut j ≤ (W : ℝ) / (2 * (J : ℝ)) := by
      have hbij : ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 =
          ∑ u ∈ Finset.Icc 1 J, (1 : ℝ) / (u : ℝ) ^ 2 := by
        apply Finset.sum_bij (fun j _ => J - j)
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
        · intro u hu; rw [Finset.mem_Icc] at hu; exact ⟨J - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hrew : ∑ j ∈ Finset.range J, cut j =
          ((W : ℝ) / (4 * (J : ℝ))) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [cut]; ring
      rw [hrew, hbij]
      have h2 := sum_inv_sq_Icc J
      have hnn : 0 ≤ (W : ℝ) / (4 * (J : ℝ)) := by positivity
      nlinarith only [h2, hnn, show (W : ℝ) / (4 * (J : ℝ)) * 2 = (W : ℝ) / (2 * (J : ℝ)) by ring]
    have hprime_le : (-(∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q))).re ≤ (W : ℝ) / (2 * (J : ℝ)) := by
      rw [sum_primeIoc_split hw0 J]
      apply (Complex.re_le_norm _).trans
      rw [norm_neg]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hall j hj).trans hsum_cut)
    have hWJ_pos : 0 < (W : ℝ) / (J : ℝ) := by positivity
    have hdiv2 : (W : ℝ) / (2 * (J : ℝ)) = (1 / 2) * ((W : ℝ) / (J : ℝ)) := by ring
    have h2WJ : 2 * (W : ℝ) / (J : ℝ) = 2 * ((W : ℝ) / (J : ℝ)) := by ring
    dsimp only [D0, D] at hDt_part
    linarith only [hY, hgw', hDt_part, herr_small, hprime_le, hWJ_pos, hdiv2, h2WJ]
  have hunion :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro χ hχ
    by_cases hY : (W : ℝ) ≤ Yval q χ η t
    · simp only [hY, ↓reduceIte]
      obtain ⟨j0, hj0, hgt⟩ := hcover q hq χ hχ hY
      calc (1 : ℝ) = if cut j0 < ‖Sblk j0 χ‖ then 1 else 0 := by simp [hgt]
        _ ≤ ∑ j ∈ Finset.range J, if cut j < ‖Sblk j χ‖ then 1 else 0 :=
            Finset.single_le_sum (f := fun j => if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) hj0
    · simp only [hY, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hblk_tail : ∀ j ∈ Finset.range J,
      Real.exp (2 * k * (W : ℝ)) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) / primCard Q) ≤
      300 * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp hj
    have hcut_pos : 0 < cut j := by
      dsimp [cut]
      have : 0 < ((J - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < J - j by omega)
      positivity
    let m : ℕ := ⌊(2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ)⌋₊
    have hmarkov : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) ≤
        (cut j) ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, ‖Sblk j χ‖ ^ (2 * m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro χ _
      by_cases hgt : cut j < ‖Sblk j χ‖
      · simp only [hgt, ↓reduceIte, zpow_neg, zpow_natCast]
        rw [inv_mul_eq_div, one_le_div (pow_pos hcut_pos _)]
        exact pow_le_pow_left₀ hcut_pos.le hgt.le _
      · simp only [hgt, ↓reduceIte]
        exact mul_nonneg (zpow_nonneg hcut_pos.le _) (pow_nonneg (norm_nonneg _) _)
    have hX_len : (Real.exp (((j + 1 : ℕ) : ℝ) * w)) ^ m ≤ Q ^ 2 := by
      rw [← Real.exp_nat_mul]
      have hm_le : (m : ℝ) ≤ (2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
      have hexp_le : (m : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 2 * D := by
        have hmul := mul_le_mul_of_nonneg_right hm_le (show 0 ≤ ((j + 1 : ℕ) : ℝ) * w by positivity)
        have hsimp : (2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = 2 * D := by
          dsimp [w]; field_simp [hW_pos.ne', show D0 ≠ 0 by linarith only [hD_pos, hD0_ge_D], show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        linarith only [hmul, hsimp]
      have hQ2 : Real.exp (2 * D) = Q ^ 2 := by
        rw [show (2 : ℝ) * D = (2 : ℕ) * Real.log Q by simp [D], Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
      exact (Real.exp_le_exp.mpr hexp_le).trans_eq hQ2
    let c_blk : ℕ → ℂ := fun p =>
      ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))
    have hmom := untilted_block_moment hQ1 (Real.one_le_exp (by positivity))
      (primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w))
      (fun p hp => ⟨(mem_primeIoc.mp hp).1,
        (Real.log_le_iff_le_exp (by exact_mod_cast (mem_primeIoc.mp hp).1.pos)).mp (mem_primeIoc.mp hp).2.2⟩)
      c_blk m hX_len
    have hnorm_c : ∀ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
        ‖c_blk p‖ = gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
      intro p hp
      have hmem := mem_primeIoc.mp hp
      have hle_h : Real.log (p : ℝ) ≤ h := by
        have hleJ : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
        dsimp [h]; nlinarith only [hleJ, hw0, hmem.2.2]
      have hphase : ‖(p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hmem.1.ne_zero), ← Complex.ofReal_natCast,
          ← Complex.ofReal_log (by exact_mod_cast hmem.1.pos.le)]
        have : ((Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * Complex.I)) = (((-Real.log (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      dsimp only [c_blk]
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hmem.1.one_lt)
      rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (gwWeight_nonneg hlogp_pos.le hle_h hη) (Real.sqrt_nonneg _))]
    let σ2 : ℝ := ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c_blk p‖ ^ 2
    have hcomb : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) / primCard Q) ≤
        300 * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m := by
      have h1 : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) / primCard Q) ≤
          (cut j) ^ (-((2 * m : ℕ) : ℤ)) * (300 * (m.factorial : ℝ) * σ2 ^ m) := by
        calc _ ≤ ((cut j) ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
                ∑ χ ∈ prims q, ‖Sblk j χ‖ ^ (2 * m)) / primCard Q :=
              div_le_div_of_nonneg_right hmarkov hpc_pos.le
          _ = (cut j) ^ (-((2 * m : ℕ) : ℤ)) * ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
                ∑ χ ∈ prims q, ‖Sblk j χ‖ ^ (2 * m)) / primCard Q) := by ring
          _ ≤ (cut j) ^ (-((2 * m : ℕ) : ℤ)) * (300 * (m.factorial : ℝ) * σ2 ^ m) :=
              mul_le_mul_of_nonneg_left hmom (zpow_nonneg hcut_pos.le _)
      have hfact := fact_le_pow m
      have hrew : (cut j) ^ (-((2 * m : ℕ) : ℤ)) * (300 * (m : ℝ) ^ m * σ2 ^ m) =
          300 * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m := by
        generalize cut j = x
        rw [zpow_neg, zpow_natCast, pow_mul, div_pow, mul_pow, div_eq_mul_inv]; ring
      have h2 : (cut j) ^ (-((2 * m : ℕ) : ℤ)) * (300 * (m.factorial : ℝ) * σ2 ^ m) ≤
          (cut j) ^ (-((2 * m : ℕ) : ℤ)) * (300 * (m : ℝ) ^ m * σ2 ^ m) := by gcongr
      exact (h1.trans h2).trans_eq hrew
    have hratio_nn : 0 ≤ (m : ℝ) * σ2 / (cut j) ^ 2 := by
      have hσ2_nn : 0 ≤ σ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hsqrt_le_W : Real.sqrt (W : ℝ) ≤ (W : ℝ) / 30 := by
      have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
      have hrt30 : (30 : ℝ) ≤ Real.sqrt (W : ℝ) := by
        have := Real.sqrt_le_sqrt (show (30 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
        rwa [Real.sqrt_sq (by norm_num)] at this
      nlinarith only [hsqW, hrt30]
    have hpow_bnd : Real.exp (2 * k * (W : ℝ)) * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m ≤
        Real.exp (-2 * Real.sqrt (W : ℝ)) := by
      by_cases hj0 : j = 0
      · subst hj0
        have hm_ge_W : (W : ℝ) ≤ (m : ℝ) := by
          have h1 : (2 * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
          have h2 : (2 * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) = 2 * (D / D0) * (W : ℝ) := by push_cast; ring
          rw [h2] at h1; nlinarith only [h1, hD_div_D0, hW_ge_1000]
        have hm_le_2W : (m : ℝ) ≤ 2 * (W : ℝ) := by
          have h1 : (m : ℝ) ≤ (2 * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
          have h2 : D / D0 ≤ 1 := (div_le_one (by linarith only [hD_pos, hD0_ge_D])).mpr hD0_ge_D
          have h3 : (2 * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) = 2 * (D / D0) * (W : ℝ) := by push_cast; ring
          rw [h3] at h1; nlinarith only [h1, h2, hW_pos]
        have hσ2_le : σ2 ≤ 3 * Real.sqrt (W : ℝ) := by
          have hσ2_eq : σ2 = ∑ p ∈ primeIoc 0 w,
              (gwWeight η ((J : ℝ) * w) (Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) ^ 2 := by
            dsimp only [σ2]
            have h0w : ((0 : ℕ) : ℝ) * w = 0 := by simp
            have h1w : (((0 + 1 : ℕ) : ℝ) * w) = w := by simp
            rw [h0w, h1w]
            apply Finset.sum_congr rfl; intro p hp
            rw [hnorm_c p (by rwa [h0w, h1w])]
          rw [hσ2_eq]
          have hb0 := block0_var_untilt hη hη4 hw_ge hJ4 hH_le_J
          have h5000 : (5000 : ℝ) ≤ 2 * Real.sqrt (W : ℝ) := by
            have h1 := Real.sqrt_le_sqrt hW_c
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
              show Real.sqrt 100 = 10 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
            linarith only [h1, hCgw]
          linarith only [hb0, hLη_le, h5000]
        have hratio_le : (m : ℝ) * σ2 / (cut 0) ^ 2 ≤ Real.exp (-4) := by
          have hcut0 : cut 0 = (W : ℝ) / (4 * (J : ℝ) ^ 3) := by
            dsimp [cut]; simp [pow_succ]; ring
          rw [hcut0]
          have h1 : (m : ℝ) * σ2 / ((W : ℝ) / (4 * (J : ℝ) ^ 3)) ^ 2 ≤
              (2 * (W : ℝ)) * (3 * Real.sqrt (W : ℝ)) / ((W : ℝ) / (4 * (J : ℝ) ^ 3)) ^ 2 := by gcongr
          have h2 : (2 * (W : ℝ)) * (3 * Real.sqrt (W : ℝ)) / ((W : ℝ) / (4 * (J : ℝ) ^ 3)) ^ 2 =
              96 * (J : ℝ) ^ 6 / Real.sqrt (W : ℝ) := by
            have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
            field_simp [hW_pos.ne', (Real.sqrt_pos.mpr hW_pos).ne']
            nlinarith only [hsqW]
          have hJ6 : (J : ℝ) ^ 6 ≤ (Real.log (W : ℝ)) ^ 6 / k ^ 6 := by
            have := pow_le_pow_left₀ (by positivity) hJ_le_log 6; rwa [div_pow] at this
          have h3 : 96 * (J : ℝ) ^ 6 / Real.sqrt (W : ℝ) ≤ 96 / (160000 * Real.exp 4) := by
            calc 96 * (J : ℝ) ^ 6 / Real.sqrt (W : ℝ)
                ≤ 96 * ((Real.log (W : ℝ)) ^ 6 / k ^ 6) / Real.sqrt (W : ℝ) := by gcongr
              _ = (96 / k ^ 6) * ((Real.log (W : ℝ)) ^ 6 / Real.sqrt (W : ℝ)) := by ring
              _ ≤ (96 / k ^ 6) * (k ^ 6 / (160000 * Real.exp 4)) :=
                  mul_le_mul_of_nonneg_left hW_log6.le (by positivity)
              _ = 96 / (160000 * Real.exp 4) := by field_simp [hk.ne']
          have h4 : 96 / (160000 * Real.exp 4) ≤ Real.exp (-4) := by
            rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 4)]
            nlinarith only [Real.exp_pos 4]
          exact (h1.trans_eq h2).trans (h3.trans h4)
        calc Real.exp (2 * k * (W : ℝ)) * ((m : ℝ) * σ2 / (cut 0) ^ 2) ^ m
            ≤ Real.exp (2 * k * (W : ℝ)) * (Real.exp (-4)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le m) (Real.exp_nonneg _)
          _ = Real.exp (2 * k * (W : ℝ) + (m : ℝ) * (-4)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith only [hk1, hm_ge_W, hsqrt_le_W, hW_pos])
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hc_blk_bnd : ∀ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
            ‖c_blk p‖ ≤ (5 + 18 * (Real.log (p : ℝ) / ((J : ℝ) * w)) *
              (1 - Real.log (p : ℝ) / ((J : ℝ) * w)) * H (η * ((J : ℝ) * w))) / Real.sqrt (p : ℝ) := by
          intro p hp
          rw [hnorm_c p hp]
          have hmem := mem_primeIoc.mp hp
          have hle_h : Real.log (p : ℝ) ≤ h := by
            have hleJ : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
            dsimp [h]; nlinarith only [hleJ, hw0, hmem.2.2]
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hmem.1.one_lt)
          have hwb := gwWeight_bound (by linarith only [hh1]) hlogp_pos hle_h hη (by linarith only [hη4])
          have hexp1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hη, hlogp_pos])
          exact div_le_div_of_nonneg_right (by linarith only [hwb, hexp1]) (Real.sqrt_nonneg _)
        have hσ2_le : σ2 ≤ 25000 * (((J - j : ℕ) : ℝ) ^ 2 / (J : ℝ)) :=
          (block_var_j hη hη4 hw_ge hJ4 hj1 hjJ hH_le_J c_blk hc_blk_bnd).1
        let u : ℝ := ((J - j : ℕ) : ℝ)
        have hu1 : 1 ≤ u := by dsimp only [u]; exact_mod_cast (show 1 ≤ J - j by omega)
        have hu_eq : u = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ.le
        have hJ_le_prod : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * u := by
          have hnat : J ≤ (j + 1) * (J - j) := by
            have : (j + 1) * (J - j) = J + j * (J - j - 1) := by
              zify [hjJ.le, show 1 ≤ J - j by omega]; ring
            omega
          dsimp only [u]; exact_mod_cast hnat
        have hm_le_real : (m : ℝ) ≤ (2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
        have hm_le_2W : (m : ℝ) ≤ 2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          have hD1 : D / D0 ≤ 1 := (div_le_one (by linarith only [hD_pos, hD0_ge_D])).mpr hD0_ge_D
          have hrew : (2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) =
              (D / D0) * (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
          rw [hrew] at hm_le_real
          nlinarith only [hm_le_real, hD1, div_nonneg (show 0 ≤ 2 * (W : ℝ) by positivity) (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity)]
        have hratio_le_poly : (m : ℝ) * σ2 / (cut j) ^ 2 ≤ 800000 * u ^ 7 / (W : ℝ) := by
          have h1 : (m : ℝ) * σ2 / (cut j) ^ 2 ≤
              (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
                ((W : ℝ) / (4 * (J : ℝ) * u ^ 2)) ^ 2 := by
            dsimp only [cut, u]; gcongr
          have h2 : (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
              ((W : ℝ) / (4 * (J : ℝ) * u ^ 2)) ^ 2 =
              800000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := by
            field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity, show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
            ring
          have h3 : (J : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u := (div_le_iff₀ (by positivity)).mpr (by linarith only [hJ_le_prod])
          calc (m : ℝ) * σ2 / (cut j) ^ 2
              ≤ 800000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := h1.trans_eq h2
            _ ≤ 800000 * u * u ^ 6 / (W : ℝ) := by gcongr
            _ = 800000 * u ^ 7 / (W : ℝ) := by ring
        have hpoly_le_exp : 800000 * u ^ 7 / (W : ℝ) ≤ Real.exp (-(k * ((j + 1 : ℕ) : ℝ) + 10)) := by
          have hpos : 0 < 800000 * u ^ 7 / (W : ℝ) := by positivity
          rw [← Real.exp_log hpos]
          apply Real.exp_le_exp.mpr
          rw [Real.log_div (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have hcast7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
          rw [hcast7]
          have helem := elem_k_sub_seven_log hk hu1
          have hC1_ge : Real.log 800000 + (7 * (Real.log (7 / k) + 1) + k) + 10 ≤
              max 1 (Real.log 800000 + (7 * (Real.log (7 / k) + 1) + k) + 10) := le_max_right _ _
          have hj_eq : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - u + 1 := by push_cast; linarith only [hu_eq]
          rw [hj_eq]
          linarith only [helem, hC1_ge, hSWA_W]
        have hratio_le_exp : (m : ℝ) * σ2 / (cut j) ^ 2 ≤ Real.exp (-(k * ((j + 1 : ℕ) : ℝ) + 10)) :=
          hratio_le_poly.trans hpoly_le_exp
        have hm_gt : (2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
        have hexp_main : 2 * k * (W : ℝ) + (m : ℝ) * (-(k * ((j + 1 : ℕ) : ℝ) + 10)) ≤ -2 * Real.sqrt (W : ℝ) := by
          have hm_mul : ((2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1) * (k * ((j + 1 : ℕ) : ℝ) + 10) ≤
              (m : ℝ) * (k * ((j + 1 : ℕ) : ℝ) + 10) :=
            mul_le_mul_of_nonneg_right hm_gt.le (by positivity)
          have hexpand : ((2 * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1) * (k * ((j + 1 : ℕ) : ℝ) + 10) =
              2 * k * (W : ℝ) * (D / D0) + 20 * (D / D0) * ((W : ℝ) / ((j + 1 : ℕ) : ℝ)) -
                k * ((j + 1 : ℕ) : ℝ) - 10 := by
            field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity, show D0 ≠ 0 by linarith only [hD_pos, hD0_ge_D]]
            ring
          rw [hexpand] at hm_mul
          have hdefect : 2 * k * (W : ℝ) * (1 - D / D0) ≤ (W : ℝ) / (2 * (J : ℝ)) := by
            have h1sub : 1 - D / D0 ≤ Real.log (2 + 100 * D) / D := by
              have hsub_eq : 1 - D / D0 = Real.log (2 + 100 * D) / D0 := by
                have h1 : 1 - D / D0 = (D0 - D) / D0 := by field_simp [hD0_pos.ne']
                have h2 : D0 - D = Real.log (2 + 100 * D) := by dsimp [D0]; ring
                rw [h1, h2]
              rw [hsub_eq]
              exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hD100])) hD_pos hD0_ge_D
            have hkJ_le : k * (J : ℝ) ≤ Real.log (4 * D) := by
              have h1 : k * (J : ℝ) ≤ Real.log (W : ℝ) := by
                have := le_max_left (1 : ℝ) (Real.log 800000 + (7 * (Real.log (7 / k) + 1) + k) + 10)
                linarith only [this, hSWA_W]
              exact h1.trans (Real.log_le_log hW_pos hW_le_4D)
            have hprod : 2 * (k * (J : ℝ)) * (Real.log (2 + 100 * D) / D) ≤ 1 / 2 := by
              have hlog_nn : 0 ≤ Real.log (2 + 100 * D) / D :=
                div_nonneg (Real.log_nonneg (by linarith only [hD100])) hD_pos.le
              have hmul := mul_le_mul_of_nonneg_right hkJ_le hlog_nn
              have hrew : Real.log (4 * D) * (Real.log (2 + 100 * D) / D) =
                  Real.log (2 + 100 * D) * Real.log (4 * D) / D := by ring
              rw [hrew] at hmul
              linarith only [hmul, hD_log2]
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (J : ℝ))]
            have h1 := mul_le_mul_of_nonneg_left h1sub (show 0 ≤ 2 * k * (W : ℝ) by positivity)
            have h1b := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (J : ℝ) by positivity)
            have h2 : 2 * k * (W : ℝ) * (Real.log (2 + 100 * D) / D) * (2 * (J : ℝ)) =
                2 * (2 * (k * (J : ℝ)) * (Real.log (2 + 100 * D) / D)) * (W : ℝ) := by ring
            nlinarith only [h1b, h2, hprod, hW_pos]
          have hj1_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
          have hgain : 15 * ((W : ℝ) / (J : ℝ)) ≤ 20 * (D / D0) * ((W : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
            have hdiv : (W : ℝ) / (J : ℝ) ≤ (W : ℝ) / ((j + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left hW_pos.le (by positivity) hj1_le_J
            nlinarith only [hdiv, hD_div_D0, div_nonneg hW_pos.le (show 0 ≤ (J : ℝ) by positivity)]
          have hWJ_ge : 4 * Real.sqrt (W : ℝ) ≤ (W : ℝ) / (J : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
            nlinarith only [hJ_rt, hsqW, Real.sqrt_pos.mpr hW_pos]
          have hdiv2 : (W : ℝ) / (2 * (J : ℝ)) = (1 / 2) * ((W : ℝ) / (J : ℝ)) := by ring
          have hkj_le : k * ((j + 1 : ℕ) : ℝ) ≤ Real.sqrt (W : ℝ) / 4 := by
            nlinarith only [hk1, hj1_le_J, hJ_rt, hk]
          have h10_le : (10 : ℝ) ≤ Real.sqrt (W : ℝ) := by
            have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
            rwa [Real.sqrt_sq (by norm_num)] at this
          nlinarith only [hm_mul, hdefect, hgain, hWJ_ge, hdiv2, hkj_le, h10_le]
        calc Real.exp (2 * k * (W : ℝ)) * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m
            ≤ Real.exp (2 * k * (W : ℝ)) * (Real.exp (-(k * ((j + 1 : ℕ) : ℝ) + 10))) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le_exp m) (Real.exp_nonneg _)
          _ = Real.exp (2 * k * (W : ℝ) + (m : ℝ) * (-(k * ((j + 1 : ℕ) : ℝ) + 10))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) := Real.exp_le_exp.mpr hexp_main
    calc Real.exp (2 * k * (W : ℝ)) *
            ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) / primCard Q)
        ≤ Real.exp (2 * k * (W : ℝ)) * (300 * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)
      _ = 300 * (Real.exp (2 * k * (W : ℝ)) * ((m : ℝ) * σ2 / (cut j) ^ 2) ^ m) := by ring
      _ ≤ 300 * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_bnd (by norm_num)
  calc Real.exp (2 * k * (W : ℝ)) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) / primCard Q)
      ≤ ∑ j ∈ Finset.range J, Real.exp (2 * k * (W : ℝ)) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then (1 : ℝ) else 0) / primCard Q) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hunion hpc_pos.le) (Real.exp_nonneg _)
    _ ≤ ∑ _j ∈ Finset.range J, 300 * Real.exp (-2 * Real.sqrt (W : ℝ)) := Finset.sum_le_sum hblk_tail
    _ = 300 * (J : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by simp; ring
    _ ≤ 300 * (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by gcongr

/-- High-tail moment bound: for `Y ≥ V_hi = C_hi * (log(1/η) + 2)^2`, the `2k`-th moment
contribution is `O_{k,c}(1)` using only `untilted_block_moment` and `ShortWindowStoppingAlgebra`. -/
theorem high_tail_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {k c : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hc : 0 < c) :
    ∃ C_hi Q_hi C_ht : ℝ, 10 ≤ C_hi ∧ 1000000 ≤ Q_hi ∧ 0 < C_ht ∧
      ∀ Q η t : ℝ, Q_hi ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 → |t| ≤ 100 * Real.log Q →
        let Vhi : ℝ := C_hi * (Real.log (1 / η) + 2) ^ 2
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q, if Vhi ≤ Yval q χ η t then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤ C_ht := by
  obtain ⟨Cgw, hCgw, hgw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨Q_det, hQ_det1, hY_cap⟩ := Yval_le_four_log hCgw hc hgw
  let C_u : ℝ := 7 * (Real.log (7 / k) + 1) + k
  let C1 : ℝ := max 1 (Real.log 800000 + C_u + 10)
  have hSWA := (Conjectures.NegMoments.ShortWindowStoppingAlgebra).2 k 1 c C1 hk zero_lt_one le_rfl hc
  have hρ : k / 1 ≤ 1 := by simpa using hk1
  obtain ⟨V0, hV0_ge1, hV0_spec⟩ := hSWA.1 hρ
  -- Choose W_min ≥ V0 large enough for asymptotic inequalities in W
  have ht_logW : Filter.Tendsto (fun W : ℝ => (Real.log W) ^ 6 / Real.sqrt W) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
    have hcomp := hlog.comp Real.tendsto_sqrt_atTop
    have hsc := hcomp.const_mul (2 ^ 6)
    rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with W hW
    simp only [Function.comp_apply, one_mul, add_zero]
    rw [Real.log_sqrt hW.le]; ring
  have ht_log2W : Filter.Tendsto (fun W : ℝ => (Real.log W) ^ 2 / W) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have ht_log1W : Filter.Tendsto (fun W : ℝ => Real.log W / Real.sqrt W) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hlog.comp Real.tendsto_sqrt_atTop
    have hsc := hcomp.const_mul 2
    rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with W hW
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
    rw [Real.log_sqrt hW.le]; ring
  have hevW := ((((ht_logW.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 6 / (160000 * Real.exp 4) by positivity))).and
    (ht_log2W.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 2 / (10 * (250 + 2 * Cgw + 1)) by positivity)))).and
    (ht_log1W.eventually (gt_mem_nhds (show (0 : ℝ) < k / 4 by positivity)))).and
    (Filter.eventually_ge_atTop (max (max V0 1000) ((200 + 2 * Cgw + 64) ^ 2 * 100))))
  obtain ⟨W_min, hW_min⟩ := Filter.eventually_atTop.mp hevW
  -- Choose D_hi large enough so 2 * (log(2 + 100 D) / D) * log(4 D) ≤ 1 and D / D0 ≥ 3/4
  have ht_D : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) * Real.log (4 * D) / D) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun D : ℝ => (Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) Filter.atTop (nhds 0) := by
      have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hlin : Filter.Tendsto (fun D : ℝ => 2 + 100 * D) Filter.atTop Filter.atTop := by
        simpa [add_comm] using
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) Filter.tendsto_id).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ)))
      simpa [Function.comp_def, one_mul, add_zero] using hlog.comp hlin
    have hsc := h2.const_mul 102
    rw [mul_zero] at hsc
    refine squeeze_zero' ?_ ?_ hsc
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (4 * D) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      have h1 : Real.log (4 * D) ≤ Real.log (2 + 100 * D) := Real.log_le_log (by linarith) (by linarith)
      have h2' : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      have h3 : (2 + 100 * D) ≤ 102 * D := by linarith
      rw [div_le_iff₀ (by linarith : 0 < D)]
      calc Real.log (2 + 100 * D) * Real.log (4 * D)
          ≤ (Real.log (2 + 100 * D)) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h1 h2'
        _ = ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * (2 + 100 * D) := by field_simp [show 2 + 100 * D ≠ 0 by linarith]
        _ ≤ ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * (102 * D) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 102 * ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * D := by ring
  have ht_D1 : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) / D) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlin : Filter.Tendsto (fun D : ℝ => 2 + 100 * D) Filter.atTop Filter.atTop := by
      simpa [add_comm] using
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) Filter.tendsto_id).atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))
    have hsc := (hlog.comp hlin).const_mul 102
    rw [mul_zero] at hsc
    refine squeeze_zero' ?_ ?_ hsc
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      simp only [Function.comp_apply, pow_one, one_mul, add_zero]
      rw [div_le_iff₀ (by linarith : 0 < D)]
      have h2' : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      calc Real.log (2 + 100 * D)
          = Real.log (2 + 100 * D) / (2 + 100 * D) * (2 + 100 * D) := by field_simp [show 2 + 100 * D ≠ 0 by linarith]
        _ ≤ Real.log (2 + 100 * D) / (2 + 100 * D) * (102 * D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 102 * (Real.log (2 + 100 * D) / (2 + 100 * D)) * D := by ring
  have hevD := ((ht_D.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (ht_D1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (Filter.eventually_ge_atTop (100 : ℝ))
  obtain ⟨D_hi, hD_hi⟩ := Filter.eventually_atTop.mp hevD
  let C_hi : ℝ := max 10 (max W_min (256 * 256))
  let Q_hi : ℝ := max Q_det (Real.exp D_hi)
  refine ⟨C_hi, Q_hi, 300 * Real.exp (2 * k) * 1500, le_max_left _ _, hQ_det1.trans (le_max_left _ _), by positivity, ?_⟩
  intro Q η t hQ hηc hη4 ht Vhi
  have hQ_det : Q_det ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1000000 ≤ Q := hQ_det1.trans hQ_det
  have hpc_pos : 0 < primCard Q := by
    have := primCard_lower hQ1; nlinarith
  set D := Real.log Q
  have hD_ge : D_hi ≤ D := by
    have := Real.log_le_log (Real.exp_pos D_hi) ((le_max_right _ _).trans hQ)
    rwa [Real.log_exp] at this
  obtain ⟨⟨hD_log2, hD_log1⟩, hD100⟩ := hD_hi D hD_ge
  have hD_pos : 0 < D := by linarith
  have hη : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hηc
  set D0 := D + Real.log (2 + 100 * D)
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
    linarith
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; linarith
  have hD_div_D0 : (3 / 4 : ℝ) ≤ D / D0 := by
    rw [le_div_iff₀ (by linarith)]; linarith
  set Lη := Real.log (1 / η) + 2
  have hLη_ge2 : 2 ≤ Lη := by
    have : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr (by linarith))
    dsimp [Lη]; linarith
  have hVhi_ge_Wmin : W_min ≤ Vhi := by
    have h1 : W_min ≤ C_hi := (le_max_left _ _).trans (le_max_right _ _)
    have hsq : 4 ≤ Lη ^ 2 := by nlinarith
    have hC10 : 10 ≤ C_hi := le_max_left _ _
    dsimp [Vhi]; nlinarith
  -- Shell decomposition over integer W ∈ Icc ⌊Vhi⌋₊ ⌊4 * D⌋₊
  let Wlo := ⌊Vhi⌋₊
  let Whi := ⌊4 * D⌋₊
  have hshell_sum :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q, if Vhi ≤ Yval q χ η t then Real.exp (2 * k * Yval q χ η t) else 0) ≤
      ∑ W ∈ Finset.Icc Wlo Whi,
        Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) *
          (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) := by
    have hswap : ∀ W : ℕ,
        Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) *
          (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) =
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) else 0 := by
      intro W
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      split_ifs with hq
      · simp
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro χ _
        split_ifs <;> simp
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro χ hχ
    by_cases hY : Vhi ≤ Yval q χ η t
    · simp only [hY, ↓reduceIte]
      have hY_cap' : Yval q χ η t ≤ 4 * D := hY_cap Q η t hQ_det hηc hη4 ht q hq χ hχ
      have hY0 : 0 ≤ Yval q χ η t := le_trans (by dsimp [Vhi]; positivity) hY
      let W0 := ⌊Yval q χ η t⌋₊
      have hW0_mem : W0 ∈ Finset.Icc Wlo Whi := Finset.mem_Icc.mpr ⟨Nat.floor_mono hY, Nat.floor_mono hY_cap'⟩
      have hW0_le : (W0 : ℝ) ≤ Yval q χ η t := Nat.floor_le hY0
      have hY_lt : Yval q χ η t < (W0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hexp_le : Real.exp (2 * k * Yval q χ η t) ≤ Real.exp (2 * k) * Real.exp (2 * k * (W0 : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hk, hY_lt])
      calc Real.exp (2 * k * Yval q χ η t)
          ≤ if (W0 : ℝ) ≤ Yval q χ η t then Real.exp (2 * k) * Real.exp (2 * k * (W0 : ℝ)) else 0 := by
            simp only [hW0_le, ↓reduceIte]; exact hexp_le
        _ ≤ ∑ W ∈ Finset.Icc Wlo Whi,
              if (W : ℝ) ≤ Yval q χ η t then Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) else 0 :=
            Finset.single_le_sum
              (f := fun W : ℕ => if (W : ℝ) ≤ Yval q χ η t then Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) else 0)
              (fun W _ => by split_ifs <;> positivity) hW0_mem
    · simp only [hY, ↓reduceIte]
      exact Finset.sum_nonneg fun W _ => by split_ifs <;> positivity
  -- Bound each integer shell W ∈ Icc Wlo Whi
  have hshell_bnd : ∀ W ∈ Finset.Icc Wlo Whi,
      Real.exp (2 * k * (W : ℝ)) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) / primCard Q) ≤
      300 * (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    intro W hW
    have hW_ge_lo : Wlo ≤ W := (Finset.mem_Icc.mp hW).1
    have hW_le_hi : W ≤ Whi := (Finset.mem_Icc.mp hW).2
    have hW_le_4D : (W : ℝ) ≤ 4 * D := (Nat.cast_le.mpr hW_le_hi).trans (Nat.floor_le (by linarith))
    have hW_ge_half : Vhi - 1 ≤ (W : ℝ) := by
      have h1 : Vhi - 1 < (Wlo : ℝ) := Nat.sub_one_lt_floor Vhi
      have h2 : (Wlo : ℝ) ≤ (W : ℝ) := Nat.cast_le.mpr hW_ge_lo
      linarith
    have hW_ge_Wmin : W_min ≤ (W : ℝ) := by
      have hC10 : 10 ≤ C_hi := le_max_left _ _
      have hCW : W_min ≤ C_hi := (le_max_left _ _).trans (le_max_right _ _)
      have hL4 : 4 ≤ Lη ^ 2 := by nlinarith
      dsimp [Vhi] at hW_ge_half
      nlinarith
    have hW_ge_halfVhi : Vhi / 2 ≤ (W : ℝ) := by
      have hC10 : 10 ≤ C_hi := le_max_left _ _
      have hL4 : 4 ≤ Lη ^ 2 := by nlinarith
      dsimp [Vhi] at hW_ge_half ⊢
      nlinarith
    obtain ⟨⟨⟨hW_log6, hW_log2⟩, hW_log1⟩, hW_const⟩ := hW_min (W : ℝ) hW_ge_Wmin
    have hW_ge_V0 : V0 ≤ (W : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hW_const
    have hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hW_const
    have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith
    -- Set up minJ for (η * D0, W)
    have hA_pos : 0 < η * D0 := mul_pos hη (by linarith)
    let J := minJ (η * D0) (W : ℝ) hA_pos hW_pos
    have hJ_spec := minJ_spec hA_pos hW_pos
    have hJ4 : 4 ≤ J := hJ_spec.1
    have hJ_H : H (η * D0 * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2 := by linarith [hJ_spec.2]
    have hSWA_W : C1 ≤ Real.log (W : ℝ) - k * (J : ℝ) := by
      have hηD0 : c / D0 ≤ η := (div_le_div_of_nonneg_left hc.le hD_pos hD0_ge_D).trans hηc
      have hW_4D0 : (W : ℝ) ≤ 4 * D0 := by linarith only [hW_le_4D, hD0_ge_D]
      have hspec' : 4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(η * D0 * (J : ℝ) / (W : ℝ))))) :=
        hJ_spec
      have hmin' : ∀ j : ℕ, j < J → ¬ (4 ≤ j ∧ (2 : ℝ) ≤ (j : ℝ) - (-Real.log (1 - Real.exp (-(η * D0 * (j : ℝ) / (W : ℝ)))))) :=
        fun j hj => minJ_min hA_pos hW_pos hj
      simpa using hV0_spec D0 η (W : ℝ) J (by linarith only [hD100, hD0_ge_D]) hηD0 hη4 hW_ge_V0 hW_4D0 hspec' hmin'
    have hW_c : (200 + 2 * Cgw + 64) ^ 2 * 100 ≤ (W : ℝ) := (le_max_right _ _).trans hW_const
    have hLη_le : Real.log (1 / η) + 2 ≤ Real.sqrt (W : ℝ) / 128 := by
      have hCbig : (256 * 256 : ℝ) ≤ C_hi := (le_max_right _ _).trans (le_max_right _ _)
      have hsq : Lη ^ 2 ≤ (W : ℝ) / (128 * 128) := by
        dsimp [Vhi] at hW_ge_halfVhi
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128 * 128)]
        nlinarith only [hCbig, hW_ge_halfVhi, sq_nonneg Lη]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith only [hLη_ge2]), Real.sqrt_div hW_pos.le,
        show Real.sqrt (128 * 128) = 128 by rw [← sq, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    exact high_tail_shell hCgw hk hk1 hgw hQ1 hη hη4 ht hD100 hD_log2 hD_log1
      hW_ge_1000 hW_le_4D hW_log6 hW_log2 hW_log1 hW_c hLη_le hJ4 hJ_H hSWA_W
  -- Sum over all shells W ∈ Icc Wlo Whi
  calc (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q, if Vhi ≤ Yval q χ η t then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q
      ≤ (∑ W ∈ Finset.Icc Wlo Whi,
          Real.exp (2 * k) * Real.exp (2 * k * (W : ℝ)) *
            (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0)) / primCard Q :=
        div_le_div_of_nonneg_right hshell_sum hpc_pos.le
    _ = ∑ W ∈ Finset.Icc Wlo Whi, Real.exp (2 * k) * (Real.exp (2 * k * (W : ℝ)) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q, if (W : ℝ) ≤ Yval q χ η t then (1 : ℝ) else 0) / primCard Q)) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro W _; ring
    _ ≤ ∑ W ∈ Finset.Icc Wlo Whi, Real.exp (2 * k) * (300 * (W : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ))) :=
        Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (hshell_bnd W hW) (Real.exp_nonneg _)
    _ ≤ ∑ W ∈ Finset.Icc Wlo Whi, Real.exp (2 * k) * (300 * (720 / (W : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum; intro W hW
        have hW1 : 1 ≤ W := by
          have hlo := (Finset.mem_Icc.mp hW).1
          have h10 : 10 ≤ Wlo := (Nat.le_floor_iff (by dsimp [Vhi]; positivity)).mpr (by
            have hC10 : 10 ≤ C_hi := le_max_left _ _
            have hL4 : 4 ≤ Lη ^ 2 := by nlinarith only [hLη_ge2]
            dsimp [Vhi]; nlinarith only [hC10, hL4])
          omega
        have hexp2 := exp_neg_two_sqrt_le W hW1
        nlinarith only [hexp2, Real.exp_pos (2 * k)]
    _ = 300 * Real.exp (2 * k) * (720 * ∑ W ∈ Finset.Icc Wlo Whi, (1 : ℝ) / (W : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro W _; ring
    _ ≤ 300 * Real.exp (2 * k) * 1500 := by
        have hsub : Finset.Icc Wlo Whi ⊆ Finset.Icc 1 Whi := by
          intro W hW; rw [Finset.mem_Icc] at hW ⊢
          have h10 : 10 ≤ Wlo := (Nat.le_floor_iff (by dsimp [Vhi]; positivity)).mpr (by
            have hC10 : 10 ≤ C_hi := le_max_left _ _
            have hL4 : 4 ≤ Lη ^ 2 := by nlinarith only [hLη_ge2]
            dsimp [Vhi]; nlinarith only [hC10, hL4])
          exact ⟨by omega, hW.2⟩
        have hsum2 : ∑ W ∈ Finset.Icc Wlo Whi, (1 : ℝ) / (W : ℝ) ^ 2 ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc Whi)
        nlinarith only [hsum2, Real.exp_pos (2 * k)]

/-! ## Section 5: Tilted tail bound (`Smain`, `gw_main_and_sq`, `tilted_disjoint_sq_moment`, `tilted_tail_shell`) -/

noncomputable def pCoef1 (η t : ℝ) (p : ℕ) : ℂ :=
  ((Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
    ((p : ℂ) ^ (-(t : ℂ) * Complex.I))

noncomputable def pCoef2 (η t : ℝ) (p : ℕ) : ℂ :=
  ((Real.exp (-(2 * η * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
    ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I))

noncomputable def Smain (h_star η t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  (-(∑ p ∈ primeIoc 0 h_star,
    (pCoef1 η t p * χ (p : ZMod q) + pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))).re

lemma norm_nat_cpow_neg_mul_I {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ‖(n : ℂ) ^ (-(s : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by exact_mod_cast hn.le)]
  have : ((Real.log (n : ℝ) : ℂ) * (-(s : ℂ) * Complex.I)) =
      (((-Real.log (n : ℝ) * s : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma pCoef1_norm {η t : ℝ} {p : ℕ} (hp : p.Prime) :
    ‖pCoef1 η t p‖ = (p : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold pCoef1
  rw [norm_mul, norm_nat_cpow_neg_mul_I hp.pos t, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hp0.le,
    Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0, ← Real.exp_add]
  congr 1; ring

lemma pCoef2_norm {η t : ℝ} {p : ℕ} (hp : p.Prime) :
    ‖pCoef2 η t p‖ = ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold pCoef2
  have h2t : -(2 * (t : ℂ)) * Complex.I = -(((2 * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [h2t, norm_mul, norm_nat_cpow_neg_mul_I hp.pos (2 * t), mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * (Real.log (p : ℝ) * (-(1 / 2 : ℝ) - η))) =
      Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) := by
    have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
    rw [eq_comm, div_eq_mul_inv, hp_inv, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hexp]; ring

lemma gw_main_and_sq {Cgw Q η h_star h t : ℝ} (hCgw : 0 < Cgw)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hQ : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hh_star1 : 1 ≤ h_star) (hh_le : h_star ≤ h) (ht : |t| ≤ 100 * Real.log Q)
    {q : ℕ} (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prims q) :
    haveI : NeZero q := ⟨by have := (Finset.mem_Ioc.mp hq).1; omega⟩
    let D0 : ℝ := Real.log Q + Real.log (2 + 100 * Real.log Q)
    let c_tail : ℕ → ℂ := fun p =>
      (((if Real.log (p : ℝ) ≤ h_star then
          gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))
        else gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(t : ℂ) * Complex.I))
    let Q_sq : ℂ := ∑ p ∈ primeIoc h_star (h / 2),
      ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q)
    Yval q χ η t - Smain h_star η t χ ≤
      D0 * H (η * h) / h +
      (-(∑ p ∈ primeIoc 0 h, c_tail p * χ (p : ZMod q))).re +
      (-Q_sq).re +
      (106 + 2 * Cgw) + (350 + 2 * Cgw) * H (η * h) := by
  have hq_gt : ⌊Q / 2⌋₊ < q := (Finset.mem_Ioc.mp hq).1
  have hq_le : q ≤ ⌊Q⌋₊ := (Finset.mem_Ioc.mp hq).2
  have hq3 : 3 ≤ q := by
    have : 500000 ≤ ⌊Q / 2⌋₊ := (Nat.le_floor_iff (by linarith only [hQ])).mpr (by linarith only [hQ])
    omega
  have : NeZero q := ⟨by omega⟩
  have hχ_prim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
  have hh1 : 1 ≤ h := hh_star1.trans hh_le
  have hh0 : 0 < h := by linarith only [hh1]
  have hη1 : η ≤ 1 := by linarith only [hη4]
  have hH : 0 ≤ H (η * h) := (H_pos (mul_pos hη hh0)).le
  have hraw := hgw q χ η h t hq3 hχ_prim hη hη1 hh0
  dsimp only at hraw
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ Real.log Q + Real.log (2 + 100 * Real.log Q) := by
    have hqR : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hq_le).trans (Nat.floor_le (by linarith only [hQ]))
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have ht_pos : (0 : ℝ) < 2 + |t| := by positivity
    rw [Real.log_mul hq_pos.ne' ht_pos.ne']
    exact add_le_add (Real.log_le_log hq_pos hqR) (Real.log_le_log ht_pos (by linarith only [ht]))
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h ≤
      (Real.log Q + Real.log (2 + 100 * Real.log Q)) * H (η * h) / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDt_le hH) hh0.le
  have hCgw_term : Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) ≤
      2 * Cgw + 2 * Cgw * H (η * h) := by
    have h1 : H (η * h) / h ≤ H (η * h) := div_le_self hH hh1
    have h2 : (1 + H (η * h)) / h ^ 2 ≤ 1 + H (η * h) := div_le_self (by linarith only [hH]) (by nlinarith only [hh1])
    nlinarith only [hCgw, h1, h2]
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let f : ℕ → ℂ := fun n =>
    (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
      ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
      χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))
  let isSq (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  have hP_eq : S.filter Nat.Prime = primeIoc 0 h := by
    ext n; simp only [S, primeIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  have hSq_eq : S.filter isSq = (primeIoc 0 (h / 2)).image (fun p => p ^ 2) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, mem_primeIoc, isSq]
    constructor
    · rintro ⟨⟨_, hn2⟩, p, hp, rfl⟩
      refine ⟨p, ⟨hp, Real.log_pos (by exact_mod_cast hp.one_lt), ?_⟩, rfl⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hsq_le : ((p : ℝ) ^ 2) ≤ Real.exp h :=
        (by exact_mod_cast hn2 : ((p : ℝ) ^ 2) ≤ (⌊Real.exp h⌋₊ : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)
      have hlog := (Real.log_le_iff_le_exp (sq_pos_of_pos hp0)).mpr hsq_le
      rw [Real.log_pow] at hlog; norm_num at hlog; linarith only [hlog]
    · rintro ⟨p, ⟨hp, _, hle⟩, rfl⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp2 : 2 ≤ p := hp.two_le
      have hlog_sq : Real.log ((p : ℝ) ^ 2) ≤ h := by
        rw [Real.log_pow]; norm_num; linarith only [hle]
      have hexp_sq : ((p : ℝ) ^ 2) ≤ Real.exp h := (Real.log_le_iff_le_exp (sq_pos_of_pos hp0)).mp hlog_sq
      refine ⟨⟨by nlinarith, (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast hexp_sq)⟩, p, hp, rfl⟩
  have hdisj_PSq : Disjoint (S.filter Nat.Prime) (S.filter isSq) := by
    rw [Finset.disjoint_left]
    rintro n hn1 hn2
    have hp := (Finset.mem_filter.mp hn1).2
    obtain ⟨p, hpp, rfl⟩ := (Finset.mem_filter.mp hn2).2
    have hne : p * p ≠ p := by nlinarith [hpp.two_le]
    have hsq : ¬ (p ^ 2).Prime := by
      rw [sq]; exact Nat.not_prime_mul hpp.ne_one hpp.ne_one
    exact hsq hp
  have hsplit3 : ∑ n ∈ S, f n =
      ∑ n ∈ S.filter Nat.Prime, f n +
      ∑ n ∈ S.filter isSq, f n +
      ∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), f n := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S Nat.Prime f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun n => ¬ n.Prime)) isSq f).symm
    rw [Finset.filter_filter] at h2
    have hfilt_sq : S.filter (fun n => ¬ n.Prime ∧ isSq n) = S.filter isSq := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hn, _, hsq⟩; exact ⟨hn, hsq⟩
      · rintro ⟨hn, hsq⟩
        refine ⟨hn, ?_, hsq⟩
        obtain ⟨p, hp, rfl⟩ := hsq
        rw [sq]; exact Nat.not_prime_mul hp.ne_one hp.ne_one
    rw [hfilt_sq, Finset.filter_filter] at h2
    rw [h1, h2]; ring
  -- Evaluate prime sum
  have hprime_eq : ∑ n ∈ S.filter Nat.Prime, f n =
      ∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q) := by
    rw [hP_eq]
    apply Finset.sum_congr rfl; intro p hp
    have hmem := mem_primeIoc.mp hp
    have hl0 : 0 < Real.log (p : ℝ) := hmem.2.1
    have habs : |Real.log (p : ℝ)| = Real.log (p : ℝ) := abs_of_pos hl0
    dsimp only [f]
    rw [habs, ite_eq_left_iff.mpr (fun hnot => absurd hmem.2.2 hnot), vonMangoldt_apply_prime hmem.1]
    have hcoef : (Real.log (p : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - Real.log (p : ℝ)) * u) / (Real.cosh (h * u) - 1)) *
        Real.log (p : ℝ) / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) =
        gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
      unfold gwWeight; field_simp [hl0.ne']
    rw [hcoef]; ring
  -- Evaluate prime-square sum
  have hsq_eq : ∑ n ∈ S.filter isSq, f n =
      ∑ p ∈ primeIoc 0 (h / 2),
        ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q) := by
    rw [hSq_eq, Finset.sum_image (fun a _ b _ hab => by nlinarith)]
    apply Finset.sum_congr rfl; intro p hp
    have hmem := mem_primeIoc.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
    have hl0 : 0 < Real.log (p : ℝ) := hmem.2.1
    have hlog_sq : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
      push_cast; rw [Real.log_pow]; norm_num
    have hle_h : 2 * Real.log (p : ℝ) ≤ h := by linarith only [hmem.2.2]
    have habs : |Real.log ((p ^ 2 : ℕ) : ℝ)| = 2 * Real.log (p : ℝ) := by
      rw [hlog_sq, abs_of_pos (by linarith only [hl0])]
    dsimp only [f]
    rw [habs, ite_eq_left_iff.mpr (fun hnot => absurd hle_h hnot), hlog_sq,
      vonMangoldt_apply_pow (by norm_num), vonMangoldt_apply_prime hmem.1]
    have hsqrt_sq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      push_cast; exact Real.sqrt_sq hp0.le
    rw [hsqrt_sq]
    have hcoef : (2 * Real.log (p : ℝ) * ∫ u in Set.Icc η 2, Real.sinh ((h - 2 * Real.log (p : ℝ)) * u) / (Real.cosh (h * u) - 1)) *
        Real.log (p : ℝ) / (2 * Real.log (p : ℝ) * (p : ℝ)) =
        gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) := by
      unfold gwWeight; field_simp [hl0.ne', hp0.ne']
    have hcpow : ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) = (p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I) := by
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hmem.1.ne_zero
      have hp2C : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hpC
      rw [Complex.cpow_def_of_ne_zero hp2C, Complex.cpow_def_of_ne_zero hpC]
      congr 1
      have hlogC : Complex.log ((p ^ 2 : ℕ) : ℂ) = 2 * Complex.log (p : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), hlog_sq,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]
        push_cast; ring
      rw [hlogC]; ring
    rw [hcoef, hcpow]; ring
  -- Bound r ≥ 3 powers by powers_ge3_cost
  have hge3_le : (-(∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), f n)).re ≤ 100 + 300 * H (η * h) := by
    rw [Complex.neg_re, Complex.re_sum]
    calc -(∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), (f n).re)
        ≤ |∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), (f n).re| := neg_le_abs _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), |(f n).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), gwTerm η h n := by
          apply Finset.sum_le_sum; intro n hn
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hnI.1
          have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn2])
          have hle : Real.log (n : ℝ) ≤ h :=
            (Real.log_le_iff_le_exp (by linarith only [hn2])).mpr ((Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (Real.exp_pos _).le))
          have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) := abs_of_pos hl0
          apply (Complex.abs_re_le_norm (f n)).trans
          dsimp only [f]
          rw [norm_mul, norm_mul, habs, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot),
            norm_nat_cpow_neg_mul_I (by omega) t, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hterm_nn : 0 ≤ gwTerm η h n := by
            unfold gwTerm
            exact div_nonneg (mul_nonneg (gwWeight_nonneg hl0.le hle hη) vonMangoldt_nonneg) (by positivity)
          change |gwTerm η h n| * ‖χ (n : ZMod q)‖ ≤ gwTerm η h n
          rw [abs_of_nonneg hterm_nn]
          exact mul_le_of_le_one_right hterm_nn (χ.norm_le_one _)
      _ ≤ 100 + 300 * H (η * h) := powers_ge3_cost hη hη1 hh1
  -- Combine prime terms: GW primes - Smain primes = c_tail on primeIoc 0 h
  have hsub_primes :
      (∑ p ∈ primeIoc 0 h,
        ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) * χ (p : ZMod q)) -
      (∑ p ∈ primeIoc 0 h_star, pCoef1 η t p * χ (p : ZMod q)) =
      ∑ p ∈ primeIoc 0 h,
        ((((if Real.log (p : ℝ) ≤ h_star then
            gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))
          else gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
          ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) * χ (p : ZMod q) := by
    have hsub_set : primeIoc 0 h_star ⊆ primeIoc 0 h := by
      intro p hp; have hmem := mem_primeIoc.mp hp
      exact mem_primeIoc.mpr ⟨hmem.1, hmem.2.1, hmem.2.2.trans hh_le⟩
    have hext : ∑ p ∈ primeIoc 0 h_star, pCoef1 η t p * χ (p : ZMod q) =
        ∑ p ∈ primeIoc 0 h, if Real.log (p : ℝ) ≤ h_star then pCoef1 η t p * χ (p : ZMod q) else 0 := by
      rw [← Finset.sum_subset hsub_set]
      · apply Finset.sum_congr rfl; intro p hp
        simp only [(mem_primeIoc.mp hp).2.2, ↓reduceIte]
      · intro p hp hnot
        have hgt : ¬ Real.log (p : ℝ) ≤ h_star := fun hle =>
          hnot (mem_primeIoc.mpr ⟨(mem_primeIoc.mp hp).1, (mem_primeIoc.mp hp).2.1, hle⟩)
        simp only [hgt, ↓reduceIte]
    rw [hext, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _
    by_cases hle : Real.log (p : ℝ) ≤ h_star
    · simp only [hle, ↓reduceIte, pCoef1]; push_cast; ring
    · simp only [hle, ↓reduceIte, sub_zero]
  -- Combine prime-square terms: GW squares - Smain squares = Q_sq + (diff on ≤ min) - (tail on (h/2, h_star])
  let Q_sq : ℂ := ∑ p ∈ primeIoc h_star (h / 2),
    ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
      ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q)
  have hsub_sq :
      (-((∑ p ∈ primeIoc 0 (h / 2),
          ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q)) -
        (∑ p ∈ primeIoc 0 h_star, pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))).re ≤
      (-Q_sq).re + (5 + 50 * H (η * h)) := by
    let gGW : ℕ → ℂ := fun p =>
      ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q)
    let gM : ℕ → ℂ := fun p => pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)
    let S1 := primeIoc 0 (min h_star (h / 2))
    let S2 := primeIoc h_star (h / 2)
    let S3 := primeIoc (h / 2) h_star
    have hsplit_GW : ∑ p ∈ primeIoc 0 (h / 2), gGW p = ∑ p ∈ S1, gGW p + ∑ p ∈ S2, gGW p := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (mem_primeIoc.mp hp1).2.2
        have h2 := (mem_primeIoc.mp hp2).2.1
        linarith only [h1, h2, min_le_left h_star (h / 2)]
      have hunion : primeIoc 0 (h / 2) = S1 ∪ S2 := by
        ext p; simp only [Finset.mem_union, mem_primeIoc, S1, S2]
        constructor
        · rintro ⟨hp, h0, hhi⟩
          by_cases hle : Real.log (p : ℝ) ≤ h_star
          · exact Or.inl ⟨hp, h0, le_min hle hhi⟩
          · exact Or.inr ⟨hp, lt_of_not_ge hle, hhi⟩
        · rintro (⟨hp, h0, hle⟩ | ⟨hp, hgt, hhi⟩)
          · exact ⟨hp, h0, hle.trans (min_le_right _ _)⟩
          · exact ⟨hp, lt_trans (by linarith only [hh_star1]) hgt, hhi⟩
      rw [hunion, Finset.sum_union hdisj]
    have hsplit_M : ∑ p ∈ primeIoc 0 h_star, gM p = ∑ p ∈ S1, gM p + ∑ p ∈ S3, gM p := by
      have hdisj : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]; intro p hp1 hp3
        have h1 := (mem_primeIoc.mp hp1).2.2
        have h3 := (mem_primeIoc.mp hp3).2.1
        linarith only [h1, h3, min_le_right h_star (h / 2)]
      have hunion : primeIoc 0 h_star = S1 ∪ S3 := by
        ext p; simp only [Finset.mem_union, mem_primeIoc, S1, S3]
        constructor
        · rintro ⟨hp, h0, hhi⟩
          by_cases hle : Real.log (p : ℝ) ≤ h / 2
          · exact Or.inl ⟨hp, h0, le_min hhi hle⟩
          · exact Or.inr ⟨hp, lt_of_not_ge hle, hhi⟩
        · rintro (⟨hp, h0, hle⟩ | ⟨hp, hgt, hhi⟩)
          · exact ⟨hp, h0, hle.trans (min_le_left _ _)⟩
          · exact ⟨hp, lt_trans (by linarith only [hh0]) hgt, hhi⟩
      rw [hunion, Finset.sum_union hdisj]
    have halg : -((∑ p ∈ primeIoc 0 (h / 2), gGW p) - (∑ p ∈ primeIoc 0 h_star, gM p)) =
        -Q_sq + (-(∑ p ∈ S1, (gGW p - gM p)) + ∑ p ∈ S3, gM p) := by
      rw [hsplit_GW, hsplit_M, Finset.sum_sub_distrib]
      change -((∑ p ∈ S1, gGW p + Q_sq) - (∑ p ∈ S1, gM p + ∑ p ∈ S3, gM p)) = _
      ring
    rw [halg, Complex.add_re]
    have hS1_bnd : (-(∑ p ∈ S1, (gGW p - gM p))).re ≤ 2 + 50 * H (η * h) := by
      apply (Complex.re_le_norm _).trans
      rw [norm_neg]
      calc ‖∑ p ∈ S1, (gGW p - gM p)‖
          ≤ ∑ p ∈ S1, ‖gGW p - gM p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S1, |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            have hmem := mem_primeIoc.mp hp
            have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
            have h2t : -(2 * (t : ℂ)) * Complex.I = -(((2 * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
            have hfac : gGW p - gM p =
                ((((gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
                  ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I))) * χ ((p ^ 2 : ℕ) : ZMod q) := by
              dsimp only [gGW, gM, pCoef2]; push_cast; ring
            rw [hfac, norm_mul, norm_mul, h2t, norm_nat_cpow_neg_mul_I hmem.1.pos (2 * t), mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
            exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
        _ ≤ ∑ p ∈ primeIoc 0 (h / 2), |gwWeight η h (2 * Real.log (p : ℝ)) - Real.exp (-(2 * η * Real.log (p : ℝ)))| / (2 * (p : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
            intro p hp; have hm := mem_primeIoc.mp hp
            exact mem_primeIoc.mpr ⟨hm.1, hm.2.1, hm.2.2.trans (min_le_right _ _)⟩
        _ ≤ 2 + 50 * H (η * h) := sq_diff_cost hη hη1 hh1
    have hS3_bnd : (∑ p ∈ S3, gM p).re ≤ 3 := by
      apply (Complex.re_le_norm _).trans
      calc ‖∑ p ∈ S3, gM p‖
          ≤ ∑ p ∈ S3, ‖gM p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S3, (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
            apply Finset.sum_le_sum; intro p hp
            have hmem := mem_primeIoc.mp hp
            have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
            dsimp only [gM]
            rw [norm_mul, pCoef2_norm hmem.1]
            apply (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans
            have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 ≤ (p : ℝ)⁻¹ := by
              have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
              rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, hp_inv]
              apply Real.exp_le_exp.mpr
              have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hmem.1.one_le)
              push_cast; nlinarith only [hη, hlp]
            linarith only [hrpow]
        _ = (1 / 2 : ℝ) * ∑ p ∈ S3, (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * ∑ p ∈ primeIoc (h / 2) h, (p : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
            intro p hp; have hm := mem_primeIoc.mp hp
            exact mem_primeIoc.mpr ⟨hm.1, hm.2.1, hm.2.2.trans hh_le⟩
        _ ≤ (1 / 2 : ℝ) * (Real.log 4 * (1 + h - h / 2) / (h / 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_prime (by linarith only [hh0]) (by linarith only [hh0])) (by norm_num)
        _ ≤ 3 := by
            have hlog4_lt : Real.log 4 < 1.4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have hfrac : (1 + h - h / 2) / (h / 2) ≤ 3 := by
              rw [div_le_iff₀ (by linarith only [hh0])]; linarith only [hh1]
            have hrew : (1 / 2 : ℝ) * (Real.log 4 * (1 + h - h / 2) / (h / 2)) =
                (1 / 2 : ℝ) * Real.log 4 * ((1 + h - h / 2) / (h / 2)) := by ring
            rw [hrew]; nlinarith only [hlog4_lt, hlog4_nn, hfrac]
    rw [Complex.add_re]
    linarith only [hS1_bnd, hS3_bnd]
  -- Assemble all pieces
  have hSmain_eq : Smain h_star η t χ =
      (-(∑ p ∈ primeIoc 0 h_star, pCoef1 η t p * χ (p : ZMod q))).re +
      (-(∑ p ∈ primeIoc 0 h_star, pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q))).re := by
    unfold Smain
    rw [Finset.sum_add_distrib, neg_add, Complex.add_re]
  have hraw' : Yval q χ η t - Smain h_star η t χ ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H (η * h) / h +
      ((-(∑ n ∈ S, f n)).re - Smain h_star η t χ) +
      Cgw * (1 + H (η * h) / h + (1 + H (η * h)) / h ^ 2) := by
    unfold Yval H
    have hneg : -(∑ n ∈ S, f n).re = (-(∑ n ∈ S, f n)).re := by simp
    linarith only [hraw, hneg]
  have hdiff_re : (-(∑ n ∈ S, f n)).re - Smain h_star η t χ =
      (-(∑ p ∈ primeIoc 0 h,
          ((((if Real.log (p : ℝ) ≤ h_star then
              gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))
            else gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) * χ (p : ZMod q))).re +
      (-((∑ p ∈ primeIoc 0 (h / 2),
            ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I)) * χ ((p ^ 2 : ℕ) : ZMod q)) -
          (∑ p ∈ primeIoc 0 h_star, pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))).re +
      (-(∑ n ∈ S.filter (fun n => ¬ n.Prime ∧ ¬ isSq n), f n)).re := by
    rw [hsplit3, hprime_eq, hsq_eq, hSmain_eq, ← hsub_primes]
    simp only [Complex.neg_re, Complex.add_re, Complex.sub_re]; ring
  rw [hdiff_re] at hraw'
  dsimp only
  linarith only [hraw', hDt_term, hCgw_term, hsub_sq, hge3_le]

lemma block0_var_diff {η w : ℝ} {J : ℕ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hw : 1 / 4 ≤ w) (hJ : 4 ≤ J) (hH : H (η * ((J : ℝ) * w)) ≤ (J : ℝ)) :
    let h := (J : ℝ) * w
    let r (p : ℕ) : ℝ := |gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))| / Real.sqrt (p : ℝ)
    (∑ p ∈ primeIoc 0 w, (r p) ^ 2 ≤ 5000) ∧
    (∑ p ∈ primeIoc 0 w, r p / Real.sqrt (p : ℝ) ≤ 150) := by
  intro h r
  have hw0 : 0 < w := by linarith only [hw]
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hH_div : H (η * h) / h ≤ 1 / w := by
    dsimp [h]; rw [div_le_div_iff₀ (by positivity) hw0]; nlinarith only [hH, hw0]
  have hpt_abs : ∀ p ∈ primeIoc 0 w,
      |gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))| ≤
      1 / (p : ℝ) ^ 2 + 18 * (Real.log (p : ℝ) / w) := by
    intro p hp
    have hmem := mem_primeIoc.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
    have hle_h : Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith only [hJ1, hmem.2.2, hw0]
    have hsub := gwWeight_sub_exp_abs hh0 hmem.2.1 hle_h hη (by linarith only [hη4])
    have hexp2 : Real.exp (-(2 * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 2 := by
      rw [show -(2 * Real.log (p : ℝ)) = -((2 : ℕ) * Real.log (p : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0, one_div]
    have hterm2 : 18 * (Real.log (p : ℝ) / h) * H (η * h) ≤ 18 * (Real.log (p : ℝ) / w) := by
      have hrew : 18 * (Real.log (p : ℝ) / h) * H (η * h) = 18 * Real.log (p : ℝ) * (H (η * h) / h) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hH_div (show 0 ≤ 18 * Real.log (p : ℝ) by linarith only [hmem.2.1])
      linarith only [hmul, show 18 * Real.log (p : ℝ) * (1 / w) = 18 * (Real.log (p : ℝ) / w) by ring]
    linarith only [hsub, hexp2, hterm2]
  have hlog4_lt : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1w : (1 + w) / w ≤ 5 := by rw [div_le_iff₀ hw0]; linarith only [hw]
  have h32 := sum_inv_rpow_3_2 (primeIoc 0 w) (fun p hp => (mem_primeIoc.mp hp).1.two_le)
  constructor
  · calc ∑ p ∈ primeIoc 0 w, (r p) ^ 2
        ≤ ∑ p ∈ primeIoc 0 w, (2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) + (648 / w ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ))) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hmem.1.one_le
          have habs := hpt_abs p hp
          have hsq : |gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))| ^ 2 ≤
              2 * (1 / (p : ℝ) ^ 2) ^ 2 + 648 * (Real.log (p : ℝ) / w) ^ 2 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith only [h1, sq_nonneg (1 / (p : ℝ) ^ 2 - 18 * (Real.log (p : ℝ) / w))]
          have hp5 : (1 / (p : ℝ) ^ 2) ^ 2 / (p : ℝ) ≤ 1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
            have hpow_le : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ 5 := by
              rw [show (p : ℝ) ^ 5 = (p : ℝ) ^ (5 : ℝ) by norm_cast]
              exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
            have hrew : (1 / (p : ℝ) ^ 2) ^ 2 / (p : ℝ) = 1 / (p : ℝ) ^ 5 := by field_simp [hp0.ne']
            rw [hrew]
            exact one_div_le_one_div_of_le (by positivity) hpow_le
          dsimp only [r]
          rw [div_pow, Real.sq_sqrt hp0.le]
          have hdiv := div_le_div_of_nonneg_right hsq hp0.le
          have hrew2 : (2 * (1 / (p : ℝ) ^ 2) ^ 2 + 648 * (Real.log (p : ℝ) / w) ^ 2) / (p : ℝ) =
              2 * ((1 / (p : ℝ) ^ 2) ^ 2 / (p : ℝ)) + (648 / w ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
            field_simp [hp0.ne', hw0.ne']
          linarith only [hdiv, hrew2, hp5]
      _ = 2 * ∑ p ∈ primeIoc 0 w, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) +
          (648 / w ^ 2) * ∑ p ∈ primeIoc 0 w, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * 4 + (648 / w ^ 2) * (Real.log 4 * w * (1 + w)) := by
          have h2 := sum_log_sq_div_prime hw0
          have hnn : 0 ≤ 648 / w ^ 2 := by positivity
          nlinarith only [h32, h2, hnn]
      _ ≤ 5000 := by
          have hrew : (648 / w ^ 2) * (Real.log 4 * w * (1 + w)) = 648 * Real.log 4 * ((1 + w) / w) := by
            field_simp [hw0.ne']
          rw [hrew]; nlinarith only [hlog4_lt, hlog4_nn, h1w]
  · calc ∑ p ∈ primeIoc 0 w, r p / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ primeIoc 0 w, (1 / (p : ℝ) ^ (3 / 2 : ℝ) + (18 / w) * (Real.log (p : ℝ) / (p : ℝ))) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hmem.1.one_le
          have habs := hpt_abs p hp
          dsimp only [r]
          rw [div_div, Real.mul_self_sqrt hp0.le]
          have hdiv := div_le_div_of_nonneg_right habs hp0.le
          have hp3 : (1 / (p : ℝ) ^ 2) / (p : ℝ) ≤ 1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
            have hpow_le : (p : ℝ) ^ (3 / 2 : ℝ) ≤ (p : ℝ) ^ 3 := by
              rw [show (p : ℝ) ^ 3 = (p : ℝ) ^ (3 : ℝ) by norm_cast]
              exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
            have hrew : (1 / (p : ℝ) ^ 2) / (p : ℝ) = 1 / (p : ℝ) ^ 3 := by field_simp [hp0.ne']
            rw [hrew]
            exact one_div_le_one_div_of_le (by positivity) hpow_le
          have hrew2 : (1 / (p : ℝ) ^ 2 + 18 * (Real.log (p : ℝ) / w)) / (p : ℝ) =
              (1 / (p : ℝ) ^ 2) / (p : ℝ) + (18 / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
            field_simp [hp0.ne', hw0.ne']
          linarith only [hdiv, hrew2, hp3]
      _ = ∑ p ∈ primeIoc 0 w, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) +
          (18 / w) * ∑ p ∈ primeIoc 0 w, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 4 + (18 / w) * (Real.log 4 * (1 + w)) := by
          have h2 : ∑ p ∈ primeIoc 0 w, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 4 * (1 + w) := by
            simpa using sum_log_div_prime hw0.le
          have hnn : 0 ≤ 18 / w := by positivity
          nlinarith only [h32, h2, hnn]
      _ ≤ 150 := by
          have hrew : (18 / w) * (Real.log 4 * (1 + w)) = 18 * Real.log 4 * ((1 + w) / w) := by
            field_simp [hw0.ne']
          rw [hrew]; nlinarith only [hlog4_lt, hlog4_nn, h1w]

lemma sum_inv_sq_primeIoc_gt {a b : ℝ} (ha : 1 ≤ a) :
    ∑ p ∈ primeIoc a b, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * Real.exp (-a) := by
  by_cases hab : b < a
  · have hemp : primeIoc a b = ∅ := by
      ext p; simp only [mem_primeIoc, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; linarith only [h1, h2, hab]
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hab
    let N1 := ⌊Real.exp a⌋₊
    let N2 := ⌊Real.exp b⌋₊
    have he1 : (2 : ℝ) ≤ Real.exp a := by
      have := Real.add_one_le_exp a; linarith only [this, ha]
    have hN1_ge2 : 2 ≤ N1 := (Nat.le_floor_iff (Real.exp_pos _).le).mpr he1
    have hsub : primeIoc a b ⊆ Finset.Ioc N1 N2 := Finset.filter_subset _ _
    have htele : ∀ n ∈ Finset.Ioc N1 N2, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn_gt : N1 < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2]
      have hpos2 : (0 : ℝ) < (n : ℝ) := by linarith only [hn2]
      have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp [hpos1.ne', hpos2.ne']; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hn2])
    have hN1_le_N2 : N1 ≤ N2 := Nat.floor_mono (Real.exp_le_exp.mpr hab)
    have hIco : Finset.Ioc N1 N2 = Finset.Ico (N1 + 1) (N2 + 1) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    calc ∑ p ∈ primeIoc a b, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc N1 N2, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Ioc N1 N2, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := Finset.sum_le_sum htele
      _ = 1 / (N1 : ℝ) - 1 / (N2 : ℝ) := by
          rw [hIco]
          have h := Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / ((n : ℝ) - 1))) (Nat.add_le_add_right hN1_le_N2 1)
          have heq : ∑ n ∈ Finset.Ico (N1 + 1) (N2 + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              ∑ n ∈ Finset.Ico (N1 + 1) (N2 + 1), (-(1 / (((n + 1 : ℕ) : ℝ) - 1)) - -(1 / ((n : ℝ) - 1))) := by
            apply Finset.sum_congr rfl; intro n _
            have hn' : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
            rw [hn']; ring
          rw [heq, h]; push_cast; ring
      _ ≤ 1 / (N1 : ℝ) := by
          have hnn : (0 : ℝ) ≤ 1 / (N2 : ℝ) := by positivity
          linarith only [hnn]
      _ ≤ 2 * Real.exp (-a) := by
          have hN1_gt : Real.exp a / 2 ≤ (N1 : ℝ) := by
            have hfl : Real.exp a - 1 < (N1 : ℝ) := Nat.sub_one_lt_floor _
            linarith only [hfl, he1]
          rw [Real.exp_neg, show 2 * (Real.exp a)⁻¹ = 1 / (Real.exp a / 2) by field_simp [(Real.exp_pos a).ne']]
          exact one_div_le_one_div_of_le (by positivity) hN1_gt

private lemma eval_pow_pFreq_sq {S : Finset ℕ} (c : ℕ → ℂ) (m : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ p ∈ S, c p * χ ((p ^ 2 : ℕ) : ZMod q)) ^ m =
      ∑ e ∈ Finset.piAntidiag S m, pCoeff S c e * χ (((pFreq S e) ^ 2 : ℕ) : ZMod q) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hχ_prod : χ (((pFreq S e) ^ 2 : ℕ) : ZMod q) = ∏ p ∈ S, (χ ((p ^ 2 : ℕ) : ZMod q)) ^ e p := by
    unfold pFreq
    rw [← Finset.prod_pow]
    push_cast
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.mul_comm (e p) 2, pow_mul, map_pow]
  simp only [pCoeff, hχ_prod, mul_pow, Finset.prod_mul_distrib, mul_assoc]

/-- Tilted large-sieve moment bound when the extra factor is a prime-square Dirichlet
polynomial `Q_sq` supported on primes `Ssq` disjoint from the primes `P` of `Eprod`. -/
theorem tilted_disjoint_sq_moment {k : ℝ} (hk : 0 < k) :
    ∃ C1 : ℝ, 0 < C1 ∧
    ∀ {Q η z Xsq : ℝ} (hQ : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hz : 2 ≤ z) (hXsq : 1 ≤ Xsq)
      (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
      (hI_sub : ∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime)
      (hI_disj : Ilist.Pairwise Disjoint)
      (Xlist : List ℝ) (hX_len : Xlist.length = Ilist.length)
      (hX_ge1 : ∀ X ∈ Xlist, 1 ≤ X)
      (hI_bnd : ∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len ▸ hi))
      (α β d_sq : ℕ → ℂ) (Ssq : Finset ℕ) (m : ℕ)
      (hα : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η))
      (hβ : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2)
      (hSsq : ∀ p ∈ Ssq, p.Prime ∧ p ∉ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime ∧ (p : ℝ) ≤ Xsq)
      (hsupp_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (Xsq ^ 2) ^ m ≤ Q ^ 2),
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let Qsq {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ Ssq, d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q ≤
        300 * C1 * η ^ (-(k ^ 2)) * (m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m := by
  obtain ⟨C1, _C2, hC1, _hC2, hHTH⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding k hk
  refine ⟨C1, hC1, ?_⟩
  intro Q η z Xsq hQ hη hη4 hz hXsq Ilist Mlist hlen_eq hI_sub hI_disj Xlist hX_len hX_ge1 hI_bnd
    α β d_sq Ssq m hα hβ hSsq hsupp_len Eprod Qsq
  let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let AE : DirPoly P :=
    dirPolyProd ((Ilist.zip Mlist).pmap (fun IM hIM =>
      (blockDirPoly IM.1 (hI_sub IM.1 (List.of_mem_zip hIM).1) hP α β).truncExp IM.2)
      (fun _ h => h))
  -- Support bound on AE
  have hAE_bnd : ∀ n ∈ AE.supp, (n : ℝ) ≤ ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod := by
    have hgen : ∀ (L1 : List (DirPoly P)) (B : List ℝ) (hlen : L1.length = B.length),
        (∀ x ∈ B, 0 ≤ x) →
        (∀ (i : ℕ) (hi : i < L1.length), ∀ n ∈ L1[i].supp, (n : ℝ) ≤ B[i]'(hlen ▸ hi)) →
        ∀ n ∈ (dirPolyProd L1).supp, (n : ℝ) ≤ B.prod := by
      intro L1
      induction L1 with
      | nil =>
        intro B hlen _ _ n hn
        cases B with
        | nil => dsimp [dirPolyProd, DirPoly.one] at hn; rw [Finset.mem_singleton] at hn; subst hn; norm_num
        | cons _ _ => simp at hlen
      | cons A1 L1 ih =>
        intro B hlen hB0 hBd n hn
        cases B with
        | nil => simp at hlen
        | cons b1 B1 =>
          have hlen' : L1.length = B1.length := by simpa using hlen
          simp only [dirPolyProd, List.prod_cons] at hn ⊢
          exact dirPoly_supp_bound_mul (hB0 b1 (by simp)) (List.prod_nonneg fun x hx => hB0 x (by simp [hx]))
            (hBd 0 (by simp)) (ih B1 hlen' (fun x hx => hB0 x (by simp [hx]))
              (fun i hi => hBd (i + 1) (by simpa using hi))) n hn
    intro n hn
    refine hgen _ _ (by simp [hlen_eq, hX_len]) ?_ ?_ n hn
    · intro x hx; rw [List.mem_map] at hx; obtain ⟨XM, hXM, rfl⟩ := hx
      have := hX_ge1 XM.1 (List.of_mem_zip hXM).1; positivity
    · intro i hi n hn
      have hiI : i < Ilist.length := by simpa [hlen_eq] using hi
      have hiM : i < Mlist.length := by omega
      have hiX : i < Xlist.length := by omega
      simp only [List.getElem_pmap, List.getElem_zip, List.getElem_map] at hn ⊢
      have hXi1 : 1 ≤ Xlist[i] := hX_ge1 _ (List.getElem_mem hiX)
      have hblk : ∀ q ∈ (blockDirPoly Ilist[i] (hI_sub Ilist[i] (List.getElem_mem hiI)) hP α β).supp,
          (q : ℝ) ≤ Xlist[i] ^ 2 := by
        intro q hq; dsimp [blockDirPoly] at hq; rw [Finset.mem_union] at hq
        rcases hq with hq | hq
        · have h1 := hI_bnd i hiI q hq; nlinarith only [h1, hXi1]
        · rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
          push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hI_bnd i hiI p hp) 2
      have ht := dirPoly_supp_bound_truncExp (one_le_pow₀ hXi1) hblk Mlist[i] n hn
      rwa [← pow_mul] at ht
  -- L2 bound on AE via dirPoly_l2_le_torus_tilted at m = 0
  have hAE_l2 : ∑ n ∈ AE.supp, ‖AE.coeff n‖ ^ 2 ≤ C1 * η ^ (-(k ^ 2)) := by
    have htorus := dirPoly_l2_le_torus_tilted hk hη hz Ilist Mlist hlen_eq hI_sub hI_disj α β (fun _ => 0) 0 hα hβ
    have hmul_one_supp : (AE.mul ((linDirPoly hP (fun _ => 0)).pow 0)).supp = AE.supp := by
      ext n; simp [DirPoly.mul, DirPoly.pow, DirPoly.one]
    have hmul_one_coeff : ∀ n ∈ AE.supp, (AE.mul ((linDirPoly hP (fun _ => 0)).pow 0)).coeff n = AE.coeff n := by
      intro n hn; simp [DirPoly.mul, DirPoly.pow, DirPoly.one, hn]
    have hsum_eq : ∑ n ∈ AE.supp, ‖AE.coeff n‖ ^ 2 =
        ∑ n ∈ (AE.mul ((linDirPoly hP (fun _ => 0)).pow 0)).supp,
          ‖(AE.mul ((linDirPoly hP (fun _ => 0)).pow 0)).coeff n‖ ^ 2 := by
      rw [hmul_one_supp]
      exact Finset.sum_congr rfl fun n hn => by rw [hmul_one_coeff n hn]
    rw [hsum_eq]
    obtain ⟨hMz_le, _⟩ := hHTH η z hη hη4 hz
    have hmin_le : (min η⁻¹ (1 + Real.log z)) ^ (k ^ 2) ≤ η ^ (-(k ^ 2)) := by
      have hpos : 0 < min η⁻¹ (1 + Real.log z) :=
        lt_min (inv_pos.mpr hη) (by linarith [Real.log_nonneg (show 1 ≤ z by linarith only [hz])])
      rw [Real.rpow_neg hη.le, ← Real.inv_rpow hη.le]
      exact Real.rpow_le_rpow hpos.le (min_le_left _ _) (sq_nonneg k)
    have hMz_eta := hMz_le.trans (mul_le_mul_of_nonneg_left hmin_le hC1.le)
    simp only [pow_zero, mul_one] at htorus
    exact htorus.trans hMz_eta
  -- Injectivity of (n, e) ↦ n * (pFreq Ssq e)^2 on AE.supp ×ˢ piAntidiag Ssq m
  let pairSet := AE.supp ×ˢ Finset.piAntidiag Ssq m
  let mapN : ℕ × (ℕ → ℕ) → ℕ := fun ne => ne.1 * (pFreq Ssq ne.2) ^ 2
  have hpFreq_ne0 : ∀ e, pFreq Ssq e ≠ 0 := fun e => by
    unfold pFreq; exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hSsq p hp).1.ne_zero
  have hmapN_inj : Set.InjOn mapN (pairSet : Set (ℕ × (ℕ → ℕ))) := by
    rintro ⟨n1, e1⟩ h1 ⟨n2, e2⟩ h2 heq
    have h1' := Finset.mem_product.mp h1
    have h2' := Finset.mem_product.mp h2
    have hsm1 : IsSmooth P n1 := AE.smooth n1 h1'.1
    have hsm2 : IsSmooth P n2 := AE.smooth n2 h2'.1
    have he_eq : e1 = e2 := by
      funext p
      by_cases hpS : p ∈ Ssq
      · have hpP : p ∉ P := (hSsq p hpS).2.1
        have hn1_0 : n1.factorization p = 0 := by
          by_contra hne
          exact hpP (hsm1.2 p ((Nat.support_factorization n1 ▸ Finsupp.mem_support_iff.mpr hne)))
        have hn2_0 : n2.factorization p = 0 := by
          by_contra hne
          exact hpP (hsm2.2 p ((Nat.support_factorization n2 ▸ Finsupp.mem_support_iff.mpr hne)))
        have hfac := congrArg (fun N : ℕ => N.factorization p) heq
        dsimp only [mapN] at hfac
        rw [Nat.factorization_mul hsm1.1.ne' (pow_ne_zero 2 (hpFreq_ne0 e1)),
          Nat.factorization_mul hsm2.1.ne' (pow_ne_zero 2 (hpFreq_ne0 e2)),
          Finsupp.add_apply, Finsupp.add_apply, hn1_0, hn2_0, zero_add, zero_add,
          Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          pFreq_factorization (fun r hr => (hSsq r hr).1) e1 p hpS,
          pFreq_factorization (fun r hr => (hSsq r hr).1) e2 p hpS] at hfac
        simpa [smul_eq_mul] using hfac
      · rw [show e1 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp h1'.2).2 p) hpS,
          show e2 p = 0 from not_imp_comm.mp ((Finset.mem_piAntidiag.mp h2'.2).2 p) hpS]
    subst he_eq
    have hn_eq : n1 = n2 := mul_right_cancel₀ (pow_ne_zero 2 (hpFreq_ne0 e1)) heq
    exact Prod.ext hn_eq rfl
  -- Construct coefficient array on range L and apply large_sieve_dyadic
  let L : ℕ := ⌊Q ^ 2⌋₊ + 1
  have hL_le : (L : ℝ) ≤ 2 * Q ^ 2 := by
    have hfl : (⌊Q ^ 2⌋₊ : ℝ) ≤ Q ^ 2 := Nat.floor_le (by positivity)
    dsimp [L]; push_cast; nlinarith only [hfl, hQ]
  let img := pairSet.image mapN
  let coeffL : ℕ → ℂ := fun N =>
    if h : ∃ ne ∈ pairSet, mapN ne = N then AE.coeff h.choose.1 * pCoeff Ssq d_sq h.choose.2 else 0
  have hcoeff_eq : ∀ ne ∈ pairSet, coeffL (mapN ne) = AE.coeff ne.1 * pCoeff Ssq d_sq ne.2 := by
    intro ne hne
    have hex : ∃ ne' ∈ pairSet, mapN ne' = mapN ne := ⟨ne, hne, rfl⟩
    simp only [coeffL, hex, ↓reduceDIte]
    have heq := hmapN_inj hex.choose_spec.1 hne hex.choose_spec.2
    rw [heq]
  have himg_sub : img ⊆ Finset.range L := by
    intro N hN
    rw [Finset.mem_image] at hN; obtain ⟨⟨n, e⟩, hne, rfl⟩ := hN
    have hne' := Finset.mem_product.mp hne
    rw [Finset.mem_range]
    have hn_le := hAE_bnd n hne'.1
    have he_le : (pFreq Ssq e : ℝ) ^ 2 ≤ (Xsq ^ 2) ^ m := by
      have h1 : (pFreq Ssq e : ℝ) ≤ Xsq ^ m := by
        unfold pFreq; push_cast
        calc ∏ p ∈ Ssq, (p : ℝ) ^ e p
            ≤ ∏ p ∈ Ssq, Xsq ^ e p := Finset.prod_le_prod₀ (fun _ _ => by positivity)
                (fun p hp => pow_le_pow_left₀ (by positivity) (hSsq p hp).2.2 (e p))
          _ = Xsq ^ (∑ p ∈ Ssq, e p) := Finset.prod_pow_eq_pow_sum Ssq e Xsq
          _ = Xsq ^ m := by rw [(Finset.mem_piAntidiag.mp hne'.2).1]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [← pow_mul, Nat.mul_comm m 2, pow_mul] at h2
    have hprod_le : (mapN (n, e) : ℝ) ≤ Q ^ 2 := by
      dsimp only [mapN]; push_cast
      have hprod_nn : 0 ≤ ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod :=
        List.prod_nonneg fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨XM, hXM, rfl⟩ := hx
          have := hX_ge1 XM.1 (List.of_mem_zip hXM).1; positivity
      exact (mul_le_mul hn_le he_le (by positivity) hprod_nn).trans hsupp_len
    have hfl : mapN (n, e) ≤ ⌊Q ^ 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hprod_le
    dsimp [L]; omega
  have heval_eq : ∀ q (χ : DirichletCharacter ℂ q),
      ∑ N ∈ Finset.range L, coeffL N * χ (N : ZMod q) = Eprod χ * (Qsq χ) ^ m := by
    intro q χ
    have hzero : ∀ N ∈ Finset.range L, N ∉ img → coeffL N * χ (N : ZMod q) = 0 := by
      intro N _ hnot
      have hnex : ¬ ∃ ne ∈ pairSet, mapN ne = N := fun ⟨ne, hne, h⟩ => hnot (Finset.mem_image.mpr ⟨ne, hne, h⟩)
      simp only [coeffL, hnex, ↓reduceDIte, zero_mul]
    rw [← Finset.sum_subset himg_sub hzero,
      Finset.sum_image (fun a ha b hb h => hmapN_inj ha hb h)]
    have hAE_eval : AE.eval (fun n => χ (n : ZMod q)) = Eprod χ := by
      have hZ1 : χ ((1 : ℕ) : ZMod q) = 1 := by simp
      have hZmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ ((a * b : ℕ) : ZMod q) = χ (a : ZMod q) * χ (b : ZMod q) := by
        intro a b _ _; push_cast; rw [map_mul]
      dsimp only [AE, Eprod]
      rw [dirPolyProd_eval _ hZ1 hZmul]
      congr 1; rw [List.map_pmap]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_pmap, List.getElem_map]
      rw [DirPoly.eval_truncExp _ _ hZ1 hZmul]
      apply Finset.sum_congr rfl; intro r _
      rw [blockDirPoly_eval]
    rw [← hAE_eval, eval_pow_pFreq_sq d_sq m χ]
    unfold DirPoly.eval
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ne hne => ?_
    rw [hcoeff_eq ne hne]
    dsimp only [mapN]; push_cast; rw [map_mul]; ring
  have hl2_coeff : ∑ N ∈ Finset.range L, ‖coeffL N‖ ^ 2 ≤
      C1 * η ^ (-(k ^ 2)) * ((m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m) := by
    have hzero : ∀ N ∈ Finset.range L, N ∉ img → ‖coeffL N‖ ^ 2 = 0 := by
      intro N _ hnot
      have hnex : ¬ ∃ ne ∈ pairSet, mapN ne = N := fun ⟨ne, hne, h⟩ => hnot (Finset.mem_image.mpr ⟨ne, hne, h⟩)
      simp only [coeffL, hnex, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← Finset.sum_subset himg_sub hzero,
      Finset.sum_image (fun a ha b hb h => hmapN_inj ha hb h)]
    have hfact : ∑ ne ∈ pairSet, ‖coeffL (mapN ne)‖ ^ 2 =
        (∑ n ∈ AE.supp, ‖AE.coeff n‖ ^ 2) * (∑ e ∈ Finset.piAntidiag Ssq m, ‖pCoeff Ssq d_sq e‖ ^ 2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ne hne => ?_
      rw [hcoeff_eq ne hne, norm_mul, mul_pow]
    rw [hfact]
    exact mul_le_mul hAE_l2 (pCoeff_sq_sum Ssq d_sq m)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hls := large_sieve_dyadic hQ L coeffL
  simp_rw [heval_eq] at hls
  have hfac : 100 * ((L : ℝ) / Q ^ 2 + 1) ≤ 300 := by
    have hdiv : (L : ℝ) / Q ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr hL_le
    linarith only [hdiv]
  calc (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q
      ≤ 100 * ((L : ℝ) / Q ^ 2 + 1) * ∑ N ∈ Finset.range L, ‖coeffL N‖ ^ 2 := hls
    _ ≤ 300 * (C1 * η ^ (-(k ^ 2)) * ((m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m)) :=
        mul_le_mul hfac hl2_coeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = 300 * C1 * η ^ (-(k ^ 2)) * (m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m := by ring

private lemma tilted_tail_sq_bound
    {k C2b C1sq Q η t h_star ε0 : ℝ}
    (hk : 0 < k) (_hk1 : k ≤ 1) (_hC2b : 0 < C2b) (hC1sq : 0 < C1sq)
    (hTSQ : ∀ {Q' η' z' Xsq' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ Xsq' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d_sq : ℕ → ℂ) (Ssq : Finset ℕ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ Ssq, p.Prime ∧ p ∉ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime ∧ (p : ℝ) ≤ Xsq') →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (Xsq' ^ 2) ^ m ≤ Q' ^ 2 →
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let Qsq {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ Ssq, d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
      (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q' ≤
        300 * C1sq * η' ^ (-(k ^ 2)) * (m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m)
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hD100 : 100 ≤ Real.log Q)
    (hD_log1 : Real.log (2 + 100 * Real.log Q) / Real.log Q < 1 / 4)
    (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
    (hI_sub : ∀ I ∈ Ilist, I ⊆ primeIoc 0 h_star)
    (hI_disj : Ilist.Pairwise Disjoint)
    (Xlist : List ℝ) (hX_len : Xlist.length = Ilist.length)
    (hX_ge1 : ∀ X ∈ Xlist, 1 ≤ X)
    (hI_bnd : ∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len ▸ hi))
    (hε0_nn : 0 ≤ ε0) (hε0_le : ε0 ≤ 1 / 100)
    (hE_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod ≤ Real.exp (ε0 * Real.log Q))
    {W J : ℕ} (hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ))
    (hh_star1 : 1 ≤ h_star)
    (hhstar_le_h : h_star ≤ (J : ℝ) * ((Real.log Q + Real.log (2 + 100 * Real.log Q)) / (W : ℝ)))
    (hsq_small : 7744 * (J : ℝ) ^ 3 * Real.exp (-h_star) ≤ 1)
    (hJ4 : 4 ≤ J)
    (hJ_H : H (η * (Real.log Q + Real.log (2 + 100 * Real.log Q)) * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2)
    (hSWA_W : max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) ≤
      Real.log (W : ℝ) - k * (J : ℝ))
    (hdefect_J :
      let m := ⌊((2 - ε0) * Real.log Q / ((J : ℝ) * (Real.log Q + Real.log (2 + 100 * Real.log Q)))) * (W : ℝ)⌋₊
      2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-(k * (J : ℝ) + 15)) ≤ -2 * Real.sqrt (W : ℝ)) :
    let D0 := Real.log Q + Real.log (2 + 100 * Real.log Q)
    let h := (J : ℝ) * (D0 / (W : ℝ))
    let α : ℕ → ℂ := fun p => -((k : ℂ) * pCoef1 η t p)
    let β : ℕ → ℂ := fun p => -((k : ℂ) * pCoef2 η t p)
    let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
      ((Ilist.zip Mlist).map (fun IM =>
        ∑ r ∈ Finset.range (IM.2 + 1),
          (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
    let d_sq : ℕ → ℂ := fun p =>
      ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I))
    let Qsq {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
      ∑ p ∈ primeIoc h_star (h / 2), d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
    Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
      ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if (W : ℝ) / (4 * (J : ℝ)) < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1sq * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
  intro D0 h α β Eprod d_sq Qsq
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set D := Real.log Q
  have hD_pos : 0 < D := by linarith only [hD100]
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith only [hD100])
    dsimp [D0]; linarith only [this]
  have hD0_pos : 0 < D0 := by linarith only [hD_pos, hD0_ge_D]
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; dsimp [D0]; linarith only [this]
  have hD_div_D0 : (3 / 4 : ℝ) ≤ D / D0 := by
    rw [le_div_iff₀ hD0_pos]; linarith only [hD0_le, hD_pos]
  have h2me_pos : 0 < 2 - ε0 := by linarith only [hε0_le]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith only [hW_ge_1000]
  have hh1 : 1 ≤ h := hh_star1.trans hhstar_le_h
  have hh0 : 0 < h := by linarith only [hh1]
  have hηh_eq : η * h = η * D0 * (J : ℝ) / (W : ℝ) := by dsimp [h]; ring
  have hH_le_J : H (η * h) ≤ (J : ℝ) := by rw [hηh_eq]; linarith only [hJ_H]
  let cut_sq : ℝ := (W : ℝ) / (4 * (J : ℝ))
  have hcut_pos : 0 < cut_sq := by dsimp [cut_sq]; positivity
  let m : ℕ := ⌊((2 - ε0) * D / ((J : ℝ) * D0)) * (W : ℝ)⌋₊
  have hmarkov : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) ≤
      cut_sq ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm m 2]
    by_cases hgt : cut_sq < ‖Qsq χ‖
    · simp only [hgt, ↓reduceIte, zpow_neg, zpow_natCast]
      have h1 : 1 ≤ (cut_sq ^ (2 * m))⁻¹ * ‖Qsq χ‖ ^ (2 * m) := by
        rw [inv_mul_eq_div, one_le_div (pow_pos hcut_pos _)]
        exact pow_le_pow_left₀ hcut_pos.le hgt.le _
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖Eprod χ‖)
      linarith only [h2, show (cut_sq ^ (2 * m))⁻¹ * (‖Eprod χ‖ ^ 2 * ‖Qsq χ‖ ^ (2 * m)) =
          ‖Eprod χ‖ ^ 2 * ((cut_sq ^ (2 * m))⁻¹ * ‖Qsq χ‖ ^ (2 * m)) by ring]
    · simp only [hgt, ↓reduceIte]
      exact mul_nonneg (zpow_nonneg hcut_pos.le _) (by positivity)
  let zE := Real.exp h_star
  let Xsq := Real.exp (h / 2)
  have hzE : 2 ≤ zE := by
    have := Real.add_one_le_exp h_star; dsimp [zE]; linarith only [this, hh_star1]
  have hXsq : 1 ≤ Xsq := Real.one_le_exp (by linarith only [hh0])
  have hPE_eq : (Finset.Icc 2 ⌊zE⌋₊).filter Nat.Prime = primeIoc 0 h_star := by
    ext p; simp only [zE, primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  have hI_subE : ∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊zE⌋₊).filter Nat.Prime := by
    intro I hI; rw [hPE_eq]; exact hI_sub I hI
  have hSsq : ∀ p ∈ primeIoc h_star (h / 2),
      p.Prime ∧ p ∉ (Finset.Icc 2 ⌊zE⌋₊).filter Nat.Prime ∧ (p : ℝ) ≤ Xsq := by
    intro p hp
    have hm := mem_primeIoc.mp hp
    refine ⟨hm.1, ?_, (Real.log_le_iff_le_exp (by exact_mod_cast hm.1.pos)).mp hm.2.2⟩
    rw [hPE_eq]; intro hmem
    have hm2 := mem_primeIoc.mp hmem
    linarith only [hm.2.1, hm2.2.2]
  have hsupp_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (Xsq ^ 2) ^ m ≤ Q ^ 2 := by
    have hXsq2 : Xsq ^ 2 = Real.exp h := by
      dsimp [Xsq]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hXsq2, ← Real.exp_nat_mul]
    have hm_le : (m : ℝ) ≤ ((2 - ε0) * D / ((J : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
    have hexp_le : ε0 * D + (m : ℝ) * h ≤ 2 * D := by
      have hmul := mul_le_mul_of_nonneg_right hm_le hh0.le
      have hsimp : ((2 - ε0) * D / ((J : ℝ) * D0)) * (W : ℝ) * h = (2 - ε0) * D := by
        dsimp [h]; field_simp [hW_pos.ne', hD0_pos.ne', show (J : ℝ) ≠ 0 by positivity]
      linarith only [hmul, hsimp]
    have hQ2 : Real.exp (2 * D) = Q ^ 2 := by
      rw [show (2 : ℝ) * D = (2 : ℕ) * Real.log Q by simp [D], Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
    calc ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * Real.exp ((m : ℝ) * h)
        ≤ Real.exp (ε0 * D) * Real.exp ((m : ℝ) * h) := mul_le_mul_of_nonneg_right hE_len (Real.exp_nonneg _)
      _ = Real.exp (ε0 * D + (m : ℝ) * h) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * D) := Real.exp_le_exp.mpr hexp_le
      _ = Q ^ 2 := hQ2
  have hα_bnd : ∀ p ∈ (Finset.Icc 2 ⌊zE⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
    intro p hp; dsimp only [α]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm (Finset.mem_filter.mp hp).2]
  have hβ_bnd : ∀ p ∈ (Finset.Icc 2 ⌊zE⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 := by
    intro p hp; dsimp only [β]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm (Finset.mem_filter.mp hp).2]
    exact le_of_eq (by ring)
  have hmom := hTSQ hQ1 hη hη4 hzE hXsq Ilist Mlist hlen_eq hI_subE hI_disj Xlist hX_len hX_ge1 hI_bnd
    α β d_sq (primeIoc h_star (h / 2)) m hα_bnd hβ_bnd hSsq hsupp_len
  let σ2_sq : ℝ := ∑ p ∈ primeIoc h_star (h / 2), ‖d_sq p‖ ^ 2
  have hcomb : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1sq * η ^ (-(k ^ 2)) * ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m := by
    have h1 : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
        cut_sq ^ (-((2 * m : ℕ) : ℤ)) *
          (300 * C1sq * η ^ (-(k ^ 2)) * (m.factorial : ℝ) * σ2_sq ^ m) := by
      calc _ ≤ (cut_sq ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q :=
            div_le_div_of_nonneg_right hmarkov hpc_pos.le
        _ = cut_sq ^ (-((2 * m : ℕ) : ℤ)) * ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmom (zpow_nonneg hcut_pos.le _)
    have hfact := fact_le_pow m
    have h2 : cut_sq ^ (-((2 * m : ℕ) : ℤ)) * (300 * C1sq * η ^ (-(k ^ 2)) * (m.factorial : ℝ) * σ2_sq ^ m) ≤
        cut_sq ^ (-((2 * m : ℕ) : ℤ)) * (300 * C1sq * η ^ (-(k ^ 2)) * (m : ℝ) ^ m * σ2_sq ^ m) := by
      have hpos : 0 ≤ 300 * C1sq * η ^ (-(k ^ 2)) := by positivity
      gcongr
    have hrew : cut_sq ^ (-((2 * m : ℕ) : ℤ)) * (300 * C1sq * η ^ (-(k ^ 2)) * (m : ℝ) ^ m * σ2_sq ^ m) =
        300 * C1sq * η ^ (-(k ^ 2)) * ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m := by
      generalize cut_sq = x
      rw [zpow_neg, zpow_natCast, pow_mul, div_pow, mul_pow, div_eq_mul_inv]; ring
    exact (h1.trans h2).trans_eq hrew
  have hσ2_le : σ2_sq ≤ 242 * (J : ℝ) ^ 2 * Real.exp (-h_star) := by
    have hJ4R : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ4
    calc σ2_sq
        ≤ ∑ p ∈ primeIoc h_star (h / 2), (121 * (J : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hmem.1.one_lt)
          have h2le : 2 * Real.log (p : ℝ) ≤ h := by linarith only [hmem.2.2]
          have hwb := gwWeight_bound hh0 (by linarith only [hlogp_pos]) h2le hη (by linarith only [hη4])
          have hwnn := gwWeight_nonneg (by linarith only [hlogp_pos]) h2le hη
          have hexp1 : Real.exp (-(η * (2 * Real.log (p : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hη, hlogp_pos])
          have hv0 : 0 ≤ 2 * Real.log (p : ℝ) / h := by positivity
          have hv1 : 2 * Real.log (p : ℝ) / h ≤ 1 := (div_le_one hh0).mpr h2le
          have hprod1 : (2 * Real.log (p : ℝ) / h) * (1 - 2 * Real.log (p : ℝ) / h) ≤ 1 := by
            nlinarith only [hv0, hv1]
          have hH0 : 0 ≤ H (η * h) := (H_pos (by positivity)).le
          have hgw_le : gwWeight η h (2 * Real.log (p : ℝ)) ≤ 22 * (J : ℝ) := by
            have hre : 18 * (2 * Real.log (p : ℝ) / h) * (1 - 2 * Real.log (p : ℝ) / h) * H (η * h) =
                18 * ((2 * Real.log (p : ℝ) / h) * (1 - 2 * Real.log (p : ℝ) / h)) * H (η * h) := by ring
            rw [hre] at hwb
            nlinarith only [hwb, hexp1, hprod1, hH0, hH_le_J, hJ4R]
          have h2t : -(2 * (t : ℂ)) * Complex.I = -(((2 * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          dsimp only [d_sq]
          rw [norm_mul, h2t, norm_nat_cpow_neg_mul_I hmem.1.pos (2 * t), mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hgw_le (show 0 ≤ 2 * (p : ℝ) by positivity)) 2
          calc (gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ))) ^ 2
              ≤ (22 * (J : ℝ) / (2 * (p : ℝ))) ^ 2 := h1
            _ = 121 * (J : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by field_simp [hp0.ne']; ring
      _ = 121 * (J : ℝ) ^ 2 * ∑ p ∈ primeIoc h_star (h / 2), (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 121 * (J : ℝ) ^ 2 * (2 * Real.exp (-h_star)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_primeIoc_gt hh_star1) (by positivity)
      _ = 242 * (J : ℝ) ^ 2 * Real.exp (-h_star) := by ring
  have hm_le_2W : (m : ℝ) ≤ 2 * (W : ℝ) / (J : ℝ) := by
    have h1 : (m : ℝ) ≤ ((2 - ε0) * D / ((J : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
    have hD1 : D / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge_D
    have hrew : ((2 - ε0) * D / ((J : ℝ) * D0)) * (W : ℝ) = ((2 - ε0) * (D / D0)) * ((W : ℝ) / (J : ℝ)) := by ring
    rw [hrew] at h1
    have hcoef : (2 - ε0) * (D / D0) ≤ 2 := by nlinarith only [hε0_nn, hD1, hD_div_D0]
    have hrew2 : 2 * (W : ℝ) / (J : ℝ) = 2 * ((W : ℝ) / (J : ℝ)) := by ring
    nlinarith only [h1, hcoef, hrew2, div_nonneg hW_pos.le (show 0 ≤ (J : ℝ) by positivity)]
  have hratio_le_exp : (m : ℝ) * σ2_sq / cut_sq ^ 2 ≤ Real.exp (-(k * (J : ℝ) + 15)) := by
    have h1 : (m : ℝ) * σ2_sq / cut_sq ^ 2 ≤
        (2 * (W : ℝ) / (J : ℝ)) * (242 * (J : ℝ) ^ 2 * Real.exp (-h_star)) / ((W : ℝ) / (4 * (J : ℝ))) ^ 2 := by
      dsimp only [cut_sq]; gcongr
    have h2 : (2 * (W : ℝ) / (J : ℝ)) * (242 * (J : ℝ) ^ 2 * Real.exp (-h_star)) / ((W : ℝ) / (4 * (J : ℝ))) ^ 2 =
        7744 * (J : ℝ) ^ 3 * Real.exp (-h_star) / (W : ℝ) := by
      field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity]; ring
    have h3 : 7744 * (J : ℝ) ^ 3 * Real.exp (-h_star) / (W : ℝ) ≤ 1 / (W : ℝ) :=
      div_le_div_of_nonneg_right hsq_small hW_pos.le
    have h4 : 1 / (W : ℝ) ≤ Real.exp (-(k * (J : ℝ) + 15)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / (W : ℝ) by positivity)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div one_ne_zero hW_pos.ne', Real.log_one, zero_sub]
      have hM_nn : 0 ≤ Real.log (max 1 (45000000 * C2b)) := Real.log_nonneg (le_max_left _ _)
      have helem := elem_k_sub_seven_log hk (le_rfl : (1 : ℝ) ≤ 1)
      rw [sub_self, mul_zero, Real.log_one, mul_zero, sub_zero] at helem
      have hC1_ge : Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15 ≤
          max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) := le_max_right _ _
      linarith only [hM_nn, helem, hC1_ge, hSWA_W]
    exact ((h1.trans_eq h2).trans h3).trans h4
  have hratio_nn : 0 ≤ (m : ℝ) * σ2_sq / cut_sq ^ 2 := by
    have hσnn : 0 ≤ σ2_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hpow_bnd : Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
      ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    calc Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) * ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m
        ≤ Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) * (Real.exp (-(k * (J : ℝ) + 15))) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le_exp m) (Real.exp_nonneg _)
      _ = Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-(k * (J : ℝ) + 15))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) := Real.exp_le_exp.mpr hdefect_J
  calc Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q)
      ≤ Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          (300 * C1sq * η ^ (-(k ^ 2)) * ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)
    _ = 300 * C1sq * η ^ (-(k ^ 2)) *
          (Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) * ((m : ℝ) * σ2_sq / cut_sq ^ 2) ^ m) := by ring
    _ ≤ 300 * C1sq * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_bnd (by positivity)

private lemma tilted_tail_blk_bound
    {k C1b C2b Q η t h_star ε0 : ℝ}
    (hk : 0 < k) (hk1 : k ≤ 1) (hC1b : 0 < C1b) (hC2b : 0 < C2b)
    (hTB : ∀ {Q' η' z' zU' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ zU' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d : ℕ → ℂ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, zU' < (p : ℝ) → d p = 0) →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q' ^ 2 →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hD100 : 100 ≤ Real.log Q)
    (hD_log1 : Real.log (2 + 100 * Real.log Q) / Real.log Q < 1 / 4)
    (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
    (hI_sub : ∀ I ∈ Ilist, I ⊆ primeIoc 0 h_star)
    (hI_disj : Ilist.Pairwise Disjoint)
    (Xlist : List ℝ) (hX_len : Xlist.length = Ilist.length)
    (hX_ge1 : ∀ X ∈ Xlist, 1 ≤ X)
    (hI_bnd : ∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len ▸ hi))
    (hε0_nn : 0 ≤ ε0) (hε0_le : ε0 ≤ 1 / 100)
    (hE_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod ≤ Real.exp (ε0 * Real.log Q))
    {W J j : ℕ}
    (hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ))
    (hW_le_4D : (W : ℝ) ≤ 4 * Real.log Q)
    (hW_log6 : (Real.log (W : ℝ)) ^ 6 / (W : ℝ) < k ^ 6 / (704000 * C2b * Real.exp 4))
    (hW_log1 : Real.log (W : ℝ) / Real.sqrt (W : ℝ) < k / 4)
    (hh_star1 : 1 ≤ h_star)
    (hw_lt_hstar : (Real.log Q + Real.log (2 + 100 * Real.log Q)) / (W : ℝ) < h_star)
    (hhstar_le_h : h_star ≤ (J : ℝ) * ((Real.log Q + Real.log (2 + 100 * Real.log Q)) / (W : ℝ)))
    (hJ4 : 4 ≤ J) (hjJ : j < J)
    (hJ_H : H (η * (Real.log Q + Real.log (2 + 100 * Real.log Q)) * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2)
    (hSWA_W : max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) ≤
      Real.log (W : ℝ) - k * (J : ℝ))
    (hdefect_j : 1 ≤ j →
      let m := ⌊((2 - ε0) * Real.log Q / (((j + 1 : ℕ) : ℝ) * (Real.log Q + Real.log (2 + 100 * Real.log Q)))) * (W : ℝ)⌋₊
      2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-(k * ((j + 1 : ℕ) : ℝ) + 15)) ≤ -2 * Real.sqrt (W : ℝ)) :
    let D0 := Real.log Q + Real.log (2 + 100 * Real.log Q)
    let w := D0 / (W : ℝ)
    let h := (J : ℝ) * w
    let α : ℕ → ℂ := fun p => -((k : ℂ) * pCoef1 η t p)
    let β : ℕ → ℂ := fun p => -((k : ℂ) * pCoef2 η t p)
    let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
      ((Ilist.zip Mlist).map (fun IM =>
        ∑ r ∈ Finset.range (IM.2 + 1),
          (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
    let c_tail : ℕ → ℂ := fun p =>
      (((if Real.log (p : ℝ) ≤ h_star then
          gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))
        else gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        ((p : ℂ) ^ (-(t : ℂ) * Complex.I))
    let Sblk {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
      ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), c_tail p * χ (p : ZMod q)
    let cut : ℝ := (W : ℝ) / (8 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)
    Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
      ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if cut < ‖Sblk χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1b * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
  intro D0 w h α β Eprod c_tail Sblk cut
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set D := Real.log Q
  have hD_pos : 0 < D := by linarith only [hD100]
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith only [hD100])
    dsimp [D0]; linarith only [this]
  have hD0_pos : 0 < D0 := by linarith only [hD_pos, hD0_ge_D]
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; dsimp [D0]; linarith only [this]
  have hD_div_D0 : (3 / 4 : ℝ) ≤ D / D0 := by
    rw [le_div_iff₀ hD0_pos]; linarith only [hD0_le, hD_pos]
  have h2me_pos : 0 < 2 - ε0 := by linarith only [hε0_le]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith only [hW_ge_1000]
  have hC1_ge1 : (1 : ℝ) ≤ max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) :=
    le_max_left _ _
  have hJ_le_log : (J : ℝ) ≤ Real.log (W : ℝ) / k := by
    rw [le_div_iff₀ hk]; linarith only [hC1_ge1, hSWA_W]
  have hJ_rt : (J : ℝ) < Real.sqrt (W : ℝ) / 4 := by
    have hlog1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hW_pos)).mp hW_log1
    have hmul := mul_le_mul_of_nonneg_left hJ_le_log hk.le
    rw [mul_div_cancel₀ _ hk.ne'] at hmul
    nlinarith only [hmul, hlog1, hk]
  have hJ_le_W : (J : ℝ) ≤ (W : ℝ) := by
    have hsq_le : Real.sqrt (W : ℝ) ≤ (W : ℝ) := by
      nlinarith only [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W : ℝ), hW_ge_1000]
    linarith only [hJ_rt, hsq_le, Real.sqrt_nonneg (W : ℝ)]
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hW_pos]; linarith only [hW_le_4D, hD0_ge_D]
  have hw0 : 0 < w := by linarith only [hw_ge]
  have hh1 : 1 ≤ h := hh_star1.trans hhstar_le_h
  have hh0 : 0 < h := by linarith only [hh1]
  have hηh_eq : η * h = η * D0 * (J : ℝ) / (W : ℝ) := by dsimp [h, w]; ring
  have hH_le_J : H (η * h) ≤ (J : ℝ) := by rw [hηh_eq]; linarith only [hJ_H]
  have hsqrt_le_W : Real.sqrt (W : ℝ) ≤ (W : ℝ) / 30 := by
    have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
    have hrt30 : (30 : ℝ) ≤ Real.sqrt (W : ℝ) := by
      have := Real.sqrt_le_sqrt (show (30 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
      rwa [Real.sqrt_sq (by norm_num)] at this
    nlinarith only [hsqW, hrt30]
  have hj1_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
  have hcut_pos : 0 < cut := by
    dsimp [cut]; have : 0 < ((J - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < J - j by omega)
    positivity
  let m : ℕ := ⌊((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ)⌋₊
  have hm_ge1 : 1 ≤ m := by
    have hm_gt : ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hdiv : (W : ℝ) / (J : ℝ) ≤ (W : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hW_pos.le (by positivity) hj1_le_J
    have hWJ_ge : 4 * Real.sqrt (W : ℝ) ≤ (W : ℝ) / (J : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
      nlinarith only [hJ_rt, hsqW, Real.sqrt_pos.mpr hW_pos]
    have hrt30 : (30 : ℝ) ≤ Real.sqrt (W : ℝ) := by
      have := Real.sqrt_le_sqrt (show (30 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hrew : ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) =
        (2 - ε0) * (D / D0) * ((W : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
    rw [hrew] at hm_gt
    have hcoef : (1 : ℝ) ≤ (2 - ε0) * (D / D0) := by nlinarith only [hε0_le, hD_div_D0]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith only [hm_gt, hdiv, hWJ_ge, hrt30, hcoef]
    exact_mod_cast (Nat.pos_of_ne_zero (by intro h0; simp [h0] at hm_pos))
  have hmarkov : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      ∑ χ ∈ prims q, if cut < ‖Sblk χ‖ then ‖Eprod χ‖ ^ 2 else 0) ≤
      cut ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, ‖Eprod χ * (Sblk χ) ^ m‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm m 2]
    by_cases hgt : cut < ‖Sblk χ‖
    · simp only [hgt, ↓reduceIte, zpow_neg, zpow_natCast]
      have h1 : 1 ≤ (cut ^ (2 * m))⁻¹ * ‖Sblk χ‖ ^ (2 * m) := by
        rw [inv_mul_eq_div, one_le_div (pow_pos hcut_pos _)]
        exact pow_le_pow_left₀ hcut_pos.le hgt.le _
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖Eprod χ‖)
      linarith only [h2, show (cut ^ (2 * m))⁻¹ * (‖Eprod χ‖ ^ 2 * ‖Sblk χ‖ ^ (2 * m)) =
          ‖Eprod χ‖ ^ 2 * ((cut ^ (2 * m))⁻¹ * ‖Sblk χ‖ ^ (2 * m)) by ring]
    · simp only [hgt, ↓reduceIte]
      exact mul_nonneg (zpow_nonneg hcut_pos.le _) (by positivity)
  let z' := Real.exp h
  let zU' := Real.exp (((j + 1 : ℕ) : ℝ) * w)
  let P' := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
  have hP'_eq : P' = primeIoc 0 h := by
    ext p; simp only [P', z', primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  have hz' : 2 ≤ z' := by have := Real.add_one_le_exp h; dsimp [z']; linarith only [this, hh1]
  have hzU' : 1 ≤ zU' := Real.one_le_exp (by positivity)
  have hI_sub' : ∀ I ∈ Ilist, I ⊆ P' := by
    intro I hI p hp; rw [hP'_eq]
    have hm := mem_primeIoc.mp (hI_sub I hI hp)
    exact mem_primeIoc.mpr ⟨hm.1, hm.2.1, hm.2.2.trans hhstar_le_h⟩
  let d_blk : ℕ → ℂ := fun p => if p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w) then c_tail p else 0
  have hd_supp : ∀ p ∈ P', zU' < (p : ℝ) → d_blk p = 0 := by
    intro p _ hgt
    have hnot : p ∉ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w) := by
      intro hp; have hm := mem_primeIoc.mp hp
      have hle := (Real.log_le_iff_le_exp (by exact_mod_cast hm.1.pos)).mp hm.2.2
      linarith only [hgt, hle]
    simp only [d_blk, hnot, ↓reduceIte]
  have hsupp_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q ^ 2 := by
    dsimp [zU']; rw [← Real.exp_nat_mul]
    have hm_le : (m : ℝ) ≤ ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
    have hexp_le : ε0 * D + (m : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 2 * D := by
      have hmul := mul_le_mul_of_nonneg_right hm_le (show 0 ≤ ((j + 1 : ℕ) : ℝ) * w by positivity)
      have hsimp : ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) * (((j + 1 : ℕ) : ℝ) * w) =
          (2 - ε0) * D := by
        dsimp [w]; field_simp [hW_pos.ne', hD0_pos.ne', show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      linarith only [hmul, hsimp]
    have hQ2 : Real.exp (2 * D) = Q ^ 2 := by
      rw [show (2 : ℝ) * D = (2 : ℕ) * Real.log Q by simp [D], Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
    calc ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * Real.exp ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * w))
        ≤ Real.exp (ε0 * D) * Real.exp ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * w)) :=
          mul_le_mul_of_nonneg_right hE_len (Real.exp_nonneg _)
      _ = Real.exp (ε0 * D + (m : ℝ) * (((j + 1 : ℕ) : ℝ) * w)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * D) := Real.exp_le_exp.mpr hexp_le
      _ = Q ^ 2 := hQ2
  have hα_bnd : ∀ p ∈ P', ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
    intro p hp; dsimp only [α]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm (Finset.mem_filter.mp hp).2]
  have hβ_bnd : ∀ p ∈ P', ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 := by
    intro p hp; dsimp only [β]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm (Finset.mem_filter.mp hp).2]
    exact le_of_eq (by ring)
  have hTB_j := (hTB hQ1 hη hη4 hz' hzU' Ilist Mlist hlen_eq hI_sub' hI_disj Xlist hX_len hX_ge1 hI_bnd
    α β d_blk m hα_bnd hβ_bnd hd_supp hsupp_len).2 hm_ge1
  dsimp only at hTB_j
  have hB_sub : primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w) ⊆ P' := by
    intro p hp; rw [hP'_eq]; have hm := mem_primeIoc.mp hp
    exact mem_primeIoc.mpr ⟨hm.1, Real.log_pos (by exact_mod_cast hm.1.one_lt),
      hm.2.2.trans (by dsimp [h]; nlinarith only [hj1_le_J, hw0])⟩
  have hU_eq : ∀ q (χ : DirichletCharacter ℂ q), ∑ p ∈ P', d_blk p * χ (p : ZMod q) = Sblk χ := by
    intro q χ
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [d_blk, hnot, ↓reduceIte, zero_mul])]
    exact Finset.sum_congr rfl fun p hp => by simp only [d_blk, hp, ↓reduceIte]
  let σ2 : ℝ := ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c_tail p‖ ^ 2
  let L1 : ℝ := ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), ‖c_tail p‖ / Real.sqrt (p : ℝ)
  have hσ2_eq : ∑ p ∈ P', ‖d_blk p‖ ^ 2 = σ2 := by
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [d_blk, hnot, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])]
    exact Finset.sum_congr rfl fun p hp => by simp only [d_blk, hp, ↓reduceIte]
  have hL1_eq : ∑ p ∈ P', ‖d_blk p‖ / Real.sqrt (p : ℝ) = L1 := by
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [d_blk, hnot, ↓reduceIte, norm_zero, zero_div])]
    exact Finset.sum_congr rfl fun p hp => by simp only [d_blk, hp, ↓reduceIte]
  dsimp only [P'] at hU_eq hσ2_eq hL1_eq
  simp_rw [hU_eq] at hTB_j
  rw [hσ2_eq, hL1_eq] at hTB_j
  have hcomb : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if cut < ‖Sblk χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1b * η ^ (-(k ^ 2)) * (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m := by
    have h1 : ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut < ‖Sblk χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
        cut ^ (-((2 * m : ℕ) : ℤ)) *
          (300 * C1b * η ^ (-(k ^ 2)) * (C2b * ((m : ℝ) * σ2 + L1 ^ 2)) ^ m) := by
      calc _ ≤ (cut ^ (-((2 * m : ℕ) : ℤ)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              ∑ χ ∈ prims q, ‖Eprod χ * (Sblk χ) ^ m‖ ^ 2) / primCard Q :=
            div_le_div_of_nonneg_right hmarkov hpc_pos.le
        _ = cut ^ (-((2 * m : ℕ) : ℤ)) * ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              ∑ χ ∈ prims q, ‖Eprod χ * (Sblk χ) ^ m‖ ^ 2) / primCard Q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTB_j (zpow_nonneg hcut_pos.le _)
    have hrew : cut ^ (-((2 * m : ℕ) : ℤ)) *
        (300 * C1b * η ^ (-(k ^ 2)) * (C2b * ((m : ℝ) * σ2 + L1 ^ 2)) ^ m) =
        300 * C1b * η ^ (-(k ^ 2)) * (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m := by
      generalize cut = x
      rw [zpow_neg, zpow_natCast, pow_mul, div_pow, div_eq_mul_inv]; ring
    exact h1.trans_eq hrew
  have hratio_nn : 0 ≤ C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2 := by
    have hσ2_nn : 0 ≤ σ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hpow_bnd : Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
      (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    by_cases hj0 : j = 0
    · subst hj0
      have hm_ge : (14 / 10 : ℝ) * (W : ℝ) ≤ (m : ℝ) := by
        have h1 : ((2 - ε0) * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
        have h2 : ((2 - ε0) * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) = (2 - ε0) * (D / D0) * (W : ℝ) := by push_cast; ring
        rw [h2] at h1
        have hcoef : (149 / 100 : ℝ) ≤ (2 - ε0) * (D / D0) := by nlinarith only [hε0_le, hD_div_D0]
        nlinarith only [h1, hcoef, hW_ge_1000]
      have hm_le : (m : ℝ) ≤ 2 * (W : ℝ) := by
        have h1 : (m : ℝ) ≤ ((2 - ε0) * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
        have hD1 : D / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge_D
        have h2 : ((2 - ε0) * D / (((0 + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) = (2 - ε0) * (D / D0) * (W : ℝ) := by push_cast; ring
        rw [h2] at h1
        have hcoef : (2 - ε0) * (D / D0) ≤ 2 := by nlinarith only [hε0_nn, hD1, hD_div_D0]
        nlinarith only [h1, hcoef, hW_pos]
      have hnorm0 : ∀ p ∈ primeIoc 0 w,
          ‖c_tail p‖ = |gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))| / Real.sqrt (p : ℝ) := by
        intro p hp
        have hmem := mem_primeIoc.mp hp
        have hle_star : Real.log (p : ℝ) ≤ h_star := hmem.2.2.trans hw_lt_hstar.le
        dsimp only [c_tail]
        rw [ite_eq_left_iff.mpr (fun hnot => absurd hle_star hnot),
          norm_mul, norm_nat_cpow_neg_mul_I hmem.1.pos t, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hb0 := block0_var_diff hη hη4 hw_ge hJ4 hH_le_J
      have hσ2_le : σ2 ≤ 5000 := by
        have h0w : ((0 : ℕ) : ℝ) * w = 0 := by simp
        have h1w : (((0 + 1 : ℕ) : ℝ) * w) = w := by simp
        dsimp only [σ2]; rw [h0w, h1w]
        exact (Finset.sum_congr rfl fun p hp => by rw [hnorm0 p hp]).trans_le hb0.1
      have hL1_le : L1 ≤ 150 := by
        have h0w : ((0 : ℕ) : ℝ) * w = 0 := by simp
        have h1w : (((0 + 1 : ℕ) : ℝ) * w) = w := by simp
        dsimp only [L1]; rw [h0w, h1w]
        exact (Finset.sum_congr rfl fun p hp => by rw [hnorm0 p hp]).trans_le hb0.2
      have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ => by positivity
      have hratio_le : C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2 ≤ Real.exp (-4) := by
        have hcut0 : cut = (W : ℝ) / (8 * (J : ℝ) ^ 3) := by dsimp [cut]; simp [pow_succ]; ring
        rw [hcut0]
        have hnum : (m : ℝ) * σ2 + L1 ^ 2 ≤ 11000 * (W : ℝ) := by
          have hL1sq : L1 ^ 2 ≤ 22500 := by nlinarith only [hL1_le, hL1_nn]
          have hmσ : (m : ℝ) * σ2 ≤ 10000 * (W : ℝ) := by
            have hσnn : 0 ≤ σ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith only [hm_le, hσ2_le, hσnn, hW_pos]
          linarith only [hL1sq, hmσ, hW_ge_1000]
        have h1 : C2b * ((m : ℝ) * σ2 + L1 ^ 2) / ((W : ℝ) / (8 * (J : ℝ) ^ 3)) ^ 2 ≤
            C2b * (11000 * (W : ℝ)) / ((W : ℝ) / (8 * (J : ℝ) ^ 3)) ^ 2 := by gcongr
        have h2 : C2b * (11000 * (W : ℝ)) / ((W : ℝ) / (8 * (J : ℝ) ^ 3)) ^ 2 =
            704000 * C2b * (J : ℝ) ^ 6 / (W : ℝ) := by field_simp [hW_pos.ne']; ring
        have hJ6 : (J : ℝ) ^ 6 ≤ (Real.log (W : ℝ)) ^ 6 / k ^ 6 := by
          have := pow_le_pow_left₀ (by positivity) hJ_le_log 6; rwa [div_pow] at this
        have h3 : 704000 * C2b * (J : ℝ) ^ 6 / (W : ℝ) ≤ Real.exp (-4) := by
          calc 704000 * C2b * (J : ℝ) ^ 6 / (W : ℝ)
              ≤ 704000 * C2b * ((Real.log (W : ℝ)) ^ 6 / k ^ 6) / (W : ℝ) := by gcongr
            _ = (704000 * C2b / k ^ 6) * ((Real.log (W : ℝ)) ^ 6 / (W : ℝ)) := by ring
            _ ≤ (704000 * C2b / k ^ 6) * (k ^ 6 / (704000 * C2b * Real.exp 4)) :=
                mul_le_mul_of_nonneg_left hW_log6.le (by positivity)
            _ = Real.exp (-4) := by rw [Real.exp_neg]; field_simp [hk.ne', hC2b.ne', (Real.exp_pos 4).ne']
        exact (h1.trans_eq h2).trans h3
      have hJ4R : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ4
      have hWJ40 : (W : ℝ) / (10 * (J : ℝ)) ≤ (W : ℝ) / 40 :=
        div_le_div_of_nonneg_left hW_pos.le (by positivity) (by linarith only [hJ4R])
      calc Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
              (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m
          ≤ Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) * (Real.exp (-4)) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le m) (Real.exp_nonneg _)
        _ = Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-4)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hk, hk1, hWJ40, hm_ge, hsqrt_le_W, hW_pos])
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hc_bnd : ∀ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w),
          ‖c_tail p‖ ≤ (5 + 18 * (Real.log (p : ℝ) / ((J : ℝ) * w)) *
            (1 - Real.log (p : ℝ) / ((J : ℝ) * w)) * H (η * ((J : ℝ) * w))) / Real.sqrt (p : ℝ) := by
        intro p hp
        have hmem := mem_primeIoc.mp hp
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hmem.1.one_lt)
        have hle_h : Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith only [hj1_le_J, hw0, hmem.2.2]
        have hwb := gwWeight_bound hh0 hlogp_pos hle_h hη (by linarith only [hη4])
        have hwnn := gwWeight_nonneg hlogp_pos.le hle_h hη
        have hexp1 : Real.exp (-(η * Real.log (p : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hη, hlogp_pos])
        have hexp0 : 0 ≤ Real.exp (-(η * Real.log (p : ℝ))) := Real.exp_nonneg _
        dsimp only [c_tail]
        rw [norm_mul, norm_nat_cpow_neg_mul_I hmem.1.pos t, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        by_cases hle : Real.log (p : ℝ) ≤ h_star
        · simp only [hle, ↓reduceIte]
          have habs : |gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))| ≤
              gwWeight η h (Real.log (p : ℝ)) + Real.exp (-(η * Real.log (p : ℝ))) := by
            rw [abs_le]; constructor <;> linarith only [hwnn, hexp0]
          linarith only [habs, hwb, hexp1]
        · simp only [hle, ↓reduceIte, abs_of_nonneg hwnn]
          linarith only [hwb, hexp1]
      have hbv := block_var_j hη hη4 hw_ge hJ4 hj1 hjJ hH_le_J c_tail hc_bnd
      let u : ℝ := ((J - j : ℕ) : ℝ)
      have hu1 : 1 ≤ u := by dsimp only [u]; exact_mod_cast (show 1 ≤ J - j by omega)
      have hu_eq : u = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ.le
      have hJ_le_prod : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * u := by
        have hnat : J ≤ (j + 1) * (J - j) := by
          have : (j + 1) * (J - j) = J + j * (J - j - 1) := by
            zify [hjJ.le, show 1 ≤ J - j by omega]; ring
          omega
        dsimp only [u]; exact_mod_cast hnat
      have hm_le_2W : (m : ℝ) ≤ 2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        have h1 : (m : ℝ) ≤ ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) := Nat.floor_le (by positivity)
        have hD1 : D / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge_D
        have hrew : ((2 - ε0) * D / (((j + 1 : ℕ) : ℝ) * D0)) * (W : ℝ) =
            ((2 - ε0) * (D / D0)) * ((W : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
        rw [hrew] at h1
        have hcoef : (2 - ε0) * (D / D0) ≤ 2 := by nlinarith only [hε0_nn, hD1, hD_div_D0]
        have hrew2 : 2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ) = 2 * ((W : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
        nlinarith only [h1, hcoef, hrew2, div_nonneg hW_pos.le (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity)]
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hratio_le_poly : C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2 ≤
          (max 1 (45000000 * C2b)) * u ^ 7 / (W : ℝ) := by
        have hterm1 : (m : ℝ) * σ2 / cut ^ 2 ≤ 3200000 * u ^ 7 / (W : ℝ) := by
          have h1 : (m : ℝ) * σ2 / cut ^ 2 ≤
              (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
                ((W : ℝ) / (8 * (J : ℝ) * u ^ 2)) ^ 2 := by
            dsimp only [cut, u]; gcongr; exact hbv.1
          have h2 : (2 * (W : ℝ) / ((j + 1 : ℕ) : ℝ)) * (25000 * (u ^ 2 / (J : ℝ))) /
              ((W : ℝ) / (8 * (J : ℝ) * u ^ 2)) ^ 2 =
              3200000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := by
            field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity, show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
          have h3 : (J : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u := (div_le_iff₀ (by positivity)).mpr (by linarith only [hJ_le_prod])
          calc (m : ℝ) * σ2 / cut ^ 2
              ≤ 3200000 * ((J : ℝ) / ((j + 1 : ℕ) : ℝ)) * u ^ 6 / (W : ℝ) := h1.trans_eq h2
            _ ≤ 3200000 * u * u ^ 6 / (W : ℝ) := by gcongr
            _ = 3200000 * u ^ 7 / (W : ℝ) := by ring
        have hterm2 : L1 ^ 2 / cut ^ 2 ≤ 40960000 * u ^ 7 / (W : ℝ) := by
          have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ => by positivity
          have hL1_sq : L1 ^ 2 ≤ (400 * (u / (j : ℝ))) ^ 2 := pow_le_pow_left₀ hL1_nn hbv.2 2
          have h1 : L1 ^ 2 / cut ^ 2 ≤
              (400 * (u / (j : ℝ))) ^ 2 / ((W : ℝ) / (8 * (J : ℝ) * u ^ 2)) ^ 2 := by
            dsimp only [cut, u]; gcongr
          have h2 : (400 * (u / (j : ℝ))) ^ 2 / ((W : ℝ) / (8 * (J : ℝ) * u ^ 2)) ^ 2 =
              10240000 * ((J : ℝ) / (j : ℝ)) ^ 2 * u ^ 6 / (W : ℝ) ^ 2 := by
            field_simp [hW_pos.ne', show (j : ℝ) ≠ 0 by positivity, show (J : ℝ) ≠ 0 by positivity]; ring
          have hJj : (J : ℝ) / (j : ℝ) ≤ 2 * u := by
            rw [div_le_iff₀ (by positivity)]
            have hj1_2j : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by push_cast; linarith only [hj_ge1]
            nlinarith only [hJ_le_prod, hj1_2j, hu1]
          have huW : u ≤ (W : ℝ) := by linarith only [hu_eq, hJ_le_W, hj_ge1]
          calc L1 ^ 2 / cut ^ 2
              ≤ 10240000 * ((J : ℝ) / (j : ℝ)) ^ 2 * u ^ 6 / (W : ℝ) ^ 2 := h1.trans_eq h2
            _ ≤ 10240000 * (2 * u) ^ 2 * u ^ 6 / (W : ℝ) ^ 2 := by gcongr
            _ = 40960000 * (u / (W : ℝ)) * (u ^ 7 / (W : ℝ)) := by field_simp [hW_pos.ne']; ring
            _ ≤ 40960000 * 1 * (u ^ 7 / (W : ℝ)) := by
                have hdiv1 : u / (W : ℝ) ≤ 1 := (div_le_one hW_pos).mpr huW
                gcongr
            _ = 40960000 * u ^ 7 / (W : ℝ) := by ring
        have hrew : C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2 =
            C2b * ((m : ℝ) * σ2 / cut ^ 2 + L1 ^ 2 / cut ^ 2) := by ring
        rw [hrew]
        have hsum_le : C2b * ((m : ℝ) * σ2 / cut ^ 2 + L1 ^ 2 / cut ^ 2) ≤
            45000000 * C2b * u ^ 7 / (W : ℝ) := by
          have hadd : (m : ℝ) * σ2 / cut ^ 2 + L1 ^ 2 / cut ^ 2 ≤ 45000000 * u ^ 7 / (W : ℝ) := by
            have hpos : 0 ≤ u ^ 7 / (W : ℝ) := by positivity
            nlinarith only [hterm1, hterm2, hpos, show 3200000 * u ^ 7 / (W : ℝ) = 3200000 * (u ^ 7 / (W : ℝ)) by ring,
              show 40960000 * u ^ 7 / (W : ℝ) = 40960000 * (u ^ 7 / (W : ℝ)) by ring,
              show 45000000 * u ^ 7 / (W : ℝ) = 45000000 * (u ^ 7 / (W : ℝ)) by ring]
          have hmul := mul_le_mul_of_nonneg_left hadd hC2b.le
          linarith only [hmul, show C2b * (45000000 * u ^ 7 / (W : ℝ)) = 45000000 * C2b * u ^ 7 / (W : ℝ) by ring]
        have hmax : 45000000 * C2b ≤ max 1 (45000000 * C2b) := le_max_right _ _
        exact hsum_le.trans (by gcongr)
      have hpoly_le_exp : (max 1 (45000000 * C2b)) * u ^ 7 / (W : ℝ) ≤
          Real.exp (-(k * ((j + 1 : ℕ) : ℝ) + 15)) := by
        have hMpos : 0 < max 1 (45000000 * C2b) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hpos : 0 < (max 1 (45000000 * C2b)) * u ^ 7 / (W : ℝ) := by positivity
        rw [← Real.exp_log hpos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_div (by positivity) hW_pos.ne', Real.log_mul hMpos.ne' (by positivity), Real.log_pow]
        have hcast7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
        rw [hcast7]
        have helem := elem_k_sub_seven_log hk hu1
        have hC1_ge : Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15 ≤
            max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) := le_max_right _ _
        have hj_eq : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - u + 1 := by push_cast; linarith only [hu_eq]
        rw [hj_eq]
        linarith only [helem, hC1_ge, hSWA_W]
      have hratio_le_exp := hratio_le_poly.trans hpoly_le_exp
      calc Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
              (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m
          ≤ Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
              (Real.exp (-(k * ((j + 1 : ℕ) : ℝ) + 15))) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le_exp m) (Real.exp_nonneg _)
        _ = Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-(k * ((j + 1 : ℕ) : ℝ) + 15))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (-2 * Real.sqrt (W : ℝ)) := Real.exp_le_exp.mpr (hdefect_j hj1)
  calc Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut < ‖Sblk χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q)
      ≤ Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          (300 * C1b * η ^ (-(k ^ 2)) * (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)
    _ = 300 * C1b * η ^ (-(k ^ 2)) *
          (Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
            (C2b * ((m : ℝ) * σ2 + L1 ^ 2) / cut ^ 2) ^ m) := by ring
    _ ≤ 300 * C1b * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_bnd (by positivity)

/-- Unified tilted tail shell bound for `(j_*, W)` in Part 2 (both Subcases 2A and 2B):
bounds the `‖Eprod χ‖^2`-weighted probability that `Yval - Smain(h_star) ≥ W - W / (10 * J)`
multiplied by `exp(2 * k * (W + 1 + W / (10 * J)))`. -/
lemma tilted_tail_shell
    {Cgw k C1b C2b C1sq Q η t h_star ε0 : ℝ}
    (hCgw : 0 < Cgw) (hk : 0 < k) (hk1 : k ≤ 1) (hC1b : 0 < C1b) (hC2b : 0 < C2b) (hC1sq : 0 < C1sq)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hTB : ∀ {Q' η' z' zU' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ zU' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d : ℕ → ℂ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, zU' < (p : ℝ) → d p = 0) →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q' ^ 2 →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hTSQ : ∀ {Q' η' z' Xsq' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ Xsq' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d_sq : ℕ → ℂ) (Ssq : Finset ℕ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ Ssq, p.Prime ∧ p ∉ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime ∧ (p : ℝ) ≤ Xsq') →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (Xsq' ^ 2) ^ m ≤ Q' ^ 2 →
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let Qsq {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ Ssq, d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
      (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q' ≤
        300 * C1sq * η' ^ (-(k ^ 2)) * (m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m)
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ht : |t| ≤ 100 * Real.log Q)
    (hD100 : 100 ≤ Real.log Q)
    (hD_log2 : Real.log (2 + 100 * Real.log Q) * Real.log (4 * Real.log Q) / Real.log Q < 1 / 4)
    (hD_log1 : Real.log (2 + 100 * Real.log Q) / Real.log Q < 1 / 4)
    (Ilist : List (Finset ℕ)) (Mlist : List ℕ) (hlen_eq : Ilist.length = Mlist.length)
    (hI_sub : ∀ I ∈ Ilist, I ⊆ primeIoc 0 h_star)
    (hI_disj : Ilist.Pairwise Disjoint)
    (Xlist : List ℝ) (hX_len : Xlist.length = Ilist.length)
    (hX_ge1 : ∀ X ∈ Xlist, 1 ≤ X)
    (hI_bnd : ∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len ▸ hi))
    (hε0_nn : 0 ≤ ε0) (hε0_le : ε0 ≤ 1 / 100)
    (hE_len : ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod ≤ Real.exp (ε0 * Real.log Q))
    {W J : ℕ}
    (hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ))
    (hW_le_4D : (W : ℝ) ≤ 4 * Real.log Q)
    (hε_logW : ε0 * Real.log (W : ℝ) ≤ 1 / 100)
    (hW_log6 : (Real.log (W : ℝ)) ^ 6 / (W : ℝ) < k ^ 6 / (704000 * C2b * Real.exp 4))
    (hW_log2 : (Real.log (W : ℝ)) ^ 2 / (W : ℝ) < k ^ 2 / (10 * (350 + 2 * Cgw + 1)))
    (hW_log1 : Real.log (W : ℝ) / Real.sqrt (W : ℝ) < k / 4)
    (hW_c : (106 + 2 * Cgw + 1) ^ 2 ≤ (W : ℝ))
    (hh_star1 : 1 ≤ h_star)
    (hw_lt_hstar : (Real.log Q + Real.log (2 + 100 * Real.log Q)) / (W : ℝ) < h_star)
    (hhstar_le_h : h_star ≤ (J : ℝ) * ((Real.log Q + Real.log (2 + 100 * Real.log Q)) / (W : ℝ)))
    (hsq_small : 7744 * (J : ℝ) ^ 3 * Real.exp (-h_star) ≤ 1)
    (hJ4 : 4 ≤ J)
    (hJ_H : H (η * (Real.log Q + Real.log (2 + 100 * Real.log Q)) * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2)
    (hSWA_W : max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) ≤
      Real.log (W : ℝ) - k * (J : ℝ)) :
    let α : ℕ → ℂ := fun p => -((k : ℂ) * pCoef1 η t p)
    let β : ℕ → ℂ := fun p => -((k : ℂ) * pCoef2 η t p)
    let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
      ((Ilist.zip Mlist).map (fun IM =>
        ∑ r ∈ Finset.range (IM.2 + 1),
          (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
    Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (J : ℝ)))) *
      ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ then ‖Eprod χ‖ ^ 2 else 0) /
        primCard Q) ≤
      300 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
  intro α β Eprod
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set D := Real.log Q
  set D0 := D + Real.log (2 + 100 * D)
  have hD_pos : 0 < D := by linarith only [hD100]
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith only [hD100])
    dsimp [D0]; linarith only [this]
  have hD0_pos : 0 < D0 := by linarith only [hD_pos, hD0_ge_D]
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; dsimp [D0]; linarith only [this]
  have hD_div_D0 : (3 / 4 : ℝ) ≤ D / D0 := by
    rw [le_div_iff₀ hD0_pos]; linarith only [hD0_le, hD_pos]
  have h2me_pos : 0 < 2 - ε0 := by linarith only [hε0_le]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith only [hW_ge_1000]
  have hC1_ge1 : (1 : ℝ) ≤ max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) :=
    le_max_left _ _
  have hJ_le_log : (J : ℝ) ≤ Real.log (W : ℝ) / k := by
    rw [le_div_iff₀ hk]; linarith only [hC1_ge1, hSWA_W]
  have hJ_rt : (J : ℝ) < Real.sqrt (W : ℝ) / 4 := by
    have hlog1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hW_pos)).mp hW_log1
    have hmul := mul_le_mul_of_nonneg_left hJ_le_log hk.le
    rw [mul_div_cancel₀ _ hk.ne'] at hmul
    nlinarith only [hmul, hlog1, hk]
  have hJ_le_W : (J : ℝ) ≤ (W : ℝ) := by
    have hsq_le : Real.sqrt (W : ℝ) ≤ (W : ℝ) := by
      nlinarith only [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W : ℝ), hW_ge_1000]
    linarith only [hJ_rt, hsq_le, Real.sqrt_nonneg (W : ℝ)]
  let w : ℝ := D0 / (W : ℝ)
  have hw_ge : (1 / 4 : ℝ) ≤ w := by
    dsimp [w]; rw [le_div_iff₀ hW_pos]; linarith only [hW_le_4D, hD0_ge_D]
  have hw0 : 0 < w := by linarith only [hw_ge]
  let h : ℝ := (J : ℝ) * w
  have hh1 : 1 ≤ h := hh_star1.trans hhstar_le_h
  have hh0 : 0 < h := by linarith only [hh1]
  have hηh_eq : η * h = η * D0 * (J : ℝ) / (W : ℝ) := by dsimp [h, w]; ring
  have hH_le_Jm2 : H (η * h) ≤ (J : ℝ) - 2 := by rwa [hηh_eq]
  have hH_le_J : H (η * h) ≤ (J : ℝ) := by linarith only [hH_le_Jm2]
  -- Define prime blocks and disjoint square sum
  let c_tail : ℕ → ℂ := fun p =>
    (((if Real.log (p : ℝ) ≤ h_star then
        gwWeight η h (Real.log (p : ℝ)) - Real.exp (-(η * Real.log (p : ℝ)))
      else gwWeight η h (Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      ((p : ℂ) ^ (-(t : ℂ) * Complex.I))
  let Sblk : ℕ → ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ := fun j {q} χ =>
    ∑ p ∈ primeIoc ((j : ℝ) * w) (((j + 1 : ℕ) : ℝ) * w), c_tail p * χ (p : ZMod q)
  let d_sq : ℕ → ℂ := fun p =>
    ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
      ((p : ℂ) ^ (-(2 * (t : ℂ)) * Complex.I))
  let Qsq : ∀ {q : ℕ}, DirichletCharacter ℂ q → ℂ := fun {q} χ =>
    ∑ p ∈ primeIoc h_star (h / 2), d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
  let cut : ℕ → ℝ := fun j => (W : ℝ) / (8 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)
  let cut_sq : ℝ := (W : ℝ) / (4 * (J : ℝ))
  -- Event cover
  have hcover : ∀ q (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prims q),
      haveI : NeZero q := ⟨by have := (Finset.mem_Ioc.mp hq).1; omega⟩
      (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ →
      (∃ j ∈ Finset.range J, cut j < ‖Sblk j χ‖) ∨ cut_sq < ‖Qsq χ‖ := by
    intro q hq χ hχ hY
    have hgw' := gw_main_and_sq hCgw hgw hQ1 hη hη4 hh_star1 hhstar_le_h ht hq χ hχ
    dsimp only at hgw'
    have hDt_part : D0 * H (η * h) / h ≤ (W : ℝ) - 2 * (W : ℝ) / (J : ℝ) := by
      have hrew : D0 * H (η * h) / h = (W : ℝ) * H (η * h) / (J : ℝ) := by
        dsimp [h, w]; field_simp [hW_pos.ne', show (J : ℝ) ≠ 0 by positivity, hD0_pos.ne']
      rw [hrew, show (W : ℝ) - 2 * (W : ℝ) / (J : ℝ) = (W : ℝ) * ((J : ℝ) - 2) / (J : ℝ) by
        field_simp [show (J : ℝ) ≠ 0 by positivity]]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le_Jm2 hW_pos.le) (by positivity)
    have herr_small : (106 + 2 * Cgw) + (350 + 2 * Cgw) * H (η * h) < (W : ℝ) / (2 * (J : ℝ)) := by
      have h1 : (350 + 2 * Cgw) * H (η * h) ≤ (350 + 2 * Cgw) * (J : ℝ) :=
        mul_le_mul_of_nonneg_left hH_le_J (by positivity)
      have hKpos : (0 : ℝ) < 10 * (350 + 2 * Cgw + 1) := by positivity
      have hJsq : (J : ℝ) ^ 2 < (W : ℝ) / (10 * (350 + 2 * Cgw + 1)) := by
        have hJ2 : (J : ℝ) ^ 2 ≤ (Real.log (W : ℝ)) ^ 2 / k ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hJ_le_log 2; rwa [div_pow] at this
        have hlt : (Real.log (W : ℝ)) ^ 2 / k ^ 2 < (W : ℝ) / (10 * (350 + 2 * Cgw + 1)) := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hk) hKpos]
          have hcross := (div_lt_div_iff₀ hW_pos hKpos).mp hW_log2
          linarith only [hcross]
        exact hJ2.trans_lt hlt
      have htermH : (350 + 2 * Cgw) * (J : ℝ) < (W : ℝ) / (10 * (J : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (J : ℝ))]
        have hmul := (lt_div_iff₀ hKpos).mp hJsq
        nlinarith only [hmul, sq_nonneg (J : ℝ)]
      have hconst_le : 106 + 2 * Cgw < Real.sqrt (W : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hW_c
        rw [Real.sqrt_sq (by positivity)] at h1; linarith only [h1]
      have hsqrt_lt : Real.sqrt (W : ℝ) < (W : ℝ) / (4 * (J : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (J : ℝ))]
        have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
        nlinarith only [hJ_rt, hsqW, Real.sqrt_pos.mpr hW_pos]
      have hWJ_pos : 0 < (W : ℝ) / (J : ℝ) := by positivity
      have hdiv2 : (W : ℝ) / (2 * (J : ℝ)) = (1 / 2) * ((W : ℝ) / (J : ℝ)) := by ring
      have hdiv4 : (W : ℝ) / (4 * (J : ℝ)) = (1 / 4) * ((W : ℝ) / (J : ℝ)) := by ring
      have hdiv10 : (W : ℝ) / (10 * (J : ℝ)) = (1 / 10) * ((W : ℝ) / (J : ℝ)) := by ring
      linarith only [h1, htermH, hconst_le, hsqrt_lt, hWJ_pos, hdiv2, hdiv4, hdiv10]
    by_contra hnot; push Not at hnot
    obtain ⟨hall, hq_le⟩ := hnot
    have hsum_cut : ∑ j ∈ Finset.range J, cut j ≤ (W : ℝ) / (4 * (J : ℝ)) := by
      have hbij : ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 =
          ∑ u ∈ Finset.Icc 1 J, (1 : ℝ) / (u : ℝ) ^ 2 := by
        apply Finset.sum_bij (fun j _ => J - j)
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
        · intro u hu; rw [Finset.mem_Icc] at hu; exact ⟨J - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hrew : ∑ j ∈ Finset.range J, cut j =
          ((W : ℝ) / (8 * (J : ℝ))) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((J - j : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [cut]; ring
      rw [hrew, hbij]
      have h2 := sum_inv_sq_Icc J
      have hnn : 0 ≤ (W : ℝ) / (8 * (J : ℝ)) := by positivity
      nlinarith only [h2, hnn, show (W : ℝ) / (8 * (J : ℝ)) * 2 = (W : ℝ) / (4 * (J : ℝ)) by ring]
    have hprime_le : (-(∑ p ∈ primeIoc 0 h, c_tail p * χ (p : ZMod q))).re ≤ (W : ℝ) / (4 * (J : ℝ)) := by
      rw [sum_primeIoc_split hw0 J]
      apply (Complex.re_le_norm _).trans
      rw [norm_neg]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hall j hj).trans hsum_cut)
    have hsq_le : (-Qsq χ).re ≤ (W : ℝ) / (4 * (J : ℝ)) := by
      apply (Complex.re_le_norm _).trans; rw [norm_neg]; exact hq_le
    have hWJ_pos : 0 < (W : ℝ) / (J : ℝ) := by positivity
    have hdiv2 : (W : ℝ) / (2 * (J : ℝ)) = (1 / 2) * ((W : ℝ) / (J : ℝ)) := by ring
    have hdiv4 : (W : ℝ) / (4 * (J : ℝ)) = (1 / 4) * ((W : ℝ) / (J : ℝ)) := by ring
    have hdiv10 : (W : ℝ) / (10 * (J : ℝ)) = (1 / 10) * ((W : ℝ) / (J : ℝ)) := by ring
    have h2WJ : 2 * (W : ℝ) / (J : ℝ) = 2 * ((W : ℝ) / (J : ℝ)) := by ring
    dsimp only [D0, D] at hDt_part
    linarith only [hY, hgw', hDt_part, herr_small, hprime_le, hsq_le, hWJ_pos, hdiv2, hdiv4, hdiv10, h2WJ]
  -- Union bound
  have hunion :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ then ‖Eprod χ‖ ^ 2 else 0) ≤
      (∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0) +
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro χ hχ
    by_cases hY : (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ
    · simp only [hY, ↓reduceIte]
      rcases hcover q hq χ hχ hY with ⟨j0, hj0, hgt⟩ | hgt
      · have h1 : ‖Eprod χ‖ ^ 2 ≤ ∑ j ∈ Finset.range J, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0 := by
          calc ‖Eprod χ‖ ^ 2 = if cut j0 < ‖Sblk j0 χ‖ then ‖Eprod χ‖ ^ 2 else 0 := by simp [hgt]
            _ ≤ _ := Finset.single_le_sum (f := fun j => if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0)
                (fun _ _ => by split_ifs <;> positivity) hj0
        have h2 : (0 : ℝ) ≤ if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0 := by split_ifs <;> positivity
        linarith only [h1, h2]
      · have h1 : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have h2 : (if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) = ‖Eprod χ‖ ^ 2 := by simp [hgt]
        linarith only [h1, h2]
    · simp only [hY, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0 := by split_ifs <;> positivity
      linarith only [h1, h2]
  -- Shared α, β norm bounds
  have hα_bnd : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
    intro p hp; dsimp only [α]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm hp]
  have hβ_bnd : ∀ p : ℕ, p.Prime → ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 / 2 := by
    intro p hp; dsimp only [β]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm hp]
    exact le_of_eq (by ring)
  have hprimeIoc_eq : ∀ u : ℝ, 0 ≤ u → primeIoc 0 u = (Finset.Icc 2 ⌊Real.exp u⌋₊).filter Nat.Prime := by
    intro u _
    ext p; simp only [primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  have hsqrt_le_W : Real.sqrt (W : ℝ) ≤ (W : ℝ) / 30 := by
    have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
    have hrt30 : (30 : ℝ) ≤ Real.sqrt (W : ℝ) := by
      have := Real.sqrt_le_sqrt (show (30 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
      rwa [Real.sqrt_sq (by norm_num)] at this
    nlinarith only [hsqW, hrt30]
  -- Helper for defect in exponent (reused for 1 ≤ j < J and Qsq)
  have hdefect_total : ∀ s : ℝ, 1 ≤ s → s ≤ (J : ℝ) →
      let m := ⌊((2 - ε0) * D / (s * D0)) * (W : ℝ)⌋₊
      2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ))) + (m : ℝ) * (-(k * s + 15)) ≤ -2 * Real.sqrt (W : ℝ) := by
    intro s hs1 hsJ m
    have hs0 : 0 < s := by linarith only [hs1]
    have hm_gt : ((2 - ε0) * D / (s * D0)) * (W : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hm_mul : (((2 - ε0) * D / (s * D0)) * (W : ℝ) - 1) * (k * s + 15) ≤ (m : ℝ) * (k * s + 15) :=
      mul_le_mul_of_nonneg_right hm_gt.le (by positivity)
    have hexpand : (((2 - ε0) * D / (s * D0)) * (W : ℝ) - 1) * (k * s + 15) =
        (2 - ε0) * k * (W : ℝ) * (D / D0) + 15 * (2 - ε0) * (D / D0) * ((W : ℝ) / s) - k * s - 15 := by
      field_simp [hs0.ne', hD0_pos.ne']; ring
    rw [hexpand] at hm_mul
    have hD1 : D / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge_D
    have hdef_D : 2 * k * (W : ℝ) * (1 - D / D0) ≤ (W : ℝ) / (2 * (J : ℝ)) := by
      have h1sub : 1 - D / D0 ≤ Real.log (2 + 100 * D) / D := by
        have h1 : 1 - D / D0 = (D0 - D) / D0 := by field_simp [hD0_pos.ne']
        have h2 : D0 - D = Real.log (2 + 100 * D) := by dsimp [D0]; ring
        rw [h1, h2]
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hD100])) hD_pos hD0_ge_D
      have hkJ_le : k * (J : ℝ) ≤ Real.log (4 * D) :=
        (show k * (J : ℝ) ≤ Real.log (W : ℝ) by linarith only [hC1_ge1, hSWA_W]).trans
          (Real.log_le_log hW_pos hW_le_4D)
      have hprod : 2 * (k * (J : ℝ)) * (Real.log (2 + 100 * D) / D) ≤ 1 / 2 := by
        have hlog_nn : 0 ≤ Real.log (2 + 100 * D) / D :=
          div_nonneg (Real.log_nonneg (by linarith only [hD100])) hD_pos.le
        have hmul := mul_le_mul_of_nonneg_right hkJ_le hlog_nn
        have hrew : Real.log (4 * D) * (Real.log (2 + 100 * D) / D) =
            Real.log (2 + 100 * D) * Real.log (4 * D) / D := by ring
        rw [hrew] at hmul; linarith only [hmul, hD_log2]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (J : ℝ))]
      have h1 := mul_le_mul_of_nonneg_left h1sub (show 0 ≤ 2 * k * (W : ℝ) by positivity)
      have h1b := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (J : ℝ) by positivity)
      have h2 : 2 * k * (W : ℝ) * (Real.log (2 + 100 * D) / D) * (2 * (J : ℝ)) =
          2 * (2 * (k * (J : ℝ)) * (Real.log (2 + 100 * D) / D)) * (W : ℝ) := by ring
      nlinarith only [h1b, h2, hprod, hW_pos]
    have hdef_eps : ε0 * k * (W : ℝ) * (D / D0) ≤ (1 / 100 : ℝ) * ((W : ℝ) / (J : ℝ)) := by
      have hkJ_le : k * (J : ℝ) ≤ Real.log (W : ℝ) := by linarith only [hC1_ge1, hSWA_W]
      have h1 : ε0 * (k * (J : ℝ)) ≤ 1 / 100 :=
        (mul_le_mul_of_nonneg_left hkJ_le hε0_nn).trans hε_logW
      have h2 : ε0 * k * (W : ℝ) ≤ (1 / 100 : ℝ) * ((W : ℝ) / (J : ℝ)) := by
        rw [show (1 / 100 : ℝ) * ((W : ℝ) / (J : ℝ)) = (1 / 100 : ℝ) * (W : ℝ) / (J : ℝ) by ring,
          le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right h1 hW_pos.le
        linarith only [this, show ε0 * k * (W : ℝ) * (J : ℝ) = ε0 * (k * (J : ℝ)) * (W : ℝ) by ring]
      nlinarith only [h2, hD1, show 0 ≤ ε0 * k * (W : ℝ) by positivity]
    have hgain : 22 * ((W : ℝ) / (J : ℝ)) ≤ 15 * (2 - ε0) * (D / D0) * ((W : ℝ) / s) := by
      have hdiv : (W : ℝ) / (J : ℝ) ≤ (W : ℝ) / s := div_le_div_of_nonneg_left hW_pos.le hs0 hsJ
      have hcoef : (22 : ℝ) ≤ 15 * (2 - ε0) * (D / D0) := by nlinarith only [hε0_le, hD_div_D0]
      nlinarith only [hdiv, hcoef, div_nonneg hW_pos.le (show 0 ≤ (J : ℝ) by positivity)]
    have hWJ_ge : 4 * Real.sqrt (W : ℝ) ≤ (W : ℝ) / (J : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
      nlinarith only [hJ_rt, hsqW, Real.sqrt_pos.mpr hW_pos]
    have hdiv2 : (W : ℝ) / (2 * (J : ℝ)) = (1 / 2) * ((W : ℝ) / (J : ℝ)) := by ring
    have hdiv10 : (W : ℝ) / (10 * (J : ℝ)) = (1 / 10) * ((W : ℝ) / (J : ℝ)) := by ring
    have hks_le : k * s ≤ Real.sqrt (W : ℝ) / 4 := by nlinarith only [hk1, hsJ, hJ_rt, hk]
    have h15_le : (15 : ℝ) ≤ Real.sqrt (W : ℝ) := by
      have := Real.sqrt_le_sqrt (show (15 : ℝ) ^ 2 ≤ (W : ℝ) by linarith only [hW_ge_1000])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hshift : 2 * k * ((W : ℝ) / (10 * (J : ℝ))) ≤ (1 / 5 : ℝ) * ((W : ℝ) / (J : ℝ)) := by
      rw [hdiv10]; nlinarith only [hk1, div_nonneg hW_pos.le (show 0 ≤ (J : ℝ) by positivity)]
    nlinarith only [hm_mul, hdef_D, hdef_eps, hgain, hWJ_ge, hdiv2, hks_le, h15_le, hshift]
  -- Bound each prime block j < J using tilted_tail_blk_bound
  have hblk_tail : ∀ j ∈ Finset.range J,
      Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1b * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp hj
    have hj1_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    exact tilted_tail_blk_bound hk hk1 hC1b hC2b hTB hQ1 hη hη4 hD100 hD_log1
      Ilist Mlist hlen_eq hI_sub hI_disj Xlist hX_len hX_ge1 hI_bnd
      hε0_nn hε0_le hE_len hW_ge_1000 hW_le_4D hW_log6 hW_log1
      hh_star1 hw_lt_hstar hhstar_le_h hJ4 hjJ hJ_H hSWA_W
      (fun hj1 => hdefect_total ((j + 1 : ℕ) : ℝ) (by exact_mod_cast (show 1 ≤ j + 1 by omega)) hj1_le_J)
  -- Bound the disjoint prime-square tail Qsq using tilted_tail_sq_bound
  have hsq_tail :
      Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
      300 * C1sq * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
    exact tilted_tail_sq_bound hk hk1 hC2b hC1sq hTSQ hQ1 hη hη4 hD100 hD_log1
      Ilist Mlist hlen_eq hI_sub hI_disj Xlist hX_len hX_ge1 hI_bnd
      hε0_nn hε0_le hE_len hW_ge_1000 hh_star1 hhstar_le_h hsq_small hJ4 hJ_H hSWA_W
      (hdefect_total (J : ℝ) hJ1 le_rfl)
  -- Assemble J + 1 pieces
  have hexp_split : Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (J : ℝ)))) =
      Real.exp (2 * k) * Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, mul_assoc]
  have hmain_inner :
      Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ then ‖Eprod χ‖ ^ 2 else 0) /
          primCard Q) ≤
      300 * max C1b C1sq * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    have hstep1 :
        Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q,
              if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain h_star η t χ then ‖Eprod χ‖ ^ 2 else 0) /
            primCard Q) ≤
        (∑ j ∈ Finset.range J, Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q)) +
        Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_add, ← add_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hunion hpc_pos.le) (Real.exp_nonneg _)
    have hsum_blk :
        (∑ j ∈ Finset.range J, Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut j < ‖Sblk j χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q)) ≤
        300 * max C1b C1sq * η ^ (-(k ^ 2)) * (J : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
      calc _ ≤ ∑ _j ∈ Finset.range J, 300 * C1b * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
              Finset.sum_le_sum hblk_tail
        _ = 300 * C1b * η ^ (-(k ^ 2)) * (J : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by simp; ring
        _ ≤ 300 * max C1b C1sq * η ^ (-(k ^ 2)) * (J : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
            have hle := le_max_left C1b C1sq; gcongr
    have hsq_max :
        Real.exp (2 * k * ((W : ℝ) + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, if cut_sq < ‖Qsq χ‖ then ‖Eprod χ‖ ^ 2 else 0) / primCard Q) ≤
        300 * max C1b C1sq * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
      hsq_tail.trans (by have hle := le_max_right C1b C1sq; gcongr)
    calc _ ≤ 300 * max C1b C1sq * η ^ (-(k ^ 2)) * (J : ℝ) * Real.exp (-2 * Real.sqrt (W : ℝ)) +
            300 * max C1b C1sq * η ^ (-(k ^ 2)) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
          hstep1.trans (add_le_add hsum_blk hsq_max)
      _ = 300 * max C1b C1sq * η ^ (-(k ^ 2)) * ((J : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by ring
      _ ≤ 300 * max C1b C1sq * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by gcongr
  calc Real.exp (2 * k) * _
      ≤ Real.exp (2 * k) * (300 * max C1b C1sq * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) :=
        mul_le_mul_of_nonneg_left hmain_inner (Real.exp_nonneg _)
    _ = 300 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by ring

/-! ## Section 6: Halving-tree assembly and main theorem -/

private lemma exp_11_10_le_five : Real.exp (11 / 10 : ℝ) ≤ 5 := by
  have h1 : (9 / 20 : ℝ) ≤ Real.exp (-(11 / 20 : ℝ)) := by
    have := Real.add_one_le_exp (-(11 / 20 : ℝ)); linarith only [this]
  have h2 : Real.exp (11 / 20 : ℝ) ≤ 20 / 9 := by
    rw [show (11 / 20 : ℝ) = -(-(11 / 20 : ℝ)) by ring, Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 20) h1
    norm_num at this; exact this
  have h3 : Real.exp (11 / 10 : ℝ) = (Real.exp (11 / 20 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [h3]
  have h4 := pow_le_pow_left₀ (Real.exp_nonneg _) h2 2
  norm_num at h4; linarith only [h4]

private lemma factorial_add_ge (M s : ℕ) : (M.factorial : ℝ) * (M : ℝ) ^ s ≤ ((M + s).factorial : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show M + (s + 1) = (M + s) + 1 by omega, Nat.factorial_succ, pow_succ]
    push_cast
    have hge : (M : ℝ) ≤ ((M + s : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hnn : 0 ≤ (M.factorial : ℝ) * (M : ℝ) ^ s := by positivity
    calc (M.factorial : ℝ) * ((M : ℝ) ^ s * (M : ℝ))
        = ((M.factorial : ℝ) * (M : ℝ) ^ s) * (M : ℝ) := by ring
      _ ≤ ((M + s).factorial : ℝ) * (((M + s : ℕ) : ℝ) + 1) :=
          mul_le_mul ih hge (by positivity) (by positivity)
      _ = ((M : ℝ) + (s : ℝ) + 1) * ((M + s).factorial : ℝ) := by push_cast; ring

lemma taylor_exp_lower {z : ℂ} {M : ℕ} (hM : 2 ≤ M) (hz : ‖z‖ ≤ (M : ℝ) / 10) :
    (1 - (1 / 2 : ℝ) ^ M) * Real.exp z.re ≤
      ‖∑ r ∈ Finset.range (M + 1), z ^ r / (r.factorial : ℂ)‖ := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsum : HasSum (fun r : ℕ => z ^ r / (r.factorial : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  have htail_sum : HasSum (fun s : ℕ => z ^ (s + (M + 1)) / (((s + (M + 1)).factorial : ℕ) : ℂ))
      (Complex.exp z - ∑ r ∈ Finset.range (M + 1), z ^ r / (r.factorial : ℂ)) :=
    (hasSum_nat_add_iff' (M + 1)).mpr hsum
  have hinv_fact : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ (M : ℝ) by positivity) (M + 1)
    have h2 : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ ∑ i ∈ Finset.range (M + 1), (M : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (M : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
    exact h2.trans h1
  have hterm_le : ∀ s : ℕ,
      ‖z ^ (s + (M + 1)) / (((s + (M + 1)).factorial : ℕ) : ℂ)‖ ≤
        (Real.exp 1 / 10) ^ M * (1 / 10 : ℝ) ^ (s + 1) := by
    intro s
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac := factorial_add_ge M (s + 1)
    have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) * (M : ℝ) ^ (s + 1) := by positivity
    rw [show s + (M + 1) = M + (s + 1) by omega]
    calc ‖z‖ ^ (M + (s + 1)) / (((M + (s + 1)).factorial : ℕ) : ℝ)
        ≤ ‖z‖ ^ (M + (s + 1)) / ((M.factorial : ℝ) * (M : ℝ) ^ (s + 1)) :=
          div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
      _ = (‖z‖ ^ M / (M.factorial : ℝ)) * (‖z‖ / (M : ℝ)) ^ (s + 1) := by
          rw [pow_add, div_pow]; field_simp [hM0.ne']
      _ ≤ (Real.exp (M : ℝ) * (1 / 10 : ℝ) ^ M) * (1 / 10 : ℝ) ^ (s + 1) := by
          have hzM : ‖z‖ / (M : ℝ) ≤ 1 / 10 := (div_le_iff₀ hM0).mpr (by linarith only [hz])
          have hpow1 : ‖z‖ ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) * (1 / 10 : ℝ) ^ M := by
            have h1 : ‖z‖ ^ M ≤ ((M : ℝ) / 10) ^ M := pow_le_pow_left₀ (norm_nonneg _) hz M
            have h2 : ((M : ℝ) / 10) ^ M / (M.factorial : ℝ) = ((M : ℝ) ^ M / (M.factorial : ℝ)) * (1 / 10 : ℝ) ^ M := by
              rw [div_pow, one_div, inv_pow]; ring
            calc ‖z‖ ^ M / (M.factorial : ℝ)
                ≤ ((M : ℝ) / 10) ^ M / (M.factorial : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
              _ = ((M : ℝ) ^ M / (M.factorial : ℝ)) * (1 / 10 : ℝ) ^ M := h2
              _ ≤ Real.exp (M : ℝ) * (1 / 10 : ℝ) ^ M := mul_le_mul_of_nonneg_right hinv_fact (by positivity)
          exact mul_le_mul hpow1 (pow_le_pow_left₀ (by positivity) hzM (s + 1)) (by positivity) (by positivity)
      _ = (Real.exp 1 / 10) ^ M * (1 / 10 : ℝ) ^ (s + 1) := by
          rw [div_pow, div_pow, div_pow, one_pow, ← Real.exp_nat_mul, mul_one]; ring
  have hgeom_sum : HasSum (fun s : ℕ => (Real.exp 1 / 10) ^ M * (1 / 10 : ℝ) ^ (s + 1))
      ((Real.exp 1 / 10) ^ M * (1 / 9 : ℝ)) := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
    have h2 := h1.mul_left ((Real.exp 1 / 10) ^ M * (1 / 10 : ℝ))
    have hval : (Real.exp 1 / 10) ^ M * (1 / 10 : ℝ) * (1 - 1 / 10 : ℝ)⁻¹ = (Real.exp 1 / 10) ^ M * (1 / 9 : ℝ) := by ring
    rw [hval] at h2
    exact h2.congr_fun fun s => by rw [pow_succ']; ring
  have hnorm_tail : ‖Complex.exp z - ∑ r ∈ Finset.range (M + 1), z ^ r / (r.factorial : ℂ)‖ ≤
      (Real.exp 1 / 10) ^ M := by
    have h1 : ‖Complex.exp z - ∑ r ∈ Finset.range (M + 1), z ^ r / (r.factorial : ℂ)‖ ≤
        ∑' s : ℕ, ‖z ^ (s + (M + 1)) / (((s + (M + 1)).factorial : ℕ) : ℂ)‖ := by
      rw [← htail_sum.tsum_eq]
      exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum.summable)
    have h2 : ∑' s : ℕ, ‖z ^ (s + (M + 1)) / (((s + (M + 1)).factorial : ℕ) : ℂ)‖ ≤
        (Real.exp 1 / 10) ^ M * (1 / 9 : ℝ) := by
      rw [← hgeom_sum.tsum_eq]
      exact Summable.tsum_le_tsum hterm_le
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum.summable) hgeom_sum.summable
    have hnn : 0 ≤ (Real.exp 1 / 10) ^ M := by positivity
    linarith only [h1, h2, hnn]
  have hre_lb : Real.exp (-(M : ℝ) / 10) ≤ Real.exp z.re := by
    apply Real.exp_le_exp.mpr
    have := Complex.abs_re_le_norm z
    linarith only [abs_le.mp (this.trans hz)]
  have hratio : (Real.exp 1 / 10) ^ M ≤ (1 / 2 : ℝ) ^ M * Real.exp z.re := by
    have h1 : (Real.exp 1 / 10) ^ M * Real.exp ((M : ℝ) / 10) ≤ (1 / 2 : ℝ) ^ M := by
      have hrew : (Real.exp 1 / 10) ^ M * Real.exp ((M : ℝ) / 10) = (Real.exp (11 / 10 : ℝ) / 10) ^ M := by
        rw [div_pow, div_pow, mul_comm, ← mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 2; ring
      rw [hrew]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [exp_11_10_le_five]) M
    calc (Real.exp 1 / 10) ^ M
        = ((Real.exp 1 / 10) ^ M * Real.exp ((M : ℝ) / 10)) * Real.exp (-(M : ℝ) / 10) := by
          rw [mul_assoc, ← Real.exp_add, show (M : ℝ) / 10 + -(M : ℝ) / 10 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (1 / 2 : ℝ) ^ M * Real.exp z.re :=
          mul_le_mul h1 hre_lb (Real.exp_nonneg _) (by positivity)
  have hrev := norm_sub_norm_le (Complex.exp z) (∑ r ∈ Finset.range (M + 1), z ^ r / (r.factorial : ℂ))
  rw [Complex.norm_exp] at hrev
  linarith only [hrev, hnorm_tail, hratio]

lemma nat_poly_le_two_pow_3 (j : ℕ) : (j + 3) * (j + 1) ^ 3 ≤ 60 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases hj : j < 11
    · interval_cases j <;> norm_num
    · push Not at hj
      have hstep : (j + 1 + 3) * (j + 1 + 1) ^ 3 ≤ 2 * ((j + 3) * (j + 1) ^ 3) := by
        zify
        have hjz : (11 : ℤ) ≤ j := by exact_mod_cast hj
        nlinarith [sq_nonneg ((j : ℤ) - 11), mul_nonneg (sub_nonneg.mpr hjz) (sq_nonneg ((j : ℤ) - 11)),
          sq_nonneg (((j : ℤ) - 11) ^ 2)]
      calc (j + 1 + 3) * (j + 1 + 1) ^ 3
          ≤ 2 * ((j + 3) * (j + 1) ^ 3) := hstep
        _ ≤ 2 * (60 * 2 ^ j) := Nat.mul_le_mul_left 2 ih
        _ = 60 * 2 ^ (j + 1) := by rw [pow_succ']; ring

lemma nat_pow6_le_two_pow (r : ℕ) (hr : 1 ≤ r) : r ^ 6 ≤ 3000 * 2 ^ (r - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  induction s with
  | zero => norm_num
  | succ s ih =>
    by_cases hs : s < 12
    · interval_cases s <;> norm_num
    · push Not at hs
      have hstep : (s + 2) ^ 6 ≤ 2 * (s + 1) ^ 6 := by
        have hlin : 10 * (s + 2) ≤ 11 * (s + 1) := by omega
        have h6 := Nat.pow_le_pow_left hlin 6
        have h11 : 11 ^ 6 ≤ 2 * 10 ^ 6 := by norm_num
        rw [mul_pow, mul_pow] at h6
        have hmul : 10 ^ 6 * (s + 2) ^ 6 ≤ 10 ^ 6 * (2 * (s + 1) ^ 6) := by
          calc 10 ^ 6 * (s + 2) ^ 6 ≤ 11 ^ 6 * (s + 1) ^ 6 := h6
            _ ≤ (2 * 10 ^ 6) * (s + 1) ^ 6 := Nat.mul_le_mul_right _ h11
            _ = 10 ^ 6 * (2 * (s + 1) ^ 6) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
      calc (s + 1 + 1) ^ 6 = (s + 2) ^ 6 := by ring
        _ ≤ 2 * (s + 1) ^ 6 := hstep
        _ ≤ 2 * (3000 * 2 ^ s) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 3000 * 2 ^ (s + 1) := by rw [pow_succ']; ring

lemma sum_inv_cube_tail (r I : ℕ) :
    ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  by_cases hrI : I ≤ r
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hrI
    have h1 : ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤
        (1 / ((r + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hjr : r ≤ j := (Finset.mem_Ico.mp hj).1
      have hrj : ((r + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show r + 1 ≤ j + 1 by omega)
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [pow_succ, ← div_div, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrj
    have hsplit : Finset.Ico r I = insert r (Finset.Ico (r + 1) I) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum2 : ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 / ((r + 1 : ℕ) : ℝ) := by
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail : ∑ j ∈ Finset.Ico (r + 1) I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((r + 1 : ℕ) : ℝ) := by
        by_cases h2 : r + 1 ≤ I
        · calc ∑ j ∈ Finset.Ico (r + 1) I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.Ico (r + 1) I, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
                apply Finset.sum_le_sum; intro j hj
                have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
                have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
                have hdiff : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
                  field_simp [show (j : ℝ) ≠ 0 by positivity, show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
                  push_cast; ring
                rw [hdiff]
                exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith only [hjR])
            _ = 1 / ((r + 1 : ℕ) : ℝ) - 1 / (I : ℝ) := by
                have h := Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / (n : ℝ))) h2
                have heq : ∑ j ∈ Finset.Ico (r + 1) I, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
                    ∑ j ∈ Finset.Ico (r + 1) I, (-(1 / ((j + 1 : ℕ) : ℝ)) - -(1 / (j : ℝ))) := by
                  apply Finset.sum_congr rfl; intro j _; ring
                rw [heq, h]; ring
            _ ≤ 1 / ((r + 1 : ℕ) : ℝ) := by
                have h0 : (0 : ℝ) ≤ 1 / (I : ℝ) := by positivity
                linarith only [h0]
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      have hfirst : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((r + 1 : ℕ) : ℝ) := by
        have h1r : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [h1r])
      linarith only [htail, hfirst, show 2 / ((r + 1 : ℕ) : ℝ) = 1 / ((r + 1 : ℕ) : ℝ) + 1 / ((r + 1 : ℕ) : ℝ) by ring]
    calc ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3
        ≤ (1 / ((r + 1 : ℕ) : ℝ)) * (2 / ((r + 1 : ℕ) : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by ring

lemma exp_neg_two_sqrt_sq_le (W : ℕ) (hW : 1 ≤ W) :
    (W : ℝ) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) ≤ 315 / (W : ℝ) ^ 2 := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * Real.sqrt (W : ℝ) by positivity) 9
  have hterm8 : (2 * Real.sqrt (W : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) ≤
      ∑ i ∈ Finset.range 9, (2 * Real.sqrt (W : ℝ)) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (2 * Real.sqrt (W : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hexp_ge : 256 * (W : ℝ) ^ 4 / 40320 ≤ Real.exp (2 * Real.sqrt (W : ℝ)) := by
    have h8 : (2 * Real.sqrt (W : ℝ)) ^ 8 = 256 * (W : ℝ) ^ 4 := by
      have hsq : Real.sqrt (W : ℝ) ^ 2 = (W : ℝ) := Real.sq_sqrt hW0.le
      calc (2 * Real.sqrt (W : ℝ)) ^ 8 = 256 * (Real.sqrt (W : ℝ) ^ 2) ^ 4 := by ring
        _ = 256 * (W : ℝ) ^ 4 := by rw [hsq]
    have hfac8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8, hfac8] at hterm8
    exact hterm8.trans hsum
  have hinv : Real.exp (-2 * Real.sqrt (W : ℝ)) ≤ 40320 / (256 * (W : ℝ) ^ 4) := by
    rw [show -2 * Real.sqrt (W : ℝ) = -(2 * Real.sqrt (W : ℝ)) by ring, Real.exp_neg]
    have h := inv_anti₀ (by positivity : (0 : ℝ) < 256 * (W : ℝ) ^ 4 / 40320) hexp_ge
    rwa [inv_div] at h
  calc (W : ℝ) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))
      ≤ (W : ℝ) * (2 * (W : ℝ)) * (40320 / (256 * (W : ℝ) ^ 4)) :=
        mul_le_mul (by nlinarith only [hW1]) hinv (Real.exp_nonneg _) (by positivity)
    _ = 315 / (W : ℝ) ^ 2 := by field_simp [hW0.ne']; ring

/-! ### Halving-tree block structures and lower/length bounds -/

noncomputable def hScale (D A : ℝ) (j : ℕ) : ℝ := D / (A * (2 : ℝ) ^ j)

noncomputable def Mdeg (k A : ℝ) (j : ℕ) : ℕ :=
  ⌊(k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3)⌋₊

noncomputable def Vthr (k A : ℝ) (j : ℕ) : ℝ := (Mdeg k A j : ℝ) / 10

noncomputable def Pblk (k η t : ℝ) (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ S, (-((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q) + -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))

noncomputable def IlistOf (D A : ℝ) (I r : ℕ) : List (Finset ℕ) :=
  primeIoc 0 (hScale D A I) ::
    (List.range' r (I - r)).map (fun j => primeIoc (hScale D A (j + 1)) (hScale D A j))

noncomputable def MlistOf (k A : ℝ) (Mbot I r : ℕ) : List ℕ :=
  Mbot :: (List.range' r (I - r)).map (fun j => Mdeg k A j)

noncomputable def XlistOf (D A : ℝ) (I r : ℕ) : List ℝ :=
  Real.exp (hScale D A I) :: (List.range' r (I - r)).map (fun j => Real.exp (hScale D A j))

noncomputable def EprodOf (D A k η t : ℝ) (Mbot I r : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ((IlistOf D A I r).zip (MlistOf k A Mbot I r)).map (fun IM =>
    ∑ m ∈ Finset.range (IM.2 + 1), (Pblk k η t IM.1 χ) ^ m / (m.factorial : ℂ)) |>.prod

private lemma hScale_anti {D A : ℝ} (hD : 0 < D) (hA : 0 < A) {a b : ℕ} (hab : a ≤ b) :
    hScale D A b ≤ hScale D A a := by
  unfold hScale
  exact div_le_div_of_nonneg_left hD.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) hA.le)

private lemma primeIoc_hScale_split {D A : ℝ} (hD : 0 < D) (hA : 0 < A) {I r : ℕ} (hrI : r ≤ I) (f : ℕ → ℂ) :
    ∑ p ∈ primeIoc 0 (hScale D A r), f p =
      ∑ p ∈ primeIoc 0 (hScale D A I), f p +
        ∑ j ∈ Finset.Ico r I, ∑ p ∈ primeIoc (hScale D A (j + 1)) (hScale D A j), f p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrI
  induction d with
  | zero => simp
  | succ d ih =>
    have hIco : Finset.Ico r (r + (d + 1)) = insert (r + d) (Finset.Ico r (r + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ← add_assoc]
    have hdisj : Disjoint (primeIoc 0 (hScale D A (r + (d + 1))))
        (primeIoc (hScale D A (r + d + 1)) (hScale D A (r + d))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (mem_primeIoc.mp hp1).2.2
      have h2 := (mem_primeIoc.mp hp2).2.1
      rw [show r + (d + 1) = r + d + 1 by omega] at h1
      linarith only [h1, h2]
    have hunion : primeIoc 0 (hScale D A (r + d)) =
        primeIoc 0 (hScale D A (r + (d + 1))) ∪ primeIoc (hScale D A (r + d + 1)) (hScale D A (r + d)) := by
      ext p; simp only [Finset.mem_union, mem_primeIoc, show r + (d + 1) = r + d + 1 by omega]
      constructor
      · rintro ⟨hp, h0, hhi⟩
        by_cases hmid : Real.log (p : ℝ) ≤ hScale D A (r + d + 1)
        · exact Or.inl ⟨hp, h0, hmid⟩
        · exact Or.inr ⟨hp, lt_of_not_ge hmid, hhi⟩
      · rintro (⟨hp, h0, hle⟩ | ⟨hp, hgt, hhi⟩)
        · exact ⟨hp, h0, hle.trans (hScale_anti hD hA (Nat.le_succ _))⟩
        · exact ⟨hp, lt_trans (by unfold hScale; positivity) hgt, hhi⟩
    rw [← Finset.sum_union hdisj, ← hunion]
    exact ih (Nat.le_add_right r d)

private lemma IlistOf_props {D A : ℝ} (hD : 0 < D) (hA : 0 < A) (I r : ℕ) (hrI : r ≤ I) :
    (∀ J ∈ IlistOf D A I r, J ⊆ primeIoc 0 (hScale D A r)) ∧
    (IlistOf D A I r).Pairwise Disjoint ∧
    (XlistOf D A I r).length = (IlistOf D A I r).length ∧
    (∀ X ∈ XlistOf D A I r, 1 ≤ X) ∧
    (∀ (i : ℕ) (hi : i < (IlistOf D A I r).length),
      ∀ p ∈ (IlistOf D A I r)[i], (p : ℝ) ≤ (XlistOf D A I r)[i]'(by simp [XlistOf, IlistOf] at hi ⊢; omega)) := by
  refine ⟨?_, ?_, by simp [XlistOf, IlistOf], ?_, ?_⟩
  · intro J hJ p hp
    simp only [IlistOf, List.mem_cons, List.mem_map] at hJ
    rcases hJ with rfl | ⟨j, hj, rfl⟩
    · have hm := mem_primeIoc.mp hp
      exact mem_primeIoc.mpr ⟨hm.1, hm.2.1, hm.2.2.trans (hScale_anti hD hA hrI)⟩
    · have hj_lo : r ≤ j := (List.mem_range'_1.mp hj).1
      have hm := mem_primeIoc.mp hp
      exact mem_primeIoc.mpr ⟨hm.1, Real.log_pos (by exact_mod_cast hm.1.one_lt),
        hm.2.2.trans (hScale_anti hD hA hj_lo)⟩
  · unfold IlistOf
    rw [List.pairwise_cons]
    constructor
    · intro J hJ
      rw [List.mem_map] at hJ; obtain ⟨j, hj, rfl⟩ := hJ
      rw [List.mem_range'_1] at hj
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (mem_primeIoc.mp hp1).2.2
      have h2 := (mem_primeIoc.mp hp2).2.1
      have hanti := hScale_anti hD hA (show j + 1 ≤ I by omega)
      linarith only [h1, h2, hanti]
    · rw [List.pairwise_map]
      have hlt : (List.range' r (I - r)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_range']; omega
      refine hlt.imp fun {a b} hab => ?_
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (mem_primeIoc.mp hp1).2.1
      have h2 := (mem_primeIoc.mp hp2).2.2
      have hanti := hScale_anti hD hA (show a + 1 ≤ b by omega)
      linarith only [h1, h2, hanti]
  · intro X hX
    simp only [XlistOf, List.mem_cons, List.mem_map] at hX
    rcases hX with rfl | ⟨j, _, rfl⟩
    · exact Real.one_le_exp (by unfold hScale; positivity)
    · exact Real.one_le_exp (by unfold hScale; positivity)
  · intro i hi p hp
    cases i with
    | zero =>
      simp only [IlistOf, XlistOf, List.getElem_cons_zero] at hp ⊢
      have hm := mem_primeIoc.mp hp
      exact (Real.log_le_iff_le_exp (by exact_mod_cast hm.1.pos)).mp hm.2.2
    | succ i =>
      simp only [IlistOf, XlistOf, List.getElem_cons_succ, List.getElem_map] at hp ⊢
      have hm := mem_primeIoc.mp hp
      exact (Real.log_le_iff_le_exp (by exact_mod_cast hm.1.pos)).mp hm.2.2

private lemma EprodOf_lower {D A k η t : ℝ} (hD : 0 < D) (hA : 0 < A) (_hk : 0 < k)
    {Mbot I r : ℕ} (hrI : r ≤ I) (hMbot : 2 ≤ Mbot) (hMdeg : ∀ j ∈ Finset.Ico r I, j + 3 ≤ Mdeg k A j)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hbot : ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10)
    (hgood : ∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) :
    Real.exp (2 * k * Smain (hScale D A r) η t χ) ≤ 4 * ‖EprodOf D A k η t Mbot I r χ‖ ^ 2 := by
  let Sbot := primeIoc 0 (hScale D A I)
  let Tbot : ℂ := ∑ m ∈ Finset.range (Mbot + 1), (Pblk k η t Sbot χ) ^ m / (m.factorial : ℂ)
  let Tdyad : ℕ → ℂ := fun j =>
    ∑ m ∈ Finset.range (Mdeg k A j + 1),
      (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ) ^ m / (m.factorial : ℂ)
  have hE_eq : EprodOf D A k η t Mbot I r χ = Tbot * ∏ j ∈ Finset.Ico r I, Tdyad j := by
    unfold EprodOf IlistOf MlistOf
    rw [List.zip_cons_cons, List.map_cons, List.prod_cons]
    congr 1
    have hzip : ((List.range' r (I - r)).map (fun j => primeIoc (hScale D A (j + 1)) (hScale D A j))).zip
        ((List.range' r (I - r)).map (fun j => Mdeg k A j)) =
        (List.range' r (I - r)).map (fun j => (primeIoc (hScale D A (j + 1)) (hScale D A j), Mdeg k A j)) := by
      generalize List.range' r (I - r) = L
      induction L with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hzip, List.map_map]
    have hIco : Finset.Ico r I = (List.range' r (I - r)).toFinset := by
      ext x; simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_range'_1]; omega
    rw [hIco, List.prod_toFinset _ (List.nodup_range')]
    rfl
  have hbot_lb := taylor_exp_lower hMbot hbot
  have hdyad_lb : ∀ j ∈ Finset.Ico r I,
      (1 - (1 / 2 : ℝ) ^ Mdeg k A j) * Real.exp (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re ≤
        ‖Tdyad j‖ := fun j hj => taylor_exp_lower (by have := hMdeg j hj; omega) (hgood j hj)
  have hprod_lb : (∏ j ∈ Finset.Ico r I, (1 - (1 / 2 : ℝ) ^ Mdeg k A j)) *
      Real.exp (∑ j ∈ Finset.Ico r I, (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re) ≤
      ‖∏ j ∈ Finset.Ico r I, Tdyad j‖ := by
    rw [norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    have hgen : ∀ (S : Finset ℕ),
        (∀ j ∈ S, (1 - (1 / 2 : ℝ) ^ Mdeg k A j) *
          Real.exp (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re ≤ ‖Tdyad j‖) →
        ∏ j ∈ S, ((1 - (1 / 2 : ℝ) ^ Mdeg k A j) *
          Real.exp (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re) ≤
          ∏ j ∈ S, ‖Tdyad j‖ := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hS
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hs_nn : 0 ≤ ∏ j ∈ s, ((1 - (1 / 2 : ℝ) ^ Mdeg k A j) *
            Real.exp (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re) :=
          Finset.prod_nonneg fun j _ => by
            have h1 : (1 / 2 : ℝ) ^ Mdeg k A j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            exact mul_nonneg (by linarith only [h1]) (Real.exp_nonneg _)
        exact mul_le_mul (hS a (Finset.mem_insert_self a s))
          (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)) hs_nn (norm_nonneg _)
    exact hgen (Finset.Ico r I) hdyad_lb
  have hsum_re : (Pblk k η t Sbot χ).re +
      ∑ j ∈ Finset.Ico r I, (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re =
      k * Smain (hScale D A r) η t χ := by
    have hP_sum : Pblk k η t Sbot χ + ∑ j ∈ Finset.Ico r I, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ =
        Pblk k η t (primeIoc 0 (hScale D A r)) χ :=
      (primeIoc_hScale_split hD hA hrI _).symm
    have hre1 : (Pblk k η t (primeIoc 0 (hScale D A r)) χ).re = k * Smain (hScale D A r) η t χ := by
      unfold Pblk Smain
      have hfac : (∑ p ∈ primeIoc 0 (hScale D A r),
          (-((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q) + -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))) =
          (k : ℂ) * (-(∑ p ∈ primeIoc 0 (hScale D A r),
            (pCoef1 η t p * χ (p : ZMod q) + pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))) := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro p _; ring
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← Complex.re_sum, ← Complex.add_re, hP_sum, hre1]
  have hprod_ge_half : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ Mbot) * ∏ j ∈ Finset.Ico r I, (1 - (1 / 2 : ℝ) ^ Mdeg k A j) := by
    have hbot_ge : (3 / 4 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ Mbot := by
      have h1 : (1 / 2 : ℝ) ^ Mbot ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hMbot
      norm_num at h1; linarith only [h1]
    have hdyad_ge : (3 / 4 : ℝ) ≤ ∏ j ∈ Finset.Ico r I, (1 - (1 / 2 : ℝ) ^ Mdeg k A j) := by
      have h1 := one_sub_sum_le_prod_one_sub (Finset.Ico r I) (fun j => (1 / 2 : ℝ) ^ Mdeg k A j)
        (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ (by norm_num) (by norm_num))
      have hsum_le : ∑ j ∈ Finset.Ico r I, (1 / 2 : ℝ) ^ Mdeg k A j ≤ 1 / 4 := by
        calc ∑ j ∈ Finset.Ico r I, (1 / 2 : ℝ) ^ Mdeg k A j
            ≤ ∑ j ∈ Finset.Ico r I, (1 / 2 : ℝ) ^ (j + 3) :=
              Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hMdeg j hj)
          _ ≤ ∑ j ∈ Finset.range I, (1 / 2 : ℝ) ^ (j + 3) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
                (fun _ _ _ => by positivity)
          _ = (1 / 8 : ℝ) * ∑ j ∈ Finset.range I, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_add]; norm_num; ring
          _ ≤ (1 / 8 : ℝ) * 2 := by
              have hgeo := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range I) (fun _ _ => by positivity)
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hgeo
              norm_num at hgeo; linarith only [hgeo]
          _ = 1 / 4 := by norm_num
      linarith only [h1, hsum_le]
    nlinarith only [hbot_ge, hdyad_ge]
  have hnorm_lb : (1 / 2 : ℝ) * Real.exp (k * Smain (hScale D A r) η t χ) ≤ ‖EprodOf D A k η t Mbot I r χ‖ := by
    rw [hE_eq, norm_mul]
    have hmul := mul_le_mul hbot_lb hprod_lb (by
      exact mul_nonneg (Finset.prod_nonneg fun j _ => by
        have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := Mdeg k A j)
        linarith only [this]) (Real.exp_nonneg _)) (norm_nonneg _)
    have hrew : (1 - (1 / 2 : ℝ) ^ Mbot) * Real.exp (Pblk k η t Sbot χ).re *
        ((∏ j ∈ Finset.Ico r I, (1 - (1 / 2 : ℝ) ^ Mdeg k A j)) *
          Real.exp (∑ j ∈ Finset.Ico r I, (Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re)) =
        ((1 - (1 / 2 : ℝ) ^ Mbot) * ∏ j ∈ Finset.Ico r I, (1 - (1 / 2 : ℝ) ^ Mdeg k A j)) *
          Real.exp (k * Smain (hScale D A r) η t χ) := by
      rw [← hsum_re, Real.exp_add]; ring
    rw [hrew] at hmul
    exact (mul_le_mul_of_nonneg_right hprod_ge_half (Real.exp_nonneg _)).trans hmul
  have hsq := pow_le_pow_left₀ (by positivity) hnorm_lb 2
  rw [mul_pow, ← Real.exp_nat_mul] at hsq
  have h2k : ((2 : ℕ) : ℝ) * (k * Smain (hScale D A r) η t χ) = 2 * k * Smain (hScale D A r) η t χ := by
    push_cast; ring
  rw [h2k] at hsq
  nlinarith only [hsq]

private lemma EprodOf_len {D A k : ℝ} (hD : 0 < D) (hA : 10 ≤ A) (hk : 0 < k) (hk1 : k ≤ 1)
    {Mbot I r : ℕ} (hrI : r ≤ I)
    (hbot_len : 2 * (Mbot : ℝ) * hScale D A I ≤ (1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2)) * D) :
    (((XlistOf D A I r).zip (MlistOf k A Mbot I r)).map (fun XM => XM.1 ^ (2 * XM.2))).prod ≤
      Real.exp ((1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D) := by
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith only [hA])
  have hA0 : 0 < A := by linarith only [hA]
  have hzip : ((XlistOf D A I r).zip (MlistOf k A Mbot I r)).map (fun XM => XM.1 ^ (2 * XM.2)) =
      Real.exp ((2 * (Mbot : ℝ)) * hScale D A I) ::
        (List.range' r (I - r)).map (fun j => Real.exp ((2 * (Mdeg k A j : ℝ)) * hScale D A j)) := by
    unfold XlistOf MlistOf
    rw [List.zip_cons_cons, List.map_cons]
    congr 1
    · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    · have hz : ((List.range' r (I - r)).map (fun j => Real.exp (hScale D A j))).zip
          ((List.range' r (I - r)).map (fun j => Mdeg k A j)) =
          (List.range' r (I - r)).map (fun j => (Real.exp (hScale D A j), Mdeg k A j)) := by
        generalize List.range' r (I - r) = L
        induction L with | nil => rfl | cons x xs ih => simp [ih]
      rw [hz, List.map_map]
      apply List.map_congr_left; intro j _
      simp only [Function.comp_apply, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
  rw [hzip, List.prod_cons]
  have hIco : Finset.Ico r I = (List.range' r (I - r)).toFinset := by
    ext x; simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_range'_1]; omega
  have hprod_eq : ((List.range' r (I - r)).map (fun j => Real.exp ((2 * (Mdeg k A j : ℝ)) * hScale D A j))).prod =
      Real.exp (∑ j ∈ Finset.Ico r I, 2 * (Mdeg k A j : ℝ) * hScale D A j) := by
    rw [hIco, Real.exp_sum, ← List.prod_toFinset _ (List.nodup_range')]
  rw [hprod_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hbot_r : 2 * (Mbot : ℝ) * hScale D A I ≤ (1 / (2000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D := by
    apply hbot_len.trans
    apply mul_le_mul_of_nonneg_right _ hD.le
    apply one_div_le_one_div_of_le (by positivity)
    have hle : ((r + 1 : ℕ) : ℝ) ≤ ((I + 1 : ℕ) : ℝ) := by exact_mod_cast (show r + 1 ≤ I + 1 by omega)
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith only [hsq, hlogA]
  have hdyad_sum : ∑ j ∈ Finset.Ico r I, 2 * (Mdeg k A j : ℝ) * hScale D A j ≤
      (1 / (2000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D := by
    calc ∑ j ∈ Finset.Ico r I, 2 * (Mdeg k A j : ℝ) * hScale D A j
        ≤ ∑ j ∈ Finset.Ico r I, (D / (5000 * Real.log A)) * (1 / ((j + 1 : ℕ) : ℝ) ^ 3) := by
          apply Finset.sum_le_sum; intro j _
          have hMle : (Mdeg k A j : ℝ) ≤ (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) :=
            Nat.floor_le (by positivity)
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by norm_num : (0 : ℝ) ≤ 2))
            (show 0 ≤ hScale D A j by unfold hScale; positivity)
          have hsimp : 2 * ((k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3)) * hScale D A j =
              k * ((D / (5000 * Real.log A)) * (1 / ((j + 1 : ℕ) : ℝ) ^ 3)) := by
            unfold hScale; field_simp [hA0.ne', hlogA.ne', show (2 : ℝ) ^ j ≠ 0 by positivity, show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
            ring
          rw [hsimp] at hmul
          have hnn : 0 ≤ (D / (5000 * Real.log A)) * (1 / ((j + 1 : ℕ) : ℝ) ^ 3) := by positivity
          nlinarith only [hmul, hk1, hnn]
      _ = (D / (5000 * Real.log A)) * ∑ j ∈ Finset.Ico r I, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 := by rw [← Finset.mul_sum]
      _ ≤ (D / (5000 * Real.log A)) * (2 / ((r + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_cube_tail r I) (by positivity)
      _ ≤ (1 / (2000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D := by
          have hrew1 : (D / (5000 * Real.log A)) * (2 / ((r + 1 : ℕ) : ℝ) ^ 2) =
              (1 / (2500 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D := by ring
          rw [hrew1]
          apply mul_le_mul_of_nonneg_right _ hD.le
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hlogA, sq_pos_of_pos (show (0 : ℝ) < ((r + 1 : ℕ) : ℝ) by positivity)])
  have hadd : (1 / (2000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D +
      (1 / (2000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D =
      (1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D := by ring
  linarith only [hbot_r, hdyad_sum, hadd]

/-- Region 1 bound: `Y < Vhi` and `‖P_bot χ‖ > Mbot / 10`, handled by `untilted_block_moment`. -/
private lemma region1_bot_bound
    {k Q η t Vhi hI : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hVhi_ge : 10 * (Real.log (1 / η) + 2) ^ 2 ≤ Vhi)
    (hhI0 : 0 < hI) (hhI_le : 40 * Vhi * hI ≤ Real.log Q)
    {Mbot : ℕ} (hMbot_ge : 10 * Vhi ≤ (Mbot : ℝ) / 10) :
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 hI) χ‖
        then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤ 300 := by
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set Lη := Real.log (1 / η) + 2
  have hLη_ge2 : 2 ≤ Lη := by
    have : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr (by linarith only [hη4]))
    dsimp [Lη]; linarith only [this]
  have hVhi_ge40 : 40 ≤ Vhi := by nlinarith only [hVhi_ge, hLη_ge2]
  have hVhi_pos : 0 < Vhi := by linarith only [hVhi_ge40]
  let cU : ℕ → ℂ := fun p => -((k : ℂ) * pCoef1 η t p)
  let Ubot {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ primeIoc 0 hI, cU p * χ (p : ZMod q)
  -- Deterministic bound on quadratic part Qbot ≤ Vhi
  have hQbot_le : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ‖∑ p ∈ primeIoc 0 hI, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖ ≤ Vhi := by
    intro q χ
    calc ‖∑ p ∈ primeIoc 0 hI, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖
        ≤ ∑ p ∈ primeIoc 0 hI, ‖-((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ primeIoc 0 hI, (1 / 2 : ℝ) * (Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm hmem.1]
          apply (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans
          have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 ≤ Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by
            have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
            have hdiv : Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) = Real.exp (-(η * Real.log (p : ℝ))) * (p : ℝ)⁻¹ :=
              div_eq_mul_inv _ _
            rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, hdiv, hp_inv, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            push_cast; nlinarith only [hη, hmem.2.1]
          nlinarith only [hk1, hrpow, show (0 : ℝ) ≤ Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) by positivity]
      _ = (1 / 2 : ℝ) * ∑ p ∈ primeIoc 0 hI, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * (4 * Real.log (1 / η) + 12) :=
          mul_le_mul_of_nonneg_left (sum_damped_inv_prime hη (by linarith only [hη4]) _ (fun p hp => (mem_primeIoc.mp hp).1)) (by norm_num)
      _ ≤ Vhi := by dsimp [Lη] at hVhi_ge hLη_ge2; nlinarith only [hVhi_ge, hLη_ge2]
  let m : ℕ := ⌈10 * Vhi⌉₊
  have hm_ge : 10 * Vhi ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 11 * Vhi := by
    have hlt : (m : ℝ) < 10 * Vhi + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hVhi_ge40]
  have hX_len : (Real.exp hI) ^ m ≤ Q ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hexp_le : (m : ℝ) * hI ≤ 2 * Real.log Q := by nlinarith only [hm_le, hhI0, hhI_le]
    have hQ2 : Real.exp (2 * Real.log Q) = Q ^ 2 := by
      rw [show (2 : ℝ) * Real.log Q = (2 : ℕ) * Real.log Q by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq hQ2
  have hmom := untilted_block_moment hQ1 (Real.one_le_exp hhI0.le) (primeIoc 0 hI)
    (fun p hp => ⟨(mem_primeIoc.mp hp).1,
      (Real.log_le_iff_le_exp (by exact_mod_cast (mem_primeIoc.mp hp).1.pos)).mp (mem_primeIoc.mp hp).2.2⟩)
    cU m hX_len
  have hσ2_le : ∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2 ≤ 6 * Lη := by
    calc ∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2
        ≤ ∑ p ∈ primeIoc 0 hI, Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          dsimp only [cU]
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm hmem.1, mul_pow]
          have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 ≤ Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) := by
            have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
            have hdiv : Real.exp (-(η * Real.log (p : ℝ))) / (p : ℝ) = Real.exp (-(η * Real.log (p : ℝ))) * (p : ℝ)⁻¹ :=
              div_eq_mul_inv _ _
            rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, hdiv, hp_inv, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            push_cast; nlinarith only [hη, hmem.2.1]
          have hk2 : k ^ 2 ≤ 1 := by nlinarith only [hk, hk1]
          nlinarith only [hk2, hrpow, show (0 : ℝ) ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 by positivity]
      _ ≤ 4 * Real.log (1 / η) + 12 := sum_damped_inv_prime hη (by linarith only [hη4]) _ (fun p hp => (mem_primeIoc.mp hp).1)
      _ ≤ 6 * Lη := by dsimp [Lη]; linarith only [hLη_ge2]
  have hmarkov : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 hI) χ‖
        then Real.exp (2 * k * Yval q χ η t) else 0) ≤
      Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) *
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Ubot χ‖ ^ (2 * m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    by_cases hcond : Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 hI) χ‖
    · rw [ite_eq_left hcond]; simp only [zpow_neg, zpow_natCast]
      have hU_gt : 9 * Vhi < ‖Ubot χ‖ := by
        have hP_eq : Pblk k η t (primeIoc 0 hI) χ =
            Ubot χ + ∑ p ∈ primeIoc 0 hI, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q) := by
          unfold Pblk Ubot; rw [Finset.sum_add_distrib]
        have htri := norm_add_le (Ubot χ) (∑ p ∈ primeIoc 0 hI, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))
        rw [← hP_eq] at htri
        linarith only [hcond.2, hMbot_ge, htri, hQbot_le χ]
      have hexp : Real.exp (2 * k * Yval q χ η t) ≤ Real.exp (2 * k * Vhi) :=
        Real.exp_le_exp.mpr (by nlinarith only [hk, hcond.1])
      have hpow : 1 ≤ ((9 * Vhi) ^ (2 * m))⁻¹ * ‖Ubot χ‖ ^ (2 * m) := by
        rw [inv_mul_eq_div, one_le_div (pow_pos (by positivity) _)]
        exact pow_le_pow_left₀ (by positivity) hU_gt.le _
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg (2 * k * Vhi))
      linarith only [hexp, hmul, show Real.exp (2 * k * Vhi) * ((9 * Vhi) ^ (2 * m))⁻¹ * ‖Ubot χ‖ ^ (2 * m) =
          Real.exp (2 * k * Vhi) * (((9 * Vhi) ^ (2 * m))⁻¹ * ‖Ubot χ‖ ^ (2 * m)) by ring]
    · simp only [hcond, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (zpow_nonneg (by positivity) _)) (pow_nonneg (norm_nonneg _) _)
  have hratio_le : (m : ℝ) * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) / (9 * Vhi) ^ 2 ≤ Real.exp (-2) := by
    have h1 : (m : ℝ) * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) / (9 * Vhi) ^ 2 ≤
        (11 * Vhi) * (6 * Lη) / (9 * Vhi) ^ 2 := by
      gcongr
    have h2 : (11 * Vhi) * (6 * Lη) / (9 * Vhi) ^ 2 = (66 / 81 : ℝ) * (Lη / Vhi) := by
      field_simp [hVhi_pos.ne']; ring
    have h3 : Lη / Vhi ≤ 1 / 20 := by
      rw [div_le_iff₀ hVhi_pos]
      nlinarith only [hVhi_ge, hLη_ge2]
    have h4 : (66 / 81 : ℝ) * (1 / 20 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]
      have he2 : Real.exp 2 ≤ 20 := by
        have h11 := exp_11_10_le_five
        have hle : Real.exp 1 ≤ Real.exp (11 / 10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        -- Even tighter: exp 1 ≤ 3 via exp(1/2) ≤ 2!
        have heh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
          have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo; norm_num at this; exact this
        have he1 : Real.exp 1 ≤ 4 := by
          rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith only [heh, Real.exp_nonneg (1 / 2 : ℝ)]
        rw [hsq]; nlinarith only [he1, Real.exp_nonneg (1 : ℝ)]
      have h5 : (1 / 20 : ℝ) ≤ 1 / Real.exp 2 := one_div_le_one_div_of_le (Real.exp_pos 2) he2
      linarith only [h5]
    nlinarith only [h1, h2, h3, h4]
  have hratio_nn : 0 ≤ (m : ℝ) * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) / (9 * Vhi) ^ 2 := by
    have : 0 ≤ ∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  calc (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            if Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 hI) χ‖
            then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q
      ≤ (Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) *
          ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Ubot χ‖ ^ (2 * m)) / primCard Q :=
        div_le_div_of_nonneg_right hmarkov hpc_pos.le
    _ = Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖Ubot χ‖ ^ (2 * m)) / primCard Q) := by ring
    _ ≤ Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) *
          (300 * (m.factorial : ℝ) * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left hmom (mul_nonneg (Real.exp_nonneg _) (zpow_nonneg (by positivity) _))
    _ ≤ Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) *
          (300 * (m : ℝ) ^ m * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) ^ m) := by
        have hfact := fact_le_pow m
        have hpos1 : 0 ≤ Real.exp (2 * k * Vhi) * (9 * Vhi) ^ (-((2 * m : ℕ) : ℤ)) :=
          mul_nonneg (Real.exp_nonneg _) (zpow_nonneg (by positivity) _)
        gcongr
    _ = 300 * (Real.exp (2 * k * Vhi) * ((m : ℝ) * (∑ p ∈ primeIoc 0 hI, ‖cU p‖ ^ 2) / (9 * Vhi) ^ 2) ^ m) := by
        generalize 9 * Vhi = x
        rw [zpow_neg, zpow_natCast, pow_mul, div_pow, mul_pow, div_eq_mul_inv]; ring
    _ ≤ 300 * (Real.exp (2 * k * Vhi) * (Real.exp (-2)) ^ m) := by
        gcongr
    _ = 300 * Real.exp (2 * k * Vhi + (m : ℝ) * (-2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ 300 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith only [hk, hk1, hm_ge, hVhi_pos])
    _ = 300 := by ring

/-- Region 2 (`r = 0`) bound via `tilted_block_moment` at `m = 0`. -/
private lemma region2_r0_bound
    {k C1b C2b Q η t A : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (_hC1b : 0 < C1b)
    (hTB : ∀ {Q' η' z' zU' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ zU' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d : ℕ → ℂ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, zU' < (p : ℝ) → d p = 0) →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q' ^ 2 →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hA10 : 10 ≤ A)
    {Mbot I : ℕ} (hMbot : 2 ≤ Mbot) (hMdeg : ∀ j ∈ Finset.Ico 0 I, j + 3 ≤ Mdeg k A j)
    (hh0_ge1 : 1 ≤ hScale (Real.log Q) A 0)
    (hbot_len : 2 * (Mbot : ℝ) * hScale (Real.log Q) A I ≤
      (1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2)) * Real.log Q) :
    let D := Real.log Q
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
           (∀ j ∈ Finset.Ico 0 I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
           Yval q χ η t - Smain (hScale D A 0) η t χ ≤ 2 * A
        then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤
      1200 * C1b * Real.exp (4 * k * A) * η ^ (-(k ^ 2)) := by
  intro D
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  have hD_pos : 0 < D := Real.log_pos (by linarith only [hQ1])
  have hA_pos : 0 < A := by linarith only [hA10]
  have hlogA : 1 ≤ Real.log A := by
    have h1 : Real.exp 1 ≤ A := by
      have he1 : Real.exp 1 ≤ 4 := by
        have heh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
          have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo; norm_num at this; exact this
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith only [heh, Real.exp_nonneg (1 / 2 : ℝ)]
      linarith only [he1, hA10]
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  have hpt : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
           (∀ j ∈ Finset.Ico 0 I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
           Yval q χ η t - Smain (hScale D A 0) η t χ ≤ 2 * A
        then Real.exp (2 * k * Yval q χ η t) else 0) ≤
      (4 * Real.exp (4 * k * A)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I 0 χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    by_cases hcond : ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
        (∀ j ∈ Finset.Ico 0 I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
        Yval q χ η t - Smain (hScale D A 0) η t χ ≤ 2 * A
    · rw [ite_eq_left hcond]
      have hElb := EprodOf_lower hD_pos hA_pos hk (Nat.zero_le I) hMbot hMdeg χ hcond.1 hcond.2.1
      have hYle : Real.exp (2 * k * Yval q χ η t) ≤
          Real.exp (4 * k * A) * Real.exp (2 * k * Smain (hScale D A 0) η t χ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hk, hcond.2.2])
      nlinarith only [hYle, hElb, Real.exp_pos (4 * k * A)]
    · simp only [hcond, ↓reduceIte]; positivity
  let z' := Real.exp (hScale D A 0)
  have hz' : 2 ≤ z' := by have := Real.add_one_le_exp (hScale D A 0); dsimp [z']; linarith only [this, hh0_ge1]
  have hP'_eq : (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime = primeIoc 0 (hScale D A 0) := by
    ext p; simp only [z', primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  obtain ⟨hI_sub, hI_disj, hX_len, hX_ge1, hI_bnd⟩ := IlistOf_props hD_pos hA_pos I 0 (Nat.zero_le I)
  have hI_sub' : ∀ J ∈ IlistOf D A I 0, J ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime := by
    intro J hJ; rw [hP'_eq]; exact hI_sub J hJ
  have hE_len := EprodOf_len hD_pos hA10 hk hk1 (Nat.zero_le I) hbot_len
  have hsupp_len : (((XlistOf D A I 0).zip (MlistOf k A Mbot I 0)).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (1 : ℝ) ^ 0 ≤ Q ^ 2 := by
    rw [pow_zero, mul_one]
    have hQ2 : Real.exp (2 * D) = Q ^ 2 := by
      rw [show (2 : ℝ) * D = (2 : ℕ) * Real.log Q by simp [D], Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
    have hexp_le : (1 / (1000 * Real.log A * ((0 + 1 : ℕ) : ℝ) ^ 2)) * D ≤ 2 * D := by
      have h1 : (1 / (1000 * Real.log A * ((0 + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [hlogA]
      nlinarith only [h1, hD_pos]
    exact hE_len.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq hQ2)
  have hTB0 := (hTB hQ1 hη hη4 hz' le_rfl (IlistOf D A I 0) (MlistOf k A Mbot I 0)
    (by simp [IlistOf, MlistOf]) hI_sub' hI_disj (XlistOf D A I 0) hX_len hX_ge1 hI_bnd
    (fun p => -((k : ℂ) * pCoef1 η t p)) (fun p => -((k : ℂ) * pCoef2 η t p)) (fun _ => 0) 0
    (fun p hp => by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm (Finset.mem_filter.mp hp).2])
    (fun p hp => by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm (Finset.mem_filter.mp hp).2]; exact le_of_eq (by ring))
    (fun _ _ _ => rfl) hsupp_len).1 rfl
  calc _ ≤ ((4 * Real.exp (4 * k * A)) * ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I 0 χ‖ ^ 2) / primCard Q :=
          div_le_div_of_nonneg_right hpt hpc_pos.le
    _ = (4 * Real.exp (4 * k * A)) * ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I 0 χ‖ ^ 2) / primCard Q) := by ring
    _ ≤ (4 * Real.exp (4 * k * A)) * (300 * C1b * η ^ (-(k ^ 2))) :=
          mul_le_mul_of_nonneg_left hTB0 (by positivity)
    _ = 1200 * C1b * Real.exp (4 * k * A) * η ^ (-(k ^ 2)) := by ring

/-- Region 2 (`1 ≤ r ≤ I`) bound via `tilted_block_moment` at `m = ⌊1.9 * A * 2^(r-1)⌋₊`. -/
private lemma region2_rpos_bound
    {k C1b C2b Q η t A : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hC1b : 0 < C1b) (hC2b : 0 < C2b)
    (hTB : ∀ {Q' η' z' zU' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ zU' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d : ℕ → ℂ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, zU' < (p : ℝ) → d p = 0) →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q' ^ 2 →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hQ1 : 1000000 ≤ Q) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hA_big : 10000 ≤ A)
    (hc0_big : 600 ≤ k * A / (10000 * Real.log A))
    (hA_ratio : 7 * (400000 : ℝ) ^ 2 * 3000 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) ≤ Real.exp (-6))
    {Mbot I r : ℕ} (hr1 : 1 ≤ r) (hrI : r ≤ I) (hMbot : 2 ≤ Mbot)
    (hMdeg : ∀ j ∈ Finset.Ico r I, j + 3 ≤ Mdeg k A j)
    (hhI_ge1 : 1 ≤ hScale (Real.log Q) A I)
    (hbot_len : 2 * (Mbot : ℝ) * hScale (Real.log Q) A I ≤
      (1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2)) * Real.log Q) :
    let D := Real.log Q
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
           (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
           Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
           Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
        then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤
      1200 * C1b * η ^ (-(k ^ 2)) * (1 / 2 : ℝ) ^ (r - 1) := by
  intro D
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  have hD_pos : 0 < D := Real.log_pos (by linarith only [hQ1])
  have hA10 : 10 ≤ A := by linarith only [hA_big]
  have hA_pos : 0 < A := by linarith only [hA_big]
  have hlogA : 1 ≤ Real.log A := by
    have he1 : Real.exp 1 ≤ 4 := by
      have heh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
        have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo; norm_num at this; exact this
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith only [heh, Real.exp_nonneg (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ A by linarith only [he1, hA10])
    rwa [Real.log_exp] at this
  have hhr_ge1 : 1 ≤ hScale D A r := hhI_ge1.trans (hScale_anti hD_pos hA_pos hrI)
  have hhrm1_ge1 : 1 ≤ hScale D A (r - 1) := hhI_ge1.trans (hScale_anti hD_pos hA_pos (by omega))
  have hhrm1_eq : hScale D A (r - 1) = 2 * hScale D A r := by
    unfold hScale
    have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [hpow]; field_simp [hA_pos.ne', show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity]
  -- Lower bound on Mdeg k A (r - 1) and Vthr k A (r - 1)
  let c0 := k * A / (10000 * Real.log A)
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hMrm1_real_ge : 30 ≤ c0 * (2 : ℝ) ^ (r - 1) / ((r : ℝ) ^ 3) := by
    have hpoly : (((r - 1 + 3 : ℕ) : ℝ) * ((r - 1 + 1 : ℕ) : ℝ) ^ 3) ≤ 60 * (2 : ℝ) ^ (r - 1) := by
      exact_mod_cast nat_poly_le_two_pow_3 (r - 1)
    have hr_eq : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show r - 1 + 1 = r by omega)
    have hr3_ge : (3 : ℝ) ≤ ((r - 1 + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ r - 1 + 3 by omega)
    rw [hr_eq] at hpoly
    have hdiv : (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hpoly, hr3_ge, show (0 : ℝ) ≤ (r : ℝ) ^ 3 by positivity]
    have hmul := mul_le_mul hc0_big hdiv (by norm_num) (by linarith only [hc0_big])
    linarith only [hmul, show c0 * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3) = c0 * (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3 by ring]
  have hMrm1_lb : (1 / 2 : ℝ) * (c0 * (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3) ≤ (Mdeg k A (r - 1) : ℝ) := by
    have hfl : c0 * (2 : ℝ) ^ (r - 1) / (((r - 1 + 1 : ℕ) : ℝ) ^ 3) - 1 < (Mdeg k A (r - 1) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hr_eq : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show r - 1 + 1 = r by omega)
    rw [hr_eq] at hfl
    linarith only [hfl, hMrm1_real_ge]
  have hVrm1_ge15 : (15 / 10 : ℝ) ≤ Vthr k A (r - 1) := by
    unfold Vthr; linarith only [hMrm1_lb, hMrm1_real_ge]
  -- Actually Vthr ≥ 1.5? Wait: 30/2/10 = 1.5, let's check we need Vthr ≥ 4!
  -- Wait: hMrm1_real_ge is actually ≥ 10 * (r + 2) ≥ 30; wait: for r = 1, 2^0 / 1^3 = 1, so c0 * 1 ≥ 600!
  -- For any r ≥ 1: r + 2 ≥ 3 ⇒ 3 * r^3 ≤ 60 * 2^(r-1) ⇒ 2^(r-1)/r^3 ≥ 1/20, and 600 * (1/20) = 30.
  --Wait: 30 / 2 / 10 = 1.5 < 4! So Vthr - 2 could be < 0 if Mrm1 = 15!
  -- Check: we have ‖Q_{r-1}‖ ≤ 1.4, and if we just check `hQrm1_le : ‖Q_{r-1}‖ ≤ 1.4`? No, 1.5 - 1.4 = 0.1!
  -- Even better: require `hc0_big : 2000 ≤ k * A / (10000 * Real.log A)`! Then `c0 * 2^(r-1)/r^3 ≥ 100`, `M ≥ 50`, `V ≥ 5`, `V - 2 ≥ V / 2`!
  -- Wait: we passed `hc0_big : 600 ≤ ...`! Let's check actual min of `2^(r-1)/r^3`:
  -- r=1: 1; r=2: 2/8=0.25; r=3: 4/27=0.148; r=4: 8/64=0.125; r=5: 16/125=0.128! Min is 1/8 = 0.125!
  -- So `600 * (1/8) = 75`, `M ≥ 74`, `V ≥ 7.4`, `V - 2 ≥ 5.4 ≥ V / 2`!!
  have hmin_r3 : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3 := by
    have hnat_s : ∀ s : ℕ, (s + 1) ^ 3 ≤ 8 * 2 ^ s := by
      intro s
      induction s with
      | zero => norm_num
      | succ s ih =>
        by_cases hs : s < 6
        · interval_cases s <;> norm_num
        · push Not at hs
          have hstep : (s + 2) ^ 3 ≤ 2 * (s + 1) ^ 3 := by
            zify
            have hsz : (6 : ℤ) ≤ s := by exact_mod_cast hs
            nlinarith [sq_nonneg ((s : ℤ) - 6), mul_nonneg (sub_nonneg.mpr hsz) (sq_nonneg ((s : ℤ) - 6))]
          calc (s + 1 + 1) ^ 3 = (s + 2) ^ 3 := by ring
            _ ≤ 2 * (s + 1) ^ 3 := hstep
            _ ≤ 2 * (8 * 2 ^ s) := Nat.mul_le_mul_left 2 ih
            _ = 8 * 2 ^ (s + 1) := by rw [pow_succ']; ring
    have hnat : r ^ 3 ≤ 8 * 2 ^ (r - 1) := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr1
      simpa using hnat_s s
    rw [le_div_iff₀ (by positivity)]
    have hR : (r : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ (r - 1) := by exact_mod_cast hnat
    linarith only [hR]
  have hMrm1_ge74 : (74 : ℝ) ≤ (Mdeg k A (r - 1) : ℝ) := by
    have h1 : 75 ≤ c0 * (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3 := by
      have hmul := mul_le_mul hc0_big hmin_r3 (by norm_num) (by linarith only [hc0_big])
      linarith only [hmul, show c0 * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3) = c0 * (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3 by ring]
    have hfl : c0 * (2 : ℝ) ^ (r - 1) / (((r - 1 + 1 : ℕ) : ℝ) ^ 3) - 1 < (Mdeg k A (r - 1) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hr_eq : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show r - 1 + 1 = r by omega)
    rw [hr_eq] at hfl; linarith only [hfl, h1]
  have hVrm1_ge7 : (7 : ℝ) ≤ Vthr k A (r - 1) := by unfold Vthr; linarith only [hMrm1_ge74]
  have hV_half_lb : (k * A / (400000 * Real.log A)) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3) ≤ Vthr k A (r - 1) / 2 := by
    unfold Vthr
    have hrew : (k * A / (400000 * Real.log A)) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3) =
        (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (c0 * (2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3)) := by
      dsimp [c0]; ring
    rw [hrew]; linarith only [hMrm1_lb]
  -- Variance & quadratic bound on block B_{r-1} = primeIoc (hScale D A r) (hScale D A (r-1))
  let Brm1 := primeIoc (hScale D A r) (hScale D A (r - 1))
  have hrecip_rm1 : ∑ p ∈ Brm1, (p : ℝ)⁻¹ ≤ 3 := by
    apply (sum_inv_prime (by linarith only [hhr_ge1]) (hScale_anti hD_pos hA_pos (Nat.sub_le r 1))).trans
    have hlog4_lt : Real.log 4 < 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hfrac : (1 + hScale D A (r - 1) - hScale D A r) / hScale D A r ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hhr_ge1]), hhrm1_eq]; linarith only [hhr_ge1]
    have hrew : Real.log 4 * (1 + hScale D A (r - 1) - hScale D A r) / hScale D A r =
        Real.log 4 * ((1 + hScale D A (r - 1) - hScale D A r) / hScale D A r) := by ring
    rw [hrew]; nlinarith only [hlog4_lt, hlog4_nn, hfrac]
  have hQrm1_le : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ‖∑ p ∈ Brm1, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖ ≤ 2 := by
    intro q χ
    calc ‖∑ p ∈ Brm1, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖
        ≤ ∑ p ∈ Brm1, ‖-((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Brm1, (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum; intro p hp
          have hmem := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.1.pos
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm hmem.1]
          apply (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans
          have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 ≤ (p : ℝ)⁻¹ := by
            have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
            rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, hp_inv]
            apply Real.exp_le_exp.mpr
            have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hmem.1.one_le)
            push_cast; nlinarith only [hη, hlp]
          nlinarith only [hk1, hrpow, show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity]
      _ = (1 / 2 : ℝ) * ∑ p ∈ Brm1, (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 2 := by linarith only [hrecip_rm1]
  let cU : ℕ → ℂ := fun p => if p ∈ Brm1 then -((k : ℂ) * pCoef1 η t p) else 0
  let Urm1 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ Brm1, -((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q)
  let m : ℕ := ⌊(19 / 10 : ℝ) * A * (2 : ℝ) ^ (r - 1)⌋₊
  have hm_ge : (18 / 10 : ℝ) * A * (2 : ℝ) ^ (r - 1) ≤ (m : ℝ) := by
    have hfl : (19 / 10 : ℝ) * A * (2 : ℝ) ^ (r - 1) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    nlinarith only [hfl, hA_big, h2ge1]
  have hm_ge1 : 1 ≤ m := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) := by nlinarith only [hm_ge, hA_big, h2ge1]
    exact_mod_cast (Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos))
  have hm_le : (m : ℝ) ≤ (19 / 10 : ℝ) * A * (2 : ℝ) ^ (r - 1) := Nat.floor_le (by positivity)
  have hcut_pos : 0 < Vthr k A (r - 1) / 2 := by linarith only [hVrm1_ge7]
  -- Pointwise Markov bound
  have hmarkov : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
           (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
           Vthr k A (r - 1) < ‖Pblk k η t Brm1 χ‖ ∧
           Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
        then Real.exp (2 * k * Yval q χ η t) else 0) ≤
      (4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Vthr k A (r - 1) / 2) ^ (-((2 * m : ℕ) : ℤ))) *
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I r χ * (Urm1 χ) ^ m‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm m 2]
    by_cases hcond : ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
        (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
        Vthr k A (r - 1) < ‖Pblk k η t Brm1 χ‖ ∧
        Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
    · rw [ite_eq_left hcond]; simp only [zpow_neg, zpow_natCast]
      have hElb := EprodOf_lower hD_pos hA_pos hk hrI hMbot hMdeg χ hcond.1 hcond.2.1
      have hYle : Real.exp (2 * k * Yval q χ η t) ≤
          Real.exp (4 * k * A * (2 : ℝ) ^ r) * Real.exp (2 * k * Smain (hScale D A r) η t χ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hk, hcond.2.2.2])
      have hU_gt : Vthr k A (r - 1) / 2 < ‖Urm1 χ‖ := by
        have hP_eq : Pblk k η t Brm1 χ =
            Urm1 χ + ∑ p ∈ Brm1, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q) := by
          unfold Pblk Urm1; rw [Finset.sum_add_distrib]
        have htri := norm_add_le (Urm1 χ) (∑ p ∈ Brm1, -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))
        rw [← hP_eq] at htri
        linarith only [hcond.2.2.1, htri, hQrm1_le χ, hVrm1_ge7]
      have hpow : 1 ≤ ((Vthr k A (r - 1) / 2) ^ (2 * m))⁻¹ * ‖Urm1 χ‖ ^ (2 * m) := by
        rw [inv_mul_eq_div, one_le_div (pow_pos hcut_pos _)]
        exact pow_le_pow_left₀ hcut_pos.le hU_gt.le _
      have hE4 : Real.exp (2 * k * Yval q χ η t) ≤
          4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * ‖EprodOf D A k η t Mbot I r χ‖ ^ 2 := by
        nlinarith only [hYle, hElb, Real.exp_pos (4 * k * A * (2 : ℝ) ^ r)]
      have hmul := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * ‖EprodOf D A k η t Mbot I r χ‖ ^ 2 by positivity)
      linarith only [hE4, hmul,
        show 4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * ((Vthr k A (r - 1) / 2) ^ (2 * m))⁻¹ *
            (‖EprodOf D A k η t Mbot I r χ‖ ^ 2 * ‖Urm1 χ‖ ^ (2 * m)) =
            (4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * ‖EprodOf D A k η t Mbot I r χ‖ ^ 2) *
              (((Vthr k A (r - 1) / 2) ^ (2 * m))⁻¹ * ‖Urm1 χ‖ ^ (2 * m)) by ring]
    · simp only [hcond, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hcut_pos.le _)) (by positivity)
  -- Apply hTB with z' = zU' = exp (hScale D A (r - 1))
  let z' := Real.exp (hScale D A (r - 1))
  let P' := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
  have hP'_eq : P' = primeIoc 0 (hScale D A (r - 1)) := by
    ext p; simp only [P', z', primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Real.exp_zero, Nat.floor_one]
    constructor <;> (rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩)
  have hz' : 2 ≤ z' := by have := Real.add_one_le_exp (hScale D A (r - 1)); dsimp [z']; linarith only [this, hhrm1_ge1]
  have hzU' : 1 ≤ z' := by linarith only [hz']
  obtain ⟨hI_sub, hI_disj, hX_len, hX_ge1, hI_bnd⟩ := IlistOf_props hD_pos hA_pos I r hrI
  have hI_sub' : ∀ J ∈ IlistOf D A I r, J ⊆ P' := by
    intro J hJ p hp; rw [hP'_eq]
    have hm := mem_primeIoc.mp (hI_sub J hJ hp)
    exact mem_primeIoc.mpr ⟨hm.1, hm.2.1, hm.2.2.trans (hScale_anti hD_pos hA_pos (Nat.sub_le r 1))⟩
  have hd_supp : ∀ p ∈ P', z' < (p : ℝ) → cU p = 0 := by
    intro p hp hgt
    have hle : (p : ℝ) ≤ z' := (Nat.le_floor_iff (by linarith only [hz'])).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    linarith only [hgt, hle]
  have hE_len := EprodOf_len hD_pos hA10 hk hk1 hrI hbot_len
  have hsupp_len : (((XlistOf D A I r).zip (MlistOf k A Mbot I r)).map (fun XM => XM.1 ^ (2 * XM.2))).prod * z' ^ m ≤ Q ^ 2 := by
    dsimp [z']; rw [← Real.exp_nat_mul]
    have hm_exp : (m : ℝ) * hScale D A (r - 1) ≤ (19 / 10 : ℝ) * D := by
      have hmul := mul_le_mul_of_nonneg_right hm_le (show 0 ≤ hScale D A (r - 1) by unfold hScale; positivity)
      have hsimp : (19 / 10 : ℝ) * A * (2 : ℝ) ^ (r - 1) * hScale D A (r - 1) = (19 / 10 : ℝ) * D := by
        unfold hScale; field_simp [hA_pos.ne', show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity]
      linarith only [hmul, hsimp]
    have heps_le : (1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D ≤ (1 / 10 : ℝ) * D := by
      have h1 : (1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hr1R : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
          nlinarith only [this]
        nlinarith only [hlogA, hr1R]
      nlinarith only [h1, hD_pos]
    have hQ2 : Real.exp (2 * D) = Q ^ 2 := by
      rw [show (2 : ℝ) * D = (2 : ℕ) * Real.log Q by simp [D], Real.exp_nat_mul, Real.exp_log (by linarith only [hQ1])]
    calc (((XlistOf D A I r).zip (MlistOf k A Mbot I r)).map (fun XM => XM.1 ^ (2 * XM.2))).prod *
            Real.exp ((m : ℝ) * hScale D A (r - 1))
        ≤ Real.exp ((1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D) *
            Real.exp ((m : ℝ) * hScale D A (r - 1)) := mul_le_mul_of_nonneg_right hE_len (Real.exp_nonneg _)
      _ = Real.exp ((1 / (1000 * Real.log A * ((r + 1 : ℕ) : ℝ) ^ 2)) * D + (m : ℝ) * hScale D A (r - 1)) :=
            (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * D) := Real.exp_le_exp.mpr (by linarith only [heps_le, hm_exp])
      _ = Q ^ 2 := hQ2
  have hTBr := (hTB hQ1 hη hη4 hz' hzU' (IlistOf D A I r) (MlistOf k A Mbot I r)
    (by simp [IlistOf, MlistOf]) hI_sub' hI_disj (XlistOf D A I r) hX_len hX_ge1 hI_bnd
    (fun p => -((k : ℂ) * pCoef1 η t p)) (fun p => -((k : ℂ) * pCoef2 η t p)) cU m
    (fun p hp => by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm (Finset.mem_filter.mp hp).2])
    (fun p hp => by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef2_norm (Finset.mem_filter.mp hp).2]; exact le_of_eq (by ring))
    hd_supp hsupp_len).2 hm_ge1
  dsimp only at hTBr
  have hB_sub : Brm1 ⊆ P' := by
    intro p hp; rw [hP'_eq]; have hm := mem_primeIoc.mp hp
    exact mem_primeIoc.mpr ⟨hm.1, Real.log_pos (by exact_mod_cast hm.1.one_lt), hm.2.2⟩
  have hU_eq : ∀ q (χ : DirichletCharacter ℂ q), ∑ p ∈ P', cU p * χ (p : ZMod q) = Urm1 χ := by
    intro q χ
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [cU, hnot, ↓reduceIte, zero_mul])]
    exact Finset.sum_congr rfl fun p hp => by simp only [cU, hp, ↓reduceIte]
  have hσ2_le : ∑ p ∈ P', ‖cU p‖ ^ 2 ≤ 3 := by
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [cU, hnot, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])]
    calc ∑ p ∈ Brm1, ‖cU p‖ ^ 2
        ≤ ∑ p ∈ Brm1, (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum; intro p hp
          have hm := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.1.pos
          simp only [cU, hp, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm hm.1, mul_pow]
          have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 ≤ (p : ℝ)⁻¹ := by
            have hp_inv : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp0]
            rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, hp_inv]
            apply Real.exp_le_exp.mpr
            have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hm.1.one_le)
            push_cast; nlinarith only [hη, hlp]
          have hk2 : k ^ 2 ≤ 1 := by nlinarith only [hk, hk1]
          nlinarith only [hk2, hrpow, show (0 : ℝ) ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ) - η)) ^ 2 by positivity]
      _ ≤ 3 := hrecip_rm1
  have hL1_le : ∑ p ∈ P', ‖cU p‖ / Real.sqrt (p : ℝ) ≤ 3 := by
    rw [← Finset.sum_subset hB_sub (fun p _ hnot => by simp only [cU, hnot, ↓reduceIte, norm_zero, zero_div])]
    calc ∑ p ∈ Brm1, ‖cU p‖ / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ Brm1, (p : ℝ)⁻¹ := by
          apply Finset.sum_le_sum; intro p hp
          have hm := mem_primeIoc.mp hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.1.pos
          simp only [cU, hp, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, pCoef1_norm hm.1]
          have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ) - η) ≤ 1 / Real.sqrt (p : ℝ) := by
            have hrhs : 1 / Real.sqrt (p : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hp0.le]
            rw [hrhs]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.1.one_le) (by linarith only [hη])
          have h2 : k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η) ≤ 1 / Real.sqrt (p : ℝ) :=
            (mul_le_of_le_one_left (by positivity) hk1).trans h1
          calc k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η) / Real.sqrt (p : ℝ)
              ≤ (1 / Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
            _ = (p : ℝ)⁻¹ := by rw [div_div, Real.mul_self_sqrt hp0.le, one_div]
      _ ≤ 3 := hrecip_rm1
  dsimp only [P'] at hU_eq hσ2_le hL1_le
  simp_rw [hU_eq] at hTBr
  -- Ratio bound ≤ exp(-6)
  have hratio_le : C2b * ((m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) +
      (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2) / (Vthr k A (r - 1) / 2) ^ 2 ≤
      Real.exp (-6) := by
    have hnum : (m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) +
        (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤
        7 * A * (2 : ℝ) ^ (r - 1) := by
      have hσnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hLnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hmσ : (m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) ≤ 6 * A * (2 : ℝ) ^ (r - 1) := by
        nlinarith only [hm_le, hσ2_le, hσnn, hA_pos, show (0 : ℝ) < (2 : ℝ) ^ (r - 1) by positivity]
      have hLsq : (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 9 := by
        nlinarith only [hL1_le, hLnn]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hmσ, hLsq, hA_big, h2ge1]
    have hden : ((k * A / (400000 * Real.log A)) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3)) ^ 2 ≤ (Vthr k A (r - 1) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV_half_lb 2
    have hr6 : (r : ℝ) ^ 6 ≤ 3000 * (2 : ℝ) ^ (r - 1) := by exact_mod_cast nat_pow6_le_two_pow r hr1
    calc _ ≤ C2b * (7 * A * (2 : ℝ) ^ (r - 1)) /
            ((k * A / (400000 * Real.log A)) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3)) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hC2b.le) (by positivity) hden
      _ = 7 * (400000 : ℝ) ^ 2 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) * ((r : ℝ) ^ 6 / (2 : ℝ) ^ (r - 1)) := by
          field_simp [hA_pos.ne', hk.ne', show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity, show (r : ℝ) ≠ 0 by positivity,
            show Real.log A ≠ 0 by linarith only [hlogA]]
      _ ≤ 7 * (400000 : ℝ) ^ 2 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) * 3000 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]; exact hr6
      _ = 7 * (400000 : ℝ) ^ 2 * 3000 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) := by ring
      _ ≤ Real.exp (-6) := hA_ratio
  have hratio_nn : 0 ≤ C2b * ((m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) +
      (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2) / (Vthr k A (r - 1) / 2) ^ 2 := by
    have : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hexp_dec : Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Real.exp (-6)) ^ m ≤ (1 / 2 : ℝ) ^ (r - 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hexp_le : 4 * k * A * (2 : ℝ) ^ r + (m : ℝ) * (-6) ≤ -((r - 1 : ℕ) : ℝ) := by
      have hrm1 : ((r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := r - 1)).le
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
      rw [h2r]; nlinarith only [hk, hk1, hm_ge, hA_big, hrm1, h2ge1]
    have h1 : Real.exp (4 * k * A * (2 : ℝ) ^ r + (m : ℝ) * (-6)) ≤ Real.exp (-((r - 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr hexp_le
    have h2 : Real.exp (-((r - 1 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (r - 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_nonneg _) h3 (r - 1))
  calc _ ≤ ((4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Vthr k A (r - 1) / 2) ^ (-((2 * m : ℕ) : ℤ))) *
            ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I r χ * (Urm1 χ) ^ m‖ ^ 2) / primCard Q :=
          div_le_div_of_nonneg_right hmarkov hpc_pos.le
    _ = 4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Vthr k A (r - 1) / 2) ^ (-((2 * m : ℕ) : ℤ)) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ χ ∈ prims q, ‖EprodOf D A k η t Mbot I r χ * (Urm1 χ) ^ m‖ ^ 2) / primCard Q) := by ring
    _ ≤ 4 * Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Vthr k A (r - 1) / 2) ^ (-((2 * m : ℕ) : ℤ)) *
          (300 * C1b * η ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) +
              (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :=
          mul_le_mul_of_nonneg_left hTBr (mul_nonneg (by positivity) (zpow_nonneg hcut_pos.le _))
    _ = 1200 * C1b * η ^ (-(k ^ 2)) *
          (Real.exp (4 * k * A * (2 : ℝ) ^ r) *
            (C2b * ((m : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ ^ 2) +
              (∑ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖cU p‖ / Real.sqrt (p : ℝ)) ^ 2) / (Vthr k A (r - 1) / 2) ^ 2) ^ m) := by
          generalize Vthr k A (r - 1) / 2 = x
          rw [zpow_neg, zpow_natCast, pow_mul, div_pow, div_eq_mul_inv]; ring
    _ ≤ 1200 * C1b * η ^ (-(k ^ 2)) * (Real.exp (4 * k * A * (2 : ℝ) ^ r) * (Real.exp (-6)) ^ m) := by
          gcongr
    _ ≤ 1200 * C1b * η ^ (-(k ^ 2)) * (1 / 2 : ℝ) ^ (r - 1) :=
          mul_le_mul_of_nonneg_left hexp_dec (by positivity)

/-- Region 3 (`Part 2`: `Δ_r > 2 * A * 2^r`) bound via `tilted_tail_shell` across Subcases 2A & 2B. -/
private lemma region3_part2_bound
    {Cgw k c C1b C2b C1sq Q η t Vhi A W_min : ℝ}
    (hCgw : 0 < Cgw) (hk : 0 < k) (hk1 : k ≤ 1) (hc : 0 < c)
    (hC1b : 0 < C1b) (hC2b : 0 < C2b) (hC1sq : 0 < C1sq)
    (hgw : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (η h t : ℝ),
      3 ≤ l → χ.IsPrimitive → 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      let b (y : ℝ) : ℝ := if |y| ≤ h then y * ∫ u in Set.Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0;
      -Real.log ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          ((b (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
          * χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re
        + Cgw * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hTB : ∀ {Q' η' z' zU' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ zU' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d : ℕ → ℂ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, zU' < (p : ℝ) → d p = 0) →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * zU' ^ m ≤ Q' ^ 2 →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let U {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, d p * χ (p : ZMod q)
      (m = 0 →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2))) ∧
      (1 ≤ m →
        (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (U χ) ^ m‖ ^ 2) / primCard Q' ≤
          300 * C1b * η' ^ (-(k ^ 2)) *
            (C2b * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m))
    (hTSQ : ∀ {Q' η' z' Xsq' : ℝ}, 1000000 ≤ Q' → 0 < η' → η' ≤ 1 / 4 → 2 ≤ z' → 1 ≤ Xsq' →
      ∀ (Ilist : List (Finset ℕ)) (Mlist : List ℕ), Ilist.length = Mlist.length →
      (∀ I ∈ Ilist, I ⊆ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime) → Ilist.Pairwise Disjoint →
      ∀ (Xlist : List ℝ) (hX_len' : Xlist.length = Ilist.length), (∀ X ∈ Xlist, 1 ≤ X) →
      (∀ (i : ℕ) (hi : i < Ilist.length), ∀ p ∈ Ilist[i], (p : ℝ) ≤ Xlist[i]'(hX_len' ▸ hi)) →
      ∀ (α β d_sq : ℕ → ℂ) (Ssq : Finset ℕ) (m : ℕ),
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖α p‖ ≤ k * (p : ℝ) ^ (-(1 / 2 : ℝ) - η')) →
      (∀ p ∈ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime, ‖β p‖ ≤ k * ((p : ℝ) ^ (-(1 / 2 : ℝ) - η')) ^ 2 / 2) →
      (∀ p ∈ Ssq, p.Prime ∧ p ∉ (Finset.Icc 2 ⌊z'⌋₊).filter Nat.Prime ∧ (p : ℝ) ≤ Xsq') →
      ((Xlist.zip Mlist).map (fun XM => XM.1 ^ (2 * XM.2))).prod * (Xsq' ^ 2) ^ m ≤ Q' ^ 2 →
      let Eprod {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
        ((Ilist.zip Mlist).map (fun IM =>
          ∑ r ∈ Finset.range (IM.2 + 1),
            (∑ p ∈ IM.1, (α p * χ (p : ZMod q) + β p * χ ((p ^ 2 : ℕ) : ZMod q))) ^ r / (r.factorial : ℂ))).prod
      let Qsq {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ Ssq, d_sq p * χ ((p ^ 2 : ℕ) : ZMod q)
      (∑ q ∈ Finset.Ioc ⌊Q' / 2⌋₊ ⌊Q'⌋₊, ∑ χ ∈ prims q, ‖Eprod χ * (Qsq χ) ^ m‖ ^ 2) / primCard Q' ≤
        300 * C1sq * η' ^ (-(k ^ 2)) * (m.factorial : ℝ) * (∑ p ∈ Ssq, ‖d_sq p‖ ^ 2) ^ m)
    {V0 : ℝ}
    (hV0_spec : ∀ (D' η' V : ℝ) (J : ℕ),
      10 ≤ D' → c / D' ≤ η' → η' ≤ 1 / 4 → V0 ≤ V → V ≤ 4 * D' →
      (4 ≤ J ∧ 2 ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(η' * D' * (J : ℝ) / V))))) →
      (∀ j < J, ¬ (4 ≤ j ∧ 2 ≤ (j : ℝ) - (-Real.log (1 - Real.exp (-(η' * D' * (j : ℝ) / V)))))) →
      max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) ≤
        Real.log V - k / 1 * (J : ℝ))
    (hW_min : ∀ W : ℝ, W_min ≤ W →
      (((Real.log W) ^ 6 / W < k ^ 6 / (704000 * C2b * Real.exp 4) ∧
        (Real.log W) ^ 2 / W < k ^ 2 / (10 * (350 + 2 * Cgw + 1))) ∧
        Real.log W / Real.sqrt W < k / 4) ∧
      max (max V0 1000) ((106 + 2 * Cgw + 1) ^ 2) ≤ W)
    (hQ1 : 1000000 ≤ Q) (hηc : c / Real.log Q ≤ η) (hη4 : η ≤ 1 / 4) (ht : |t| ≤ 100 * Real.log Q)
    (hD100 : 100 ≤ Real.log Q)
    (hD_log2 : Real.log (2 + 100 * Real.log Q) * Real.log (4 * Real.log Q) / Real.log Q < 1 / 4)
    (hD_log1 : Real.log (2 + 100 * Real.log Q) / Real.log Q < 1 / 4)
    (hA_big : max 25000 W_min ≤ A)
    {Mbot I : ℕ} (hMbot : 2 ≤ Mbot) (hMbot_le : (Mbot : ℝ) / 10 ≤ 11 * Vhi)
    (_hVhi_ge40 : 40 ≤ Vhi) (hA2I_Vhi : (40 / k) * Vhi ≤ A * (2 : ℝ) ^ I)
    (hA2I_4D : A * (2 : ℝ) ^ I ≤ 4 * Real.log Q)
    (hMdeg : ∀ j ∈ Finset.Ico 0 I, j + 3 ≤ Mdeg k A j)
    (hhI_ge1 : 1 ≤ hScale (Real.log Q) A I)
    (hsq_I : 7744 * (Real.log (4 * Real.log Q) / k) ^ 3 * Real.exp (-hScale (Real.log Q) A I) ≤ 1)
    (hbot_len : 2 * (Mbot : ℝ) * hScale (Real.log Q) A I ≤
      (1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2)) * Real.log Q) :
    let D := Real.log Q
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if Yval q χ η t < Vhi ∧
           ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
           ∃ r ≤ I,
             (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
             2 * A * (2 : ℝ) ^ r < Yval q χ η t - Smain (hScale D A r) η t χ
        then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤
      756000 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) := by
  intro D
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  have hD_pos : 0 < D := by linarith only [hD100]
  have hη : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hηc
  set D0 := D + Real.log (2 + 100 * D)
  have hD0_ge_D : D ≤ D0 := by
    have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith only [hD100])
    dsimp [D0]; linarith only [this]
  have hD0_pos : 0 < D0 := by linarith only [hD_pos, hD0_ge_D]
  have hD0_le : D0 ≤ (5 / 4 : ℝ) * D := by
    have := (div_lt_iff₀ hD_pos).mp hD_log1; dsimp [D0]; linarith only [this]
  have hA25000 : 25000 ≤ A := (le_max_left _ _).trans hA_big
  have hA_Wmin : W_min ≤ A := (le_max_right _ _).trans hA_big
  have hA10 : 10 ≤ A := by linarith only [hA25000]
  have hA_pos : 0 < A := by linarith only [hA25000]
  have hlogA2 : 2 ≤ Real.log A := by
    have heh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo; norm_num at this; exact this
    have he1 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith only [heh, Real.exp_nonneg (1 / 2 : ℝ)]
    have he2 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he1, Real.exp_nonneg (1 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ A by linarith only [he2, hA25000])
    rwa [Real.log_exp] at this
  have hA0_pos : 0 < A := hA_pos
  -- Shell index set: W ∈ Icc ⌈W_min⌉₊ ⌊A * 2^I⌋₊
  let Wlo : ℕ := ⌈W_min⌉₊
  let Whi : ℕ := ⌊A * (2 : ℝ) ^ I⌋₊
  have hWlo_ge1 : 1 ≤ Wlo := by
    have hWmin_ge : (1000 : ℝ) ≤ W_min := by
      have h := (hW_min W_min le_rfl).2
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans h
    have : (1 : ℝ) ≤ (Wlo : ℝ) := (show (1 : ℝ) ≤ W_min by linarith only [hWmin_ge]).trans (Nat.le_ceil W_min)
    exact_mod_cast this
  -- Helper Jof(W) = minJ(η * D0, W) for W > 0
  let Jof (W : ℕ) : ℕ :=
    if hW : 0 < W then minJ (η * D0) (W : ℝ) (mul_pos hη hD0_pos) (by exact_mod_cast hW) else 4
  -- Valid j_* filter for a given W
  let validJ (W : ℕ) : Finset ℕ :=
    (Finset.range W).filter fun j =>
      j ≤ I ∧
      D0 / (W : ℝ) < hScale D A j ∧
      hScale D A j ≤ (Jof W : ℝ) * (D0 / (W : ℝ))
  -- Helper: sum of Vthr k A j over j < m is ≤ (k * A / 100000) * 2^m
  have hsum_Vthr : ∀ m : ℕ, ∑ j ∈ Finset.range m, Vthr k A j ≤ (k * A / 100000) * (2 : ℝ) ^ m := by
    intro m
    have hgeo : ∑ j ∈ Finset.range m, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ']; linarith only [ih]
    calc ∑ j ∈ Finset.range m, Vthr k A j
        ≤ ∑ j ∈ Finset.range m, (k * A / 100000) * (2 : ℝ) ^ j := by
          apply Finset.sum_le_sum; intro j _
          unfold Vthr Mdeg
          have hfl : (⌊(k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3)⌋₊ : ℝ) ≤
              (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) := Nat.floor_le (by positivity)
          have hden : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 3 :=
            one_le_pow₀ (by exact_mod_cast (show 1 ≤ j + 1 by omega))
          have hdiv1 : (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) ≤
              (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j := div_le_self (by positivity) hden
          have hlog1 : (k * A / (10000 * Real.log A)) ≤ k * A / 10000 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hlogA2])
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
          nlinarith only [hfl, hdiv1, hlog1, h2nn]
      _ = (k * A / 100000) * ∑ j ∈ Finset.range m, (2 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ (k * A / 100000) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hgeo (by positivity)
  -- Pointwise cover by (W, j_*)
  have hcover_sum :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if Yval q χ η t < Vhi ∧
             ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
             ∃ r ≤ I,
               (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
               2 * A * (2 : ℝ) ^ r < Yval q χ η t - Smain (hScale D A r) η t χ
          then Real.exp (2 * k * Yval q χ η t) else 0) ≤
      ∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
        4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
          (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q,
              if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
              then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) := by
    -- Swap sums cleanly
    have hRHS_eq :
        (∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
          4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
            (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0)) =
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            ∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
              if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
              then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
                ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) := by
      have hpush : ∀ (W j_star : ℕ),
          4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
            (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) =
          ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q,
              if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
              then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
                ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0 := by
        intro W j_star
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
        split_ifs with hq
        · simp
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _
          split_ifs <;> simp
      simp_rw [hpush]
      trans (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
          then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
            ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0)
      · calc (∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W, ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
                  ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0)
            = ∑ W ∈ Finset.Icc Wlo Whi, ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, ∑ j_star ∈ validJ W,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
                  ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0 := by
              apply Finset.sum_congr rfl; intro W _; exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      · apply Finset.sum_congr rfl; intro q _
        by_cases hq : q = 0
        · simp [hq]
        · have : NeZero q := ⟨hq⟩
          simp only [hq, ↓reduceDIte]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro χ _
          rw [Finset.sum_comm]
    rw [hRHS_eq]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte]
    apply Finset.sum_le_sum; intro χ _
    by_cases hcond : Yval q χ η t < Vhi ∧
        ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
        ∃ r ≤ I,
          (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
          2 * A * (2 : ℝ) ^ r < Yval q χ η t - Smain (hScale D A r) η t χ
    · rw [ite_eq_left hcond]
      obtain ⟨hY_lt, hbot_ok, r, hrI, hgood_r, hΔ_gt⟩ := hcond
      set Δr := Yval q χ η t - Smain (hScale D A r) η t χ
      have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hΔ_pos : 0 < Δr := lt_trans (by positivity) hΔ_gt
      -- Upper bound Δr ≤ A * 2^I
      have hSmain_abs : |Smain (hScale D A r) η t χ| ≤ (11 / 40 + 1 / 100000 : ℝ) * A * (2 : ℝ) ^ I := by
        have hP_sum : Pblk k η t (primeIoc 0 (hScale D A I)) χ +
            ∑ j ∈ Finset.Ico r I, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ =
            Pblk k η t (primeIoc 0 (hScale D A r)) χ := (primeIoc_hScale_split hD_pos hA_pos hrI _).symm
        have hre_eq : (Pblk k η t (primeIoc 0 (hScale D A r)) χ).re = k * Smain (hScale D A r) η t χ := by
          unfold Pblk Smain
          have hfac : (∑ p ∈ primeIoc 0 (hScale D A r),
              (-((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q) + -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))) =
              (k : ℂ) * (-(∑ p ∈ primeIoc 0 (hScale D A r),
                (pCoef1 η t p * χ (p : ZMod q) + pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))) := by
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro p _; ring
          rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hk_abs : k * |Smain (hScale D A r) η t χ| ≤ (Mbot : ℝ) / 10 + ∑ j ∈ Finset.Ico r I, Vthr k A j := by
          calc k * |Smain (hScale D A r) η t χ|
              = |k * Smain (hScale D A r) η t χ| := by rw [abs_mul, abs_of_pos hk]
            _ = |(Pblk k η t (primeIoc 0 (hScale D A r)) χ).re| := by rw [hre_eq]
            _ ≤ ‖Pblk k η t (primeIoc 0 (hScale D A r)) χ‖ := Complex.abs_re_le_norm _
            _ ≤ ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ +
                ‖∑ j ∈ Finset.Ico r I, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ := by
                rw [← hP_sum]; exact norm_add_le _ _
            _ ≤ (Mbot : ℝ) / 10 + ∑ j ∈ Finset.Ico r I, Vthr k A j := by
                exact add_le_add hbot_ok ((norm_sum_le _ _).trans (Finset.sum_le_sum hgood_r))
        have hsub_rng : ∑ j ∈ Finset.Ico r I, Vthr k A j ≤ (k * A / 100000) * (2 : ℝ) ^ I :=
          (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun _ _ _ => by unfold Vthr; positivity)).trans (hsum_Vthr I)
        have h11 : (Mbot : ℝ) / 10 ≤ (11 / 40 : ℝ) * k * A * (2 : ℝ) ^ I := by
          have h1 : 40 * Vhi ≤ k * (A * (2 : ℝ) ^ I) := by
            have := (div_le_iff₀ hk).mp (show 40 * Vhi / k ≤ A * (2 : ℝ) ^ I by
              linarith only [hA2I_Vhi, show (40 / k) * Vhi = 40 * Vhi / k by ring])
            linarith only [this]
          nlinarith only [hMbot_le, h1]
        have htot : k * |Smain (hScale D A r) η t χ| ≤ k * ((11 / 40 + 1 / 100000 : ℝ) * A * (2 : ℝ) ^ I) := by
          linarith only [hk_abs, hsub_rng, h11,
            show k * ((11 / 40 + 1 / 100000 : ℝ) * A * (2 : ℝ) ^ I) =
              (11 / 40 : ℝ) * k * A * (2 : ℝ) ^ I + (k * A / 100000) * (2 : ℝ) ^ I by ring]
        exact le_of_mul_le_mul_left htot hk
      have hΔ_le : Δr ≤ A * (2 : ℝ) ^ I := by
        have hVhi_le : Vhi ≤ (1 / 40 : ℝ) * A * (2 : ℝ) ^ I := by
          have h1 : 40 * Vhi ≤ k * (A * (2 : ℝ) ^ I) := by
            have := (div_le_iff₀ hk).mp (show 40 * Vhi / k ≤ A * (2 : ℝ) ^ I by
              linarith only [hA2I_Vhi, show (40 / k) * Vhi = 40 * Vhi / k by ring])
            linarith only [this]
          nlinarith only [h1, hk1, show (0 : ℝ) ≤ A * (2 : ℝ) ^ I by positivity]
        have hneg := (abs_le.mp hSmain_abs).1
        dsimp [Δr]; linarith only [hY_lt, hVhi_le, hneg, show (0 : ℝ) ≤ A * (2 : ℝ) ^ I by positivity]
      let W0 : ℕ := ⌊Δr⌋₊
      have hW0_le_Δ : (W0 : ℝ) ≤ Δr := Nat.floor_le hΔ_pos.le
      have hΔ_lt_W0 : Δr < (W0 : ℝ) + 1 := Nat.lt_floor_add_one Δr
      have hW0_gt : (3 / 2 : ℝ) * A * (2 : ℝ) ^ r < (W0 : ℝ) := by
        nlinarith only [hΔ_gt, hΔ_lt_W0, hA25000, h2r_ge1]
      have hW0_mem : W0 ∈ Finset.Icc Wlo Whi := by
        rw [Finset.mem_Icc]
        constructor
        · have hceil : (Wlo : ℝ) < W_min + 1 := Nat.ceil_lt_add_one (by
            have h := (hW_min W_min le_rfl).2
            have : (1000 : ℝ) ≤ W_min := ((le_max_right _ _).trans (le_max_left _ _)).trans h
            linarith only [this])
          have hlt : (Wlo : ℝ) < (W0 : ℝ) := by nlinarith only [hceil, hA_Wmin, hA25000, h2r_ge1, hW0_gt]
          exact_mod_cast hlt.le
        · exact (Nat.le_floor_iff (by positivity)).mpr (hW0_le_Δ.trans hΔ_le)
      have hW0_pos_nat : 0 < W0 := Nat.lt_of_lt_of_le Nat.zero_lt_one (hWlo_ge1.trans (Finset.mem_Icc.mp hW0_mem).1)
      have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0_pos_nat
      let J0 : ℕ := Jof W0
      have hJ0_eq : J0 = minJ (η * D0) (W0 : ℝ) (mul_pos hη hD0_pos) hW0_pos := by simp [J0, Jof, hW0_pos_nat]
      have hJ0_ge4 : 4 ≤ J0 := by rw [hJ0_eq]; exact (minJ_spec (mul_pos hη hD0_pos) hW0_pos).1
      let w0 := D0 / (W0 : ℝ)
      let h0 := (J0 : ℝ) * w0
      have hh0_gt_hI : hScale D A I < h0 := by
        have hJ4R : (4 : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hJ0_ge4
        have hW0_le_I : (W0 : ℝ) ≤ A * (2 : ℝ) ^ I := hW0_le_Δ.trans hΔ_le
        have h1 : D / (A * (2 : ℝ) ^ I) ≤ D0 / (W0 : ℝ) :=
          div_le_div₀ hD0_pos.le hD0_ge_D hW0_pos hW0_le_I
        unfold hScale; dsimp [h0, w0]
        nlinarith only [h1, hJ4R, show (0 : ℝ) < D / (A * (2 : ℝ) ^ I) by positivity]
      -- Pick j_star ∈ validJ W0 covering both Subcases 2A & 2B
      have hex_jstar : ∃ j_star ∈ validJ W0,
          (W0 : ℝ) - (W0 : ℝ) / (10 * (J0 : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ ∧
          Real.exp (2 * k * Yval q χ η t) ≤
            4 * Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (J0 : ℝ)))) *
              ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 := by
        by_cases h2A : hScale D A r ≤ h0
        · -- Subcase 2A: j_star = r
          have hw0_lt : w0 < hScale D A r := by
            dsimp [w0]; unfold hScale
            rw [div_lt_div_iff₀ hW0_pos (by positivity)]
            have hA2r_pos : 0 < A * (2 : ℝ) ^ r := by positivity
            nlinarith only [hD0_le, hW0_gt, hD_pos, hA2r_pos]
          have hr_lt_W0 : r < W0 := by
            have h2r_lt : (2 : ℝ) ^ r < (W0 : ℝ) := by
              nlinarith only [hW0_gt, hA25000, h2r_ge1]
            have hlt_r : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
            exact_mod_cast (hlt_r.trans h2r_lt)
          refine ⟨r, ?_, ?_, ?_⟩
          · dsimp only [validJ]; rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hr_lt_W0, hrI, hw0_lt, ?_⟩
            simpa [h0, w0, ← hJ0_eq] using h2A
          · have hnn : (0 : ℝ) ≤ (W0 : ℝ) / (10 * (J0 : ℝ)) := by positivity
            linarith only [hW0_le_Δ, hnn]
          · have hMdeg_r : ∀ j ∈ Finset.Ico r I, j + 3 ≤ Mdeg k A j :=
              fun j hj => hMdeg j (Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hj).2⟩)
            have hElb := EprodOf_lower hD_pos hA_pos hk hrI hMbot hMdeg_r χ hbot_ok hgood_r
            have hYle : Real.exp (2 * k * Yval q χ η t) ≤
                Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (J0 : ℝ)))) *
                  Real.exp (2 * k * Smain (hScale D A r) η t χ) := by
              rw [← Real.exp_add]
              have hnn : (0 : ℝ) ≤ (W0 : ℝ) / (10 * (J0 : ℝ)) := by positivity
              exact Real.exp_le_exp.mpr (by nlinarith only [hk, hΔ_lt_W0, hnn])
            nlinarith only [hYle, hElb, Real.exp_pos (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (J0 : ℝ))))]
        · -- Subcase 2B: h0 < hScale D A r
          push Not at h2A
          have hex : ∃ j : ℕ, hScale D A j ≤ h0 := ⟨I, hh0_gt_hI.le⟩
          let j_star := Nat.find hex
          have hjs_le : hScale D A j_star ≤ h0 := Nat.find_spec hex
          have hjs_le_I : j_star ≤ I := Nat.find_min' hex hh0_gt_hI.le
          have hr_lt_js : r < j_star := by
            by_contra hle; push Not at hle
            have h1 := hScale_anti hD_pos hA_pos hle
            linarith only [h1, hjs_le, h2A]
          have hjs_pos : 1 ≤ j_star := by omega
          have hprev_gt : h0 < hScale D A (j_star - 1) :=
            lt_of_not_ge (Nat.find_min hex (show j_star - 1 < j_star by omega))
          have hprev_eq : hScale D A (j_star - 1) = 2 * hScale D A j_star := by
            unfold hScale
            have hpow : (2 : ℝ) ^ j_star = 2 * (2 : ℝ) ^ (j_star - 1) := by
              conv_lhs => rw [show j_star = (j_star - 1) + 1 by omega, pow_succ']
            rw [hpow]; field_simp [hA_pos.ne', show (2 : ℝ) ^ (j_star - 1) ≠ 0 by positivity]
          have hw0_lt_js : w0 < hScale D A j_star := by
            have hJ4R : (4 : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hJ0_ge4
            have hw0_pos : 0 < w0 := div_pos hD0_pos hW0_pos
            dsimp [h0] at hprev_gt; rw [hprev_eq] at hprev_gt
            nlinarith only [hJ4R, hw0_pos, hprev_gt]
          have hjs_lt_W0 : j_star < W0 := by
            have h2js_lt : (2 : ℝ) ^ j_star < (W0 : ℝ) := by
              dsimp [w0] at hw0_lt_js; unfold hScale at hw0_lt_js
              have hcross := (div_lt_div_iff₀ hW0_pos (by positivity)).mp hw0_lt_js
              have h2nn : (0 : ℝ) < (2 : ℝ) ^ j_star := by positivity
              have h1 : D * (A * (2 : ℝ) ^ j_star) ≤ D0 * (A * (2 : ℝ) ^ j_star) :=
                mul_le_mul_of_nonneg_right hD0_ge_D (by positivity)
              have h2 : A * (2 : ℝ) ^ j_star < (W0 : ℝ) :=
                lt_of_mul_lt_mul_left (h1.trans_lt hcross) hD_pos.le
              nlinarith only [h2, hA25000, h2nn]
            have hlt_js : (j_star : ℝ) < (2 : ℝ) ^ j_star := by exact_mod_cast (Nat.lt_two_pow_self (n := j_star))
            exact_mod_cast (hlt_js.trans h2js_lt)
          -- Bound |Smain(h_r) - Smain(h_{j_star})| ≤ W0 / (10 * J0)
          have hdiff_Smain : |Smain (hScale D A r) η t χ - Smain (hScale D A j_star) η t χ| ≤
              (W0 : ℝ) / (10 * (J0 : ℝ)) := by
            have hP_diff : Pblk k η t (primeIoc 0 (hScale D A r)) χ - Pblk k η t (primeIoc 0 (hScale D A j_star)) χ =
                ∑ j ∈ Finset.Ico r j_star, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ := by
              have h1 := primeIoc_hScale_split hD_pos hA_pos hr_lt_js.le
                (fun p => -((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q) + -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))
              change Pblk k η t (primeIoc 0 (hScale D A r)) χ =
                Pblk k η t (primeIoc 0 (hScale D A j_star)) χ +
                  ∑ j ∈ Finset.Ico r j_star, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ at h1
              rw [h1]; ring
            have hre_of : ∀ s : ℕ, (Pblk k η t (primeIoc 0 (hScale D A s)) χ).re = k * Smain (hScale D A s) η t χ := by
              intro s; unfold Pblk Smain
              have hfac : (∑ p ∈ primeIoc 0 (hScale D A s),
                  (-((k : ℂ) * pCoef1 η t p) * χ (p : ZMod q) + -((k : ℂ) * pCoef2 η t p) * χ ((p ^ 2 : ℕ) : ZMod q))) =
                  (k : ℂ) * (-(∑ p ∈ primeIoc 0 (hScale D A s),
                    (pCoef1 η t p * χ (p : ZMod q) + pCoef2 η t p * χ ((p ^ 2 : ℕ) : ZMod q)))) := by
                rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl; intro p _; ring
              rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hk_diff : k * |Smain (hScale D A r) η t χ - Smain (hScale D A j_star) η t χ| ≤
                (k * A / 100000) * (2 : ℝ) ^ j_star := by
              calc k * |Smain (hScale D A r) η t χ - Smain (hScale D A j_star) η t χ|
                  = |k * (Smain (hScale D A r) η t χ - Smain (hScale D A j_star) η t χ)| := by
                    rw [abs_mul, abs_of_pos hk]
                _ = |(∑ j ∈ Finset.Ico r j_star, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ).re| := by
                    rw [mul_sub, ← hre_of r, ← hre_of j_star, ← Complex.sub_re, hP_diff]
                _ ≤ ‖∑ j ∈ Finset.Ico r j_star, Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ∑ j ∈ Finset.Ico r j_star, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ j ∈ Finset.Ico r j_star, Vthr k A j :=
                    Finset.sum_le_sum fun j hj => hgood_r j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                      lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hjs_le_I⟩)
                _ ≤ ∑ j ∈ Finset.range j_star, Vthr k A j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                      (fun _ _ _ => by unfold Vthr; positivity)
                _ ≤ (k * A / 100000) * (2 : ℝ) ^ j_star := hsum_Vthr j_star
            have hA2js_lt : A * (2 : ℝ) ^ j_star < 2 * (W0 : ℝ) / (J0 : ℝ) := by
              rw [hprev_eq] at hprev_gt
              unfold hScale at hprev_gt; dsimp [h0, w0] at hprev_gt
              have h1 : (J0 : ℝ) * (D / (W0 : ℝ)) < 2 * (D / (A * (2 : ℝ) ^ j_star)) :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD0_ge_D hW0_pos.le) (by positivity)) hprev_gt
              have hrew1 : (J0 : ℝ) * (D / (W0 : ℝ)) = D * ((J0 : ℝ) / (W0 : ℝ)) := by ring
              have hrew2 : 2 * (D / (A * (2 : ℝ) ^ j_star)) = D * (2 / (A * (2 : ℝ) ^ j_star)) := by ring
              rw [hrew1, hrew2] at h1
              have h2 := lt_of_mul_lt_mul_left h1 hD_pos.le
              have hcross := (div_lt_div_iff₀ hW0_pos (by positivity)).mp h2
              rw [lt_div_iff₀ (by positivity)]; linarith only [hcross]
            have hdiv_k : |Smain (hScale D A r) η t χ - Smain (hScale D A j_star) η t χ| ≤
                (1 / 100000 : ℝ) * (A * (2 : ℝ) ^ j_star) :=
              le_of_mul_le_mul_left (by linarith only [hk_diff, show k * ((1 / 100000 : ℝ) * (A * (2 : ℝ) ^ j_star)) = (k * A / 100000) * (2 : ℝ) ^ j_star by ring]) hk
            have hrew3 : (W0 : ℝ) / (10 * (J0 : ℝ)) = (1 / 10 : ℝ) * ((W0 : ℝ) / (J0 : ℝ)) := by ring
            have hrew4 : 2 * (W0 : ℝ) / (J0 : ℝ) = 2 * ((W0 : ℝ) / (J0 : ℝ)) := by ring
            nlinarith only [hdiv_k, hA2js_lt, hrew3, hrew4, show (0 : ℝ) ≤ (W0 : ℝ) / (J0 : ℝ) by positivity]
          have hgood_js : ∀ j ∈ Finset.Ico j_star I,
              ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j :=
            fun j hj => hgood_r j (Finset.mem_Ico.mpr ⟨le_trans hr_lt_js.le (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩)
          refine ⟨j_star, ?_, ?_, ?_⟩
          · dsimp only [validJ]; rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hjs_lt_W0, hjs_le_I, hw0_lt_js, ?_⟩
            simpa [h0, w0, ← hJ0_eq] using hjs_le
          · have habs := abs_le.mp hdiff_Smain
            have hW0_Δ' : (W0 : ℝ) ≤ Yval q χ η t - Smain (hScale D A r) η t χ := hW0_le_Δ
            linarith only [hW0_Δ', habs.1]
          · have hMdeg_js : ∀ j ∈ Finset.Ico j_star I, j + 3 ≤ Mdeg k A j :=
              fun j hj => hMdeg j (Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hj).2⟩)
            have hElb := EprodOf_lower hD_pos hA_pos hk hjs_le_I hMbot hMdeg_js χ hbot_ok hgood_js
            have habs := abs_le.mp hdiff_Smain
            have hΔ_W0' : Yval q χ η t - Smain (hScale D A r) η t χ < (W0 : ℝ) + 1 := hΔ_lt_W0
            have hYle : Real.exp (2 * k * Yval q χ η t) ≤
                Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (J0 : ℝ)))) *
                  Real.exp (2 * k * Smain (hScale D A j_star) η t χ) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith only [hk, hΔ_W0', habs.2])
            nlinarith only [hYle, hElb, Real.exp_pos (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (J0 : ℝ))))]
      obtain ⟨j_star, hj_mem, hΔ_js, hY_js⟩ := hex_jstar
      have hterm_le :
          Real.exp (2 * k * Yval q χ η t) ≤
          ∑ j_s ∈ validJ W0,
            if (W0 : ℝ) - (W0 : ℝ) / (10 * (Jof W0 : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_s) η t χ
            then 4 * Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (Jof W0 : ℝ)))) *
              ‖EprodOf D A k η t Mbot I j_s χ‖ ^ 2 else 0 := by
        calc Real.exp (2 * k * Yval q χ η t)
            ≤ if (W0 : ℝ) - (W0 : ℝ) / (10 * (Jof W0 : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
              then 4 * Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (Jof W0 : ℝ)))) *
                ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0 := by
                simp only [J0] at hΔ_js hY_js; simp only [hΔ_js, ↓reduceIte]; exact hY_js
          _ ≤ _ := Finset.single_le_sum
                (f := fun j_s => if (W0 : ℝ) - (W0 : ℝ) / (10 * (Jof W0 : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_s) η t χ
                  then 4 * Real.exp (2 * k * ((W0 : ℝ) + 1 + (W0 : ℝ) / (10 * (Jof W0 : ℝ)))) *
                    ‖EprodOf D A k η t Mbot I j_s χ‖ ^ 2 else 0)
                (fun _ _ => by split_ifs <;> positivity) hj_mem
      exact hterm_le.trans (Finset.single_le_sum
        (f := fun W => ∑ j_s ∈ validJ W,
          if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_s) η t χ
          then 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
            ‖EprodOf D A k η t Mbot I j_s χ‖ ^ 2 else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hW0_mem)
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- Bound each (W, j_star) via tilted_tail_shell
  have hpair_bnd : ∀ W ∈ Finset.Icc Wlo Whi, ∀ j_star ∈ validJ W,
      4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
        ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
            then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) / primCard Q) ≤
      1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by
    intro W hW j_star hj_mem
    have hW1 : 1 ≤ W := hWlo_ge1.trans (Finset.mem_Icc.mp hW).1
    have hW0_nat : 0 < W := Nat.lt_of_lt_of_le Nat.zero_lt_one hW1
    have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW1
    set J := Jof W
    have hJ_eq : J = minJ (η * D0) (W : ℝ) (mul_pos hη hD0_pos) hW_pos := by simp [J, Jof, hW0_nat]
    have hW_ge_Wmin : W_min ≤ (W : ℝ) := (Nat.le_ceil W_min).trans (by exact_mod_cast (Finset.mem_Icc.mp hW).1)
    have hW_le_4D : (W : ℝ) ≤ 4 * D :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hW).2).trans (Nat.floor_le (by positivity))).trans hA2I_4D
    obtain ⟨⟨⟨hW_log6, hW_log2⟩, hW_log1⟩, hW_const⟩ := hW_min (W : ℝ) hW_ge_Wmin
    have hW_ge_V0 : V0 ≤ (W : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hW_const
    have hW_ge_1000 : (1000 : ℝ) ≤ (W : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hW_const
    have hW_c : (106 + 2 * Cgw + 1) ^ 2 ≤ (W : ℝ) := (le_max_right _ _).trans hW_const
    dsimp only [validJ] at hj_mem
    obtain ⟨_, hjs_le_I, hw_lt_js, hjs_le_h⟩ := Finset.mem_filter.mp hj_mem
    have hJ_spec : 4 ≤ J ∧ (2 : ℝ) ≤ (J : ℝ) - (-Real.log (1 - Real.exp (-(η * D0 * (J : ℝ) / (W : ℝ))))) := by
      rw [hJ_eq]; exact minJ_spec (mul_pos hη hD0_pos) hW_pos
    have hJ4 : 4 ≤ J := hJ_spec.1
    have hJ_H : H (η * D0 * (J : ℝ) / (W : ℝ)) ≤ (J : ℝ) - 2 := by unfold H; linarith only [hJ_spec.2]
    have hSWA_W : max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15) ≤
        Real.log (W : ℝ) - k * (J : ℝ) := by
      have hηD0 : c / D0 ≤ η := (div_le_div_of_nonneg_left hc.le hD_pos hD0_ge_D).trans hηc
      have hW_4D0 : (W : ℝ) ≤ 4 * D0 := by linarith only [hW_le_4D, hD0_ge_D]
      have hmin' : ∀ j < J, ¬ (4 ≤ j ∧ (2 : ℝ) ≤ (j : ℝ) - (-Real.log (1 - Real.exp (-(η * D0 * (j : ℝ) / (W : ℝ)))))) := by
        rw [hJ_eq]; exact fun j hj => minJ_min (mul_pos hη hD0_pos) hW_pos hj
      simpa using hV0_spec D0 η (W : ℝ) J (by linarith only [hD100, hD0_ge_D]) hηD0 hη4 hW_ge_V0 hW_4D0 hJ_spec hmin'
    have hJ_le_log : (J : ℝ) ≤ Real.log (W : ℝ) / k := by
      rw [le_div_iff₀ hk]; linarith only [le_max_left (1 : ℝ) (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15), hSWA_W]
    have hJ_rt : (J : ℝ) < Real.sqrt (W : ℝ) / 4 := by
      have hlog1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hW_pos)).mp hW_log1
      have hmul := mul_le_mul_of_nonneg_left hJ_le_log hk.le
      rw [mul_div_cancel₀ _ hk.ne'] at hmul
      nlinarith only [hmul, hlog1, hk]
    have hhstar1 : 1 ≤ hScale D A j_star := hhI_ge1.trans (hScale_anti hD_pos hA_pos hjs_le_I)
    have hsq_small : 7744 * (J : ℝ) ^ 3 * Real.exp (-hScale D A j_star) ≤ 1 := by
      have hJ_4D : (J : ℝ) ≤ Real.log (4 * D) / k :=
        hJ_le_log.trans (div_le_div_of_nonneg_right (Real.log_le_log hW_pos hW_le_4D) hk.le)
      have hlog4D_nn : 0 ≤ Real.log (4 * D) := Real.log_nonneg (by linarith only [hD100])
      have hexp_le : Real.exp (-hScale D A j_star) ≤ Real.exp (-hScale D A I) :=
        Real.exp_le_exp.mpr (neg_le_neg (hScale_anti hD_pos hA_pos hjs_le_I))
      calc 7744 * (J : ℝ) ^ 3 * Real.exp (-hScale D A j_star)
          ≤ 7744 * (Real.log (4 * D) / k) ^ 3 * Real.exp (-hScale D A I) := by gcongr
        _ ≤ 1 := hsq_I
    let ε0 : ℝ := 1 / (1000 * Real.log A * ((j_star + 1 : ℕ) : ℝ) ^ 2)
    have hε0_nn : 0 ≤ ε0 := by dsimp [ε0]; positivity
    have hε0_le : ε0 ≤ 1 / 100 := by
      dsimp [ε0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ ((j_star + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ j_star + 1 by omega))
      nlinarith only [hlogA2, h1]
    have hε_logW : ε0 * Real.log (W : ℝ) ≤ 1 / 100 := by
      have hsqrt_le : Real.sqrt (W : ℝ) ≤ A * (2 : ℝ) ^ j_star := by
        have h1 : hScale D A j_star ≤ (J : ℝ) * (D0 / (W : ℝ)) := by simpa [J] using hjs_le_h
        unfold hScale at h1
        have h2 : (J : ℝ) * (D0 / (W : ℝ)) ≤ (5 / 16 : ℝ) * D / Real.sqrt (W : ℝ) := by
          have hsqW : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hW_pos.le
          have hmul : (J : ℝ) * D0 ≤ (5 / 16 : ℝ) * D * Real.sqrt (W : ℝ) := by
            nlinarith only [hJ_rt, hD0_le, hD_pos, hD0_pos, Real.sqrt_pos.mpr hW_pos]
          rw [mul_div_assoc', div_le_div_iff₀ hW_pos (Real.sqrt_pos.mpr hW_pos)]
          calc (J : ℝ) * D0 * Real.sqrt (W : ℝ)
              ≤ (5 / 16 : ℝ) * D * Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) :=
                mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
            _ = (5 / 16 : ℝ) * D * (W : ℝ) := by rw [mul_assoc, hsqW]
        have h3 := h1.trans h2
        have hcross := (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hW_pos)).mp h3
        nlinarith only [hcross, hD_pos, show (0 : ℝ) < A * (2 : ℝ) ^ j_star by positivity]
      have hW_le_pow : (W : ℝ) ≤ A ^ 2 * ((2 : ℝ) ^ j_star) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt hW_pos.le, mul_pow] at hsq
      have hlogW_le : Real.log (W : ℝ) ≤ 2 * Real.log A + 2 * ((j_star + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hW_pos hW_le_pow
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
        have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        push_cast at h1 ⊢
        nlinarith only [h1, hlog2_lt, show (0 : ℝ) ≤ (j_star : ℝ) by positivity]
      have h1 : (1 : ℝ) ≤ ((j_star + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j_star + 1 by omega)
      have h2 : ε0 * (2 * Real.log A) ≤ 2 / 1000 := by
        dsimp [ε0]
        have hrew : 1 / (1000 * Real.log A * ((j_star + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.log A) =
            2 / (1000 * ((j_star + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp [show Real.log A ≠ 0 by linarith only [hlogA2], show ((j_star + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [h1]
      have h3 : ε0 * (2 * ((j_star + 1 : ℕ) : ℝ)) ≤ 2 / 2000 := by
        dsimp [ε0]
        have hrew : 1 / (1000 * Real.log A * ((j_star + 1 : ℕ) : ℝ) ^ 2) * (2 * ((j_star + 1 : ℕ) : ℝ)) =
            2 / (1000 * Real.log A * ((j_star + 1 : ℕ) : ℝ)) := by
          field_simp [show Real.log A ≠ 0 by linarith only [hlogA2], show ((j_star + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hlogA2, h1]
      nlinarith only [mul_le_mul_of_nonneg_left hlogW_le hε0_nn, h2, h3]
    obtain ⟨hI_sub, hI_disj, hX_len, hX_ge1, hI_bnd⟩ := IlistOf_props hD_pos hA_pos I j_star hjs_le_I
    have hE_len := EprodOf_len hD_pos hA10 hk hk1 hjs_le_I hbot_len
    have htt := tilted_tail_shell hCgw hk hk1 hC1b hC2b hC1sq hgw hTB hTSQ hQ1 hη hη4 ht hD100 hD_log2 hD_log1
      (IlistOf D A I j_star) (MlistOf k A Mbot I j_star) (by simp [IlistOf, MlistOf])
      hI_sub hI_disj (XlistOf D A I j_star) hX_len hX_ge1 hI_bnd
      hε0_nn hε0_le hE_len hW_ge_1000 hW_le_4D hε_logW hW_log6 hW_log2 hW_log1 hW_c
      hhstar1 hw_lt_js (by simpa [J] using hjs_le_h) hsq_small hJ4 hJ_H hSWA_W
    calc 4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (J : ℝ)))) *
          ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q,
              if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
              then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) / primCard Q)
        = 4 * (Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (J : ℝ)))) *
            ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (J : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) / primCard Q)) := by ring
      _ ≤ 4 * (300 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) :=
            mul_le_mul_of_nonneg_left htt (by norm_num)
      _ = 1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) := by ring
  -- Sum over W ∈ Icc Wlo Whi and j_star ∈ validJ W
  calc _ ≤ (∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
            4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
              (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
                if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
                ∑ χ ∈ prims q,
                  if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                  then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0)) / primCard Q :=
          div_le_div_of_nonneg_right hcover_sum hpc_pos.le
    _ = ∑ W ∈ Finset.Icc Wlo Whi, ∑ j_star ∈ validJ W,
          4 * Real.exp (2 * k * ((W : ℝ) + 1 + (W : ℝ) / (10 * (Jof W : ℝ)))) *
            ((∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
              if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
              ∑ χ ∈ prims q,
                if (W : ℝ) - (W : ℝ) / (10 * (Jof W : ℝ)) ≤ Yval q χ η t - Smain (hScale D A j_star) η t χ
                then ‖EprodOf D A k η t Mbot I j_star χ‖ ^ 2 else 0) / primCard Q) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro W _
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro j_star _; ring
    _ ≤ ∑ W ∈ Finset.Icc Wlo Whi, ∑ _j_star ∈ validJ W,
          1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ)) :=
          Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun j_star hj => hpair_bnd W hW j_star hj
    _ ≤ ∑ W ∈ Finset.Icc Wlo Whi,
          1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * (315 / (W : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro W hW
          have hcard : ((validJ W).card : ℝ) ≤ (W : ℝ) := by
            have h1 : (validJ W).card ≤ (Finset.range W).card := Finset.card_filter_le _ _
            rw [Finset.card_range] at h1; exact_mod_cast h1
          have hW1 : 1 ≤ W := hWlo_ge1.trans (Finset.mem_Icc.mp hW).1
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : ((validJ W).card : ℝ) *
              (1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) ≤
              (W : ℝ) *
              (1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (W : ℝ) *
              (1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) =
              (1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2))) *
                ((W : ℝ) * ((W : ℝ) + 1) * Real.exp (-2 * Real.sqrt (W : ℝ))) := by ring
          exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (exp_neg_two_sqrt_sq_le W hW1) (by positivity))
    _ = 1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) * (315 * ∑ W ∈ Finset.Icc Wlo Whi, (1 : ℝ) / (W : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro W _; ring
    _ ≤ 756000 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) := by
          have hsub : Finset.Icc Wlo Whi ⊆ Finset.Icc 1 Whi := fun W hW =>
            Finset.mem_Icc.mpr ⟨hWlo_ge1.trans (Finset.mem_Icc.mp hW).1, (Finset.mem_Icc.mp hW).2⟩
          have hsum2 : ∑ W ∈ Finset.Icc Wlo Whi, (1 : ℝ) / (W : ℝ) ^ 2 ≤ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc Whi)
          have hpos : 0 ≤ 1200 * max C1b C1sq * Real.exp (2 * k) * η ^ (-(k ^ 2)) := by positivity
          nlinarith only [hsum2, hpos]

end Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux

namespace Conjectures.NegMoments

open Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux

/-- Flagship target `L-neg-moments-critical-endpoint-dirichlet-moment` (Theorem 1.2(i)):
Sharp all-conductor critical negative moment bound `≪_{k,c} η^{-k²}` through `k = 1` under
Dirichlet GRH. -/
theorem CriticalEndpointDirichletMoment :
    letI := Classical.propDecidable;
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ k c : ℝ, 0 < k → k ≤ 1 → 0 < c →
      ∃ C Q0 : ℝ, 0 < C ∧ 10 ≤ Q0 ∧ ∀ Q η t : ℝ,
        Q0 ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 → |t| ≤ 100 * Real.log Q →
        let primCard : ℝ := ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ);
        (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)))
          / primCard ≤ C * η ^ (-(k ^ 2)) := by
  classical
  intro hGRH k c hk hk1 hc
  obtain ⟨Cgw, hCgw, hgw⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨C_hi, Q_hi, C_ht, hC_hi10, hQ_hi1, hC_ht, h_ht⟩ := high_tail_bound hGRH hk hk1 hc
  obtain ⟨C1b, C2b, hC1b, hC2b, hTB⟩ := tilted_block_moment hk
  obtain ⟨C1sq, hC1sq, hTSQ⟩ := tilted_disjoint_sq_moment hk
  let C1_tt : ℝ := max 1 (Real.log (max 1 (45000000 * C2b)) + (7 * (Real.log (7 / k) + 1) + k) + 15)
  have hSWA := (Conjectures.NegMoments.ShortWindowStoppingAlgebra).2 k 1 c C1_tt hk zero_lt_one le_rfl hc
  have hρ : k / 1 ≤ 1 := by simpa using hk1
  obtain ⟨V0, _hV0_ge1, hV0_spec⟩ := hSWA.1 hρ
  -- Choose W_min for tilted_tail_shell
  have ht_log6W : Filter.Tendsto (fun W : ℝ => (Real.log W) ^ 6 / W) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
  have ht_log2W : Filter.Tendsto (fun W : ℝ => (Real.log W) ^ 2 / W) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have ht_log1W : Filter.Tendsto (fun W : ℝ => Real.log W / Real.sqrt W) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsc := (hlog.comp Real.tendsto_sqrt_atTop).const_mul 2
    rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with W hW
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]; rw [Real.log_sqrt hW.le]; ring
  have hevW := ((((ht_log6W.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 6 / (704000 * C2b * Real.exp 4) by positivity))).and
    (ht_log2W.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 2 / (10 * (350 + 2 * Cgw + 1)) by positivity)))).and
    (ht_log1W.eventually (gt_mem_nhds (show (0 : ℝ) < k / 4 by positivity)))).and
    (Filter.eventually_ge_atTop (max (max V0 1000) ((106 + 2 * Cgw + 1) ^ 2))))
  obtain ⟨W_min, hW_min⟩ := Filter.eventually_atTop.mp hevW
  -- Choose fixed large constant A depending only on k, C2b, W_min
  have ht_log1A : Filter.Tendsto (fun A : ℝ => Real.log A / A) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hevA := ((ht_log1A.eventually (gt_mem_nhds (show (0 : ℝ) < k / 6000000 by positivity))).and
    (ht_log2W.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 2 * Real.exp (-6) / (7 * (400000 : ℝ) ^ 2 * 3000 * C2b) by positivity)))).and
    (Filter.eventually_ge_atTop (max 25000 W_min))
  obtain ⟨A, hA_spec⟩ := Filter.eventually_atTop.mp hevA
  obtain ⟨⟨hA_log1, hA_log2⟩, hA_big⟩ := hA_spec A le_rfl
  have hA25000 : 25000 ≤ A := (le_max_left _ _).trans hA_big
  have hA_pos : 0 < A := by linarith only [hA25000]
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith only [hA25000])
  have hc0_big : 600 ≤ k * A / (10000 * Real.log A) := by
    have h1 := (div_lt_iff₀ hA_pos).mp hA_log1
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h1]
  have hA_ratio : 7 * (400000 : ℝ) ^ 2 * 3000 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) ≤ Real.exp (-6) := by
    have h1 := (div_lt_iff₀ hA_pos).mp hA_log2
    have hKpos : (0 : ℝ) < 7 * (400000 : ℝ) ^ 2 * 3000 * C2b := by positivity
    have h2 : 7 * (400000 : ℝ) ^ 2 * 3000 * C2b * ((Real.log A) ^ 2 / (k ^ 2 * A)) =
        (7 * (400000 : ℝ) ^ 2 * 3000 * C2b / k ^ 2) * ((Real.log A) ^ 2 / A) := by ring
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_left hA_log2.le (show 0 ≤ 7 * (400000 : ℝ) ^ 2 * 3000 * C2b / k ^ 2 by positivity)
    have hsimp : (7 * (400000 : ℝ) ^ 2 * 3000 * C2b / k ^ 2) *
        (k ^ 2 * Real.exp (-6) / (7 * (400000 : ℝ) ^ 2 * 3000 * C2b)) = Real.exp (-6) := by
      field_simp [hk.ne', hKpos.ne']
    linarith only [hmul, hsimp]
  -- Choose C_top for A * 2^I ≤ C_top * Lη^4
  let B_I : ℝ := max (1000000 * C_hi * Real.log A) ((40 / k) * C_hi)
  have hBI_pos : 0 < B_I := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_top : ℝ := max (2 * A) (6000 * B_I ^ 2 / A)
  have hCtop_pos : 0 < C_top := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Choose D0_main large enough for asymptotic bounds in D = log Q
  have ht_D_log2 : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) * Real.log (4 * D) / D) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun D : ℝ => (Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) Filter.atTop (nhds 0) := by
      have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hlin : Filter.Tendsto (fun D : ℝ => 2 + 100 * D) Filter.atTop Filter.atTop := by
        simpa [add_comm] using
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) Filter.tendsto_id).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ)))
      simpa [Function.comp_def, one_mul, add_zero] using hlog.comp hlin
    have hsc := h2.const_mul 102; rw [mul_zero] at hsc
    refine squeeze_zero' ?_ ?_ hsc
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      have : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (4 * D) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      have h1 : Real.log (4 * D) ≤ Real.log (2 + 100 * D) := Real.log_le_log (by linarith) (by linarith)
      have h2' : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ (by linarith : 0 < D)]
      calc Real.log (2 + 100 * D) * Real.log (4 * D)
          ≤ (Real.log (2 + 100 * D)) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h1 h2'
        _ = ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * (2 + 100 * D) := by field_simp [show 2 + 100 * D ≠ 0 by linarith]
        _ ≤ ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * (102 * D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 102 * ((Real.log (2 + 100 * D)) ^ 2 / (2 + 100 * D)) * D := by ring
  have ht_D_log1 : Filter.Tendsto (fun D : ℝ => Real.log (2 + 100 * D) / D) Filter.atTop (nhds 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlin : Filter.Tendsto (fun D : ℝ => 2 + 100 * D) Filter.atTop Filter.atTop := by
      simpa [add_comm] using
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 100) Filter.tendsto_id).atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))
    have hsc := (hlog.comp hlin).const_mul 102; rw [mul_zero] at hsc
    refine squeeze_zero' ?_ ?_ hsc
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      simp only [Function.comp_apply, pow_one, one_mul, add_zero]
      have hlog_nn : 0 ≤ Real.log (2 + 100 * D) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ (by linarith : 0 < D)]
      calc Real.log (2 + 100 * D)
          = Real.log (2 + 100 * D) / (2 + 100 * D) * (2 + 100 * D) := by field_simp [show 2 + 100 * D ≠ 0 by linarith]
        _ ≤ Real.log (2 + 100 * D) / (2 + 100 * D) * (102 * D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 102 * (Real.log (2 + 100 * D) / (2 + 100 * D)) * D := by ring
  have ht_D_L4 : Filter.Tendsto (fun D : ℝ => (Real.log (D / c) + 2) ^ 4 / Real.sqrt D) Filter.atTop (nhds 0) := by
    have hlog4 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
    have hcomp : Filter.Tendsto (fun D : ℝ => (Real.log (Real.sqrt D)) ^ 4 / Real.sqrt D) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, one_mul, add_zero] using hlog4.comp Real.tendsto_sqrt_atTop
    have hsc := hcomp.const_mul (4 ^ 4); rw [mul_zero] at hsc
    refine squeeze_zero' ?_ ?_ hsc
    · filter_upwards [Filter.eventually_ge_atTop (max 1 c)] with D hD
      have hDc : 1 ≤ D / c := (one_le_div hc).mpr ((le_max_right _ _).trans hD)
      have : 0 ≤ Real.log (D / c) := Real.log_nonneg hDc
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (max (max 1 c) (Real.exp (max 0 (-Real.log c) + 2)))] with D hD
      have hD1 : 1 ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
      have hDc : c ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
      have hDe : Real.exp (max 0 (-Real.log c) + 2) ≤ D := (le_max_right _ _).trans hD
      have hlogD : max 0 (-Real.log c) + 2 ≤ Real.log D := by
        have := Real.log_le_log (Real.exp_pos _) hDe; rwa [Real.log_exp] at this
      have hbound : Real.log (D / c) + 2 ≤ 4 * Real.log (Real.sqrt D) := by
        rw [Real.log_div (by linarith only [hD1]) hc.ne', Real.log_sqrt (by linarith only [hD1])]
        have hlc : -Real.log c ≤ max 0 (-Real.log c) := le_max_right _ _
        linarith only [hlogD, hlc]
      have hnn : 0 ≤ Real.log (D / c) + 2 := by
        have : 0 ≤ Real.log (D / c) := Real.log_nonneg ((one_le_div hc).mpr hDc)
        linarith only [this]
      have hpow := pow_le_pow_left₀ hnn hbound 4
      rw [mul_pow] at hpow
      calc (Real.log (D / c) + 2) ^ 4 / Real.sqrt D
          ≤ (4 ^ 4 * (Real.log (Real.sqrt D)) ^ 4) / Real.sqrt D :=
            div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
        _ = 4 ^ 4 * ((Real.log (Real.sqrt D)) ^ 4 / Real.sqrt D) := by ring
  have ht_D_sq : Filter.Tendsto (fun D : ℝ => (Real.log (4 * D)) ^ 3 / D) Filter.atTop (nhds 0) := by
    have hlog3 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    have hlin : Filter.Tendsto (fun D : ℝ => 4 * D) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) Filter.tendsto_id
    have hcomp : Filter.Tendsto (fun D : ℝ => (Real.log (4 * D)) ^ 3 / (4 * D)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, one_mul, add_zero] using hlog3.comp hlin
    have hsc := hcomp.const_mul 4; rw [mul_zero] at hsc
    refine Filter.Tendsto.congr' ?_ hsc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    field_simp [hD.ne']
  have hevD := ((((ht_D_log2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (ht_D_log1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (ht_D_L4.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / C_top by positivity)))).and
    (ht_D_sq.eventually (gt_mem_nhds (show (0 : ℝ) < k ^ 3 / 16000 by positivity)))).and
    (Filter.eventually_ge_atTop (max 10000 (max (4 * A) c)))
  obtain ⟨D_main, hD_main⟩ := Filter.eventually_atTop.mp hevD
  let Q0 : ℝ := max Q_hi (Real.exp D_main)
  let C_fin : ℝ :=
    C_ht + 300 + 1200 * C1b * Real.exp (4 * k * A) + 2400 * C1b +
      756000 * max C1b C1sq * Real.exp (2 * k)
  refine ⟨C_fin, Q0, by positivity, by linarith only [hQ_hi1, le_max_left Q_hi (Real.exp D_main)], ?_⟩
  intro Q η t hQ hηc hη4 ht primCard_target
  have hQ_hi : Q_hi ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1000000 ≤ Q := hQ_hi1.trans hQ_hi
  have hpc_eq : primCard_target = primCard Q := rfl
  rw [hpc_eq]
  have hpc_pos : 0 < primCard Q := by have := primCard_lower hQ1; nlinarith only [this, hQ1]
  set D := Real.log Q
  have hD_ge : D_main ≤ D := by
    have := Real.log_le_log (Real.exp_pos D_main) ((le_max_right _ _).trans hQ)
    rwa [Real.log_exp] at this
  obtain ⟨⟨⟨⟨hD_log2, hD_log1⟩, hD_L4⟩, hD_sq⟩, hD_big⟩ := hD_main D hD_ge
  have hD10000 : 10000 ≤ D := (le_max_left _ _).trans hD_big
  have hD100 : 100 ≤ D := by linarith only [hD10000]
  have hD_pos : 0 < D := by linarith only [hD100]
  have hD_ge_4A : 4 * A ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD_big
  have hD_ge_c : c ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD_big
  have hη : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hηc
  have hη_ge1 : (1 : ℝ) ≤ η ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hη.le, ← Real.inv_rpow hη.le]
    exact Real.one_le_rpow ((one_le_inv₀ hη).mpr (by linarith only [hη4])) (sq_nonneg k)
  set Lη := Real.log (1 / η) + 2
  have hLη_ge2 : 2 ≤ Lη := by
    have : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr (by linarith only [hη4]))
    dsimp [Lη]; linarith only [this]
  have hLη_le_Dc : Lη ≤ Real.log (D / c) + 2 := by
    dsimp [Lη]
    have h1 : 1 / η ≤ D / c := by
      rw [div_le_div_iff₀ hη hc]
      have := (div_le_iff₀ hD_pos).mp hηc; linarith only [this]
    linarith only [Real.log_le_log (by positivity) h1]
  let Vhi : ℝ := C_hi * Lη ^ 2
  have hVhi_ge40 : 40 ≤ Vhi := by dsimp [Vhi]; nlinarith only [hC_hi10, hLη_ge2]
  -- Choose stopping depth I ≥ 1
  have hex_I : ∃ n : ℕ, 1 ≤ n ∧
      max (1000000 * C_hi * Real.log A * Lη ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ((40 / k) * Vhi) ≤ A * (2 : ℝ) ^ n := by
    let K := ⌈60 * B_I * Lη ^ 2 / A⌉₊ + 1
    refine ⟨K, by omega, ?_⟩
    have hpoly : ((K + 3 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 3 ≤ 60 * (2 : ℝ) ^ K := by
      exact_mod_cast nat_poly_le_two_pow_3 K
    have hK_ge : 60 * B_I * Lη ^ 2 / A ≤ (K : ℝ) := (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
    have hK1 : (K : ℝ) ≤ ((K + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hK2 : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
      nlinarith only [this]
    have hmain : B_I * Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ A * (2 : ℝ) ^ K := by
      have h1 : (60 * B_I * Lη ^ 2 / A) * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 60 * (2 : ℝ) ^ K := by
        have hmul := mul_le_mul (hK_ge.trans hK1) hK2 (by positivity) (by positivity)
        exact hmul.trans hpoly
      have h2 := mul_le_mul_of_nonneg_left h1 hA_pos.le
      have hrew : A * ((60 * B_I * Lη ^ 2 / A) * ((K + 1 : ℕ) : ℝ) ^ 2) =
          60 * (B_I * Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hA_pos.ne']
      rw [hrew] at h2; linarith only [h2]
    apply max_le
    · have hB1 : 1000000 * C_hi * Real.log A ≤ B_I := le_max_left _ _
      have hnn : 0 ≤ Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hB1 hnn
      linarith only [hmul, hmain,
        show 1000000 * C_hi * Real.log A * Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 =
          (1000000 * C_hi * Real.log A) * (Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2) by ring,
        show B_I * (Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2) = B_I * Lη ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 by ring]
    · have hB2 : (40 / k) * C_hi ≤ B_I := le_max_right _ _
      have hKsq1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ K + 1 by omega))
      have h1 : (40 / k) * Vhi ≤ B_I * Lη ^ 2 := by
        dsimp [Vhi]
        have hmul := mul_le_mul_of_nonneg_right hB2 (sq_nonneg Lη)
        linarith only [hmul, show (40 / k) * (C_hi * Lη ^ 2) = ((40 / k) * C_hi) * Lη ^ 2 by ring]
      nlinarith only [h1, hKsq1, hmain, show 0 ≤ B_I * Lη ^ 2 by positivity]
  let I : ℕ := Nat.find hex_I
  have hI_spec := Nat.find_spec hex_I
  have hI_ge1 : 1 ≤ I := hI_spec.1
  have hA2I_bot : 1000000 * C_hi * Real.log A * Lη ^ 2 * ((I + 1 : ℕ) : ℝ) ^ 2 ≤ A * (2 : ℝ) ^ I :=
    (le_max_left _ _).trans hI_spec.2
  have hA2I_Vhi : (40 / k) * Vhi ≤ A * (2 : ℝ) ^ I := (le_max_right _ _).trans hI_spec.2
  -- Upper bound A * 2^I ≤ C_top * Lη^4 ≤ √D
  have hA2I_upper : A * (2 : ℝ) ^ I ≤ C_top * Lη ^ 4 := by
    by_cases hI1 : I = 1
    · rw [hI1, pow_one]
      have hL4 : (1 : ℝ) ≤ Lη ^ 4 := one_le_pow₀ (by linarith only [hLη_ge2])
      have hC2A : 2 * A ≤ C_top := le_max_left _ _
      nlinarith only [hL4, hC2A, hA_pos]
    · have hI2 : 2 ≤ I := by omega
      have hfail := Nat.find_min hex_I (show I - 1 < I by omega)
      push Not at hfail
      have hlt := hfail (by omega)
      have hI_eq : ((I - 1 + 1 : ℕ) : ℝ) = (I : ℝ) := by exact_mod_cast (show I - 1 + 1 = I by omega)
      have hI1_sq : (1 : ℝ) ≤ (I : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ I by omega))
      have hmax_le : max (1000000 * C_hi * Real.log A * Lη ^ 2 * ((I - 1 + 1 : ℕ) : ℝ) ^ 2) ((40 / k) * Vhi) ≤
          B_I * Lη ^ 2 * (I : ℝ) ^ 2 := by
        rw [hI_eq]
        apply max_le
        · have hB1 : 1000000 * C_hi * Real.log A ≤ B_I := le_max_left _ _
          nlinarith only [hB1, show 0 ≤ Lη ^ 2 * (I : ℝ) ^ 2 by positivity]
        · have hB2 : (40 / k) * C_hi ≤ B_I := le_max_right _ _
          dsimp [Vhi]
          have h1 : (40 / k) * (C_hi * Lη ^ 2) ≤ B_I * Lη ^ 2 := by
            have := mul_le_mul_of_nonneg_right hB2 (sq_nonneg Lη)
            linarith only [this, show (40 / k) * (C_hi * Lη ^ 2) = ((40 / k) * C_hi) * Lη ^ 2 by ring]
          nlinarith only [h1, hI1_sq, show 0 ≤ B_I * Lη ^ 2 by positivity]
      have hlt2 : A * (2 : ℝ) ^ (I - 1) ≤ B_I * Lη ^ 2 * (I : ℝ) ^ 2 := hlt.le.trans hmax_le
      have hsq := pow_le_pow_left₀ (by positivity) hlt2 2
      have hI4_le : (I : ℝ) ^ 4 ≤ 3000 * (2 : ℝ) ^ (I - 1) := by
        have h6 : (I : ℝ) ^ 6 ≤ 3000 * (2 : ℝ) ^ (I - 1) := by exact_mod_cast nat_pow6_le_two_pow I hI_ge1
        have hI46 : (I : ℝ) ^ 4 ≤ (I : ℝ) ^ 6 := pow_le_pow_right₀ (by exact_mod_cast hI_ge1) (by omega)
        exact hI46.trans h6
      have h2pow : (A * (2 : ℝ) ^ (I - 1)) * (A * (2 : ℝ) ^ (I - 1)) ≤
          (A * (2 : ℝ) ^ (I - 1)) * ((3000 * B_I ^ 2 / A) * Lη ^ 4) := by
        calc (A * (2 : ℝ) ^ (I - 1)) * (A * (2 : ℝ) ^ (I - 1))
            = (A * (2 : ℝ) ^ (I - 1)) ^ 2 := (sq _).symm
          _ ≤ (B_I * Lη ^ 2 * (I : ℝ) ^ 2) ^ 2 := hsq
          _ = B_I ^ 2 * Lη ^ 4 * (I : ℝ) ^ 4 := by ring
          _ ≤ B_I ^ 2 * Lη ^ 4 * (3000 * (2 : ℝ) ^ (I - 1)) :=
              mul_le_mul_of_nonneg_left hI4_le (by positivity)
          _ = (A * (2 : ℝ) ^ (I - 1)) * ((3000 * B_I ^ 2 / A) * Lη ^ 4) := by field_simp [hA_pos.ne']
      have hhalf : A * (2 : ℝ) ^ (I - 1) ≤ (3000 * B_I ^ 2 / A) * Lη ^ 4 :=
        le_of_mul_le_mul_left h2pow (by positivity)
      have h2I : (2 : ℝ) ^ I = 2 * (2 : ℝ) ^ (I - 1) := by
        conv_lhs => rw [show I = (I - 1) + 1 by omega, pow_succ']
      have hC_ge : 6000 * B_I ^ 2 / A ≤ C_top := le_max_right _ _
      rw [h2I]
      have hmul2 : A * (2 * (2 : ℝ) ^ (I - 1)) ≤ (6000 * B_I ^ 2 / A) * Lη ^ 4 := by
        linarith only [hhalf,
          show A * (2 * (2 : ℝ) ^ (I - 1)) = 2 * (A * (2 : ℝ) ^ (I - 1)) by ring,
          show (6000 * B_I ^ 2 / A) * Lη ^ 4 = 2 * ((3000 * B_I ^ 2 / A) * Lη ^ 4) by ring]
      exact hmul2.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  have hA2I_le_sqrtD : A * (2 : ℝ) ^ I ≤ Real.sqrt D := by
    have h1 : Lη ^ 4 ≤ (Real.log (D / c) + 2) ^ 4 := pow_le_pow_left₀ (by linarith only [hLη_ge2]) hLη_le_Dc 4
    have h2 := (div_lt_iff₀ (Real.sqrt_pos.mpr hD_pos)).mp hD_L4
    have h3 : C_top * ((Real.log (D / c) + 2) ^ 4) ≤ Real.sqrt D := by
      have hmul := mul_le_mul_of_nonneg_left h2.le hCtop_pos.le
      rw [show C_top * (1 / C_top * Real.sqrt D) = Real.sqrt D by field_simp [hCtop_pos.ne']] at hmul
      exact hmul
    exact hA2I_upper.trans ((mul_le_mul_of_nonneg_left h1 hCtop_pos.le).trans h3)
  have hA2I_4D : A * (2 : ℝ) ^ I ≤ 4 * D := by
    have hsqD : Real.sqrt D ≤ D := by
      nlinarith only [Real.sq_sqrt hD_pos.le, Real.sqrt_nonneg D, hD100]
    linarith only [hA2I_le_sqrtD, hsqD, hD_pos]
  have hhI_ge_sqrtD : Real.sqrt D ≤ hScale D A I := by
    unfold hScale; rw [le_div_iff₀ (by positivity)]
    have hsqW : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    nlinarith only [hA2I_le_sqrtD, hsqW, Real.sqrt_pos.mpr hD_pos]
  have hhI_ge1 : 1 ≤ hScale D A I := by
    have hrt100 : (100 : ℝ) ≤ Real.sqrt D := by
      have := Real.sqrt_le_sqrt (show (100 : ℝ) ^ 2 ≤ D by linarith only [hD10000])
      rwa [Real.sqrt_sq (by norm_num)] at this
    linarith only [hhI_ge_sqrtD, hrt100]
  have hh0_ge1 : 1 ≤ hScale D A 0 := hhI_ge1.trans (hScale_anti hD_pos hA_pos (Nat.zero_le I))
  have hsq_I : 7744 * (Real.log (4 * D) / k) ^ 3 * Real.exp (-hScale D A I) ≤ 1 := by
    have hexp_inv : Real.exp (-hScale D A I) ≤ 2 / D := by
      have h1 : Real.exp (-hScale D A I) ≤ Real.exp (-Real.sqrt D) :=
        Real.exp_le_exp.mpr (neg_le_neg hhI_ge_sqrtD)
      have h2 : D / 2 ≤ Real.exp (Real.sqrt D) := by
        have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg D) 3
        have ht2 : (Real.sqrt D) ^ 2 / (Nat.factorial 2 : ℝ) ≤
            ∑ i ∈ Finset.range 3, (Real.sqrt D) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => (Real.sqrt D) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
        rw [Real.sq_sqrt hD_pos.le] at ht2
        have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hf2] at ht2; exact ht2.trans hsum
      have h3 : Real.exp (-Real.sqrt D) ≤ 2 / D := by
        rw [Real.exp_neg]
        have := inv_anti₀ (by positivity : (0 : ℝ) < D / 2) h2
        rwa [inv_div] at this
      exact h1.trans h3
    calc 7744 * (Real.log (4 * D) / k) ^ 3 * Real.exp (-hScale D A I)
        ≤ 7744 * (Real.log (4 * D) / k) ^ 3 * (2 / D) :=
          mul_le_mul_of_nonneg_left hexp_inv (by
            have : 0 ≤ Real.log (4 * D) := Real.log_nonneg (by linarith only [hD100])
            positivity)
      _ = (15488 / k ^ 3) * ((Real.log (4 * D)) ^ 3 / D) := by rw [div_pow]; ring
      _ ≤ (15488 / k ^ 3) * (k ^ 3 / 16000) := mul_le_mul_of_nonneg_left hD_sq.le (by positivity)
      _ ≤ 1 := by field_simp [hk.ne']; norm_num
  -- Define Mbot and verify its bounds
  let Mbot : ℕ := ⌈100 * Vhi⌉₊ + 2
  have hMbot2 : 2 ≤ Mbot := by dsimp [Mbot]; omega
  have hMbot_ge : 10 * Vhi ≤ (Mbot : ℝ) / 10 := by
    have h1 : 100 * Vhi ≤ (Mbot : ℝ) := (Nat.le_ceil _).trans (by dsimp [Mbot]; push_cast; linarith)
    linarith only [h1]
  have hMbot_le : (Mbot : ℝ) / 10 ≤ 11 * Vhi := by
    have h1 : (⌈100 * Vhi⌉₊ : ℝ) < 100 * Vhi + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [Mbot]; push_cast; linarith only [h1, hVhi_ge40]
  have hbot_len : 2 * (Mbot : ℝ) * hScale D A I ≤
      (1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2)) * D := by
    unfold hScale
    have hM220 : 2 * (Mbot : ℝ) ≤ 220 * Vhi := by linarith only [hMbot_le]
    have h1 : 2 * (Mbot : ℝ) * (D / (A * (2 : ℝ) ^ I)) ≤ (220 * Vhi) * (D / (A * (2 : ℝ) ^ I)) :=
      mul_le_mul_of_nonneg_right hM220 (by positivity)
    have h2 : 220 * Vhi / (A * (2 : ℝ) ^ I) ≤ 1 / (2000 * Real.log A * ((I + 1 : ℕ) : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp [Vhi]
      nlinarith only [hA2I_bot, show 0 ≤ C_hi * Real.log A * Lη ^ 2 * ((I + 1 : ℕ) : ℝ) ^ 2 by positivity]
    have h3 := mul_le_mul_of_nonneg_right h2 hD_pos.le
    linarith only [h1, h3, show (220 * Vhi) * (D / (A * (2 : ℝ) ^ I)) = (220 * Vhi / (A * (2 : ℝ) ^ I)) * D by ring]
  have hMdeg : ∀ j ∈ Finset.Ico 0 I, j + 3 ≤ Mdeg k A j := by
    intro j _
    have hpoly : ((j + 3 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 60 * (2 : ℝ) ^ j := by
      exact_mod_cast nat_poly_le_two_pow_3 j
    have hdiv : ((j + 3 : ℕ) : ℝ) / 60 ≤ (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hpoly]
    have hmul := mul_le_mul hc0_big hdiv (by positivity) (by linarith only [hc0_big])
    have hge : ((j + 3 : ℕ) : ℝ) ≤ (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) := by
      have h10 : 10 * ((j + 3 : ℕ) : ℝ) ≤ (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) := by
        linarith only [hmul, show 600 * (((j + 3 : ℕ) : ℝ) / 60) = 10 * ((j + 3 : ℕ) : ℝ) by ring,
          show (k * A / (10000 * Real.log A)) * ((2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3)) =
            (k * A / (10000 * Real.log A)) * (2 : ℝ) ^ j / (((j + 1 : ℕ) : ℝ) ^ 3) by ring]
      linarith only [h10, show (0 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) by positivity]
    exact (Nat.le_floor_iff (by positivity)).mpr hge
  -- Pointwise partition of all χ ∈ prims q into Regions 0, 1, 2 (r=0, 1≤r≤I), and 3
  have hpart :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q, ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q, if Vhi ≤ Yval q χ η t then Real.exp (2 * k * Yval q χ η t) else 0) +
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖
          then Real.exp (2 * k * Yval q χ η t) else 0) +
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
             (∀ j ∈ Finset.Ico 0 I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
             Yval q χ η t - Smain (hScale D A 0) η t χ ≤ 2 * A
          then Real.exp (2 * k * Yval q χ η t) else 0) +
      (∑ r ∈ Finset.Icc 1 I,
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
               (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
               Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
               Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
            then Real.exp (2 * k * Yval q χ η t) else 0) +
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          if Yval q χ η t < Vhi ∧
             ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
             ∃ r ≤ I,
               (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
               2 * A * (2 : ℝ) ^ r < Yval q χ η t - Smain (hScale D A r) η t χ
          then Real.exp (2 * k * Yval q χ η t) else 0) := by
    -- Swap the r-sum inside q, χ first
    have hr_swap :
        (∑ r ∈ Finset.Icc 1 I,
          ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
            if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
            ∑ χ ∈ prims q,
              if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
                 (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
                 Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
                 Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
              then Real.exp (2 * k * Yval q χ η t) else 0) =
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q, ∑ r ∈ Finset.Icc 1 I,
            if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
               (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
               Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
               Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
            then Real.exp (2 * k * Yval q χ η t) else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
      by_cases hq : q = 0
      · simp [hq]
      · have : NeZero q := ⟨hq⟩; simp only [hq, ↓reduceDIte]; rw [Finset.sum_comm]
    rw [hr_swap]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q hq
    have hq_ne0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨hq_ne0⟩
    simp only [hq_ne0, ↓reduceDIte, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro χ _
    rw [norm_LFunction_rpow_eq_exp hGRH χ hη hη4]
    have hle5 : ∀ a b c d e x : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
        (x ≤ a ∨ x ≤ b ∨ x ≤ c ∨ x ≤ d ∨ x ≤ e) → x ≤ a + b + c + d + e := by
      intro a b c d e x ha hb hc hd he h
      rcases h with h | h | h | h | h <;> linarith only [h, ha, hb, hc, hd, he]
    refine hle5 _ _ _ _ _ _
      (by split_ifs <;> positivity)
      (by split_ifs <;> positivity)
      (by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (by split_ifs <;> positivity) ?_
    by_cases hY : Vhi ≤ Yval q χ η t
    · exact Or.inl (by rw [ite_eq_left hY])
    · push Not at hY
      by_cases hbot : (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖
      · exact Or.inr (Or.inl (by rw [ite_eq_left ⟨hY, hbot⟩]))
      · push Not at hbot
        have hex_r : ∃ r : ℕ, r ≤ I ∧ ∀ j ∈ Finset.Ico r I,
            ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j :=
          ⟨I, le_rfl, fun j hj => by simp at hj⟩
        let r0 := Nat.find hex_r
        obtain ⟨hr0_le, hgood_r0⟩ := Nat.find_spec hex_r
        have hgood_r0' : ∀ j ∈ Finset.Ico r0 I,
            ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j := hgood_r0
        have hr0_le' : r0 ≤ I := hr0_le
        by_cases hΔ : Yval q χ η t - Smain (hScale D A r0) η t χ ≤ 2 * A * (2 : ℝ) ^ r0
        · by_cases hr0_zero : r0 = 0
          · rw [hr0_zero] at hΔ hgood_r0'
            simp only [pow_zero, mul_one] at hΔ
            exact Or.inr (Or.inr (Or.inl (by rw [ite_eq_left ⟨hbot, hgood_r0', hΔ⟩])))
          · have hr0_ge1 : 1 ≤ r0 := Nat.one_le_iff_ne_zero.mpr hr0_zero
            have hbad : Vthr k A (r0 - 1) < ‖Pblk k η t (primeIoc (hScale D A r0) (hScale D A (r0 - 1))) χ‖ := by
              by_contra hle; push Not at hle
              have hmin := Nat.find_min hex_r (show r0 - 1 < r0 by omega)
              apply hmin
              refine ⟨by omega, fun j hj => ?_⟩
              by_cases hjeq : j = r0 - 1
              · subst hjeq
                have hadd : r0 - 1 + 1 = r0 := by omega
                rwa [hadd]
              · exact hgood_r0' j (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)
            refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            calc Real.exp (2 * k * Yval q χ η t)
                = if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
                     (∀ j ∈ Finset.Ico r0 I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
                     Vthr k A (r0 - 1) < ‖Pblk k η t (primeIoc (hScale D A r0) (hScale D A (r0 - 1))) χ‖ ∧
                     Yval q χ η t - Smain (hScale D A r0) η t χ ≤ 2 * A * (2 : ℝ) ^ r0
                  then Real.exp (2 * k * Yval q χ η t) else 0 :=
                    (ite_eq_left ⟨hbot, hgood_r0', hbad, hΔ⟩).symm
              _ ≤ _ := Finset.single_le_sum
                    (f := fun r => if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
                       (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
                       Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
                       Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
                      then Real.exp (2 * k * Yval q χ η t) else 0)
                    (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨hr0_ge1, hr0_le'⟩)
        · push Not at hΔ
          exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [ite_eq_left ⟨hY, hbot, r0, hr0_le', hgood_r0', hΔ⟩]))))
  -- Apply each region bound and combine
  have hR0 : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q, if Vhi ≤ Yval q χ η t then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤
      C_ht * η ^ (-(k ^ 2)) :=
    (h_ht Q η t hQ_hi hηc hη4 ht).trans (le_mul_of_one_le_right hC_ht.le hη_ge1)
  have hR1 : (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
      ∑ χ ∈ prims q,
        if Yval q χ η t < Vhi ∧ (Mbot : ℝ) / 10 < ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖
        then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤ 300 * η ^ (-(k ^ 2)) := by
    have hhI_le : 40 * Vhi * hScale D A I ≤ D := by
      unfold hScale
      have h1 : 40 * Vhi ≤ A * (2 : ℝ) ^ I := by
        have h2 : 40 * Vhi ≤ (40 / k) * Vhi := by
          have : (40 : ℝ) ≤ 40 / k := (le_div_iff₀ hk).mpr (by nlinarith only [hk1])
          nlinarith only [this, hVhi_ge40]
        exact h2.trans hA2I_Vhi
      have hmul := mul_le_mul_of_nonneg_right h1 hD_pos.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith only [hmul]
    have hVhi10 : 10 * (Real.log (1 / η) + 2) ^ 2 ≤ Vhi := by
      dsimp [Vhi, Lη]; nlinarith only [hC_hi10, sq_nonneg (Real.log (1 / η) + 2)]
    exact (region1_bot_bound hk hk1 hQ1 hη hη4 hVhi10 (by linarith only [hhI_ge1]) hhI_le hMbot_ge).trans
      (le_mul_of_one_le_right (by norm_num) hη_ge1)
  have hR2_0 := region2_r0_bound (t := t) hk hk1 hC1b hTB hQ1 hη hη4 (by linarith only [hA25000])
    hMbot2 hMdeg hh0_ge1 hbot_len
  dsimp only at hR2_0
  have hR2_pos :
      (∑ r ∈ Finset.Icc 1 I,
        ∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
          if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
          ∑ χ ∈ prims q,
            if ‖Pblk k η t (primeIoc 0 (hScale D A I)) χ‖ ≤ (Mbot : ℝ) / 10 ∧
               (∀ j ∈ Finset.Ico r I, ‖Pblk k η t (primeIoc (hScale D A (j + 1)) (hScale D A j)) χ‖ ≤ Vthr k A j) ∧
               Vthr k A (r - 1) < ‖Pblk k η t (primeIoc (hScale D A r) (hScale D A (r - 1))) χ‖ ∧
               Yval q χ η t - Smain (hScale D A r) η t χ ≤ 2 * A * (2 : ℝ) ^ r
            then Real.exp (2 * k * Yval q χ η t) else 0) / primCard Q ≤
      2400 * C1b * η ^ (-(k ^ 2)) := by
    rw [Finset.sum_div]
    calc _ ≤ ∑ r ∈ Finset.Icc 1 I, 1200 * C1b * η ^ (-(k ^ 2)) * (1 / 2 : ℝ) ^ (r - 1) := by
            apply Finset.sum_le_sum; intro r hr
            have hr1 := (Finset.mem_Icc.mp hr).1
            have hrI := (Finset.mem_Icc.mp hr).2
            exact region2_rpos_bound (t := t) hk hk1 hC1b hC2b hTB hQ1 hη hη4 (by linarith only [hA25000])
              hc0_big hA_ratio hr1 hrI hMbot2
              (fun j hj => hMdeg j (Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hj).2⟩))
              hhI_ge1 hbot_len
      _ = 1200 * C1b * η ^ (-(k ^ 2)) * ∑ r ∈ Finset.Icc 1 I, (1 / 2 : ℝ) ^ (r - 1) := by rw [← Finset.mul_sum]
      _ ≤ 1200 * C1b * η ^ (-(k ^ 2)) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hbij : ∑ r ∈ Finset.Icc 1 I, (1 / 2 : ℝ) ^ (r - 1) = ∑ s ∈ Finset.range I, (1 / 2 : ℝ) ^ s := by
              apply Finset.sum_bij (fun r _ => r - 1)
              · intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
              · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
              · intro s hs; rw [Finset.mem_range] at hs; exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            have hgeo := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range I) (fun _ _ => by positivity)
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hgeo
            norm_num at hgeo; exact hgeo
      _ = 2400 * C1b * η ^ (-(k ^ 2)) := by ring
  have hR3 := region3_part2_bound hCgw hk hk1 hc hC1b hC2b hC1sq hgw hTB hTSQ hV0_spec hW_min
    hQ1 hηc hη4 ht hD100 hD_log2 hD_log1 hA_big hMbot2 hMbot_le hVhi_ge40 hA2I_Vhi hA2I_4D
    hMdeg hhI_ge1 hsq_I hbot_len
  dsimp only at hR3
  -- Final assembly
  have hdiv := div_le_div_of_nonneg_right hpart hpc_pos.le
  simp only [add_div] at hdiv
  have hfinal :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
        if hq : q = 0 then (0 : ℝ) else letI : NeZero q := ⟨hq⟩;
        ∑ χ ∈ prims q,
          ‖DirichletCharacter.LFunction χ ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))) / primCard Q ≤
      C_fin * η ^ (-(k ^ 2)) := by
    refine hdiv.trans ((add_le_add (add_le_add (add_le_add (add_le_add
      hR0 hR1) hR2_0) hR2_pos) hR3).trans_eq ?_)
    dsimp only [C_fin]; ring
  apply le_of_eq_of_le _ hfinal
  congr 1
  apply Finset.sum_congr rfl; intro q _
  by_cases hq : q = 0
  · simp [hq]
  · simp only [hq, ↓reduceDIte, prims]

end Conjectures.NegMoments
