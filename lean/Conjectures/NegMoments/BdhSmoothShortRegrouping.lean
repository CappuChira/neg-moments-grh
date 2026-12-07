import Mathlib

namespace Conjectures.NegMoments.BdhSmoothShortRegrouping_aux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def A (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹

private lemma inv_one_sub_inv_sqrt_gt_one {p : ℕ} (hp : p.Prime) :
    1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsq : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hinv_pos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  have hden_pos : 0 < 1 - (Real.sqrt (p : ℝ))⁻¹ := by linarith
  exact (one_lt_inv₀ hden_pos).mpr (by linarith)

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_f : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hfgt) hprod_f (le_trans hfa hga)

private lemma prod_subset_le_of_one_le {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  have hd_ge1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    calc (1 : ℝ) = ∏ _x ∈ t \ s, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ x ∈ t \ s, f x := prod_le_prod_of_nonneg (t \ s) (fun _ _ => zero_le_one)
          (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  nlinarith

private lemma one_le_A (m : ℕ) : 1 ≤ A m := by
  unfold A
  calc (1 : ℝ) = ∏ _p ∈ m.primeFactors, (1 : ℝ) := (Finset.prod_const_one).symm
    _ ≤ ∏ p ∈ m.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
      prod_le_prod_of_nonneg m.primeFactors (fun _ _ => zero_le_one)
        (fun p hp => (inv_one_sub_inv_sqrt_gt_one (Nat.prime_of_mem_primeFactors hp)).le)

private lemma totient_div_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hq : (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hr : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    simpa [Rat.cast_prod] using hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [hr, mul_div_cancel_left₀ _ hn_pos.ne']

private lemma div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := totient_div_eq_prod hn
  have hinv := congrArg Inv.inv h
  rw [inv_div, ← Finset.prod_inv_distrib] at hinv
  exact hinv

private lemma totient_mul_ge {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (Nat.totient l : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (l * m) : ℝ) := by
  have hl_ne : l ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hlm_ne : l * m ≠ 0 := mul_ne_zero hl_ne hm_ne
  have h1 := totient_div_eq_prod hl_ne
  have h2 := totient_div_eq_prod hm_ne
  have h3 := totient_div_eq_prod hlm_ne
  rw [Nat.primeFactors_mul hl_ne hm_ne] at h3
  have hunion := Finset.prod_union_inter (s₁ := l.primeFactors) (s₂ := m.primeFactors)
    (f := fun p => (1 : ℝ) - (p : ℝ)⁻¹)
  have hinter_le : (∏ p ∈ l.primeFactors ∩ m.primeFactors, ((1 : ℝ) - (p : ℝ)⁻¹)) ≤ 1 := by
    calc (∏ p ∈ l.primeFactors ∩ m.primeFactors, ((1 : ℝ) - (p : ℝ)⁻¹))
        ≤ ∏ _p ∈ l.primeFactors ∩ m.primeFactors, (1 : ℝ) := by
          refine prod_le_prod_of_nonneg _ (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
            have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            linarith
          · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
            linarith
      _ = 1 := Finset.prod_const_one
  have hunion_nonneg : 0 ≤ ∏ p ∈ l.primeFactors ∪ m.primeFactors, ((1 : ℝ) - (p : ℝ)⁻¹) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp_pr : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hprod_le :
      (Nat.totient l : ℝ) / (l : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) ≤
      (Nat.totient (l * m) : ℝ) / ((l * m : ℕ) : ℝ) := by
    rw [h1, h2, h3, ← hunion]
    nlinarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlm_pos : (0 : ℝ) < ((l * m : ℕ) : ℝ) := by push_cast; positivity
  have hmul := mul_le_mul_of_nonneg_right hprod_le hlm_pos.le
  have hlhs : (Nat.totient l : ℝ) / (l : ℝ) * ((Nat.totient m : ℝ) / (m : ℝ)) * ((l * m : ℕ) : ℝ) =
      (Nat.totient l : ℝ) * (Nat.totient m : ℝ) := by
    push_cast
    field_simp [hl_pos.ne', hm_pos.ne']
  have hrhs : (Nat.totient (l * m) : ℝ) / ((l * m : ℕ) : ℝ) * ((l * m : ℕ) : ℝ) =
      (Nat.totient (l * m) : ℝ) := div_mul_cancel₀ _ hlm_pos.ne'
  linarith

-- Part 1: Regrouping inequality

open Classical in
private lemma part1 (Q : ℝ) (F : (q l : ℕ) → DirichletCharacter ℂ l → ℝ)
    (hQ : 2 ≤ Q) (hF : ∀ q l χ, 0 ≤ F q l χ) :
    (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊,
      (1 / (Nat.totient q : ℝ)) *
        ∑ l ∈ q.divisors,
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F q l χ) ≤
    ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
      (2 * Q / ((m : ℝ) ^ 2)) * ((m : ℝ) / (Nat.totient m : ℝ)) *
        ((1 / ((Q / (m : ℝ)) ^ 2)) *
          ∑ l ∈ Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊,
            ((l : ℝ) / (Nat.totient l : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive),
                F (l * m) l χ) := by
  let S : ℕ → ℕ → ℝ := fun q l =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F q l χ
  have hS_nonneg : ∀ q l, 0 ≤ S q l := fun q l => Finset.sum_nonneg fun χ _ => hF q l χ
  have hQ_pos : 0 < Q := by linarith
  have hLHS :
      (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, (1 / (Nat.totient q : ℝ)) * ∑ l ∈ q.divisors, S q l) =
      ∑ ql ∈ (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors),
        (1 / (Nat.totient ql.1 : ℝ)) * S ql.1 ql.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  have hRHS :
      (∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
        (2 * Q / ((m : ℝ) ^ 2)) * ((m : ℝ) / (Nat.totient m : ℝ)) *
          ((1 / ((Q / (m : ℝ)) ^ 2)) *
            ∑ l ∈ Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊,
              ((l : ℝ) / (Nat.totient l : ℝ)) * S (l * m) l)) =
      ∑ ml ∈ (Finset.Icc 1 ⌊Q⌋₊).sigma (fun m => Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊),
        (2 * Q / ((ml.1 : ℝ) ^ 2)) * ((ml.1 : ℝ) / (Nat.totient ml.1 : ℝ)) *
          ((1 / ((Q / (ml.1 : ℝ)) ^ 2)) * (((ml.2 : ℝ) / (Nat.totient ml.2 : ℝ)) * S (ml.2 * ml.1) ml.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  change (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, (1 / (Nat.totient q : ℝ)) * ∑ l ∈ q.divisors, S q l) ≤ _
  rw [hLHS, hRHS]
  let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun ql => ⟨ql.1 / ql.2, ql.2⟩
  have hinj : Set.InjOn φ (((Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors)) : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    rcases x with ⟨qx, lx⟩
    rcases y with ⟨qy, ly⟩
    simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hlx_dvd : lx ∣ qx := Nat.dvd_of_mem_divisors hx.2
    have hly_dvd : ly ∣ qy := Nat.dvd_of_mem_divisors hy.2
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at hxy
    rcases hxy with ⟨hdiv, rfl⟩
    have hqeq : qx = qy := by
      calc qx = lx * (qx / lx) := (Nat.mul_div_cancel' hlx_dvd).symm
        _ = lx * (qy / lx) := by rw [hdiv]
        _ = qy := Nat.mul_div_cancel' hly_dvd
    subst hqeq
    rfl
  have hmaps :
      ((Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors)).image φ ⊆
      (Finset.Icc 1 ⌊Q⌋₊).sigma (fun m => Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊) := by
    intro ml hml
    rcases Finset.mem_image.mp hml with ⟨⟨q, l⟩, hql, rfl⟩
    rcases Finset.mem_sigma.mp hql with ⟨hq_mem, hl_mem⟩
    rcases Finset.mem_Ioc.mp hq_mem with ⟨hq_gt, hq_le⟩
    have hl_dvd : l ∣ q := Nat.dvd_of_mem_divisors hl_mem
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl_mem).2
    have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl_mem
    set m : ℕ := q / l
    have hlm_eq : l * m = q := Nat.mul_div_cancel' hl_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0, mul_zero] at hlm_eq; omega
      · exact hm_pos
    have hm_le_q : m ≤ q := Nat.div_le_self q l
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hq_gt_half : Q / 2 < (q : ℝ) := by
      by_contra hle
      have hle' : (q : ℝ) ≤ Q / 2 := le_of_not_gt hle
      have : q ≤ ⌊Q / 2⌋₊ := Nat.le_floor hle'
      exact not_le_of_gt hq_gt this
    have hq_le_Q : (q : ℝ) ≤ Q := by
      have hfloor : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
      have hq_cast : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hq_le
      linarith
    have hl_le_Qm : (l : ℝ) ≤ Q / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      have : (l : ℝ) * (m : ℝ) = (q : ℝ) := by exact_mod_cast hlm_eq
      linarith
    have hl_gt_half : (Q / (m : ℝ)) / 2 < (l : ℝ) := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      have : (l : ℝ) * (m : ℝ) = (q : ℝ) := by exact_mod_cast hlm_eq
      linarith
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, le_trans hm_le_q hq_le⟩,
      Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hl_le_Qm⟩⟩
    have hfl : (⌊(Q / (m : ℝ)) / 2⌋₊ : ℝ) ≤ (Q / (m : ℝ)) / 2 :=
      Nat.floor_le (by positivity)
    have hlt : (⌊(Q / (m : ℝ)) / 2⌋₊ : ℝ) < (l : ℝ) := lt_of_le_of_lt hfl hl_gt_half
    exact_mod_cast hlt
  have hstep1 :
      (∑ ql ∈ (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors),
        (1 / (Nat.totient ql.1 : ℝ)) * S ql.1 ql.2) ≤
      ∑ ql ∈ (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors),
        (2 * Q / (((φ ql).1 : ℝ) ^ 2)) * (((φ ql).1 : ℝ) / (Nat.totient (φ ql).1 : ℝ)) *
          ((1 / ((Q / ((φ ql).1 : ℝ)) ^ 2)) *
            ((((φ ql).2 : ℝ) / (Nat.totient (φ ql).2 : ℝ)) * S ((φ ql).2 * (φ ql).1) (φ ql).2)) := by
    refine Finset.sum_le_sum fun ⟨q, l⟩ hql => ?_
    rcases Finset.mem_sigma.mp hql with ⟨hq_mem, hl_mem⟩
    rcases Finset.mem_Ioc.mp hq_mem with ⟨hq_gt, _⟩
    have hl_dvd : l ∣ q := Nat.dvd_of_mem_divisors hl_mem
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl_mem).2
    have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl_mem
    set m : ℕ := q / l
    have hlm_eq : l * m = q := Nat.mul_div_cancel' hl_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0, mul_zero] at hlm_eq; omega
      · exact hm_pos
    dsimp only [φ]
    rw [hlm_eq]
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hl_rpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    have hφm_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
    have hφl_pos : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl_pos
    have hφq_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hrhs_simp :
        (2 * Q / ((m : ℝ) ^ 2)) * ((m : ℝ) / (Nat.totient m : ℝ)) *
          ((1 / ((Q / (m : ℝ)) ^ 2)) * (((l : ℝ) / (Nat.totient l : ℝ)) * S q l)) =
        ((2 * (q : ℝ)) / (Q * ((Nat.totient l : ℝ) * (Nat.totient m : ℝ)))) * S q l := by
      have hq_cast : (l : ℝ) * (m : ℝ) = (q : ℝ) := by exact_mod_cast hlm_eq
      rw [← hq_cast]
      field_simp [hQ_pos.ne', hm_rpos.ne', hφm_pos.ne', hφl_pos.ne']
    rw [hrhs_simp]
    refine mul_le_mul_of_nonneg_right ?_ (hS_nonneg q l)
    have hq_gt_half : Q / 2 < (q : ℝ) := by
      by_contra hle
      have hle' : (q : ℝ) ≤ Q / 2 := le_of_not_gt hle
      have : q ≤ ⌊Q / 2⌋₊ := Nat.le_floor hle'
      exact not_le_of_gt hq_gt this
    have hφ_le : (Nat.totient l : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient q : ℝ) := by
      rw [← hlm_eq]
      exact totient_mul_ge hl_pos hm_pos
    rw [div_le_div_iff₀ hφq_pos (by positivity)]
    nlinarith
  have hstep2 :
      (∑ ql ∈ (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors),
        (2 * Q / (((φ ql).1 : ℝ) ^ 2)) * (((φ ql).1 : ℝ) / (Nat.totient (φ ql).1 : ℝ)) *
          ((1 / ((Q / ((φ ql).1 : ℝ)) ^ 2)) *
            ((((φ ql).2 : ℝ) / (Nat.totient (φ ql).2 : ℝ)) * S ((φ ql).2 * (φ ql).1) (φ ql).2))) =
      ∑ ml ∈ ((Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors)).image φ,
        (2 * Q / ((ml.1 : ℝ) ^ 2)) * ((ml.1 : ℝ) / (Nat.totient ml.1 : ℝ)) *
          ((1 / ((Q / (ml.1 : ℝ)) ^ 2)) * (((ml.2 : ℝ) / (Nat.totient ml.2 : ℝ)) * S (ml.2 * ml.1) ml.2)) :=
    (Finset.sum_image (f := fun ml : (Σ _ : ℕ, ℕ) =>
      (2 * Q / ((ml.1 : ℝ) ^ 2)) * ((ml.1 : ℝ) / (Nat.totient ml.1 : ℝ)) *
        ((1 / ((Q / (ml.1 : ℝ)) ^ 2)) * (((ml.2 : ℝ) / (Nat.totient ml.2 : ℝ)) * S (ml.2 * ml.1) ml.2)))
      hinj).symm
  have hstep3 :
      (∑ ml ∈ ((Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).sigma (fun q => q.divisors)).image φ,
        (2 * Q / ((ml.1 : ℝ) ^ 2)) * ((ml.1 : ℝ) / (Nat.totient ml.1 : ℝ)) *
          ((1 / ((Q / (ml.1 : ℝ)) ^ 2)) * (((ml.2 : ℝ) / (Nat.totient ml.2 : ℝ)) * S (ml.2 * ml.1) ml.2))) ≤
      ∑ ml ∈ (Finset.Icc 1 ⌊Q⌋₊).sigma (fun m => Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊),
        (2 * Q / ((ml.1 : ℝ) ^ 2)) * ((ml.1 : ℝ) / (Nat.totient ml.1 : ℝ)) *
          ((1 / ((Q / (ml.1 : ℝ)) ^ 2)) * (((ml.2 : ℝ) / (Nat.totient ml.2 : ℝ)) * S (ml.2 * ml.1) ml.2)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun ml _ _ => ?_
    have h0 := hS_nonneg (ml.2 * ml.1) ml.2
    positivity
  exact le_trans hstep1 (by rw [hstep2]; exact hstep3)

-- Part 2: Convergent weighted Euler sum

private lemma prime_weight_le_sqrt {p : ℕ} (hp9 : 9 ≤ p) :
    ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.sqrt (p : ℝ) := by
  set u := Real.sqrt (p : ℝ)
  have hp9r : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp9
  have hu3 : (3 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_sub1 : 0 < u - 1 := by linarith
  have hu_sq : u ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hlhs : ((1 - u⁻¹)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ = u ^ 4 / ((u - 1) ^ 3 * (u + 1)) := by
    rw [← hu_sq]
    field_simp [hu_pos.ne', hu_sub1.ne', (by linarith : u + 1 ≠ 0), (by nlinarith : u ^ 2 - 1 ≠ 0)]
    ring
  rw [hlhs, div_le_iff₀ (by positivity)]
  have hpoly : u * ((u - 1) ^ 3 * (u + 1)) - u ^ 4 = u * (u ^ 3 * (u - 3) + (2 * u - 1)) := by ring
  have hpos : 0 ≤ u * (u ^ 3 * (u - 3) + (2 * u - 1)) := by
    have h1 : 0 ≤ u ^ 3 * (u - 3) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * u - 1 := by linarith
    nlinarith
  linarith

private lemma prime_weight_ge_one {p : ℕ} (hp : p.Prime) :
    1 ≤ ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h1 : 1 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := inv_one_sub_inv_sqrt_gt_one hp
  have hsq : 1 ≤ ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 := by nlinarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpinv_pos : 0 < (p : ℝ)⁻¹ := by positivity
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h2 : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := ((one_lt_inv₀ hden_pos).mpr (by linarith)).le
  nlinarith

private lemma inv_sqrt_cube_le_diff (m : ℕ) (hm : 2 ≤ m) :
    ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ ≤ 2 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹) := by
  have ha_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  have hb_pos : 0 < Real.sqrt (m : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 0 < m := by omega
    exact_mod_cast this
  have hab : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : m - 1 ≤ m := by omega
    exact_mod_cast this
  set a := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b := Real.sqrt (m : ℝ)
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
    dsimp only [a, b]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  have h2 : (b - a) * (b + a) = 1 := by
    have : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    linarith
  have hden : a * b * (b + a) ≤ 2 * b ^ 3 := by
    have hba : b + a ≤ 2 * b := by linarith
    have hab2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb_pos.le
    calc a * b * (b + a) ≤ (b * b) * (2 * b) := mul_le_mul hab2 hba (by linarith) (by positivity)
      _ = 2 * b ^ 3 := by ring
  rw [h1, inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (mul_pos ha_pos hb_pos)]
  have h4 : 1 * (a * b) * (b + a) ≤ 2 * (b - a) * b ^ 3 * (b + a) := by
    calc 1 * (a * b) * (b + a) = a * b * (b + a) := by ring
      _ ≤ 2 * b ^ 3 := hden
      _ = 2 * b ^ 3 * ((b - a) * (b + a)) := by rw [h2]; ring
      _ = 2 * (b - a) * b ^ 3 * (b + a) := by ring
  exact le_of_mul_le_mul_right h4 (by linarith : 0 < b + a)

private lemma sum_Icc_inv_sqrt_cube_le_three (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹) ≤ 3 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hM0⟩
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm1 : ((Real.sqrt ((1 : ℕ) : ℝ)) ^ 3)⁻¹ = 1 := by norm_num
  rw [hterm1]
  have htel_le : (∑ m ∈ Finset.Icc 2 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹) ≤ 2 := by
    have h1 : (∑ m ∈ Finset.Icc 2 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹) ≤
        ∑ m ∈ Finset.Icc 2 M, 2 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹) :=
      Finset.sum_le_sum fun m hm => inv_sqrt_cube_le_diff m (Finset.mem_Icc.mp hm).1
    rw [← Finset.mul_sum] at h1
    have htel : ∀ N, 1 ≤ N →
        (∑ m ∈ Finset.Icc 2 N, ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹)) =
        1 - (Real.sqrt (N : ℝ))⁻¹ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [htel M (Nat.pos_of_ne_zero hM0)] at h1
    have hnonneg : 0 ≤ (Real.sqrt (M : ℝ))⁻¹ := by positivity
    linarith
  linarith

private lemma part2_with_const :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2)) ≤ C := by
  let w : ℕ → ℝ := fun p => ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹
  let K0 : ℝ := ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), w p
  have hK0_ge1 : 1 ≤ K0 := by
    calc (1 : ℝ) = ∏ _p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), w p := by
        refine prod_le_prod_of_nonneg _ (fun _ _ => zero_le_one) fun p hp => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact prime_weight_ge_one Nat.prime_two
        · exact prime_weight_ge_one Nat.prime_three
        · exact prime_weight_ge_one (by norm_num)
        · exact prime_weight_ge_one (by norm_num)
  refine ⟨3 * K0, by linarith, fun M => ?_⟩
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2) ≤
      K0 * ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_ne : m ≠ 0 := by omega
    have hprod_eq : (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) = ∏ p ∈ m.primeFactors, w p := by
      unfold A
      rw [div_totient_eq_prod hm_ne, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    set S_lo := m.primeFactors.filter (fun p => p ≤ 8)
    set S_hi := m.primeFactors.filter (fun p => ¬ p ≤ 8)
    have hsplit : (∏ p ∈ m.primeFactors, w p) = (∏ p ∈ S_lo, w p) * (∏ p ∈ S_hi, w p) :=
      (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p ≤ 8) w).symm
    have hlo : (∏ p ∈ S_lo, w p) ≤ K0 := by
      have hsub : S_lo ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hle8⟩
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hp2 := hp_pr.two_le
        have hne4 : p ≠ 4 := fun h => by rw [h] at hp_pr; norm_num at hp_pr
        have hne6 : p ≠ 6 := fun h => by rw [h] at hp_pr; norm_num at hp_pr
        have hne8 : p ≠ 8 := fun h => by rw [h] at hp_pr; norm_num at hp_pr
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      refine prod_subset_le_of_one_le hsub fun p hp => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact prime_weight_ge_one Nat.prime_two
      · exact prime_weight_ge_one Nat.prime_three
      · exact prime_weight_ge_one (by norm_num)
      · exact prime_weight_ge_one (by norm_num)
    have hhi : (∏ p ∈ S_hi, w p) ≤ Real.sqrt (m : ℝ) := by
      have h1 : (∏ p ∈ S_hi, w p) ≤ ∏ p ∈ S_hi, Real.sqrt (p : ℝ) := by
        refine prod_le_prod_of_nonneg S_hi (fun p hp => ?_) (fun p hp => ?_)
        · exact le_trans zero_le_one (prime_weight_ge_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
        · have hgt := (Finset.mem_filter.mp hp).2
          exact prime_weight_le_sqrt (by omega)
      have h2 : (∏ p ∈ S_hi, Real.sqrt (p : ℝ)) ≤ ∏ p ∈ m.primeFactors, Real.sqrt (p : ℝ) := by
        refine prod_subset_le_of_one_le (Finset.filter_subset _ _) fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have h3 : (∏ p ∈ m.primeFactors, Real.sqrt (p : ℝ)) = Real.sqrt ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p)]
      have h4 : (∏ p ∈ m.primeFactors, p) ≤ m :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) (Nat.prod_primeFactors_dvd m)
      have h5 : Real.sqrt ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast h4)
      linarith
    have hhi_nonneg : 0 ≤ ∏ p ∈ S_hi, w p :=
      Finset.prod_nonneg fun p hp =>
        le_trans zero_le_one (prime_weight_ge_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    have hnum_le : (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) ≤ K0 * Real.sqrt (m : ℝ) := by
      rw [hprod_eq, hsplit]
      exact mul_le_mul hlo hhi hhi_nonneg (by linarith)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdiv : (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2) ≤
        (K0 * Real.sqrt (m : ℝ)) / ((m : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hrhs_eq : (K0 * Real.sqrt (m : ℝ)) / ((m : ℝ) ^ 2) = K0 * ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ := by
      set s := Real.sqrt (m : ℝ)
      have hs2 : (m : ℝ) = s ^ 2 := (Real.sq_sqrt hm_pos.le).symm
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hm_pos
      rw [hs2]
      field_simp [hs_pos.ne']
    rwa [hrhs_eq] at hdiv
  calc
    (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Icc 1 M, K0 * ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ := Finset.sum_le_sum hterm
    _ = K0 * ∑ m ∈ Finset.Icc 1 M, ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ K0 * 3 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_cube_le_three M) (by linarith)
    _ = 3 * K0 := mul_comm _ _

-- Part 3: Tail bound via m / φ(m) = ∑_{h ∣ m} μ(h)² / φ(h)

private lemma div_totient_eq_sum_moebius_sq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) =
      ∑ h ∈ m.divisors, ((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ) := by
  have hm_ne : m ≠ 0 := by omega
  rw [div_totient_eq_prod hm_ne]
  have hprod_eq : (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) =
      ∏ p ∈ m.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    ring
  rw [hprod_eq]
  -- Evaluate RHS via multiplicativity on prime powers
  let g : ℕ → ℝ := fun n =>
    ∑ h ∈ n.divisors, ((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)
  change (∏ p ∈ m.primeFactors, (1 + ((p : ℝ) - 1)⁻¹)) = g m
  revert hm
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => 1 ≤ n →
      (∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 1)⁻¹)) = g n) ?_ ?_ ?_ ?_ m
  · intro p k hp hk _
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.prod_singleton]
    dsimp only [g]
    rw [Nat.divisors_prime_pow hp]
    have hsum :
        (∑ j ∈ Finset.range (k + 1),
          ((ArithmeticFunction.moebius (p ^ j) : ℝ) ^ 2) / (Nat.totient (p ^ j) : ℝ)) =
        1 + ((p : ℝ) - 1)⁻¹ := by
      have hk2 : 2 ≤ k + 1 := by omega
      rw [Finset.sum_range_succ']
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Finset.sum_range_succ']
      have htail :
          (∑ i ∈ Finset.range (k - 1),
            ((ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℝ) ^ 2) /
              (Nat.totient (p ^ (i + 1 + 1)) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hμ0 : ArithmeticFunction.moebius (p ^ (i + 2)) = 0 := by
          rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
          simp
        rw [show i + 1 + 1 = i + 2 by omega, hμ0]
        simp
      rw [htail, zero_add]
      simp only [zero_add, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one, Nat.totient_prime hp]
      rw [Nat.cast_sub hp.one_le]
      norm_num
      ring
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using hsum.symm
  · intro h0; omega
  · intro _
    simp [g]
  · intro a b ha hb hcop iha ihb _
    have ha_ne : a ≠ 0 := by omega
    have hb_ne : b ≠ 0 := by omega
    rw [Nat.primeFactors_mul ha_ne hb_ne,
        Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
        iha (by omega), ihb (by omega)]
    dsimp only [g]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
    · rintro ⟨d₁, d₂⟩ hxy
      rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h₁) (Nat.dvd_of_mem_divisors h₂),
        mul_ne_zero ha_ne hb_ne⟩
    · rintro ⟨d₁, d₂⟩ hxy ⟨d₁', d₂'⟩ hxy' heq
      rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
      rcases Finset.mem_product.mp hxy' with ⟨h₁', h₂'⟩
      have hd1 : d₁ ∣ a := Nat.dvd_of_mem_divisors h₁
      have hd2 : d₂ ∣ b := Nat.dvd_of_mem_divisors h₂
      have hd1' : d₁' ∣ a := Nat.dvd_of_mem_divisors h₁'
      have hd2' : d₂' ∣ b := Nat.dvd_of_mem_divisors h₂'
      have h1 : d₁ ∣ d₁' := ((hcop.coprime_dvd_left hd1).coprime_dvd_right hd2').dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right d₁ d₂)
      have h2 : d₁' ∣ d₁ := ((hcop.coprime_dvd_left hd1').coprime_dvd_right hd2).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right d₁' d₂')
      have heq1 : d₁ = d₁' := Nat.dvd_antisymm h1 h2
      have heq2 : d₂ = d₂' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h₁) (by simpa [heq1] using heq)
      exact Prod.ext heq1 heq2
    · intro d hd
      have hddvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha_ne⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb_ne⟩⟩
      · rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hddvd]
    · rintro ⟨d₁, d₂⟩ hxy
      rcases Finset.mem_product.mp hxy with ⟨h₁, h₂⟩
      have hcop_d : Nat.Coprime d₁ d₂ :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h₁)).coprime_dvd_right (Nat.dvd_of_mem_divisors h₂)
      have hμ : ArithmeticFunction.moebius (d₁ * d₂) =
          ArithmeticFunction.moebius d₁ * ArithmeticFunction.moebius d₂ :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d
      rw [hμ, Nat.totient_mul hcop_d]
      push_cast
      ring

private lemma sum_Ioc_inv_sq_le (L R : ℕ) :
    (∑ j ∈ Finset.Ioc L R, ((j : ℝ) ^ 2)⁻¹) ≤ if L = 0 then 2 else (L : ℝ)⁻¹ := by
  have htel : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (∑ j ∈ Finset.Ioc a b, ((j : ℝ) ^ 2)⁻¹) ≤ (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
    intro a b ha hab
    have hsum_eq : (∑ j ∈ Finset.Ioc a b, (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹)) =
        (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hak ih =>
        have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hstep : (∑ j ∈ Finset.Ioc a b, ((j : ℝ) ^ 2)⁻¹) ≤
        ∑ j ∈ Finset.Ioc a b, (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj2 : 2 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
      have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
        have : 1 ≤ j - 1 := by omega
        exact_mod_cast this
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hjm1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hjm1_pos.ne' hj_pos.ne',
          div_le_div_iff₀ (by positivity) (mul_pos hjm1_pos hj_pos)]
      rw [hjm1_cast]
      nlinarith
    linarith
  split_ifs with hL0
  · subst hL0
    rcases eq_or_ne R 0 with rfl | hR0
    · simp
    have hsplit : Finset.Ioc 0 R = insert 1 (Finset.Ioc 1 R) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : (((1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num
    rw [h1]
    have h2 := htel 1 R le_rfl (Nat.pos_of_ne_zero hR0)
    have hRnonneg : 0 ≤ (R : ℝ)⁻¹ := by positivity
    norm_num at h2
    linarith
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    by_cases hLR : L ≤ R
    · have h2 := htel L R hL1 hLR
      have hRnonneg : 0 ≤ (R : ℝ)⁻¹ := by positivity
      linarith
    · have hemp : Finset.Ioc L R = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity

private lemma part3 :
    ∃ C : ℝ, ∀ M K : ℕ, 1 ≤ M → M < K →
      (∑ m ∈ Finset.Ioc M K, ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2)) ≤ C / (M : ℝ) := by
  obtain ⟨C2, hC2_nonneg, hC2⟩ := part2_with_const
  refine ⟨2 * C2, fun M K hM hMK => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hexpand :
      (∑ m ∈ Finset.Ioc M K, ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2)) =
      ∑ m ∈ Finset.Ioc M K, ∑ h ∈ m.divisors,
        (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (((m : ℝ) ^ 2)⁻¹) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [div_totient_eq_sum_moebius_sq hm1, div_eq_mul_inv, Finset.sum_mul]
  rw [hexpand]
  have hswap :
      (∑ m ∈ Finset.Ioc M K, ∑ h ∈ m.divisors,
        (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (((m : ℝ) ^ 2)⁻¹)) =
      ∑ h ∈ Finset.Icc 1 K,
        (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) *
          ∑ m ∈ (Finset.Ioc M K).filter (fun m => h ∣ m), (((m : ℝ) ^ 2)⁻¹) := by
    calc
      (∑ m ∈ Finset.Ioc M K, ∑ h ∈ m.divisors,
          (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (((m : ℝ) ^ 2)⁻¹))
          = ∑ m ∈ Finset.Ioc M K, ∑ h ∈ Finset.Icc 1 K,
              if h ∣ m then (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (((m : ℝ) ^ 2)⁻¹) else 0 := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
              have hm_le : m ≤ K := (Finset.mem_Ioc.mp hm).2
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext h
              simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨hdvd, _⟩
                exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm_pos, le_trans (Nat.le_of_dvd hm_pos hdvd) hm_le⟩, hdvd⟩
              · rintro ⟨_, hdvd⟩
                exact ⟨hdvd, hm_pos.ne'⟩
      _ = ∑ h ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Ioc M K,
            if h ∣ m then (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (((m : ℝ) ^ 2)⁻¹) else 0 :=
            Finset.sum_comm
      _ = ∑ h ∈ Finset.Icc 1 K,
            (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) *
              ∑ m ∈ (Finset.Ioc M K).filter (fun m => h ∣ m), (((m : ℝ) ^ 2)⁻¹) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  have hinner_le : ∀ h ∈ Finset.Icc 1 K,
      (∑ m ∈ (Finset.Ioc M K).filter (fun m => h ∣ m), (((m : ℝ) ^ 2)⁻¹)) ≤
      2 / ((M : ℝ) * (h : ℝ)) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hbij :
        (∑ m ∈ (Finset.Ioc M K).filter (fun m => h ∣ m), (((m : ℝ) ^ 2)⁻¹)) =
        (((h : ℝ) ^ 2)⁻¹) * ∑ j ∈ Finset.Ioc (M / h) (K / h), (((j : ℝ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun j _ => h * j) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Ioc.mp hj with ⟨hj1, hj2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right h j⟩
        · have hdiv := Nat.div_add_mod M h
          have hmod := Nat.mod_lt M (show 0 < h by omega)
          have hmul : h * (M / h + 1) ≤ h * j := Nat.mul_le_mul_left h (by omega)
          nlinarith
        · calc h * j ≤ h * (K / h) := Nat.mul_le_mul_left h hj2
            _ ≤ K := Nat.mul_div_le K h
      · intro j₁ _ j₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (show 0 < h by omega) heq
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmIoc, hdvd⟩
        rcases Finset.mem_Ioc.mp hmIoc with ⟨hm1, hm2⟩
        rcases hdvd with ⟨j, rfl⟩
        refine ⟨j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hle
          have hle' : j ≤ M / h := le_of_not_gt hle
          have : h * j ≤ M := le_trans (Nat.mul_le_mul_left h hle') (Nat.mul_div_le M h)
          omega
        · exact (Nat.le_div_iff_mul_le (show 0 < h by omega)).mpr (by rw [mul_comm]; exact hm2)
      · intro j _
        push_cast
        ring
    rw [hbij]
    have hsq_le := sum_Ioc_inv_sq_le (M / h) (K / h)
    have hmul_le : (((h : ℝ) ^ 2)⁻¹) * ∑ j ∈ Finset.Ioc (M / h) (K / h), (((j : ℝ) ^ 2)⁻¹) ≤
        (((h : ℝ) ^ 2)⁻¹) * (if M / h = 0 then 2 else ((M / h : ℕ) : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    refine le_trans hmul_le ?_
    split_ifs with hMh0
    · have hM_lt_h : M < h := (Nat.div_eq_zero_iff.mp hMh0).resolve_left (by omega)
      have hM_le_h : (M : ℝ) ≤ (h : ℝ) := by exact_mod_cast hM_lt_h.le
      rw [inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have hMh_pos : 1 ≤ M / h := Nat.pos_of_ne_zero hMh0
      have hMh_rpos : (0 : ℝ) < ((M / h : ℕ) : ℝ) := by exact_mod_cast hMh_pos
      have hM_le : M < h * (M / h + 1) := by
        have hdiv := Nat.div_add_mod M h
        have hmod := Nat.mod_lt M (show 0 < h by omega)
        nlinarith
      have hM_le_2 : (M : ℝ) ≤ 2 * (h : ℝ) * ((M / h : ℕ) : ℝ) := by
        have h1 : (M : ℝ) ≤ (h : ℝ) * (((M / h : ℕ) : ℝ) + 1) := by exact_mod_cast hM_le.le
        have h2 : (1 : ℝ) ≤ ((M / h : ℕ) : ℝ) := by exact_mod_cast hMh_pos
        nlinarith
      rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hsum_bound :
      (∑ h ∈ Finset.Icc 1 K,
        (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) *
          ∑ m ∈ (Finset.Ioc M K).filter (fun m => h ∣ m), (((m : ℝ) ^ 2)⁻¹)) ≤
      (2 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 K, (A h) ^ 2 * ((h : ℝ) / (Nat.totient h : ℝ)) / ((h : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hφ_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh1
    have hμsq_le : ((ArithmeticFunction.moebius h : ℝ) ^ 2) ≤ 1 := by
      have habs := ArithmeticFunction.abs_moebius_le_one (n := h)
      have hr : |(ArithmeticFunction.moebius h : ℝ)| ≤ 1 := by exact_mod_cast habs
      have h0 : (0 : ℝ) ≤ |(ArithmeticFunction.moebius h : ℝ)| := abs_nonneg _
      rw [← sq_abs]
      nlinarith
    have hA_sq : 1 ≤ (A h) ^ 2 := by
      have := one_le_A h
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left (hinner_le h hh)
      (div_nonneg (sq_nonneg (ArithmeticFunction.moebius h : ℝ)) hφ_pos.le)
    have h2 : (((ArithmeticFunction.moebius h : ℝ) ^ 2) / (Nat.totient h : ℝ)) * (2 / ((M : ℝ) * (h : ℝ))) ≤
        (1 / (Nat.totient h : ℝ)) * (2 / ((M : ℝ) * (h : ℝ))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμsq_le hφ_pos.le) (by positivity)
    have h3 : (1 / (Nat.totient h : ℝ)) * (2 / ((M : ℝ) * (h : ℝ))) =
        (2 / (M : ℝ)) * (1 * ((h : ℝ) / (Nat.totient h : ℝ)) / ((h : ℝ) ^ 2)) := by
      field_simp [hM_pos.ne', hh_pos.ne', hφ_pos.ne']
    have h4 : (2 / (M : ℝ)) * (1 * ((h : ℝ) / (Nat.totient h : ℝ)) / ((h : ℝ) ^ 2)) ≤
        (2 / (M : ℝ)) * ((A h) ^ 2 * ((h : ℝ) / (Nat.totient h : ℝ)) / ((h : ℝ) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hA_sq (by positivity)
    linarith
  have hfinal := mul_le_mul_of_nonneg_left (hC2 K) (show (0 : ℝ) ≤ 2 / (M : ℝ) by positivity)
  have heq : (2 / (M : ℝ)) * C2 = (2 * C2) / (M : ℝ) := by ring
  linarith

end Conjectures.NegMoments.BdhSmoothShortRegrouping_aux

theorem Conjectures.NegMoments.BdhSmoothShortRegrouping :
    letI := Classical.propDecidable; let A (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹; (∀ (Q : ℝ) (F : (q l : ℕ) → DirichletCharacter ℂ l → ℝ), 2 ≤ Q → (∀ q l χ, 0 ≤ F q l χ) → (∑ q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊, (1 / (Nat.totient q : ℝ)) * ∑ l ∈ q.divisors, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F q l χ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, (2 * Q / ((m : ℝ) ^ 2)) * ((m : ℝ) / (Nat.totient m : ℝ)) * ((1 / ((Q / (m : ℝ)) ^ 2)) * ∑ l ∈ Finset.Ioc ⌊(Q / (m : ℝ)) / 2⌋₊ ⌊Q / (m : ℝ)⌋₊, ((l : ℝ) / (Nat.totient l : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ l)).filter (·.IsPrimitive), F (l * m) l χ)) ∧ (∃ C : ℝ, ∀ M : ℕ, (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2)) ≤ C) ∧ (∃ C : ℝ, ∀ M K : ℕ, 1 ≤ M → M < K → (∑ m ∈ Finset.Ioc M K, ((m : ℝ) / (Nat.totient m : ℝ)) / ((m : ℝ) ^ 2)) ≤ C / (M : ℝ)) := by
  classical
  refine ⟨fun Q F hQ hF => Conjectures.NegMoments.BdhSmoothShortRegrouping_aux.part1 Q F hQ hF,
          ?_, Conjectures.NegMoments.BdhSmoothShortRegrouping_aux.part3⟩
  obtain ⟨C, _, hC⟩ := Conjectures.NegMoments.BdhSmoothShortRegrouping_aux.part2_with_const
  exact ⟨C, hC⟩
