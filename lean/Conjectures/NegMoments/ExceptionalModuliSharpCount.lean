import MertensRH.EndToEndClosures
import Conjectures.NegMoments.ExceptionalModuliDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: nap. Exceptional conductors in the critical-endpoint negative moment. -/

open Finset

namespace ExceptionalModuli

open Conjectures.NegMoments.CriticalEndpointDirichletMoment_aux
open ExceptionalModuliDensity

noncomputable def density (q : ℕ) : ℝ := ((prims q).card : ℝ) / (q : ℝ)

noncomputable def modulusTotal (q : ℕ) (k η t : ℝ) : ℝ :=
  letI := Classical.propDecidable
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ ∈ prims q, ‖χ.LFunction ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))

noncomputable def exceptional (Q k η t threshold : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊).filter fun q ↦
    0 < (prims q).card ∧ threshold < modulusTotal q k η t / (prims q).card

/-- Uniform count at each admissible point, with a single threshold constant. -/
def CountBound (k c : ℝ) (bound : ℝ → ℝ → ℝ) : Prop :=
  ∃ C Q₀ : ℝ, 0 < C ∧ 10 ≤ Q₀ ∧
    ∀ Q η t b : ℝ, Q₀ ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 →
      |t| ≤ 100 * Real.log Q → 1 ≤ b →
        ((exceptional Q k η t (b * (C * η ^ (-(k ^ 2))))).card : ℝ) ≤ bound Q b

theorem dyadic_mem {q : ℕ} {Q : ℝ} (hQ : 10 ≤ Q)
    (hq : q ∈ Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊) :
    0 < q ∧ Q / 2 < (q : ℝ) ∧ (q : ℝ) ≤ Q := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hq
  exact ⟨(Nat.zero_le _).trans_lt h₁,
    (Nat.floor_lt (by linarith : 0 ≤ Q / 2)).mp h₁,
    (Nat.le_floor_iff (by linarith : 0 ≤ Q)).mp h₂⟩

theorem primitive_mass_le {Q : ℝ} (hQ : 10 ≤ Q) : primCard Q ≤ Q ^ 2 := by
  classical
  let S := Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊
  have hS : (S.card : ℝ) ≤ Q := by
    have hsub : S ⊆ Finset.Ioc 0 ⌊Q⌋₊ := fun q hq ↦ Finset.mem_Ioc.mpr
      ⟨(dyadic_mem hQ hq).1, (Finset.mem_Ioc.mp hq).2⟩
    have hN : S.card ≤ ⌊Q⌋₊ := by simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hN).trans (Nat.floor_le (by linarith))
  calc
    primCard Q ≤ ∑ _q ∈ S, Q := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have : NeZero q := ⟨(dyadic_mem hQ hq).1.ne'⟩
      have hcard : (prims q).card ≤ q := by
        unfold prims
        exact (Finset.card_filter_le _ _).trans (by
          rw [Finset.card_univ, card_dirichletCharacter_eq_totient]
          exact Nat.totient_le q)
      exact (Nat.cast_le.mpr hcard).trans (dyadic_mem hQ hq).2.2
    _ = (S.card : ℝ) * Q := by simp
    _ ≤ Q ^ 2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right hS (by linarith)

theorem exceptional_density_mass (hGRH : MertensRH.DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) :
    ∃ C Q₀ : ℝ, 0 < C ∧ 10 ≤ Q₀ ∧
      ∀ Q η t b : ℝ, Q₀ ≤ Q → c / Real.log Q ≤ η → η ≤ 1 / 4 →
        |t| ≤ 100 * Real.log Q → 1 ≤ b →
          ∑ q ∈ exceptional Q k η t (b * (C * η ^ (-(k ^ 2)))), density q ≤ 2 * Q / b := by
  classical
  obtain ⟨C, Q₀, hC, hQ₀, hmoment⟩ :=
    MertensRH.thm1_2_critical_endpoint_dirichlet_grh hGRH k c hk hk₁ hc
  refine ⟨C, max Q₀ 1000000, hC, hQ₀.trans (le_max_left _ _), ?_⟩
  intro Q η t b hQ hη hη₁ ht hb
  have hQ₀' := (le_max_left Q₀ 1000000).trans hQ
  have hQ' : 10 ≤ Q := hQ₀.trans hQ₀'
  have hQpos : 0 < Q := by linarith
  have hbpos : 0 < b := by linarith
  have hpos : 0 < η := (div_pos hc (Real.log_pos (by linarith))).trans_le hη
  let U := C * η ^ (-(k ^ 2))
  have hU : 0 < U := mul_pos hC (Real.rpow_pos_of_pos hpos _)
  let S := Finset.Ioc ⌊Q / 2⌋₊ ⌊Q⌋₊
  let B := exceptional Q k η t (b * U)
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hP : 0 < primCard Q := by
    have h := primCard_lower ((le_max_right Q₀ 1000000).trans hQ)
    exact (show 0 < (0.01 : ℝ) * Q ^ 2 by positivity).trans_le h
  have hsum : (∑ q ∈ S, modulusTotal q k η t) ≤ U * primCard Q := by
    apply (div_le_iff₀ hP).mp
    simpa only [S, U, modulusTotal, primCard, prims] using hmoment Q η t hQ₀' hη hη₁ ht
  have hmarkov : ∑ q ∈ B, ((prims q).card : ℝ) ≤ primCard Q / b := by
    apply (le_div_iff₀ hbpos).mpr
    apply (mul_le_mul_iff_of_pos_left hU).mp
    calc
      _ = ∑ q ∈ B, (b * U) * ((prims q).card : ℝ) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ ∑ q ∈ B, modulusTotal q k η t := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hh := (Finset.mem_filter.mp hq).2
        exact (lt_div_iff₀ (by exact_mod_cast hh.1)).mp hh.2 |>.le
      _ ≤ ∑ q ∈ S, modulusTotal q k η t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hB
        intro q _ _
        unfold modulusTotal
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ _ := hsum
  calc
    _ ≤ (∑ q ∈ B, ((prims q).card : ℝ)) / (Q / 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun q hq ↦ div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (by positivity) (dyadic_mem hQ' (hB hq)).2.1.le
    _ ≤ (Q ^ 2 / b) / (Q / 2) := by
      gcongr
      exact hmarkov.trans (div_le_div_of_nonneg_right (primitive_mass_le hQ') hbpos.le)
    _ = _ := by field_simp [hQpos.ne']

theorem holder_count (m : ℕ) (hm : 1 ≤ m) (B : Finset ℕ)
    (hB : ∀ q ∈ B, 0 < q ∧ 0 < (prims q).card) :
    (B.card : ℝ) ≤ (∑ q ∈ B, density q) ^ ((m : ℝ) / (m + 1)) *
      (∑ q ∈ B, densityInverse q ^ m) ^ (1 / (m + 1 : ℝ)) := by
  let p : ℝ := ((m : ℝ) + 1) / m
  let r : ℝ := (m : ℝ) + 1
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp : 1 < p := (lt_div_iff₀ hm₀).mpr (by linarith)
  have hr : 0 < r := by dsimp [r]; positivity
  have hpr : p.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp [p, r]
    field_simp⟩
  have hrec : 1 / p = (m : ℝ) / (m + 1) := by simp [p]
  have hu (q : ℕ) (hq : q ∈ B) : 0 < density q := by
    exact div_pos (by exact_mod_cast (hB q hq).2) (by exact_mod_cast (hB q hq).1)
  have hv (q : ℕ) (hq : q ∈ B) : 0 < densityInverse q := by
    exact div_pos (by exact_mod_cast (hB q hq).1) (by exact_mod_cast (hB q hq).2)
  have huv (q : ℕ) (hq : q ∈ B) : density q * densityInverse q = 1 := by
    have hn : (q : ℝ) ≠ 0 := by exact_mod_cast (hB q hq).1.ne'
    have hd : ((prims q).card : ℝ) ≠ 0 := by exact_mod_cast (hB q hq).2.ne'
    unfold density densityInverse
    change ((prims q).card : ℝ) / q * ((q : ℝ) / (prims q).card) = 1
    field_simp
  let f (q : ℕ) := density q ^ (1 / p)
  let g (q : ℕ) := densityInverse q ^ (1 / p)
  have hs : (∑ q ∈ B, f q * g q) = (B.card : ℝ) := by
    calc
      _ = ∑ _q ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        dsimp only [f, g]
        rw [← Real.mul_rpow (hu q hq).le (hv q hq).le, huv q hq, Real.one_rpow]
      _ = _ := by simp
  have hf : ∑ q ∈ B, f q ^ p = ∑ q ∈ B, density q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only [f]
    rw [← Real.rpow_mul (hu q hq).le, one_div_mul_cancel (lt_trans zero_lt_one hp).ne',
      Real.rpow_one]
  have hg : ∑ q ∈ B, g q ^ r = ∑ q ∈ B, densityInverse q ^ m := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only [g]
    rw [← Real.rpow_mul (hv q hq).le, hrec,
      show ((m : ℝ) / (m + 1)) * r = m from div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := B) (f := f) (g := g) hpr
    (fun q hq ↦ Real.rpow_nonneg (hu q hq).le _) (fun q hq ↦ Real.rpow_nonneg (hv q hq).le _)
  simpa only [hs, hf, hg, hrec, r] using hh

theorem holder (hGRH : MertensRH.DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ CountBound k c
      (fun Q b ↦ A * Q * b ^ (-((m : ℝ) / (m + 1)))) := by
  classical
  obtain ⟨D, hD, hmoment⟩ := reciprocal_moment m
  let e : ℝ := (m : ℝ) / (m + 1)
  let f : ℝ := 1 / (m + 1 : ℝ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hef : e + f = 1 := by dsimp [e, f]; field_simp
  obtain ⟨C, Q₀, hC, hQ₀, hmass⟩ := exceptional_density_mass hGRH k c hk hk₁ hc
  refine ⟨2 ^ e * D ^ f, by positivity, C, Q₀, hC, hQ₀, ?_⟩
  intro Q η t b hQ hη hη₁ ht hb
  let B := exceptional Q k η t (b * (C * η ^ (-(k ^ 2))))
  have hQ' := hQ₀.trans hQ
  have hB (q : ℕ) (hq : q ∈ B) : 0 < q ∧ 0 < (prims q).card :=
    ⟨(dyadic_mem hQ' (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2.1⟩
  have hsub : B ⊆ (Finset.Ioc 0 ⌊Q⌋₊).filter
      (fun q ↦ 0 < (SingleModulusHybrid.primSet q).card) := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hB q hq).1,
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2⟩, (hB q hq).2⟩
  have hMom : ∑ q ∈ B, densityInverse q ^ m ≤ D * Q := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ ?_)).trans
      ((hmoment ⌊Q⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hD.le))
    unfold densityInverse
    positivity
  have hQpos : 0 < Q := by linarith
  have hbpos : 0 < b := by linarith
  calc
    _ ≤ (∑ q ∈ B, density q) ^ e * (∑ q ∈ B, densityInverse q ^ m) ^ f :=
      holder_count m hm B hB
    _ ≤ (2 * Q / b) ^ e * (D * Q) ^ f := by
      have hNN : 0 ≤ ∑ q ∈ B, density q := Finset.sum_nonneg fun q _ ↦ by unfold density; positivity
      exact mul_le_mul (Real.rpow_le_rpow hNN (hmass Q η t b hQ hη hη₁ ht hb) he)
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by unfold densityInverse; positivity) hMom hf)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by unfold densityInverse; positivity) _)
        (by positivity)
    _ = _ := by
      change (2 * Q / b) ^ e * (D * Q) ^ f = (2 ^ e * D ^ f) * Q * b ^ (-e)
      rw [Real.div_rpow (by positivity) hbpos.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hQpos.le,
        Real.mul_rpow hD.le hQpos.le, Real.rpow_neg hbpos.le, div_eq_mul_inv]
      calc
        _ = (2 ^ e * D ^ f) * (Q ^ e * Q ^ f) * (b ^ e)⁻¹ := by ring
        _ = _ := by rw [← Real.rpow_add hQpos, hef, Real.rpow_one]

theorem mertens (hGRH : MertensRH.DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ CountBound k c
      (fun Q b ↦ A * (Q / b) * (Real.log (Real.log (3 * Q))) ^ 2) := by
  classical
  obtain ⟨D, hD, hden⟩ := mertens_density
  obtain ⟨C, Q₀, hC, hQ₀, hmass⟩ := exceptional_density_mass hGRH k c hk hk₁ hc
  refine ⟨2 * D, by positivity, C, Q₀, hC, hQ₀, ?_⟩
  intro Q η t b hQ hη hη₁ ht hb
  let B := exceptional Q k η t (b * (C * η ^ (-(k ^ 2))))
  let R := D * (Real.log (Real.log (3 * Q))) ^ 2
  have hR : 0 ≤ R := mul_nonneg hD.le (sq_nonneg _)
  have hQ' := hQ₀.trans hQ
  calc
    _ = ∑ _q ∈ B, (1 : ℝ) := by simp [B]
    _ ≤ ∑ q ∈ B, R * density q := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      obtain ⟨hqS, hqprim, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq₀, _, hqQ⟩ := dyadic_mem hQ' hqS
      have hp : 0 < ((prims q).card : ℝ) := by exact_mod_cast hqprim
      have hcast : (0 : ℝ) < q := by exact_mod_cast hq₀
      have hh := hden Q q hQ' hq₀ hqQ hqprim
      change (q : ℝ) / ((prims q).card : ℝ) ≤ R at hh
      unfold density
      rw [← mul_div_assoc, le_div_iff₀ hcast, one_mul]
      exact (div_le_iff₀ hp).mp hh
    _ ≤ R * (2 * Q / b) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass Q η t b hQ hη hη₁ ht hb) hR
    _ = _ := by dsimp [R]; ring

end ExceptionalModuli

namespace Conjectures.NegMoments

theorem ExceptionalModuliSharpCount (hGRH : MertensRH.DirichletGRH)
    (k c : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ExceptionalModuli.CountBound k c
      (fun Q b ↦ A * Q * b ^ (-((m : ℝ) / (m + 1)))) :=
  ExceptionalModuli.holder hGRH k c hk hk₁ hc m hm

end Conjectures.NegMoments
