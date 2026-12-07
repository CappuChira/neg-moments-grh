import Mathlib

namespace Conjectures.NegMoments.PrimitiveCharGramIdentity_aux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma star_dirichlet_apply {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {a : ZMod d} (ha : IsUnit a) :
    star (χ a) = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod d)) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod d)‖ ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
  have hnorm : ‖χ (u : ZMod d)‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ < 1 ^ Fintype.card (ZMod d)ˣ :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
      rw [one_pow] at this
      linarith
    · have : (1 : ℝ) ^ Fintype.card (ZMod d)ˣ < ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ :=
        pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      rw [one_pow] at this
      linarith
  have hstar_mul : star (χ (u : ZMod d)) * χ (u : ZMod d) = 1 := by
    have hmul : χ (u : ZMod d) * star (χ (u : ZMod d)) = ((‖χ (u : ZMod d)‖ : ℂ) ^ 2) := by
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (χ (u : ZMod d))
    rw [mul_comm, hmul, hnorm]
    norm_num
  have hinv_one : (u : ZMod d)⁻¹ * (u : ZMod d) = 1 :=
    (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod d)).mpr rfl
  have hinv_mul : χ ((u : ZMod d)⁻¹) * χ (u : ZMod d) = 1 := by
    rw [← map_mul, hinv_one, map_one]
  have hne0 : χ (u : ZMod d) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv_mul
    exact zero_ne_one hinv_mul
  exact mul_right_cancel₀ hne0 (hstar_mul.trans hinv_mul.symm)

private lemma zmod_natCast_eq_iff_dvd_dist {d m n : ℕ} :
    (n : ZMod d) = (m : ZMod d) ↔ d ∣ Nat.dist m n := by
  rw [ZMod.natCast_eq_natCast_iff]
  unfold Nat.dist
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' h)
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    exact Nat.modEq_iff_dvd' h

private lemma allSum_eq {d m n : ℕ} [NeZero d] (hn : Nat.Coprime n d) :
    (∑ χ : DirichletCharacter ℂ d, χ (m : ZMod d) * star (χ (n : ZMod d))) =
      if d ∣ Nat.dist m n then (d.totient : ℂ) else 0 := by
  have hun : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hn
  calc
    ∑ χ : DirichletCharacter ℂ d, χ (m : ZMod d) * star (χ (n : ZMod d))
        = ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * χ (m : ZMod d) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [star_dirichlet_apply χ hun, mul_comm]
    _ = if (n : ZMod d) = (m : ZMod d) then (d.totient : ℂ) else 0 :=
          DirichletCharacter.sum_char_inv_mul_char_eq ℂ hun (m : ZMod d)
    _ = if d ∣ Nat.dist m n then (d.totient : ℂ) else 0 := by
          simp only [zmod_natCast_eq_iff_dvd_dist]

open Classical in
private lemma allSum_eq_sum_divisors_primSum {k m n : ℕ} [NeZero k]
    (hm : Nat.Coprime m k) (hn : Nat.Coprime n k) :
    (∑ χ : DirichletCharacter ℂ k, χ (m : ZMod k) * star (χ (n : ZMod k))) =
      ∑ d ∈ k.divisors,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive),
          ψ (m : ZMod d) * star (ψ (n : ZMod d)) := by
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ k)), χ.conductor ∈ k.divisors := by
    intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne k⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  symm
  refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hdk ψ) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel ψ hdk]
    exact hψ
  · intro ψ₁ _ ψ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hdk heq
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    refine ⟨DirichletCharacter.changeLevel (dvd_of_eq hχ) χ.primitiveCharacter, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirichletCharacter.isPrimitive_def]
      rw [DirichletCharacter.conductor_changeLevel χ.primitiveCharacter (dvd_of_eq hχ),
        χ.primitiveCharacter_isPrimitive, hχ]
    · rw [← DirichletCharacter.changeLevel_trans]
      exact χ.changeLevel_primitiveCharacter
  · intro ψ _
    have hm_int : IsCoprime (m : ℤ) (k : ℤ) := hm.isCoprime
    have hn_int : IsCoprime (n : ℤ) (k : ℤ) := hn.isCoprime
    have h1 : (DirichletCharacter.changeLevel hdk ψ) (m : ZMod k) = ψ (m : ZMod d) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := ψ) hdk hm_int
    have h2 : (DirichletCharacter.changeLevel hdk ψ) (n : ZMod k) = ψ (n : ZMod d) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := ψ) hdk hn_int
    rw [h1, h2]

open Classical in
private lemma primSum_eq_gramEntry {q m n : ℕ} (hq : 1 ≤ q)
    (hm : Nat.Coprime m q) (hn : Nat.Coprime n q) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        χ (m : ZMod q) * star (χ (n : ZMod q))) =
      ((∑ d ∈ q.divisors,
        if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ)
        else 0 : ℝ) : ℂ) := by
  let f : ℕ → ℂ := fun d =>
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive),
      ψ (m : ZMod d) * star (ψ (n : ZMod d))
  let g : ℕ → ℂ := fun d =>
    if d ∣ Nat.dist m n then (d.totient : ℂ) else 0
  have hfg : ∀ k > 0, k ∈ {x : ℕ | x ∣ q} → (∑ d ∈ k.divisors, f d) = g k := by
    intro k hk hkq
    have : NeZero k := ⟨hk.ne'⟩
    have hmk : Nat.Coprime m k := hm.coprime_dvd_right hkq
    have hnk : Nat.Coprime n k := hn.coprime_dvd_right hkq
    rw [← allSum_eq_sum_divisors_primSum hmk hnk, allSum_eq hnk]
  have hinv :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ) (f := f) (g := g)
      {x : ℕ | x ∣ q} (fun a b hab hb => dvd_trans hab hb)).mp hfg q (by omega) dvd_rfl
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (μ x : ℂ) * g y)] at hinv
  change f q = _
  rw [← hinv]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only [g]
  split_ifs <;> simp

end Conjectures.NegMoments.PrimitiveCharGramIdentity_aux

theorem Conjectures.NegMoments.PrimitiveCharGramIdentity :
    letI := Classical.propDecidable; ∀ (q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ), 1 ≤ q → (∀ n ∈ S, Nat.Coprime n q) → let gramEntry (m n : ℕ) : ℝ := ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) else 0; (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) = ∑ m ∈ S, ∑ n ∈ S, gramEntry m n * (a m * star (a n)).re := by
  classical
  intro q S a hq hS
  dsimp only
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    have h := Complex.mul_conj z
    have hre := congrArg Complex.re h
    simpa [Complex.normSq_eq_norm_sq, sq] using hre.symm
  simp_rw [hnorm_sq]
  rw [← Complex.re_sum]
  have hexpand :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        (∑ n ∈ S, a n * χ (n : ZMod q)) * star (∑ n ∈ S, a n * χ (n : ZMod q))) =
      ∑ m ∈ S, ∑ n ∈ S,
        (a m * star (a n)) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            χ (m : ZMod q) * star (χ (n : ZMod q))) := by
    calc
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          (∑ n ∈ S, a n * χ (n : ZMod q)) * star (∑ n ∈ S, a n * χ (n : ZMod q)))
          = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ∑ m ∈ S, ∑ n ∈ S,
                (a m * star (a n)) * (χ (m : ZMod q) * star (χ (n : ZMod q))) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [star_mul']
              ring
      _ = ∑ m ∈ S, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ∑ n ∈ S, (a m * star (a n)) * (χ (m : ZMod q) * star (χ (n : ZMod q))) :=
            Finset.sum_comm
      _ = ∑ m ∈ S, ∑ n ∈ S,
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              (a m * star (a n)) * (χ (m : ZMod q) * star (χ (n : ZMod q))) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ S, ∑ n ∈ S,
            (a m * star (a n)) *
              (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
                χ (m : ZMod q) * star (χ (n : ZMod q))) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
  rw [hexpand, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hprim := Conjectures.NegMoments.PrimitiveCharGramIdentity_aux.primSum_eq_gramEntry hq (hS m hm) (hS n hn)
  convert congrArg (fun z : ℂ => ((a m * star (a n)) * z).re) hprim using 1
  simp [Complex.mul_re, mul_comm]
