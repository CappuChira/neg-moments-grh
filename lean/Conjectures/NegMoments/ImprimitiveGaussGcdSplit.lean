import Mathlib

namespace Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def e (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))

private noncomputable def G (h : ℕ) (a : ℤ) (ψ : DirichletCharacter ℂ h) : ℂ :=
  ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
    e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))

private noncomputable def τ (l : ℕ) (χ : DirichletCharacter ℂ l) : ℂ :=
  ∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((v : ℝ) / (l : ℝ))

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_add (u v : ℝ) : e (u + v) = e u * e v := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (u : ℝ) : e (-u) = star (e u) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e_add_int (u : ℝ) (k : ℤ) : e (u + (k : ℝ)) = e u := by
  rw [e_add, e_int, mul_one]

private lemma e_nat_mul (u : ℝ) (n : ℕ) : e ((n : ℝ) * u) = (e u) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma e_eq_of_modeq {m : ℕ} (hm : 0 < m) {x y : ℤ} (h : (x : ZMod m) = (y : ZMod m)) :
    e ((x : ℝ) / (m : ℝ)) = e ((y : ℝ) / (m : ℝ)) := by
  have hdvd : (m : ℤ) ∣ (x - y) := by
    have h1 : (x : ZMod m) - (y : ZMod m) = 0 := sub_eq_zero.mpr h
    rw [← Int.cast_sub] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) m).mp h1
  rcases hdvd with ⟨k, hk⟩
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdiff : (x : ℝ) / (m : ℝ) = (y : ℝ) / (m : ℝ) + (k : ℝ) := by
    have hk_r : (x : ℝ) - (y : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hm_ne]
    linarith
  rw [hdiff, e_add_int]

private lemma sum_e_geom {m : ℕ} (hm : 0 < m) (a : ℤ) :
    (∑ t ∈ Finset.range m, e ((a : ℝ) * (t : ℝ) / (m : ℝ))) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set z : ℂ := e ((a : ℝ) / (m : ℝ))
  have hterm : ∀ t : ℕ, e ((a : ℝ) * (t : ℝ) / (m : ℝ)) = z ^ t := by
    intro t
    have : (a : ℝ) * (t : ℝ) / (m : ℝ) = (t : ℝ) * ((a : ℝ) / (m : ℝ)) := by ring
    rw [this, e_nat_mul]
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hz1 : z = 1 := by
      dsimp only [z]
      have hdiv : (((m * k : ℤ) : ℝ) / (m : ℝ)) = (k : ℝ) := by
        push_cast; field_simp [hm_ne]
      rw [hdiv, e_int]
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z, e] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (((a : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hk]; ring
      have hrat_r : (a : ℝ) / (m : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hrat
        simpa using this
      have ha_eq : (a : ℝ) = (m : ℝ) * (k : ℝ) := by
        rw [div_eq_iff hm_ne] at hrat_r
        linarith
      have ha_int : a = (m : ℤ) * k := by exact_mod_cast ha_eq
      exact hdvd ⟨k, ha_int⟩
    have hzm : z ^ m = 1 := by
      dsimp only [z]
      rw [← e_nat_mul]
      have : (m : ℝ) * ((a : ℝ) / (m : ℝ)) = (a : ℝ) := by field_simp [hm_ne]
      rw [this, e_int]
    have hmul := geom_sum_mul z m
    rw [hzm, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz_ne)

private lemma norm_dirichlet_apply_of_isUnit {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {a : ZMod d} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod d)) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod d)‖ ^ (Fintype.card (ZMod d)ˣ) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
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

private lemma star_dirichlet_eq_inv {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm := norm_dirichlet_apply_of_isUnit χ ha
    have hstar_mul : star (χ a) * χ a = 1 := by
      have hmul : χ a * star (χ a) = ((‖χ a‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (χ a)
      rw [mul_comm, hmul, hnorm]; norm_num
    have hinv_mul : χ⁻¹ a * χ a = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ha]
    have hne0 : χ a ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hinv_mul; exact zero_ne_one hinv_mul
    exact mul_right_cancel₀ hne0 (hstar_mul.trans hinv_mul.symm)
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, star_zero]

private lemma star_dirichlet_apply_unit {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {a : ZMod d} (ha : IsUnit a) : star (χ a) = χ a⁻¹ := by
  rw [star_dirichlet_eq_inv]
  obtain ⟨u, rfl⟩ := ha
  have hinv_one : (u : ZMod d)⁻¹ * (u : ZMod d) = 1 :=
    (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod d)).mpr rfl
  have h1 : χ ((u : ZMod d)⁻¹) * χ (u : ZMod d) = 1 := by
    rw [← map_mul, hinv_one, map_one]
  have h2 : χ⁻¹ (u : ZMod d) * χ (u : ZMod d) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
  have hne0 : χ (u : ZMod d) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne0 (h2.trans h1.symm)

private noncomputable def stdAddChar (l : ℕ) [NeZero l] : AddChar (ZMod l) ℂ :=
  { toFun := fun x => e ((x.val : ℝ) / (l : ℝ))
    map_zero_eq_one' := by simp [e_zero]
    map_add_eq_mul' := fun x y => by
      change e (((x + y).val : ℝ) / (l : ℝ)) =
        e ((x.val : ℝ) / (l : ℝ)) * e ((y.val : ℝ) / (l : ℝ))
      rw [← e_add]
      have h := e_eq_of_modeq (m := l) (x := ((x + y).val : ℤ)) (y := (x.val : ℤ) + (y.val : ℤ))
        (Nat.pos_of_ne_zero (NeZero.ne l)) (by simp)
      push_cast at h
      rw [add_div] at h
      exact h }

private lemma stdAddChar_apply {l : ℕ} [NeZero l] (x : ZMod l) :
    stdAddChar l x = e ((x.val : ℝ) / (l : ℝ)) := rfl

private lemma stdAddChar_natCast {l : ℕ} [NeZero l] (v : ℕ) :
    stdAddChar l (v : ZMod l) = e ((v : ℝ) / (l : ℝ)) := by
  rw [stdAddChar_apply]
  have hmodeq : ((((v : ZMod l).val : ℤ)) : ZMod l) = ((v : ℤ) : ZMod l) := by simp
  have h := e_eq_of_modeq (Nat.pos_of_ne_zero (NeZero.ne l)) hmodeq
  simpa only [Int.cast_natCast] using h

private lemma stdAddChar_mulShift_apply {l : ℕ} [NeZero l] (c : ℤ) (v : ℕ) :
    (stdAddChar l).mulShift (c : ZMod l) (v : ZMod l) = e ((c : ℝ) * (v : ℝ) / (l : ℝ)) := by
  rw [AddChar.mulShift_apply, stdAddChar_apply]
  have hmodeq : (((((c : ZMod l) * (v : ZMod l)).val : ℤ)) : ZMod l) = ((c * (v : ℤ) : ℤ) : ZMod l) := by
    simp
  have h := e_eq_of_modeq (Nat.pos_of_ne_zero (NeZero.ne l)) hmodeq
  simpa [Int.cast_mul] using h

private lemma tau_eq_gaussSum {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) :
    τ l χ = gaussSum χ⁻¹ (stdAddChar l) := by
  unfold τ gaussSum
  refine Finset.sum_bij (fun v _ => (v : ZMod l)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := Finset.mem_range.mp hv₁
    have h2 := Finset.mem_range.mp hv₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro v _
    rw [star_dirichlet_eq_inv, stdAddChar_natCast]

private lemma shifted_tau_eq {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ.IsPrimitive)
    (c : ℤ) :
    (∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))) =
      χ (c : ZMod l) * τ l χ := by
  have hsum :
      (∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))) =
      gaussSum χ⁻¹ ((stdAddChar l).mulShift (c : ZMod l)) := by
    unfold gaussSum
    refine Finset.sum_bij (fun v _ => (v : ZMod l)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := Finset.mem_range.mp hv₁
      have h2 := Finset.mem_range.mp hv₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro v _
      rw [star_dirichlet_eq_inv, stdAddChar_mulShift_apply]
  rw [hsum, gaussSum_mulShift_of_isPrimitive (stdAddChar l) hχ.inv (c : ZMod l), inv_inv,
      tau_eq_gaussSum]

private lemma norm_tau_eq_sqrt {l : ℕ} (hl : 1 ≤ l) {χ : DirichletCharacter ℂ l} (hχ : χ.IsPrimitive) :
    ‖τ l χ‖ = Real.sqrt (l : ℝ) := by
  have : NeZero l := ⟨by omega⟩
  have hsum_norm_chi : (∑ v ∈ Finset.range l, ‖χ (v : ZMod l)‖ ^ 2) = (Nat.totient l : ℝ) := by
    have h1 : (∑ v ∈ Finset.range l, ‖χ (v : ZMod l)‖ ^ 2) =
        ∑ v ∈ (Finset.range l).filter (fun v => Nat.Coprime v l), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hcop
      · have hu : IsUnit (v : ZMod l) := (ZMod.isUnit_iff_coprime v l).mpr hcop
        rw [norm_dirichlet_apply_of_isUnit χ hu]; norm_num
      · have hnu : ¬ IsUnit (v : ZMod l) := fun hu => hcop ((ZMod.isUnit_iff_coprime v l).mp hu)
        rw [MulChar.map_nonunit χ hnu]; norm_num
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.range l).filter (fun v => Nat.Coprime v l)).card = Nat.totient l := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext v
      simp [Nat.coprime_comm]
    exact_mod_cast hcard
  have hLHS :
      (∑ c ∈ Finset.range l, ‖∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))‖ ^ 2) =
      (Nat.totient l : ℝ) * ‖τ l χ‖ ^ 2 := by
    calc
      (∑ c ∈ Finset.range l, ‖∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))‖ ^ 2)
          = ∑ c ∈ Finset.range l, ‖χ (c : ZMod l) * τ l χ‖ ^ 2 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have h := shifted_tau_eq hχ (c : ℤ)
              simpa using congrArg (fun z : ℂ => ‖z‖ ^ 2) h
      _ = ∑ c ∈ Finset.range l, ‖χ (c : ZMod l)‖ ^ 2 * ‖τ l χ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun c _ => by rw [norm_mul, mul_pow]
      _ = (∑ c ∈ Finset.range l, ‖χ (c : ZMod l)‖ ^ 2) * ‖τ l χ‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (Nat.totient l : ℝ) * ‖τ l χ‖ ^ 2 := by rw [hsum_norm_chi]
  have hRHS :
      (∑ c ∈ Finset.range l, ‖∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))‖ ^ 2) =
      (Nat.totient l : ℝ) * (l : ℝ) := by
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
      intro z
      have h := Complex.mul_conj z
      simpa [Complex.normSq_eq_norm_sq, sq] using (congrArg Complex.re h).symm
    simp_rw [hnorm_sq]
    rw [← Complex.re_sum]
    have hexp :
        (∑ c ∈ Finset.range l,
          (∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ))) *
          star (∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((c : ℝ) * (v : ℝ) / (l : ℝ)))) =
        ∑ u ∈ Finset.range l, ∑ v ∈ Finset.range l,
          (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
            (∑ c ∈ Finset.range l, e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ))) := by
      calc
        _ = ∑ c ∈ Finset.range l, ∑ u ∈ Finset.range l, ∑ v ∈ Finset.range l,
              (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
                e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [star_mul', star_star, ← e_neg]
            have he : e ((c : ℝ) * (u : ℝ) / (l : ℝ)) * e (-((c : ℝ) * (v : ℝ) / (l : ℝ))) =
                e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)) := by
              rw [← e_add]
              congr 1
              push_cast
              ring
            calc (star (χ ↑u) * e (↑c * ↑u / ↑l)) * (χ ↑v * e (-(↑c * ↑v / ↑l)))
                = (star (χ ↑u) * χ ↑v) * (e (↑c * ↑u / ↑l) * e (-(↑c * ↑v / ↑l))) := by ring
              _ = (star (χ ↑u) * χ ↑v) * e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * ↑c / ↑l) := by rw [he]
        _ = ∑ u ∈ Finset.range l, ∑ c ∈ Finset.range l, ∑ v ∈ Finset.range l,
              (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
                e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)) := Finset.sum_comm
        _ = ∑ u ∈ Finset.range l, ∑ v ∈ Finset.range l, ∑ c ∈ Finset.range l,
              (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
                e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [hexp]
    have hdiag :
        (∑ u ∈ Finset.range l, ∑ v ∈ Finset.range l,
          (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
            (∑ c ∈ Finset.range l, e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)))) =
        ((l : ℂ)) * ∑ u ∈ Finset.range l, (star (χ (u : ZMod l)) * χ (u : ZMod l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_lt := Finset.mem_range.mp hu
      have hinner :
          (∑ v ∈ Finset.range l,
            (star (χ (u : ZMod l)) * χ (v : ZMod l)) *
              (∑ c ∈ Finset.range l, e ((((u : ℤ) - (v : ℤ) : ℤ) : ℝ) * (c : ℝ) / (l : ℝ)))) =
          (star (χ (u : ZMod l)) * χ (u : ZMod l)) * (l : ℂ) := by
        rw [Finset.sum_eq_single u]
        · rw [sub_self, sum_e_geom (by omega)]
          simp
        · intro v hv hvu
          rw [sum_e_geom (by omega)]
          have hndvd : ¬ ((l : ℤ) ∣ (u : ℤ) - (v : ℤ)) := by
            have hv_lt := Finset.mem_range.mp hv
            intro ⟨k, hk⟩
            have h1 : -(l : ℤ) < (u : ℤ) - (v : ℤ) := by omega
            have h2 : (u : ℤ) - (v : ℤ) < (l : ℤ) := by omega
            have hk0 : k = 0 := by nlinarith
            subst hk0
            omega
          simp [hndvd]
        · intro hnu; exact absurd hu hnu
      rw [hinner, mul_comm]
    rw [hdiag]
    have hre : (((l : ℂ) * ∑ u ∈ Finset.range l, star (χ (u : ZMod l)) * χ (u : ZMod l)).re) =
        (l : ℝ) * ∑ u ∈ Finset.range l, ‖χ (u : ZMod l)‖ ^ 2 := by
      rw [Complex.mul_re]
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm, ← hnorm_sq]
    rw [hre, hsum_norm_chi, mul_comm]
  have hφ_pos : (0 : ℝ) < (Nat.totient l : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hsq : ‖τ l χ‖ ^ 2 = (l : ℝ) := mul_left_cancel₀ hφ_pos.ne' (hLHS.symm.trans hRHS)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sum_divisors_moebius_gcd (b k : ℕ) (hk : 1 ≤ k) :
    (∑ d ∈ k.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime b k then 1 else 0 := by
  have hfilter :
      (∑ d ∈ k.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd b k).divisors, (ArithmeticFunction.moebius d : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgcd_ne : Nat.gcd b k ≠ 0 := by
      intro h0
      have := Nat.gcd_eq_zero_iff.mp h0
      omega
    constructor
    · rintro ⟨⟨hdk, _⟩, hdb⟩
      exact ⟨Nat.dvd_gcd hdb hdk, hgcd_ne⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right b k), by omega⟩, dvd_trans hdg (Nat.gcd_dvd_left b k)⟩
  rw [hfilter]
  have hconv : (μ : ArithmeticFunction ℂ) * (ζ : ArithmeticFunction ℂ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd b k)) hconv
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  have h1 : ((1 : ArithmeticFunction ℂ) (Nat.gcd b k)) = if Nat.gcd b k = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  rw [h1] at h
  simpa [Nat.Coprime] using h

private lemma G_imprimitive_eq {h l : ℕ} {a : ℤ} {χ : DirichletCharacter ℂ l}
    {ψ : DirichletCharacter ℂ h} (hl : 1 ≤ l) (hlh : l ∣ h) (ha : Nat.Coprime a.natAbs h)
    (hχ : χ.IsPrimitive) (hψ : ∀ n : ℕ, Nat.Coprime n h → ψ (n : ZMod h) = χ (n : ZMod l)) :
    G h a ψ =
      ((ArithmeticFunction.moebius (h / l) : ℝ) : ℂ) *
        star (χ ((h / l : ℕ) : ZMod l)) * χ (a : ZMod l) * τ l χ := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [G]
  have : NeZero l := ⟨by omega⟩
  set k : ℕ := h / l
  have hlk : l * k = h := Nat.mul_div_cancel' hlh
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, mul_zero] at hlk; exact absurd hlk.symm hh0
    · exact hk_pos
  have hG_step1 :
      G h a ψ = ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b k),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l)) := by
    unfold G
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hbh hbk1 hbk2
    · rw [hψ b hbh]
    · exact absurd (hbh.coprime_dvd_right (Nat.div_dvd_of_dvd hlh)) hbk1
    · have hbl : ¬ Nat.Coprime b l := fun h => hbh (by rw [← hlk]; exact h.mul_right hbk2)
      have hnu : ¬ IsUnit (b : ZMod l) := fun hu => hbl ((ZMod.isUnit_iff_coprime b l).mp hu)
      rw [MulChar.map_nonunit χ hnu, star_zero, mul_zero]
    · rfl
  rw [hG_step1]
  have hG_mob :
      (∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b k),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ b ∈ (Finset.range h).filter (fun b => d ∣ b),
          e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l)) := by
    calc
      (∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b k),
          e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l)))
          = ∑ b ∈ Finset.range h,
              (if Nat.Coprime b k then (1 : ℂ) else 0) *
                (e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      _ = ∑ b ∈ Finset.range h, ∑ d ∈ k.divisors,
            (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
              (e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← sum_divisors_moebius_gcd b k hk_pos, Finset.sum_mul]
      _ = ∑ d ∈ k.divisors, ∑ b ∈ Finset.range h,
            (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
              (e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) := Finset.sum_comm
      _ = ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ b ∈ (Finset.range h).filter (fun b => d ∣ b),
              e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l)) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [hG_mob]
  have hinner_eval : ∀ d ∈ k.divisors,
      (∑ b ∈ (Finset.range h).filter (fun b => d ∣ b),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) =
      if d = k then star (χ (k : ZMod l)) * (χ (a : ZMod l) * τ l χ) else 0 := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    set m : ℕ := k / d
    have hdm : d * m = k := Nat.mul_div_cancel' hdk
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0, mul_zero] at hdm; omega
      · exact hm_pos
    have hh_eq : d * (l * m) = h := by
      calc d * (l * m) = l * (d * m) := by ring
        _ = l * k := by rw [hdm]
        _ = h := hlk
    have hbij :
        (∑ b ∈ (Finset.range h).filter (fun b => d ∣ b),
          e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (χ (b : ZMod l))) =
        star (χ (d : ZMod l)) *
          ∑ r ∈ Finset.range (l * m),
            e ((a : ℝ) * (r : ℝ) / ((l * m : ℕ) : ℝ)) * star (χ (r : ZMod l)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d r⟩
        calc d * r < d * (l * m) := Nat.mul_lt_mul_of_pos_left hr_lt hd_pos
          _ = h := hh_eq
      · intro r₁ _ r₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbr, ⟨r, rfl⟩⟩
        have hlt := Finset.mem_range.mp hbr
        refine ⟨r, Finset.mem_range.mpr ?_, rfl⟩
        rw [← hh_eq] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · intro r _
        have hcast : ((d * r : ℕ) : ZMod l) = (d : ZMod l) * (r : ZMod l) := Nat.cast_mul d r
        rw [hcast, map_mul, star_mul']
        have hdiv : (a : ℝ) * ((d * r : ℕ) : ℝ) / (h : ℝ) = (a : ℝ) * (r : ℝ) / ((l * m : ℕ) : ℝ) := by
          have hh_r : (h : ℝ) = (d : ℝ) * ((l * m : ℕ) : ℝ) := by exact_mod_cast hh_eq.symm
          have hd_rne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
          rw [hh_r, Nat.cast_mul]
          field_simp [hd_rne]
        rw [hdiv]
        ring
    rw [hbij]
    have hsplit_r :
        (∑ r ∈ Finset.range (l * m),
          e ((a : ℝ) * (r : ℝ) / ((l * m : ℕ) : ℝ)) * star (χ (r : ZMod l))) =
        ∑ v ∈ Finset.range l,
          (star (χ (v : ZMod l)) * e ((a : ℝ) * (v : ℝ) / ((l * m : ℕ) : ℝ))) *
            (∑ t ∈ Finset.range m, e ((a : ℝ) * (t : ℝ) / (m : ℝ))) := by
      have hprod :
          (∑ r ∈ Finset.range (l * m),
            e ((a : ℝ) * (r : ℝ) / ((l * m : ℕ) : ℝ)) * star (χ (r : ZMod l))) =
          ∑ vt ∈ Finset.range l ×ˢ Finset.range m,
            e ((a : ℝ) * ((vt.1 + l * vt.2 : ℕ) : ℝ) / ((l * m : ℕ) : ℝ)) *
              star (χ ((vt.1 + l * vt.2 : ℕ) : ZMod l)) := by
        symm
        refine Finset.sum_bij (fun vt _ => vt.1 + l * vt.2) ?_ ?_ ?_ ?_
        · rintro ⟨v, t⟩ hvt
          rcases Finset.mem_product.mp hvt with ⟨hv, ht⟩
          have hv_lt := Finset.mem_range.mp hv
          have ht_lt := Finset.mem_range.mp ht
          dsimp only
          refine Finset.mem_range.mpr ?_
          have : l * t + l ≤ l * m := by
            calc l * t + l = l * (t + 1) := by ring
              _ ≤ l * m := Nat.mul_le_mul_left l ht_lt
          omega
        · rintro ⟨v₁, t₁⟩ hvt₁ ⟨v₂, t₂⟩ hvt₂ heq
          rcases Finset.mem_product.mp hvt₁ with ⟨hv₁, _⟩
          rcases Finset.mem_product.mp hvt₂ with ⟨hv₂, _⟩
          have hv1_lt := Finset.mem_range.mp hv₁
          have hv2_lt := Finset.mem_range.mp hv₂
          dsimp only at heq
          have ht : t₁ = t₂ := by
            have h1 : (v₁ + l * t₁) / l = t₁ := by
              rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv1_lt, zero_add]
            have h2 : (v₂ + l * t₂) / l = t₂ := by
              rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv2_lt, zero_add]
            rw [← h1, ← h2, heq]
          subst ht
          have hv : v₁ = v₂ := by omega
          exact Prod.ext hv rfl
        · intro r hr
          have hr_lt := Finset.mem_range.mp hr
          refine ⟨(Nat.mod r l, r / l), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)),
              Finset.mem_range.mpr ?_⟩
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hr_lt)
          · rw [add_comm]; exact Nat.div_add_mod r l
        · intro _ _; rfl
      rw [hprod, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmod : ((v + l * t : ℕ) : ZMod l) = (v : ZMod l) := by simp
      have harg : (a : ℝ) * ((v + l * t : ℕ) : ℝ) / ((l * m : ℕ) : ℝ) =
          (a : ℝ) * (v : ℝ) / ((l * m : ℕ) : ℝ) + (a : ℝ) * (t : ℝ) / (m : ℝ) := by
        have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        push_cast
        field_simp [hl_ne, hm_ne]
      rw [hmod, harg, e_add]
      ring
    rw [hsplit_r]
    by_cases hdk_eq : d = k
    · subst hdk_eq
      have hm1 : m = 1 := by
        dsimp only [m]
        exact Nat.div_self hk_pos
      simp only [↓reduceIte, hm1, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
        zero_div, e_zero, mul_one]
      have hsh := shifted_tau_eq hχ a
      congr 1
    · simp only [hdk_eq, ↓reduceIte]
      have hm_gt1 : 1 < m := by
        by_contra hle
        have hm1 : m = 1 := by omega
        rw [hm1, mul_one] at hdm
        exact hdk_eq hdm
      have hm_dvd_h : m ∣ h := by
        rw [← hh_eq]
        exact dvd_trans (dvd_mul_left m l) (dvd_mul_left (l * m) d)
      have ha_cop_m : Nat.Coprime a.natAbs m := ha.coprime_dvd_right hm_dvd_h
      have hndvd : ¬ ((m : ℤ) ∣ a) := by
        intro hdvd
        have hnat : m ∣ a.natAbs := Int.natCast_dvd.mp hdvd
        have hm1 : m ∣ 1 := ha_cop_m.gcd_eq_one ▸ Nat.dvd_gcd hnat dvd_rfl
        have := Nat.le_of_dvd zero_lt_one hm1
        omega
      have hsum0 : (∑ t ∈ Finset.range m, e ((a : ℝ) * (t : ℝ) / (m : ℝ))) = 0 := by
        rw [sum_e_geom hm_pos]
        simp only [hndvd, ↓reduceIte]
      simp [hsum0]
  rw [Finset.sum_eq_single k]
  · rw [hinner_eval k (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    simp only [↓reduceIte]
    push_cast
    ring
  · intro d hd hdk_ne
    rw [hinner_eval d hd]
    simp only [hdk_ne, ↓reduceIte, mul_zero]
  · intro hnk
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnk

-- Part 2: GCD-stratified character expansion for μ and λ

private lemma ortho_G_apply {h : ℕ} (hh : 1 ≤ h) (a : ℤ) (m : ℕ) :
    (1 / (Nat.totient h : ℂ)) * (∑ ψ : DirichletCharacter ℂ h, G h a ψ * ψ (m : ZMod h)) =
      if Nat.Coprime m h then e ((a : ℝ) * (m : ℝ) / (h : ℝ)) else 0 := by
  have : NeZero h := ⟨by omega⟩
  have hφ_ne : (Nat.totient h : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hh).ne'
  have hswap :
      (∑ ψ : DirichletCharacter ℂ h, G h a ψ * ψ (m : ZMod h)) =
      ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ h, star (ψ (b : ZMod h)) * ψ (m : ZMod h) := by
    unfold G
    calc
      (∑ ψ : DirichletCharacter ℂ h,
          (∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
            e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))) * ψ (m : ZMod h))
          = ∑ ψ : DirichletCharacter ℂ h, ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
              e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * (star (ψ (b : ZMod h)) * ψ (m : ZMod h)) := by
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h), ∑ ψ : DirichletCharacter ℂ h,
              e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * (star (ψ (b : ZMod h)) * ψ (m : ZMod h)) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hinner : ∀ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      (∑ ψ : DirichletCharacter ℂ h, star (ψ (b : ZMod h)) * ψ (m : ZMod h)) =
      if (b : ZMod h) = (m : ZMod h) then (Nat.totient h : ℂ) else 0 := by
    intro b hb
    have hcop : Nat.Coprime b h := (Finset.mem_filter.mp hb).2
    have hu : IsUnit (b : ZMod h) := (ZMod.isUnit_iff_coprime b h).mpr hcop
    calc
      (∑ ψ : DirichletCharacter ℂ h, star (ψ (b : ZMod h)) * ψ (m : ZMod h))
          = ∑ ψ : DirichletCharacter ℂ h, ψ (b : ZMod h)⁻¹ * ψ (m : ZMod h) := by
            refine Finset.sum_congr rfl fun ψ _ => by rw [star_dirichlet_apply_unit ψ hu]
      _ = if (b : ZMod h) = (m : ZMod h) then (Nat.totient h : ℂ) else 0 :=
            DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (m : ZMod h)
  have hsum_eval :
      (∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ h, star (ψ (b : ZMod h)) * ψ (m : ZMod h)) =
      if Nat.Coprime m h then (Nat.totient h : ℂ) * e ((a : ℝ) * (m : ℝ) / (h : ℝ)) else 0 := by
    split_ifs with hcm
    · set b0 : ℕ := (m : ZMod h).val
      have hb0_lt : b0 < h := ZMod.val_lt (m : ZMod h)
      have hb0_eq : (b0 : ZMod h) = (m : ZMod h) := ZMod.natCast_zmod_val (m : ZMod h)
      have hb0_cop : Nat.Coprime b0 h :=
        (ZMod.isUnit_iff_coprime b0 h).mp (hb0_eq.symm ▸ (ZMod.isUnit_iff_coprime m h).mpr hcm)
      have hb0_mem : b0 ∈ (Finset.range h).filter (fun b => Nat.Coprime b h) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb0_lt, hb0_cop⟩
      rw [Finset.sum_eq_single b0]
      · rw [hinner b0 hb0_mem]
        simp only [hb0_eq, ↓reduceIte]
        have he_eq : e ((a : ℝ) * (b0 : ℝ) / (h : ℝ)) = e ((a : ℝ) * (m : ℝ) / (h : ℝ)) := by
          have hm_eq : ((a * (b0 : ℤ) : ℤ) : ZMod h) = ((a * (m : ℤ) : ℤ) : ZMod h) := by
            push_cast; rw [hb0_eq]
          have h := e_eq_of_modeq (by omega) hm_eq
          simpa [Int.cast_mul] using h
        rw [he_eq, mul_comm]
      · intro b hb hne
        rw [hinner b hb]
        have hneq : (b : ZMod h) ≠ (m : ZMod h) := by
          intro heq
          have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          have hval := congrArg ZMod.val (heq.trans hb0_eq.symm)
          rw [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt hb0_lt] at hval
          exact hne hval
        simp [hneq]
      · intro hnb; exact absurd hb0_mem hnb
    · refine Finset.sum_eq_zero fun b hb => ?_
      rw [hinner b hb]
      have hneq : (b : ZMod h) ≠ (m : ZMod h) := by
        intro heq
        have hb_cop := (Finset.mem_filter.mp hb).2
        have hu : IsUnit (b : ZMod h) := (ZMod.isUnit_iff_coprime b h).mpr hb_cop
        rw [heq] at hu
        exact hcm ((ZMod.isUnit_iff_coprime m h).mp hu)
      simp [hneq]
  rw [hsum_eval]
  split_ifs
  · field_simp [hφ_ne]
  · simp

private lemma gcd_stratify_sum {q N : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      ∑ d ∈ q.divisors, ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m (q / d)),
        f (d * m) := by
  have hmaps : ∀ n ∈ Finset.Icc 1 N, Nat.gcd n q ∈ q.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  symm
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hcop⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmle⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mul_pos hd_pos hm1
    · calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmle
        _ ≤ N := Nat.mul_div_le N d
    · calc Nat.gcd (d * m) q = Nat.gcd (d * m) (d * (q / d)) := by rw [Nat.mul_div_cancel' hdq]
        _ = d * Nat.gcd m (q / d) := Nat.gcd_mul_left d m (q / d)
        _ = d * 1 := by rw [hcop.gcd_eq_one]
        _ = d := mul_one d
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd_pos heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hgcd⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnle⟩
    have hdn : d ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
    refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnle⟩, ?_⟩
    · have hle : d ≤ n := Nat.le_of_dvd hn1 hdn
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    · have h1 : d * Nat.gcd (n / d) (q / d) = d * 1 := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdn, Nat.mul_div_cancel' hdq, hgcd, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  · intro _ _; rfl

private lemma part2_mu {q : ℕ} {a : ℤ} {w : ℕ → ℂ} {N : ℕ} (hq : 1 ≤ q) :
    (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) =
      ∑ d ∈ q.divisors,
        (((ArithmeticFunction.moebius d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
            ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
              ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m) := by
  rw [gcd_stratify_sum hq]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hqd_pos : 1 ≤ q / d := by
    have hmul := Nat.mul_div_cancel' hdq
    rcases Nat.eq_zero_or_pos (q / d) with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  have hRHS_simp :
      (((ArithmeticFunction.moebius d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
          ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
            ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m) =
      ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
        if Nat.Coprime m (q / d) then
          ((ArithmeticFunction.moebius d : ℝ) : ℂ) * ((ArithmeticFunction.moebius m : ℝ) : ℂ) *
            e ((a : ℝ) * (m : ℝ) / ((q / d : ℕ) : ℝ)) * w (d * m)
        else 0 := by
    calc
      _ = ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
            ((1 / (Nat.totient (q / d) : ℂ)) *
              ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
                (((ArithmeticFunction.moebius m : ℝ) : ℂ) * w (d * m)) *
                  ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d))) := by
            have hswap :
                (∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
                  ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
                    ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)) =
                ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
                  (((ArithmeticFunction.moebius m : ℝ) : ℂ) * w (d * m)) *
                    ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d)) := by
              calc
                _ = ∑ ψ : DirichletCharacter ℂ (q / d),
                      ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
                        (((ArithmeticFunction.moebius m : ℝ) : ℂ) * w (d * m)) *
                          (G (q / d) a ψ * ψ (m : ZMod (q / d))) := by
                      refine Finset.sum_congr rfl fun ψ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun m _ => by ring
                _ = ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
                      ∑ ψ : DirichletCharacter ℂ (q / d),
                        (((ArithmeticFunction.moebius m : ℝ) : ℂ) * w (d * m)) *
                          (G (q / d) a ψ * ψ (m : ZMod (q / d))) := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
            rw [hswap]
            ring
      _ = ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              ((((ArithmeticFunction.moebius m : ℝ) : ℂ) * w (d * m)) *
                ((1 / (Nat.totient (q / d) : ℂ)) *
                  ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ortho_G_apply hqd_pos a m]
            split_ifs <;> ring
  rw [hRHS_simp, ← Finset.sum_filter]
  have hLHS_filt :
      (∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m (q / d)),
        ((ArithmeticFunction.moebius (d * m) : ℝ) : ℂ) * e ((a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ)) * w (d * m)) =
      ∑ m ∈ ((Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d)).filter (fun m => Nat.Coprime m (q / d)),
        ((ArithmeticFunction.moebius (d * m) : ℝ) : ℂ) * e ((a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ)) * w (d * m) := by
    rw [Finset.filter_filter, Finset.sum_filter]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h12 h1a h1b
    · rfl
    · exact absurd h12.2 h1a
    · have h2 : ¬ Nat.Coprime m d := fun h => h12 ⟨h, h1b⟩
      have hnot_sf : ¬ Squarefree (d * m) := by
        intro hsf
        have hgcd_gt1 : 1 < Nat.gcd m d := by
          have hne1 : Nat.gcd m d ≠ 1 := h2
          have hne0 : Nat.gcd m d ≠ 0 := by
            intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
          omega
        obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m d ≠ 1 by omega)
        have hpm : p ∣ m := dvd_trans hp_dvd (Nat.gcd_dvd_left m d)
        have hpd : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right m d)
        have hpp : p * p ∣ d * m := mul_dvd_mul hpd hpm
        exact hp_pr.not_isUnit (hsf p hpp)
      have hμ0 : ArithmeticFunction.moebius (d * m) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf
      simp [hμ0]
    · rfl
  rw [hLHS_filt]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcmd : Nat.Coprime m d := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have hμ_mul : ArithmeticFunction.moebius (d * m) =
      ArithmeticFunction.moebius d * ArithmeticFunction.moebius m :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcmd.symm
  have he_eq : (a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ) = (a : ℝ) * (m : ℝ) / ((q / d : ℕ) : ℝ) := by
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdq).symm
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    rw [hq_eq, Nat.cast_mul]
    field_simp [hd_ne]
  rw [hμ_mul, he_eq]
  push_cast
  ring

private lemma part2_liouville {q : ℕ} {a : ℤ} {w : ℕ → ℂ} {N : ℕ} (hq : 1 ≤ q) :
    (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.liouville n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) =
      ∑ d ∈ q.divisors,
        (((ArithmeticFunction.liouville d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
            ∑ m ∈ Finset.Icc 1 (N / d),
              ((ArithmeticFunction.liouville m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m) := by
  rw [gcd_stratify_sum hq]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hqd_pos : 1 ≤ q / d := by
    have hmul := Nat.mul_div_cancel' hdq
    rcases Nat.eq_zero_or_pos (q / d) with h0 | hp
    · rw [h0, mul_zero] at hmul; omega
    · exact hp
  have hRHS_simp :
      (((ArithmeticFunction.liouville d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
          ∑ m ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.liouville m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m) =
      ∑ m ∈ Finset.Icc 1 (N / d),
        if Nat.Coprime m (q / d) then
          ((ArithmeticFunction.liouville d : ℝ) : ℂ) * ((ArithmeticFunction.liouville m : ℝ) : ℂ) *
            e ((a : ℝ) * (m : ℝ) / ((q / d : ℕ) : ℝ)) * w (d * m)
        else 0 := by
    calc
      _ = ((ArithmeticFunction.liouville d : ℝ) : ℂ) *
            ((1 / (Nat.totient (q / d) : ℂ)) *
              ∑ m ∈ Finset.Icc 1 (N / d),
                (((ArithmeticFunction.liouville m : ℝ) : ℂ) * w (d * m)) *
                  ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d))) := by
            have hswap :
                (∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ *
                  ∑ m ∈ Finset.Icc 1 (N / d),
                    ((ArithmeticFunction.liouville m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)) =
                ∑ m ∈ Finset.Icc 1 (N / d),
                  (((ArithmeticFunction.liouville m : ℝ) : ℂ) * w (d * m)) *
                    ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d)) := by
              calc
                _ = ∑ ψ : DirichletCharacter ℂ (q / d),
                      ∑ m ∈ Finset.Icc 1 (N / d),
                        (((ArithmeticFunction.liouville m : ℝ) : ℂ) * w (d * m)) *
                          (G (q / d) a ψ * ψ (m : ZMod (q / d))) := by
                      refine Finset.sum_congr rfl fun ψ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun m _ => by ring
                _ = ∑ m ∈ Finset.Icc 1 (N / d),
                      ∑ ψ : DirichletCharacter ℂ (q / d),
                        (((ArithmeticFunction.liouville m : ℝ) : ℂ) * w (d * m)) *
                          (G (q / d) a ψ * ψ (m : ZMod (q / d))) := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
            rw [hswap]
            ring
      _ = ∑ m ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.liouville d : ℝ) : ℂ) *
              ((((ArithmeticFunction.liouville m : ℝ) : ℂ) * w (d * m)) *
                ((1 / (Nat.totient (q / d) : ℂ)) *
                  ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ψ (m : ZMod (q / d)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ortho_G_apply hqd_pos a m]
            split_ifs <;> ring
  rw [hRHS_simp, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hL_mul : ArithmeticFunction.liouville (d * m) =
      ArithmeticFunction.liouville d * ArithmeticFunction.liouville m :=
    ArithmeticFunction.liouville_apply_mul d m
  have he_eq : (a : ℝ) * ((d * m : ℕ) : ℝ) / (q : ℝ) = (a : ℝ) * (m : ℝ) / ((q / d : ℕ) : ℝ) := by
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdq).symm
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    rw [hq_eq, Nat.cast_mul]
    field_simp [hd_ne]
  rw [hL_mul, he_eq]
  push_cast
  ring

end Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux

theorem Conjectures.NegMoments.ImprimitiveGaussGcdSplit :
    let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)); let G (h : ℕ) (a : ℤ) (ψ : DirichletCharacter ℂ h) : ℂ := ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h), e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h)); let τ (l : ℕ) (χ : DirichletCharacter ℂ l) : ℂ := ∑ v ∈ Finset.range l, star (χ (v : ZMod l)) * e ((v : ℝ) / (l : ℝ)); (∀ (h l : ℕ) (a : ℤ) (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ h), 1 ≤ l → l ∣ h → Nat.Coprime a.natAbs h → χ.IsPrimitive → (∀ n : ℕ, Nat.Coprime n h → ψ (n : ZMod h) = χ (n : ZMod l)) → G h a ψ = ((ArithmeticFunction.moebius (h / l) : ℝ) : ℂ) * star (χ ((h / l : ℕ) : ZMod l)) * χ (a : ZMod l) * τ l χ ∧ ‖τ l χ‖ = Real.sqrt (l : ℝ)) ∧ (∀ (q : ℕ) (a : ℤ) (w : ℕ → ℂ) (N : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q → (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) = ∑ d ∈ q.divisors, (((ArithmeticFunction.moebius d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) * ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d), ((ArithmeticFunction.moebius m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m) ∧ (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.liouville n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) = ∑ d ∈ q.divisors, (((ArithmeticFunction.liouville d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) * ∑ ψ : DirichletCharacter ℂ (q / d), G (q / d) a ψ * ∑ m ∈ Finset.Icc 1 (N / d), ((ArithmeticFunction.liouville m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)) := by
  dsimp only
  refine ⟨fun h l a χ ψ hl hlh ha hχ hψ =>
    ⟨Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux.G_imprimitive_eq hl hlh ha hχ hψ,
     Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux.norm_tau_eq_sqrt hl hχ⟩,
    fun q a w N hq _ =>
    ⟨Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux.part2_mu hq,
     Conjectures.NegMoments.ImprimitiveGaussGcdSplit_aux.part2_liouville hq⟩⟩
