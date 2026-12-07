import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.NegMoments.SupercriticalSingleModulusMoment
import Conjectures.NegMoments.ShortIntervalMellinKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Author: nap.
# Theorem 1.7 Short-Interval All-Frequency Exponential Sum Closures under Dirichlet GRH

Closes Target 1C:
1. `thm1_7_expsum_short_interval_fixed_phi_grh` (`1/2 < φ < 1`, `y = x^φ`,
   exponent `(2 - 2φ) / (3 - 2φ)`).
2. `thm1_7_expsum_short_interval_uniform_grh` (uniform over all `√x ≤ y ≤ x`, `α ∈ ℝ`,
   exponent `√X / log X`).
3. `thm1_7_expsum_short_interval_littleO_grh` (uniform `o(y)` cancellation down to
   `y ≥ √x exp(A √X / log X)` for every fixed `A > 2C`).
-/

namespace ExpsumShortInterval

open MeasureTheory Complex Real Set Filter Finset ExpsumClosure ShortIntervalKernel
open scoped Topology

/-! ### Section 1: Short-interval divisor-Gauss reduction -/

private lemma sum_Ioc_eq_sub_Icc {α : Type*} [AddCommGroup α] (f : ℕ → α) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, f n = (∑ n ∈ Finset.Icc 1 B, f n) - (∑ n ∈ Finset.Icc 1 A, f n) := by
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Icc.mp hn1).2
    have h2 := (Finset.mem_Ioc.mp hn2).1
    omega
  have hunion : Finset.Icc 1 A ∪ Finset.Ioc A B = Finset.Icc 1 B := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hadd : (∑ n ∈ Finset.Icc 1 A, f n) + (∑ n ∈ Finset.Ioc A B, f n) = ∑ n ∈ Finset.Icc 1 B, f n := by
    rw [← Finset.sum_union hdisj, hunion]
  exact eq_sub_of_add_eq' hadd

private lemma sum_Ioc_filter_eq_sub_Icc {α : Type*} [AddCommGroup α] (f : ℕ → α) (P : ℕ → Prop)
    [DecidablePred P] {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ (Finset.Ioc A B).filter P, f n =
      (∑ n ∈ (Finset.Icc 1 B).filter P, f n) - (∑ n ∈ (Finset.Icc 1 A).filter P, f n) := by
  simp only [Finset.sum_filter]
  exact sum_Ioc_eq_sub_Icc (fun n => if P n then f n else 0) hAB

private lemma imprimitive_gauss_Ioc_split (flag : Bool) {q : ℕ} {a : ℤ} (w : ℕ → ℂ)
    {A B : ℕ} (hAB : A ≤ B) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q) :
    let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
    let Gfun (h : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
      ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
        e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))
    let innerIoc (d : ℕ) (ψ : DirichletCharacter ℂ (q / d)) : ℂ :=
      if flag then
        ∑ m ∈ Finset.Ioc (A / d) (B / d),
          ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
      else
        ∑ m ∈ (Finset.Ioc (A / d) (B / d)).filter (fun m => Nat.Coprime m d),
          ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
    (∑ n ∈ Finset.Ioc A B,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) =
      ∑ d ∈ q.divisors, (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * innerIoc d ψ := by
  intro e Gfun innerIoc
  rw [sum_Ioc_eq_sub_Icc _ hAB]
  have hB := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).2 q a w B hq hcop
  have hA := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).2 q a w A hq hcop
  dsimp only at hB hA
  cases flag
  · have hB' := hB.1
    have hA' := hA.1
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false, innerIoc]
    rw [hB', hA', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [← mul_sub]
    congr 1
    exact (sum_Ioc_filter_eq_sub_Icc _ (fun m => Nat.Coprime m d) (Nat.div_le_div_right hAB)).symm
  · have hB' := hB.2
    have hA' := hA.2
    simp only [ApAllModuli.arithCoeff, ite_true, innerIoc]
    rw [hB', hA', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [← mul_sub]
    congr 1
    exact (sum_Ioc_eq_sub_Icc _ (Nat.div_le_div_right hAB)).symm

private lemma short_interval_divisor_reduction
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {x y α η : ℝ} {q : ℕ} {a : ℤ}
    (hx : 4 ≤ x) (hy_lo : Real.sqrt x ≤ y) (hy_hi : y ≤ x)
    (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let β : ℝ := α - (a : ℝ) / (q : ℝ)
    let z := z2 x y
    let H := shortH x y
    let v0 := shortV0 x y
    let ω : ℝ := 2 * Real.pi * β * z
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
      (Real.sqrt z / (2 * Real.pi)) * z ^ η *
        ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              else 0
            else 0) := by
  intro β z H v0 ω
  have hgeom := short_geom hx hy_lo hy_hi
  have hz0 : 0 < z := by linarith only [hgeom.1, hgeom.2.1]
  have hq_ne0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq_ne0⟩
  let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
  let w (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * β : ℝ) : ℂ))
  have hsplit_exp : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc (((ApAllModuli.arithCoeff flag n : ℝ) : ℂ))]
    congr 1; dsimp only [e, w, β]; rw [← Complex.exp_add]; congr 1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne0
    have hreal : (a : ℝ) * (n : ℝ) / (q : ℝ) + (n : ℝ) * (α - (a : ℝ) / (q : ℝ)) = (n : ℝ) * α := by
      field_simp [hq0]; ring
    rw [← mul_add, ← Complex.ofReal_add, hreal]
  rw [hsplit_exp]
  have hAB : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith only [hy_lo, Real.sqrt_nonneg x])
  rw [imprimitive_gauss_Ioc_split flag w hAB hq hcop]
  let Gfun (h : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
    ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))
  let innerIoc (d : ℕ) (ψ : DirichletCharacter ℂ (q / d)) : ℂ :=
    if flag then
      ∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
        ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
    else
      ∑ m ∈ (Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d)).filter (fun m => Nat.Coprime m d),
        ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_pos
  set h := q / d
  have hdh_eq : d * h = q := Nat.mul_div_cancel' hd_dvd
  have hh_dvd : h ∣ q := hdh_eq ▸ dvd_mul_left h d
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd (by omega)
  have : NeZero h := ⟨hh_pos.ne'⟩
  have hcop_ah : Nat.Coprime a.natAbs h := hcop.coprime_dvd_right hh_dvd
  have hφ_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh_pos
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hcoef_le : |ApAllModuli.arithCoeff flag d| / (Nat.totient h : ℝ) ≤ 1 / (Nat.totient h : ℝ) :=
    div_le_div_of_nonneg_right (ApAllModuli.abs_arithCoeff_le_one flag d) hφ_pos.le
  rw [ApAllModuli.sum_all_eq_sum_divisors_prim (q := h) (F := fun ψ => Gfun h ψ * innerIoc d ψ)]
  have hsum_norm : ‖∑ l ∈ h.divisors, if hlh : l ∣ h then
        ∑ χ ∈ ApAllModuli.primSet l, Gfun h (DirichletCharacter.changeLevel hlh χ) *
          innerIoc d (DirichletCharacter.changeLevel hlh χ) else 0‖ ≤
      ∑ l ∈ h.divisors, (Real.sqrt z / (2 * Real.pi)) * z ^ η *
        ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
        (letI := Classical.propDecidable
          if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0) *
        (if hl0 : l ≠ 0 then
          haveI : NeZero l := ⟨hl0⟩
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
        else 0) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
    have hlq : l ∣ q := hlh.trans hh_dvd
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
    have : NeZero l := ⟨hl_pos.ne'⟩
    simp only [hlh, dite_true]
    rw [dif_pos (Nat.ne_of_gt hl_pos)]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hprim : χ.IsPrimitive := by classical exact (Finset.mem_filter.mp hχ).2
    rw [norm_mul]
    have hG_bd := norm_G_le_indicator_sqrt hl_pos hlh hcop_ah χ hprim
    dsimp only at hG_bd
    have hinner_bd : ‖innerIoc d (DirichletCharacter.changeLevel hlh χ)‖ ≤
        (Real.sqrt z / (2 * Real.pi)) * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
          ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
      have hfactor_z : ∀ t : ℝ, ‖(((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t))‖ ≤
          Real.sqrt z * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) := fun t => by
        have hzd0 : 0 < z / (d : ℝ) := div_pos hz0 hd0
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hzd0]
        have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
        rw [hre, Real.div_rpow hz0.le hd0.le, Real.rpow_add hz0, Real.rpow_add hd0,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd0.le]
        have hd_neg_le : ((d : ℝ) ^ η)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hd_pos) hη0.le)
        calc Real.sqrt z * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * ((d : ℝ) ^ η)⁻¹)
            ≤ Real.sqrt z * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_neg_le (Real.rpow_nonneg hd0.le _)) (by positivity)
          _ = Real.sqrt z * z ^ η * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      have hne1_line : ∀ t : ℝ, SingleModulusHybrid.lineS η t ≠ 1 := fun t h1 => by
        have := congrArg Complex.re h1; simp [SingleModulusHybrid.lineS] at this; linarith
      have hint_χ : Integrable (fun t : ℝ =>
          ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
        have hcs_χ := (short_interval_contour_shift_exact hGRH flag χ (β := β) hx hy_lo hy_hi hd_pos hη0 hη_hi).1
        have hzd0 : 0 < z / (d : ℝ) := div_pos hz0 hd0
        have hpos_c : 0 < (z / (d : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos hzd0 _
        have heq_f : (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
            fun t : ℝ => ((z / (d : ℝ)) ^ (1 / 2 + η))⁻¹ *
              ‖(((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
                KV H v0 ω (SingleModulusHybrid.lineS η t) *
                ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
          ext t
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hzd0]
          have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
          rw [hre, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
        rw [heq_f]; exact hcs_χ.norm.const_mul _
      cases flag
      · let ψq := DirichletCharacter.changeLevel hlq χ
        have hsum_eq : innerIoc d (DirichletCharacter.changeLevel hlh χ) =
            ∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
              ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψq (m : ZMod q) *
                Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ)) := by
          change (∑ m ∈ (Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d)).filter (fun m => Nat.Coprime m d),
            ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * (DirichletCharacter.changeLevel hlh χ) (m : ZMod h) *
              Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) = _
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hfilt := changeLevel_coprime_filter hdh_eq hlh hlq χ m
          dsimp only [ψq]; rw [← hfilt]; split_ifs <;> simp
        rw [hsum_eq]
        obtain ⟨hint_q, heq_q⟩ := short_interval_contour_shift_exact hGRH false ψq (β := β) hx hy_lo hy_hi hd_pos hη0 hη_hi
        rw [heq_q, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hint_le : ‖∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            KV H v0 ω (SingleModulusHybrid.lineS η t) * ApAllModuli.Fg false ψq (SingleModulusHybrid.lineS η t)‖ ≤
            (Real.sqrt z * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_q.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := ApAllModuli.Fg_changeLevel_norm_le hlq false χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))
          exact (mul_le_mul (mul_le_mul (hfactor_z t) le_rfl (norm_nonneg _) (by positivity))
            hch (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
      · let ψh := DirichletCharacter.changeLevel hlh χ
        obtain ⟨hint_h, heq_h⟩ := short_interval_contour_shift_exact hGRH true ψh (β := β) hx hy_lo hy_hi hd_pos hη0 hη_hi
        change ‖∑ m ∈ Finset.Ioc (⌊x⌋₊ / d) (⌊x + y⌋₊ / d),
          ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψh (m : ZMod h) *
            Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))‖ ≤ _
        rw [heq_h, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hAql_le : ApAllModuli.Aql h l ≤ ApAllModuli.Aql q l := Aql_le_of_dvd hh_dvd hq_ne0
        have hint_le : ‖∫ t : ℝ, (((z / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            KV H v0 ω (SingleModulusHybrid.lineS η t) * ApAllModuli.Fg true ψh (SingleModulusHybrid.lineS η t)‖ ≤
            (Real.sqrt z * z ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                ‖ApAllModuli.Fg true χ (SingleModulusHybrid.lineS η t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_h.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := (ApAllModuli.Fg_changeLevel_norm_le hlh true χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))).trans
            (mul_le_mul_of_nonneg_right hAql_le (norm_nonneg _))
          exact (mul_le_mul (mul_le_mul (hfactor_z t) le_rfl (norm_nonneg _) (by positivity))
            hch (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
    split_ifs at hG_bd ⊢
    · exact (mul_le_mul hG_bd hinner_bd (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    · have hG0 : ‖Gfun h (DirichletCharacter.changeLevel hlh χ)‖ = 0 := le_antisymm hG_bd (norm_nonneg _)
      rw [hG0, zero_mul, mul_zero, zero_mul]
  refine (mul_le_mul hcoef_le hsum_norm (norm_nonneg _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
  have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  rw [dif_pos (Nat.ne_of_gt hl_pos), dif_pos (Nat.ne_of_gt hl_pos)]
  set S_int : ℝ := ∑ χ ∈ ApAllModuli.primSet l,
    ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  have hcard_eq : ((ApAllModuli.primSet l).card : ℝ) = ApAllModuli.primCount l :=
    ApAllModuli.primSet_card_eq_primCount hl_pos
  by_cases hcard_pos : 0 < (ApAllModuli.primSet l).card
  · simp only [hcard_pos, ite_true]
    have hcard_r_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    dsimp only [twistedV]
    split_ifs
    · apply le_of_eq; rw [← hcard_eq]
      have hc2 : (((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
          (1 / ((ApAllModuli.primSet l).card : ℝ)) = 1 / (Nat.totient h : ℝ) := by
        rw [div_mul_eq_mul_div, mul_one_div_cancel hcard_r_pos.ne']
      calc (1 / (Nat.totient h : ℝ)) *
            (Real.sqrt z / (2 * Real.pi) * z ^ η * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int)
          = ((((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
              (1 / ((ApAllModuli.primSet l).card : ℝ))) *
            (Real.sqrt z / (2 * Real.pi) * z ^ η * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int) := by rw [hc2]
        _ = Real.sqrt z / (2 * Real.pi) * z ^ η *
            ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) *
              ApAllModuli.Aql q l * Real.sqrt (l : ℝ) *
              (1 / ((ApAllModuli.primSet l).card : ℝ) * S_int)) := by ring
    · simp only [mul_zero, zero_mul, le_rfl]
  · have hemp : ApAllModuli.primSet l = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS0 : S_int = 0 := by dsimp [S_int]; rw [hemp, Finset.sum_empty]
    simp only [hcard_pos, ite_false, hS0, mul_zero, le_rfl]

/-! ### Section 2: Translated supercritical short-window moments & grid cover -/

private lemma short_window_avg_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {τ : ℝ} (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1) :
    ∃ K_τ C_sup x0_w : ℝ, 100 ≤ K_τ ∧ 0 < C_sup ∧ Real.exp 2 ≤ x0_w ∧
      ∀ x : ℝ, x0_w ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := K_τ * X ^ (-τ) / Real.log X
        100 / X ≤ η ∧ η ≤ 1 / 4 ∧
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          ∀ B T b : ℝ, 100 ≤ B → x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B →
            B / 5 ≤ T → T ≤ 3 * B → 1 ≤ b → b ≤ B / 10 →
            (10 * (l : ℝ) * B) ^ τ ≤ (l : ℝ) * b →
            ∫ t in Icc T (T + b),
              ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
              b * C_sup * η ^ (-(1 / 4 : ℝ)) := by
  have hτ0 : 0 < τ := by linarith only [hτ_lo]
  have hτ1 : τ ≤ 1 := hτ_hi.le
  obtain ⟨Kd, Cd, D0d, hKd1, hCd, hD0d, hSupD⟩ :=
    SupercriticalSingleModulus.single_modulus_supercritical_grh hGRH (r := 1) (θ := τ) hτ0 hτ1 hτ_hi
  obtain ⟨Kz, Cz, D0z, hKz1, hCz, hD0z, hSupZ⟩ :=
    SupercriticalSingleModulus.zeta_short_supercritical_rh (ApAllModuli.GRH_implies_RH hGRH)
      (r := 1) (θ := τ) hτ0 hτ1 hτ_hi
  let K_τ : ℝ := 400 * max Kd Kz
  let C_sup : ℝ := max Cd Cz
  let D0 : ℝ := max D0d D0z
  let δ : ℝ := 1 - τ
  have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hτ_hi]
  let X0 : ℝ := max (max 1000 (200 * D0 / τ))
    (max (Real.exp (2 * Real.log 200 + 10))
      (max ((4 * K_τ) ^ (1 / τ)) ((1 / (δ / 2)) ^ (1 / (δ / 2)) + 100)))
  have hX0_ge1000 : (1000 : ℝ) ≤ X0 := (le_max_left ..).trans (le_max_left ..)
  have hX0_ge2 : (2 : ℝ) ≤ X0 := by linarith only [hX0_ge1000]
  refine ⟨K_τ, C_sup, Real.exp X0, by linarith only [le_max_left Kd Kz, hKd1],
    lt_of_lt_of_le hCd (le_max_left ..), Real.exp_le_exp.mpr hX0_ge2, ?_⟩
  intro x hx X η
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_1000 : (1000 : ℝ) ≤ X := hX0_ge1000.trans hX_ge
  have hX_pos : 0 < X := by linarith only [hX_1000]
  have hX_D0 : 200 * D0 / τ ≤ X := ((le_max_right ..).trans (le_max_left ..)).trans hX_ge
  have hlogX_ge : 2 * Real.log 200 + 10 ≤ Real.log X := by
    have h1 := ((le_max_left ..).trans (le_max_right ..)).trans hX_ge
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog200_pos : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have hlogX_ge10 : (10 : ℝ) ≤ Real.log X := by linarith only [hlogX_ge, hlog200_pos]
  have hKτ_ge100 : (100 : ℝ) ≤ K_τ := by linarith only [le_max_left Kd Kz, hKd1]
  have hη_lo : 100 / X ≤ η := by
    dsimp [η]
    rw [div_le_div_iff₀ hX_pos (by linarith only [hlogX_ge10])]
    have hlogX_le : Real.log X ≤ X ^ δ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (δ / 2))
      rw [Real.log_rpow hX_pos] at h1
      have hX_del : (1 / (δ / 2)) ^ (1 / (δ / 2)) ≤ X :=
        le_trans (by linarith) (((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hX_ge)
      have hpow : 1 / (δ / 2) ≤ X ^ (δ / 2) := by
        have h2 := Real.rpow_le_rpow (by positivity) hX_del (by positivity : 0 ≤ δ / 2)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity)] at h2
        simpa using h2
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hX_pos.le (δ / 2))
      have hcomb : X ^ (δ / 2) * X ^ (δ / 2) = X ^ δ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hlog_bd : Real.log X ≤ (1 / (δ / 2)) * X ^ (δ / 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < δ / 2)]
        linarith only [h1]
      exact hlog_bd.trans (hmul.trans_eq hcomb)
    have hpow_comb : X ^ (-τ) * X = X ^ δ := by
      rw [← Real.rpow_add_one hX_pos.ne']; congr 1; dsimp [δ]; ring
    calc 100 * Real.log X ≤ 100 * X ^ δ := mul_le_mul_of_nonneg_left hlogX_le (by norm_num)
      _ = 100 * (X ^ (-τ) * X) := by rw [hpow_comb]
      _ ≤ K_τ * (X ^ (-τ) * X) := mul_le_mul_of_nonneg_right hKτ_ge100 (by positivity)
      _ = K_τ * X ^ (-τ) * X := by ring
  have hη_hi : η ≤ 1 / 4 := by
    dsimp [η]
    have hX_K : (4 * K_τ) ^ (1 / τ) ≤ X :=
      ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hX_ge
    have h4K_le : 4 * K_τ ≤ X ^ τ := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_K hτ0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ0.ne'] at h1
      simpa using h1
    rw [div_le_iff₀ (by linarith only [hlogX_ge10])]
    have h1 : K_τ * X ^ (-τ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hX_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX_pos τ)]
      linarith only [h4K_le]
    nlinarith only [h1, hlogX_ge10]
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos (by norm_num) hX_pos) hη_lo
  refine ⟨hη_lo, hη_hi, fun l _ hcard_pos B T b hB100 hlB hT_lo hT_hi hb1 hb_hi hlb_ge => ?_⟩
  have hl_ne0 : l ≠ 0 := NeZero.ne l
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hT10 : 10 ≤ T := by linarith only [hB100, hT_lo]
  have hb_le_T : b ≤ T := by linarith only [hb_hi, hT_lo, hB100]
  have hlog_lB : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * B) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlB
    rwa [Real.log_rpow hx_pos] at h1
  have hlog_lb_ge : τ * Real.log (10 * (l : ℝ) * B) ≤ Real.log ((l : ℝ) * b) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hlb_ge
    rwa [Real.log_rpow (by positivity)] at h1
  have hlog_lT_le : Real.log ((l : ℝ) * T) ≤ Real.log (10 * (l : ℝ) * B) :=
    Real.log_le_log (by positivity) (by nlinarith only [hl0, hT_hi, hB100])
  have hτ_lT : τ * Real.log ((l : ℝ) * T) ≤ Real.log ((l : ℝ) * b) :=
    (mul_le_mul_of_nonneg_left hlog_lT_le hτ0.le).trans hlog_lb_ge
  have hD0_lb : D0 ≤ Real.log ((l : ℝ) * b) := by
    have h1 : Real.log ((l : ℝ) * B) ≤ Real.log (10 * (l : ℝ) * B) :=
      Real.log_le_log (by positivity) (by nlinarith only [hl0, hB100])
    have h2 : D0 ≤ τ * ((1 / 100 : ℝ) * X) := by
      have h3 := (div_le_iff₀ hτ0).mp hX_D0
      have hD0_pos : 0 < D0 := lt_of_lt_of_le (Real.exp_pos 100) (hD0d.trans (le_max_left ..))
      linarith only [h3, hD0_pos]
    nlinarith only [h2, hlog_lB, h1, hlog_lb_ge, hτ0]
  have hlog_lT_ge : (1 / 200 : ℝ) * X ≤ Real.log ((l : ℝ) * T) := by
    have h1 : (l : ℝ) * B / 5 ≤ (l : ℝ) * T := by nlinarith only [hl0, hT_lo]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num)] at h2
    have hlog5 : Real.log 5 ≤ 5 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith only [h2, hlog_lB, hlog5, hX_1000]
  have hη_sup : max Kd Kz * (Real.log ((l : ℝ) * T)) ^ (-τ / 1) / Real.log (Real.log ((l : ℝ) * T)) ≤ η := by
    rw [div_one]
    have hD_pos : 0 < Real.log ((l : ℝ) * T) := by linarith only [hlog_lT_ge, hX_1000]
    have hpow_le : (Real.log ((l : ℝ) * T)) ^ (-τ) ≤ 200 * X ^ (-τ) := by
      have h1 : (Real.log ((l : ℝ) * T)) ^ (-τ) ≤ ((1 / 200 : ℝ) * X) ^ (-τ) := by
        rw [Real.rpow_neg hD_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) τ)
          (Real.rpow_le_rpow (by positivity) hlog_lT_ge hτ0.le)
      refine h1.trans ?_
      rw [Real.mul_rpow (by norm_num) hX_pos.le, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
      have h200 : (200 : ℝ) ^ τ ≤ 200 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 200) hτ1
      exact mul_le_mul_of_nonneg_right h200 (Real.rpow_nonneg hX_pos.le _)
    have hlogD_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log (Real.log ((l : ℝ) * T)) := by
      have h1 := Real.log_le_log (by positivity : 0 < (1 / 200 : ℝ) * X) hlog_lT_ge
      rw [Real.log_mul (by norm_num) hX_pos.ne', one_div, Real.log_inv] at h1
      linarith only [h1, hlogX_ge]
    have hlogD_pos : 0 < Real.log (Real.log ((l : ℝ) * T)) := by linarith only [hlogD_ge, hlogX_ge10]
    have hdiv_le : (Real.log ((l : ℝ) * T)) ^ (-τ) / Real.log (Real.log ((l : ℝ) * T)) ≤
        400 * X ^ (-τ) / Real.log X := by
      have h1 := div_le_div₀ (by positivity) hpow_le (by linarith only [hlogX_ge10] : 0 < (1 / 2 : ℝ) * Real.log X) hlogD_ge
      refine h1.trans_eq ?_
      field_simp [(show Real.log X ≠ 0 by linarith only [hlogX_ge10])]; ring
    dsimp [η, K_τ]
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ max Kd Kz)
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hcont : ∀ χ ∈ ApAllModuli.primSet l, Continuous (fun t : ℝ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) :=
    fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi
  have hrew : ∫ t in Icc T (T + b),
        ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
      b * ((1 / (b * ((ApAllModuli.primSet l).card : ℝ))) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun χ hχ => (hcont χ hχ).integrableOn_Icc)]
    have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    have hb_ne : b ≠ 0 := by linarith only [hb1]
    field_simp [hcard_ne, hb_ne]
  rw [hrew]
  by_cases hl2 : l = 2
  · subst hl2
    have hcard0 : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
      rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]
      unfold ApAllModuli.primCount
      rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Nat.div_one, Nat.div_self (by norm_num : 0 < 2), Nat.totient_one, Nat.totient_two,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
    have : (0 : ℝ) < ((ApAllModuli.primSet 2).card : ℝ) := by exact_mod_cast hcard_pos
    linarith
  by_cases hl1_eq : l = 1
  · subst hl1_eq
    have h1 : (1 / (b * ((ApAllModuli.primSet 1).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet 1, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ =
        (1 / b) * ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ^ (1 : ℝ) := by
      have hp1 : ApAllModuli.primSet 1 = {(1 : DirichletCharacter ℂ 1)} := SupercriticalSingleModulus.primSet_one_eq
      simp only [hp1, Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, Real.rpow_one]
    rw [h1]
    simp only [Nat.cast_one, one_mul] at hD0_lb hτ_lT hη_sup hlog_lT_ge
    have hη_z : Kz * (Real.log T) ^ (-τ / 1) / Real.log (Real.log T) ≤ η :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Kd Kz)
        (Real.rpow_nonneg (by linarith only [hlog_lT_ge, hX_1000]) _))
        (Real.log_pos (by linarith only [hlog_lT_ge, hX_1000])).le).trans hη_sup
    have hz := (hSupZ flag T b η hT10 hb1 hb_le_T ((le_max_right D0d D0z).trans hD0_lb) hτ_lT hη_z hη_hi).1
    have h2 : Cz * η ^ (-(1 ^ 2 / 4 : ℝ)) ≤ C_sup * η ^ (-(1 / 4 : ℝ)) := by
      norm_num; exact mul_le_mul_of_nonneg_right (le_max_right Cd Cz) (Real.rpow_nonneg hη0.le _)
    exact (mul_le_mul_of_nonneg_left (hz.trans h2) (by linarith only [hb1])).trans_eq (by ring)
  · have hl3 : 3 ≤ l := by omega
    have hη_d : Kd * (Real.log ((l : ℝ) * T)) ^ (-τ / 1) / Real.log (Real.log ((l : ℝ) * T)) ≤ η :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Kd Kz)
        (Real.rpow_nonneg (by linarith only [hlog_lT_ge, hX_1000]) _))
        (Real.log_pos (by linarith only [hlog_lT_ge, hX_1000])).le).trans hη_sup
    have hd := (hSupD flag l T b η hl3 hT10 hb1 hb_le_T hcard_pos
      ((le_max_left D0d D0z).trans hD0_lb) hτ_lT hη_d hη_hi).1
    simp only [Real.rpow_one] at hd
    have h2 : Cd * η ^ (-(1 ^ 2 / 4 : ℝ)) ≤ C_sup * η ^ (-(1 / 4 : ℝ)) := by
      norm_num; exact mul_le_mul_of_nonneg_right (le_max_left Cd Cz) (Real.rpow_nonneg hη0.le _)
    exact (mul_le_mul_of_nonneg_left (hd.trans h2) (by linarith only [hb1])).trans_eq (by ring)

private lemma grid_interval_bound {g : ℝ → ℝ} {L R b_min M : ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hb0 : 0 < b_min) (hM : 0 ≤ M)
    (hstep : ∀ T : ℝ, L ≤ T → T ≤ R → ∫ t in Icc T (T + b_min), g t ≤ b_min * M)
    {p q : ℝ} (hpL : L ≤ p) (hpq : p ≤ q) (hqR : q ≤ R) :
    ∫ t in Icc p q, g t ≤ (q - p + b_min) * M := by
  set N : ℕ := ⌊(q - p) / b_min⌋₊ + 1
  have hcover : q ≤ p + (N : ℝ) * b_min := by
    have hlt := Nat.lt_floor_add_one ((q - p) / b_min)
    have hmul := mul_le_mul_of_nonneg_right hlt.le hb0.le
    rw [div_mul_cancel₀ _ hb0.ne'] at hmul
    dsimp [N]; push_cast; linarith only [hmul]
  have hN_le : ((N : ℝ) - 1) * b_min ≤ q - p := by
    have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hpq) hb0.le)
    have hmul := mul_le_mul_of_nonneg_right hfl hb0.le
    rw [div_mul_cancel₀ _ hb0.ne'] at hmul
    dsimp [N]; push_cast; linarith only [hmul]
  have hsub : ∫ t in Icc p q, g t ≤ ∫ t in Icc p (p + (N : ℝ) * b_min), g t :=
    setIntegral_mono_set hg_cont.integrableOn_Icc (Eventually.of_forall hg_nn)
      (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hcover⟩)
  have hsum_eq : ∀ n : ℕ, p + ((n : ℝ) - 1) * b_min ≤ R →
      ∫ t in Icc p (p + (n : ℝ) * b_min), g t ≤ (n : ℝ) * (b_min * M) := by
    intro n
    induction n with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]
    | succ k ih =>
      intro hkR
      have hk_prev : p + ((k : ℝ) - 1) * b_min ≤ R := by
        push_cast at hkR; nlinarith only [hkR, hb0]
      have hkb_nn : 0 ≤ (k : ℝ) * b_min := mul_nonneg (Nat.cast_nonneg k) hb0.le
      have hsplit : ∫ t in Icc p (p + ((k + 1 : ℕ) : ℝ) * b_min), g t =
          (∫ t in Icc p (p + (k : ℝ) * b_min), g t) +
          (∫ t in Icc (p + (k : ℝ) * b_min) (p + (k : ℝ) * b_min + b_min), g t) := by
        have heq_end : p + ((k + 1 : ℕ) : ℝ) * b_min = p + (k : ℝ) * b_min + b_min := by push_cast; ring
        rw [heq_end]
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by linarith only [hkb_nn, hb0] : p ≤ p + (k : ℝ) * b_min + b_min),
          ← intervalIntegral.integral_of_le (by linarith only [hkb_nn] : p ≤ p + (k : ℝ) * b_min),
          ← intervalIntegral.integral_of_le (by linarith only [hb0] : p + (k : ℝ) * b_min ≤ p + (k : ℝ) * b_min + b_min)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) _ _)
          (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
      rw [hsplit]
      have hTk_lo : L ≤ p + (k : ℝ) * b_min := by
        have : 0 ≤ (k : ℝ) * b_min := by positivity
        linarith only [hpL, this]
      have hTk_hi : p + (k : ℝ) * b_min ≤ R := by push_cast at hkR; linarith only [hkR]
      have h1 := ih hk_prev
      have h2 := hstep (p + (k : ℝ) * b_min) hTk_lo hTk_hi
      push_cast; linarith only [h1, h2]
  have hbound := hsum_eq N (by linarith only [hN_le, hqR])
  have hNb : (N : ℝ) * b_min ≤ q - p + b_min := by linarith only [hN_le]
  calc ∫ t in Icc p q, g t ≤ ∫ t in Icc p (p + (N : ℝ) * b_min), g t := hsub
    _ ≤ (N : ℝ) * (b_min * M) := hbound
    _ = ((N : ℝ) * b_min) * M := by ring
    _ ≤ (q - p + b_min) * M := mul_le_mul_of_nonneg_right hNb hM

/-! ### Section 3: Off-shell and stationary-shell vertical integrals -/

private noncomputable def statShell (ω : ℝ) : Set ℝ :=
  if ω < 0 then Icc (|ω| / 4) (2 * |ω|) else Icc (-(2 * |ω|)) (-(|ω| / 4))

private lemma measurableSet_statShell (ω : ℝ) : MeasurableSet (statShell ω) := by
  unfold statShell; split_ifs <;> exact measurableSet_Icc

private lemma off_shell_dist_bound {ω v0 t : ℝ} (hv0_lo : 1 / 3 ≤ v0) (hv0_hi : v0 ≤ 1)
    (ht : t ∉ statShell ω) :
    1 / (1 + distI0 ω v0 t) ≤ 3 / (1 + |t|) := by
  have h1t : 0 < 1 + |t| := by positivity
  have h1d : 0 < 1 + distI0 ω v0 t := by linarith only [distI0_nonneg ω v0 t]
  rw [div_le_div_iff₀ h1d h1t]
  suffices h : |t| ≤ 3 * distI0 ω v0 t + 2 by linarith only [h]
  unfold statShell at ht
  unfold distI0
  by_cases hω : ω < 0
  · simp only [hω, ite_true, Set.mem_Icc, not_and_or, not_le] at ht
    have hΩ : |ω| = -ω := abs_of_neg hω
    have hmin : min (-ω) (-ω * v0) = |ω| * v0 := by
      rw [← hΩ, min_eq_right (by nlinarith only [hv0_hi, hω, hΩ])]
    have hmax : max (-ω) (-ω * v0) = |ω| := by
      rw [← hΩ, max_eq_left (by nlinarith only [hv0_hi, hω, hΩ])]
    rw [hmin, hmax]
    rcases ht with hlt | hgt
    · by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0]
        have hd : |ω| * v0 - t ≤ max 0 (max (|ω| * v0 - t) (t - |ω|)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        nlinarith only [hv0_lo, hlt, hd, ht0, abs_nonneg ω]
      · rw [abs_of_neg (lt_of_not_ge ht0)]
        have hd : |ω| * v0 - t ≤ max 0 (max (|ω| * v0 - t) (t - |ω|)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        nlinarith only [hv0_lo, hd, abs_nonneg ω, ht0]
    · rw [abs_of_nonneg (by linarith only [hgt, abs_nonneg ω])]
      have hd : t - |ω| ≤ max 0 (max (|ω| * v0 - t) (t - |ω|)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      nlinarith only [hgt, hd, abs_nonneg ω]
  · simp only [hω, ite_false, Set.mem_Icc, not_and_or, not_le] at ht
    have hω0 : 0 ≤ ω := le_of_not_gt hω
    have hΩ : |ω| = ω := abs_of_nonneg hω0
    have hmin : min (-ω) (-ω * v0) = -|ω| := by
      rw [hΩ, min_eq_left (by nlinarith only [hv0_hi, hω0])]
    have hmax : max (-ω) (-ω * v0) = -(|ω| * v0) := by
      rw [hΩ, max_eq_right (by nlinarith only [hv0_hi, hω0])]; ring
    rw [hmin, hmax]
    rcases ht with hlt | hgt
    · rw [abs_of_neg (by linarith only [hlt, abs_nonneg ω])]
      have hd : -|ω| - t ≤ max 0 (max (-|ω| - t) (t - -(|ω| * v0))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      nlinarith only [hlt, hd, abs_nonneg ω]
    · by_cases ht0 : t ≤ 0
      · rw [abs_of_nonpos ht0]
        have hd : t - -(|ω| * v0) ≤ max 0 (max (-|ω| - t) (t - -(|ω| * v0))) :=
          (le_max_right _ _).trans (le_max_right _ _)
        nlinarith only [hv0_lo, hgt, hd, ht0, abs_nonneg ω]
      · rw [abs_of_pos (lt_of_not_ge ht0)]
        have hd : t - -(|ω| * v0) ≤ max 0 (max (-|ω| - t) (t - -(|ω| * v0))) :=
          (le_max_right _ _).trans (le_max_right _ _)
        nlinarith only [hv0_lo, hd, abs_nonneg ω, ht0]

private lemma small_dyadic_pow_sum_le' {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < M), (2 : ℝ) ^ (k + 4) ≤ 2 * M := by
  induction N with
  | zero => simp; linarith
  | succ n ih =>
    by_cases hlt : (2 : ℝ) ^ (n + 4) < M
    · have hsum_all : ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (k + 4) ≤ 2 * (2 : ℝ) ^ (n + 4) := by
        have hgeom : ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (n + 1)
          rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at this
          exact this
        have hfac : ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (k + 4) =
            (2 : ℝ) ^ 4 * ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        rw [hfac, hgeom, pow_succ (2 : ℝ) n]
        have hpow : (2 : ℝ) ^ (n + 4) = 16 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
        rw [hpow]
        have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        norm_num; linarith only [this]
      have hsub : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => (2 : ℝ) ^ (k + 4) < M), (2 : ℝ) ^ (k + 4) ≤
          ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (k + 4) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity)
      linarith only [hsub, hsum_all, hlt]
    · have heq : (Finset.range (n + 1)).filter (fun k => (2 : ℝ) ^ (k + 4) < M) =
          (Finset.range n).filter (fun k => (2 : ℝ) ^ (k + 4) < M) := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hlt]
      rw [heq]; exact ih

private lemma tail_dyadic_inv_sum_le {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∑ k ∈ (Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4)), ((2 : ℝ) ^ (k + 4))⁻¹ ≤ 2 / M := by
  by_cases hemp : ((Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4))).Nonempty
  · set k0 := ((Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4))).min' hemp
    have hk0_mem := Finset.min'_mem _ hemp
    have hk0_ge : M ≤ (2 : ℝ) ^ (k0 + 4) := (Finset.mem_filter.mp hk0_mem).2
    have hsub : ∑ k ∈ (Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4)), ((2 : ℝ) ^ (k + 4))⁻¹ ≤
        ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k0 + j + 4))⁻¹ := by
      have hsub_set : (Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4)) ⊆
          (Finset.range N).image (fun j => k0 + j) := by
        intro k hk
        have hk_ge : k0 ≤ k := Finset.min'_le _ k hk
        have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_image.mpr ⟨k - k0, Finset.mem_range.mpr (by omega), by omega⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun _ _ _ => by positivity)).trans_eq ?_
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have hgeom : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k0 + j + 4))⁻¹ ≤ 2 * ((2 : ℝ) ^ (k0 + 4))⁻¹ := by
      have hfac : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k0 + j + 4))⁻¹ =
          ((2 : ℝ) ^ (k0 + 4))⁻¹ * ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k0 + j + 4 = (k0 + 4) + j by omega, pow_add, mul_inv, one_div, inv_pow]
      rw [hfac]
      have hs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
      have hle2 : ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
        rw [hs]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        linarith only [hrew, hnn]
      exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq (by ring)
    have hinv : ((2 : ℝ) ^ (k0 + 4))⁻¹ ≤ 1 / M := by
      rw [one_div]; exact inv_anti₀ hM hk0_ge
    calc ∑ k ∈ (Finset.range N).filter (fun k => M ≤ (2 : ℝ) ^ (k + 4)), ((2 : ℝ) ^ (k + 4))⁻¹
        ≤ 2 * ((2 : ℝ) ^ (k0 + 4))⁻¹ := hsub.trans hgeom
      _ ≤ 2 * (1 / M) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 2 / M := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]; positivity

private lemma off_shell_vertical_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_off x0_off : ℝ, 0 < C_off ∧ Real.exp 2 ≤ x0_off ∧
      ∀ (x y β η : ℝ), x0_off ≤ x → Real.sqrt x ≤ y → y ≤ x → |β| ≤ 1 →
        100 / Real.log x ≤ η → η ≤ 1 / 4 →
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          let H := shortH x y
          let v0 := shortV0 x y
          let ω := 2 * Real.pi * β * z2 x y
          let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
          Real.sqrt (l : ℝ) *
            ∫ t : ℝ, (statShell ω)ᶜ.indicator (fun t => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t) t ≤
          200000 * deltaY x y * x ^ (4 / 100 : ℝ) +
            Real.sqrt (l : ℝ) * C_off * (1 + Real.log x) * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_sharp, D0, hC_sharp, hD0_e100, hBlock, hLowBlk⟩ := expsum_sharp_blocks hGRH flag
  obtain ⟨x0_sm, hx0_sm_e2, hSmall⟩ := SmallBlockPointwise.small_block_pointwise_any_eta hGRH flag
  let X0 : ℝ := max 400 (100 * D0)
  let x0_off : ℝ := max x0_sm (Real.exp X0)
  let C_off : ℝ := 2404 * 10000 * C_sharp
  refine ⟨C_off, x0_off, by positivity, hx0_sm_e2.trans (le_max_left ..), ?_⟩
  intro x y β η hx hy_lo hy_hi hβ hη_lo hη_hi l _ hcard_pos H v0 ω g
  have hx_sm : x0_sm ≤ x := (le_max_left ..).trans hx
  have hx_e2 : Real.exp 2 ≤ x := (hx0_sm_e2.trans (le_max_left ..)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
  have hX_400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp X; rw [Real.exp_log hx_pos] at this; linarith only [this, hX_400]
  have hX_D0 : 100 * D0 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith only [hX_400]
  have hη_lo1 : 1 / X ≤ η := (div_le_div_of_nonneg_right (by norm_num) hX0_pos.le).trans hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hX0_pos) hη_lo1
  have hgeom := short_geom hx4 hy_lo hy_hi
  have hΩH := omega_div_H_le_pi_div_two hx4 hy_lo hy_hi hβ
  have hz2_le : z2 x y ≤ 3 * x := by
    unfold z2; have := Nat.floor_le (by linarith only [hx4, hy_lo, Real.sqrt_nonneg x] : 0 ≤ x + y); linarith only [this, hx4, hy_hi]
  have hH_le : H ≤ 12 * x := by dsimp [H, shortH]; linarith only [hz2_le]
  have hΩ_le : |ω| ≤ 20 * x := by
    dsimp [ω]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (by linarith only [hgeom.1, hgeom.2.1] : 0 < z2 x y)]
    have h2pi : 2 * Real.pi ≤ 20 / 3 := by linarith only [Real.pi_lt_d2]
    have h1 : 2 * Real.pi * |β| ≤ 20 / 3 := by nlinarith only [h2pi, hβ, abs_nonneg β]
    nlinarith only [h1, hz2_le, hgeom.1, hgeom.2.1]
  have hnum_le : 1 + H + |ω| + |ω| ^ 2 * deltaY x y ≤ 440 * x ^ 2 := by
    have hsq : |ω| ^ 2 * deltaY x y ≤ 400 * x ^ 2 := by
      have h1 : |ω| ^ 2 ≤ (20 * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΩ_le 2
      nlinarith only [h1, hgeom.2.2.2.2.2.2.2.2.2]
    nlinarith only [hH_le, hΩ_le, hsq, hx4]
  have hl1 : 1 ≤ l := by have := NeZero.ne l; omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp [g]; refine congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·) ?_
    have h1 : ∀ χ : DirichletCharacter ℂ l,
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
        ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ => by
      have := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t)
        (by linarith only [hη0])
        (Or.inr fun h => by have hre := congrArg Complex.re h; simp at hre; linarith only [hη_hi, hre])
      simpa [SingleModulusHybrid.lineS] using this
    simp_rw [h1]
    exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hg_neg_Icc : ∀ a b : ℝ, a ≤ b → ∫ t in Icc (-b) (-a), g t = ∫ t in Icc a b, g t := fun a b hab => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hab] : -b ≤ -a), ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := a) (b := b)
    rw [intervalIntegral.integral_congr fun t _ => hg_even t] at hcomp; exact hcomp.symm
  have hint_KVg : Integrable (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t) := by
    have hint_each : ∀ χ ∈ ApAllModuli.primSet l,
        Integrable (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := fun χ _ => by
      have hcs := (short_interval_contour_shift_exact hGRH flag χ (β := β) hx4 hy_lo hy_hi le_rfl hη0 hη_hi).1
      have hz0 : 0 < z2 x y := by linarith only [hgeom.1, hgeom.2.1]
      have hpos_c : 0 < (z2 x y / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos (by simp; exact hz0) _
      have heq : (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
          fun t : ℝ => ((z2 x y / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η))⁻¹ *
            ‖(((z2 x y / ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
              KV H v0 ω (SingleModulusHybrid.lineS η t) *
              ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
        ext t
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by simp; exact hz0)]
        have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
        rw [hre, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
      rw [heq]; exact hcs.norm.const_mul _
    have h1 := (MeasureTheory.integrable_finsetSum (ApAllModuli.primSet l) hint_each).const_mul
      (1 / ((ApAllModuli.primSet l).card : ℝ))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  let foff : ℝ → ℝ := (statShell ω)ᶜ.indicator (fun t => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t)
  have hfoff_int : Integrable foff := hint_KVg.indicator (measurableSet_statShell ω).compl
  have hfoff_nn : ∀ t : ℝ, 0 ≤ foff t := fun t => by
    dsimp [foff]; by_cases ht : t ∈ (statShell ω)ᶜ
    · rw [Set.indicator_of_mem ht]; exact mul_nonneg (norm_nonneg _) (hg_nn t)
    · rw [Set.indicator_of_notMem ht]
  have hKV_bd : ∀ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ ≤
      2404 * min (deltaY x y) (min (1 / Real.sqrt (1 + |ω|))
        (min (1 / (1 + distI0 ω v0 t)) ((1 + H + |ω| + |ω| ^ 2 * deltaY x y) / (1 + t ^ 2)))) := fun t => by
    have h := KV_four_bounds (ω := ω) (σ := 1 / 2 + η) (t := t) hx4 hy_lo hy_hi (by linarith only [hη0]) (by linarith only [hη_hi]) hΩH
    have hline : SingleModulusHybrid.lineS η t = (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      simp [SingleModulusHybrid.lineS]
    rw [hline]; exact h
  have hfoff_delta : ∀ t : ℝ, foff t ≤ 2404 * deltaY x y * g t := fun t => by
    dsimp [foff]; by_cases ht : t ∈ (statShell ω)ᶜ
    · rw [Set.indicator_of_mem ht]
      exact mul_le_mul_of_nonneg_right ((hKV_bd t).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))) (hg_nn t)
    · rw [Set.indicator_of_notMem ht]; have := hgeom.2.2.2.2.2.2.2.2.1; exact mul_nonneg (by positivity) (hg_nn t)
  have hfoff_inv : ∀ t : ℝ, foff t ≤ (7212 / (1 + |t|)) * g t := fun t => by
    dsimp [foff]; by_cases ht : t ∈ (statShell ω)ᶜ
    · rw [Set.indicator_of_mem ht]
      have h1 := (hKV_bd t).trans (mul_le_mul_of_nonneg_left
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))) (by norm_num))
      have hv0_le1 : v0 ≤ 1 := by linarith only [hgeom.2.2.2.2.1, div_pos one_pos (by linarith only [hgeom.2.2.1] : (0 : ℝ) < H)]
      have h2 := off_shell_dist_bound hgeom.2.2.2.1 hv0_le1 ht
      exact mul_le_mul_of_nonneg_right (h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))) (hg_nn t)
    · rw [Set.indicator_of_notMem ht]; exact mul_nonneg (by positivity) (hg_nn t)
  have hfoff_tail : ∀ t : ℝ, foff t ≤ (2404 * 440 * x ^ 2 / (1 + t ^ 2)) * g t := fun t => by
    dsimp [foff]; by_cases ht : t ∈ (statShell ω)ᶜ
    · rw [Set.indicator_of_mem ht]
      have h1 := (hKV_bd t).trans (mul_le_mul_of_nonneg_left
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))) (by norm_num))
      have h2 := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ 1 + t ^ 2)
      exact mul_le_mul_of_nonneg_right (h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))) (hg_nn t)
    · rw [Set.indicator_of_notMem ht]; exact mul_nonneg (by positivity) (hg_nn t)
  have hg_small : ∀ t : ℝ, (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) → g t ≤ x ^ (3 / 100 : ℝ) := fun t hlt => by
    dsimp [g]
    have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        ∑ _χ ∈ ApAllModuli.primSet l, x ^ (3 / 100 : ℝ) :=
      Finset.sum_le_sum fun χ hχ => hSmall x η hx_sm hη_lo1 hη_hi l χ t hχ hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard_ne])
  have hg_large : ∀ B : ℝ, 10 ≤ B → x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B →
      ∫ t in Icc B (2 * B), g t ≤ B * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun B hB10 hlB => by
    have hlog_lB : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * B) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlB
      rwa [Real.log_rpow hx_pos] at h1
    have hD0_le : D0 ≤ Real.log ((l : ℝ) * B) := by linarith only [hX_D0, hlog_lB]
    have hη_lB : 1 / Real.log ((l : ℝ) * B) ≤ η :=
      ((div_le_div_iff₀ (by linarith only [hlog_lB, hX0_pos]) hX0_pos).mpr (by linarith only [hlog_lB])).trans hη_lo
    exact hBlock l B η hcard_pos hB10 hD0_le hη_lB hη_hi
  have hcenter : Real.sqrt (l : ℝ) * (∫ t in Icc (-16 : ℝ) 16, foff t) ≤
      100000 * deltaY x y * x ^ (4 / 100 : ℝ) +
        Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by
    by_cases hsm : (l : ℝ) * 10 < x ^ (1 / 100 : ℝ)
    · have hpt : ∀ t ∈ Icc (-16 : ℝ) 16, foff t ≤ 2404 * deltaY x y * x ^ (3 / 100 : ℝ) := fun t ht =>
        (hfoff_delta t).trans (mul_le_mul_of_nonneg_left
          (hg_small t (by have := abs_le.mpr ht; nlinarith only [hl0, this, hsm]))
          (by have := hgeom.2.2.2.2.2.2.2.2.1; positivity))
      have hint_le : ∫ t in Icc (-16 : ℝ) 16, foff t ≤ 32 * (2404 * deltaY x y * x ^ (3 / 100 : ℝ)) := by
        have h1 := setIntegral_mono_on (hfoff_int.integrableOn) continuous_const.integrableOn_Icc measurableSet_Icc hpt
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
        linarith only [h1]
      have hsql_le : Real.sqrt (l : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
        have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        have h1 : Real.sqrt (l : ℝ) ≤ (l : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hl0], by nlinarith only [hl1r]⟩
        linarith only [h1, hsm, hl0]
      have hprod : Real.sqrt (l : ℝ) * (32 * (2404 * deltaY x y * x ^ (3 / 100 : ℝ))) ≤
          100000 * deltaY x y * x ^ (4 / 100 : ℝ) := by
        have h1 : Real.sqrt (l : ℝ) * x ^ (3 / 100 : ℝ) ≤ x ^ (4 / 100 : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right hsql_le (Real.rpow_nonneg hx_pos.le (3 / 100 : ℝ))
          refine ha.trans_eq ?_; rw [← Real.rpow_add hx_pos]; norm_num
        have hdy : 0 ≤ deltaY x y := hgeom.2.2.2.2.2.2.2.2.1.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * 2404 * deltaY x y)
        nlinarith only [h2, hdy, Real.rpow_nonneg hx_pos.le (4 / 100 : ℝ)]
      have h2_nn : 0 ≤ Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg (l : ℝ)), hprod, h2_nn]
    · have hlg : x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * 10 := le_of_not_gt hsm
      have hl3 : 3 ≤ l := by
        by_contra hlt3
        by_cases hl2 : l = 2
        · subst hl2
          have hcard0 : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
            rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]; unfold ApAllModuli.primCount
            rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
            simp only [Nat.div_one, Nat.div_self (by norm_num : 0 < 2), Nat.totient_one, Nat.totient_two,
              ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num
          have : (0 : ℝ) < ((ApAllModuli.primSet 2).card : ℝ) := by exact_mod_cast hcard_pos
          linarith
        · have hl1' : l = 1 := by omega
          subst hl1'
          have h10_lt : (10 : ℝ) < x ^ (1 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos hx_pos]
            have h4 : (4 : ℝ) ≤ X * (1 / 100 : ℝ) := by linarith only [hX_400]
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have he4 : (10 : ℝ) < Real.exp 4 := by
              have heq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
              have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
              nlinarith only [h2, heq]
            exact he4.trans_le (Real.exp_le_exp.mpr h4)
          simp at hlg; linarith only [h10_lt, hlg]
      have hcrude : ∫ t in Icc (-16 : ℝ) 16, foff t ≤ 7212 * ∫ t in Icc (-16 : ℝ) 16, g t := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on hfoff_int.integrableOn (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t _ =>
          (hfoff_inv t).trans (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) (by linarith only [abs_nonneg t])) (hg_nn t))
      have hsplit : ∫ t in Icc (-16 : ℝ) 16, g t =
          (∫ t in Icc (-16 : ℝ) (-10), g t) + (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 16, g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
          ← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ -10),
          ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
          ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 16)]
        have ha := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-16) (-10))
          (hg_cont.intervalIntegrable (μ := volume) (-10) 10)
        have hb := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-16) 10)
          (hg_cont.intervalIntegrable (μ := volume) 10 16)
        linarith only [ha, hb]
      have h1016 : ∫ t in Icc (10 : ℝ) 16, g t ≤ 10 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        have hsub : ∫ t in Icc (10 : ℝ) 16, g t ≤ ∫ t in Icc (10 : ℝ) 20, g t :=
          setIntegral_mono_set hg_cont.integrableOn_Icc (Eventually.of_forall hg_nn)
            (Eventually.of_forall fun t ht => ⟨ht.1, by linarith only [ht.2]⟩)
        exact hsub.trans (by simpa [g, show (2 : ℝ) * 10 = 20 by norm_num] using hg_large 10 le_rfl hlg)
      have hlow10 : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        have hlog20 : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * 20) := by
          have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (hlg.trans (show (l : ℝ) * 10 ≤ (l : ℝ) * 20 by linarith only [hl0]))
          rwa [Real.log_rpow hx_pos] at h1
        have hη20 : 1 / Real.log ((l : ℝ) * 20) ≤ η :=
          ((div_le_div_iff₀ (by linarith only [hlog20, hX0_pos]) hX0_pos).mpr (by linarith only [hlog20])).trans hη_lo
        exact hLowBlk l η hl3 hcard_pos (by linarith only [hX_D0, hlog20]) hη20 hη_hi
      have hg16 : ∫ t in Icc (-16 : ℝ) 16, g t ≤ 40 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        rw [hsplit, hg_neg_Icc 10 16 (by norm_num)]; linarith only [h1016, hlow10]
      have h1X : 1 ≤ 1 + X := by linarith only [hX0_pos]
      have hbig : Real.sqrt (l : ℝ) * (7212 * (40 * C_sharp * η ^ (-(1 / 4 : ℝ)))) ≤
          Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by
        have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp)) h1X
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hη0.le (-(1 / 4 : ℝ)))
        linarith only [h2, show Real.sqrt (l : ℝ) * (7212 * (40 * C_sharp * η ^ (-(1 / 4 : ℝ)))) =
          Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp) * η ^ (-(1 / 4 : ℝ)) by ring]
      have hsm_nn : 0 ≤ 100000 * deltaY x y * x ^ (4 / 100 : ℝ) := by
        have := hgeom.2.2.2.2.2.2.2.2.1; positivity
      linarith only [mul_le_mul_of_nonneg_left (hcrude.trans (mul_le_mul_of_nonneg_left hg16 (by norm_num : (0 : ℝ) ≤ 7212))) (Real.sqrt_nonneg (l : ℝ)), hbig, hsm_nn]
  have hcov := dyadic_symmetric_cover (f := fun t => Real.sqrt (l : ℝ) * foff t)
    (B := 200000 * deltaY x y * x ^ (4 / 100 : ℝ) + Real.sqrt (l : ℝ) * C_off * (1 + X) * η ^ (-(1 / 4 : ℝ)))
    (hfoff_int.const_mul _) (fun t => mul_nonneg (Real.sqrt_nonneg _) (hfoff_nn t)) fun N => by
      classical
      simp_rw [MeasureTheory.integral_const_mul]
      let Psmall : ℕ → Prop := fun k => (l : ℝ) * (2 : ℝ) ^ (k + 4) < x ^ (1 / 100 : ℝ)
      let Pmid : ℕ → Prop := fun k => ¬ Psmall k ∧ (2 : ℝ) ^ (k + 4) < x ^ 3
      let Ptail : ℕ → Prop := fun k => ¬ Psmall k ∧ x ^ 3 ≤ (2 : ℝ) ^ (k + 4)
      have hband : ∀ k : ℕ,
          Real.sqrt (l : ℝ) * (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), foff t) +
          Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), foff t) ≤
          if Psmall k then
            4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * ((l : ℝ) * (2 : ℝ) ^ (k + 4)) * x ^ (3 / 100 : ℝ)
          else if (2 : ℝ) ^ (k + 4) < x ^ 3 then
            Real.sqrt (l : ℝ) * (14424 * C_sharp * η ^ (-(1 / 4 : ℝ)))
          else
            Real.sqrt (l : ℝ) * (2 * 2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * ((2 : ℝ) ^ (k + 4))⁻¹ := by
        intro k
        set B : ℝ := (2 : ℝ) ^ (k + 4)
        have hB16 : 16 ≤ B := by
          dsimp [B]; rw [pow_add]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ 4 = 16 := by norm_num
          linarith only [h1, h2]
        have hB0 : 0 < B := by linarith only [hB16]
        have h2B : (2 : ℝ) ^ (k + 5) = 2 * B := by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
        rw [h2B]
        by_cases hsm : Psmall k
        · simp only [hsm, ite_true]
          have hpt : ∀ t ∈ Icc B (2 * B), g t ≤ x ^ (3 / 100 : ℝ) := fun t ht =>
            hg_small t (by rw [abs_of_pos (by linarith only [ht.1, hB0])]; have : (l : ℝ) * B < x ^ (1 / 100 : ℝ) := hsm; nlinarith only [hl0, ht.2, hB16, this])
          have hpt_neg : ∀ t ∈ Icc (-(2 * B)) (-B), g t ≤ x ^ (3 / 100 : ℝ) := fun t ht =>
            hg_small t (by rw [abs_of_neg (by linarith only [ht.2, hB0])]; have : (l : ℝ) * B < x ^ (1 / 100 : ℝ) := hsm; nlinarith only [hl0, ht.1, hB16, this])
          have hint1 : ∫ t in Icc B (2 * B), foff t ≤ B * (2404 * deltaY x y * x ^ (3 / 100 : ℝ)) := by
            have h1 := setIntegral_mono_on hfoff_int.integrableOn continuous_const.integrableOn_Icc measurableSet_Icc
              fun t ht => (hfoff_delta t).trans (mul_le_mul_of_nonneg_left (hpt t ht) (by have := hgeom.2.2.2.2.2.2.2.2.1; positivity))
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
            linarith only [h1]
          have hint2 : ∫ t in Icc (-(2 * B)) (-B), foff t ≤ B * (2404 * deltaY x y * x ^ (3 / 100 : ℝ)) := by
            have h1 := setIntegral_mono_on hfoff_int.integrableOn continuous_const.integrableOn_Icc measurableSet_Icc
              fun t ht => (hfoff_delta t).trans (mul_le_mul_of_nonneg_left (hpt_neg t ht) (by have := hgeom.2.2.2.2.2.2.2.2.1; positivity))
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
            linarith only [h1]
          have hsq_id : Real.sqrt (l : ℝ) = (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) := by
            symm; rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hl0).ne', Real.mul_self_sqrt hl0.le]
          calc Real.sqrt (l : ℝ) * (∫ t in Icc B (2 * B), foff t) + Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 * B)) (-B), foff t)
              ≤ Real.sqrt (l : ℝ) * (2 * B * (2404 * deltaY x y * x ^ (3 / 100 : ℝ))) := by
                have := mul_le_mul_of_nonneg_left (add_le_add hint1 hint2) (Real.sqrt_nonneg (l : ℝ))
                linarith only [this]
            _ = 4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * ((l : ℝ) * B) * x ^ (3 / 100 : ℝ) := by
                conv_lhs => rw [hsq_id]
                ring
        · simp only [hsm, ite_false]
          have hlg : x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B := le_of_not_gt hsm
          have hbg := hg_large B (by linarith only [hB16]) hlg
          by_cases hmid : (2 : ℝ) ^ (k + 4) < x ^ 3
          · simp only [hmid, ite_true]
            have hpos : ∫ t in Icc B (2 * B), foff t ≤ (7212 / B) * ∫ t in Icc B (2 * B), g t := by
              rw [← MeasureTheory.integral_const_mul]
              refine setIntegral_mono_on hfoff_int.integrableOn (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
                (hfoff_inv t).trans (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by norm_num) hB0 (by rw [abs_of_pos (by linarith only [ht.1, hB0])]; linarith only [ht.1])) (hg_nn t))
            have hneg : ∫ t in Icc (-(2 * B)) (-B), foff t ≤ (7212 / B) * ∫ t in Icc B (2 * B), g t := by
              rw [← hg_neg_Icc B (2 * B) (by linarith only [hB0]), ← MeasureTheory.integral_const_mul]
              refine setIntegral_mono_on hfoff_int.integrableOn (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
                (hfoff_inv t).trans (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by norm_num) hB0 (by rw [abs_of_neg (by linarith only [ht.2, hB0])]; linarith only [ht.2])) (hg_nn t))
            have h1 := mul_le_mul_of_nonneg_left hbg (by positivity : 0 ≤ 7212 / B)
            have hsimp : (7212 / B) * (B * C_sharp * η ^ (-(1 / 4 : ℝ))) = 7212 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
              field_simp [hB0.ne']
            rw [hsimp] at h1
            have h2 := mul_le_mul_of_nonneg_left (add_le_add (hpos.trans h1) (hneg.trans h1)) (Real.sqrt_nonneg (l : ℝ))
            linarith only [h2]
          · simp only [hmid, ite_false]
            have hpos : ∫ t in Icc B (2 * B), foff t ≤ (2404 * 440 * x ^ 2 / B ^ 2) * ∫ t in Icc B (2 * B), g t := by
              rw [← MeasureTheory.integral_const_mul]
              refine setIntegral_mono_on hfoff_int.integrableOn (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
                (hfoff_tail t).trans (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hB0) (by nlinarith only [ht.1, hB0])) (hg_nn t))
            have hneg : ∫ t in Icc (-(2 * B)) (-B), foff t ≤ (2404 * 440 * x ^ 2 / B ^ 2) * ∫ t in Icc B (2 * B), g t := by
              rw [← hg_neg_Icc B (2 * B) (by linarith only [hB0]), ← MeasureTheory.integral_const_mul]
              refine setIntegral_mono_on hfoff_int.integrableOn (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc fun t ht =>
                (hfoff_tail t).trans (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hB0) (by nlinarith only [ht.2, hB0])) (hg_nn t))
            have h1 := mul_le_mul_of_nonneg_left hbg (by positivity : 0 ≤ 2404 * 440 * x ^ 2 / B ^ 2)
            have hsimp : (2404 * 440 * x ^ 2 / B ^ 2) * (B * C_sharp * η ^ (-(1 / 4 : ℝ))) =
                (2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * B⁻¹ := by
              field_simp [hB0.ne']
            rw [hsimp] at h1
            have h2 := mul_le_mul_of_nonneg_left (add_le_add (hpos.trans h1) (hneg.trans h1)) (Real.sqrt_nonneg (l : ℝ))
            linarith only [h2]
      have hsum_sm : ∑ k ∈ (Finset.range N).filter Psmall,
            4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * ((l : ℝ) * (2 : ℝ) ^ (k + 4)) * x ^ (3 / 100 : ℝ) ≤
          100000 * deltaY x y * x ^ (4 / 100 : ℝ) := by
        have hfeq : (Finset.range N).filter Psmall =
            (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < x ^ (1 / 100 : ℝ) / (l : ℝ)) := by
          ext k; simp only [Finset.mem_filter, Psmall, lt_div_iff₀ hl0, mul_comm]
        rw [hfeq]
        have hfac : ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < x ^ (1 / 100 : ℝ) / (l : ℝ)),
              4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * ((l : ℝ) * (2 : ℝ) ^ (k + 4)) * x ^ (3 / 100 : ℝ) =
            (4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * x ^ (3 / 100 : ℝ)) *
              ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < x ^ (1 / 100 : ℝ) / (l : ℝ)), (2 : ℝ) ^ (k + 4) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac]
        have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
        have h1 := mul_le_mul_of_nonneg_left (small_dyadic_pow_sum_le' (div_pos (Real.rpow_pos_of_pos hx_pos (1 / 100 : ℝ)) hl0) N)
          (by positivity : 0 ≤ 4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * x ^ (3 / 100 : ℝ))
        have hinv1 : (Real.sqrt (l : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hl1))
        have hsimp : 4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) * x ^ (3 / 100 : ℝ) *
            (2 * (x ^ (1 / 100 : ℝ) / (l : ℝ))) = 9616 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * x ^ (4 / 100 : ℝ) := by
          have hxp : x ^ (3 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x ^ (4 / 100 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          field_simp [hl0.ne']; rw [← hxp]; ring
        rw [hsimp] at h1
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv1 (by positivity : 0 ≤ 9616 * deltaY x y))
          (Real.rpow_nonneg hx_pos.le (4 / 100 : ℝ))
        nlinarith only [h1, h2, hdy, Real.rpow_nonneg hx_pos.le (4 / 100 : ℝ)]
      have hsum_mid : ∑ k ∈ (Finset.range N).filter Pmid,
            Real.sqrt (l : ℝ) * (14424 * C_sharp * η ^ (-(1 / 4 : ℝ))) ≤
          Real.sqrt (l : ℝ) * (6 * 14424 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.range N).filter Pmid ⊆ Finset.range (⌊6 * X⌋₊ + 1) := by
          intro k hk
          have hlt : (2 : ℝ) ^ (k + 4) < x ^ 3 := (Finset.mem_filter.mp hk).2.2
          have hlog := Real.log_lt_log (by positivity) hlt
          rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
          have hk_lt : (k : ℝ) < 6 * X := by nlinarith only [hlog, hlog2, hX0_pos]
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk_lt.le))
        have hcard : (((Finset.range N).filter Pmid).card : ℝ) ≤ 6 * (1 + X) := by
          have h1 : ((Finset.range N).filter Pmid).card ≤ ⌊6 * X⌋₊ + 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          have h2 : (⌊6 * X⌋₊ : ℝ) ≤ 6 * X := Nat.floor_le (by positivity)
          have h3 : (((Finset.range N).filter Pmid).card : ℝ) ≤ (⌊6 * X⌋₊ : ℝ) + 1 := by exact_mod_cast h1
          linarith only [h2, h3]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
      have hsum_tail : ∑ k ∈ (Finset.range N).filter Ptail,
            Real.sqrt (l : ℝ) * (2 * 2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * ((2 : ℝ) ^ (k + 4))⁻¹ ≤
          Real.sqrt (l : ℝ) * (4 * 2404 * 440 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by
        rw [← Finset.mul_sum]
        have hsub : ∑ k ∈ (Finset.range N).filter Ptail, ((2 : ℝ) ^ (k + 4))⁻¹ ≤ 2 / x ^ 3 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)).trans
            (tail_dyadic_inv_sum_le (pow_pos hx_pos 3) N)
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.2⟩
        have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2 * 2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))))
        have hsimp : Real.sqrt (l : ℝ) * (2 * 2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * (2 / x ^ 3) =
            Real.sqrt (l : ℝ) * (4 * 2404 * 440 * C_sharp) * x⁻¹ * η ^ (-(1 / 4 : ℝ)) := by
          field_simp [hx_pos.ne']; ring
        rw [hsimp] at h1
        have hxinv : x⁻¹ ≤ 1 + X := le_trans (inv_le_one_of_one_le₀ (by linarith only [hx4])) (by linarith only [hX0_pos])
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxinv (by positivity)) (Real.rpow_nonneg hη0.le _))
      have hsplit_N : ∑ k ∈ Finset.range N,
            (Real.sqrt (l : ℝ) * (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), foff t) +
             Real.sqrt (l : ℝ) * (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), foff t)) ≤
          (∑ k ∈ (Finset.range N).filter Psmall,
            4808 * deltaY x y * (Real.sqrt (l : ℝ))⁻¹ * ((l : ℝ) * (2 : ℝ) ^ (k + 4)) * x ^ (3 / 100 : ℝ)) +
          (∑ k ∈ (Finset.range N).filter Pmid,
            Real.sqrt (l : ℝ) * (14424 * C_sharp * η ^ (-(1 / 4 : ℝ)))) +
          (∑ k ∈ (Finset.range N).filter Ptail,
            Real.sqrt (l : ℝ) * (2 * 2404 * 440 * x ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * ((2 : ℝ) ^ (k + 4))⁻¹) := by
        refine (Finset.sum_le_sum fun k _ => hband k).trans_eq ?_
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) Psmall, add_assoc]
        congr 1
        · exact Finset.sum_congr rfl fun k hk => by simp only [(Finset.mem_filter.mp hk).2, ite_true]
        · rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range N).filter (fun k => ¬ Psmall k))
            (fun k => (2 : ℝ) ^ (k + 4) < x ^ 3)]
          congr 1
          · rw [Finset.filter_filter]
            exact Finset.sum_congr rfl fun k hk => by
              have h := (Finset.mem_filter.mp hk).2
              simp only [h.1, h.2, ite_false, ite_true]
          · rw [Finset.filter_filter]
            have hfeq : (Finset.range N).filter (fun k => ¬ Psmall k ∧ ¬ (2 : ℝ) ^ (k + 4) < x ^ 3) =
                (Finset.range N).filter Ptail := by ext k; simp [Ptail, not_lt]
            rw [hfeq]
            exact Finset.sum_congr rfl fun k hk => by
              have h := (Finset.mem_filter.mp hk).2
              simp only [h.1, not_lt.mpr h.2, ite_false]
      have hC_comb : (40 * 7212 + 6 * 14424 + 4 * 2404 * 440) * C_sharp ≤ C_off := by
        dsimp [C_off]; nlinarith only [hC_sharp]
      have hbig_comb : Real.sqrt (l : ℝ) * (40 * 7212 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) +
          Real.sqrt (l : ℝ) * (6 * 14424 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) +
          Real.sqrt (l : ℝ) * (4 * 2404 * 440 * C_sharp) * (1 + X) * η ^ (-(1 / 4 : ℝ)) ≤
          Real.sqrt (l : ℝ) * C_off * (1 + X) * η ^ (-(1 / 4 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC_comb (Real.sqrt_nonneg (l : ℝ)))
          (mul_nonneg (by positivity : 0 ≤ 1 + X) (Real.rpow_nonneg hη0.le (-(1 / 4 : ℝ))))
        linarith only [h1]
      linarith only [hcenter, hsplit_N, hsum_sm, hsum_mid, hsum_tail, hbig_comb]
  rw [MeasureTheory.integral_const_mul] at hcov
  exact hcov

/-! ### Section 4: Stationary shell integral (low-Ω, small-block, and adaptive grid cover) -/

private lemma continuous_Kpos (B v0 : ℝ) :
    Continuous (fun t : ℝ => min (1 / Real.sqrt B) (1 / (1 + max 0 (max (B * v0 - t) (t - B))))) := by
  have h1 : Continuous (fun t : ℝ => B * v0 - t) := continuous_const.sub continuous_id
  have h2 : Continuous (fun t : ℝ => t - B) := continuous_id.sub continuous_const
  have h3 : Continuous (fun t : ℝ => max (B * v0 - t) (t - B)) := h1.max h2
  have h3' : Continuous (fun t : ℝ => max (0 : ℝ) (max (B * v0 - t) (t - B))) := continuous_const.max h3
  have h4 : Continuous (fun t : ℝ => (1 : ℝ) + max (0 : ℝ) (max (B * v0 - t) (t - B))) := continuous_const.add h3'
  have h4_ne : ∀ t : ℝ, (1 : ℝ) + max (0 : ℝ) (max (B * v0 - t) (t - B)) ≠ 0 :=
    fun t => ne_of_gt (by linarith only [le_max_left (0 : ℝ) (max (B * v0 - t) (t - B))])
  have h5 : Continuous (fun t : ℝ => (1 : ℝ) / (1 + max 0 (max (B * v0 - t) (t - B)))) :=
    continuous_const.div h4 h4_ne
  exact continuous_const.min h5

private lemma adaptive_positive_shell_bound {B v0 b_min M : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hB100 : 100 ≤ B) (hv0_lo : 1 / 3 ≤ v0) (hv0_hi : v0 ≤ 1)
    (hb1 : 1 ≤ b_min) (hM : 0 ≤ M)
    (hgrid : ∀ p q : ℝ, B / 4 ≤ p → p ≤ q → q ≤ 2 * B → ∫ t in Icc p q, g t ≤ (q - p + b_min) * M)
    {M_side : ℕ} (hM_side : 2 * B ≤ (2 : ℝ) ^ M_side * max b_min (B * (1 - v0))) :
    let W0 := max b_min (B * (1 - v0))
    let Kpos (t : ℝ) : ℝ := min (1 / Real.sqrt B) (1 / (1 + max 0 (max (B * v0 - t) (t - B))))
    ∫ t in Icc (B / 4) (2 * B), Kpos t * g t ≤ (4 * W0 / Real.sqrt B + 4 * (M_side : ℝ)) * M := by
  intro W0 Kpos
  have hB0 : 0 < B := by linarith only [hB100]
  have hW0_ge_b : b_min ≤ W0 := le_max_left ..
  have hW0_ge_b0 : B * (1 - v0) ≤ W0 := le_max_right ..
  have hW0_ge1 : 1 ≤ W0 := hb1.trans hW0_ge_b
  have hW0_pos : 0 < W0 := by linarith only [hW0_ge1]
  have hK_cont : Continuous Kpos := continuous_Kpos B v0
  have hKg_cont : Continuous (fun t : ℝ => Kpos t * g t) := hK_cont.mul hg_cont
  have hK_nn : ∀ t : ℝ, 0 ≤ Kpos t := fun t =>
    le_min (by positivity) (div_nonneg zero_le_one (by linarith only [le_max_left (0 : ℝ) (max (B * v0 - t) (t - B))]))
  let p0 : ℝ := max (B / 4) (B * v0 - W0)
  let q0 : ℝ := min (2 * B) (B + W0)
  have hp0_lo : B / 4 ≤ p0 := le_max_left ..
  have hq0_hi : q0 ≤ 2 * B := min_le_left ..
  have hp0_le_q0 : p0 ≤ q0 := by
    dsimp [p0, q0]; refine max_le (le_min (by linarith only [hB0]) (by linarith only [hB0, hW0_pos]))
      (le_min (by nlinarith only [hv0_hi, hB0, hW0_pos]) (by nlinarith only [hv0_hi, hB0, hW0_pos]))
  have hcore : ∫ t in Icc p0 q0, Kpos t * g t ≤ (4 * W0 / Real.sqrt B) * M := by
    have h1 : ∫ t in Icc p0 q0, Kpos t * g t ≤ (1 / Real.sqrt B) * ∫ t in Icc p0 q0, g t := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hK_cont.mul hg_cont).integrableOn_Icc (continuous_const.mul hg_cont).integrableOn_Icc
        measurableSet_Icc fun t _ => mul_le_mul_of_nonneg_right (min_le_left ..) (hg_nn t)
    have hlen : q0 - p0 + b_min ≤ 4 * W0 := by
      have hp : B * v0 - W0 ≤ p0 := le_max_right ..
      have hq : q0 ≤ B + W0 := min_le_right ..
      nlinarith only [hp, hq, hW0_ge_b, hW0_ge_b0]
    have h2 := hgrid p0 q0 hp0_lo hp0_le_q0 hq0_hi
    calc ∫ t in Icc p0 q0, Kpos t * g t ≤ (1 / Real.sqrt B) * ((q0 - p0 + b_min) * M) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (1 / Real.sqrt B) * ((4 * W0) * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM) (by positivity)
      _ = (4 * W0 / Real.sqrt B) * M := by ring
  let rf (j : ℕ) : ℝ := min (2 * B) (B + (2 : ℝ) ^ j * W0)
  let lf (j : ℕ) : ℝ := max (B / 4) (B * v0 - (2 : ℝ) ^ j * W0)
  have hrf_mono : ∀ j : ℕ, rf j ≤ rf (j + 1) := fun j =>
    min_le_min le_rfl (by rw [pow_succ]; nlinarith only [hW0_pos, show (0 : ℝ) < (2 : ℝ) ^ j by positivity])
  have hlf_anti : ∀ j : ℕ, lf (j + 1) ≤ lf j := fun j =>
    max_le_max le_rfl (by rw [pow_succ]; nlinarith only [hW0_pos, show (0 : ℝ) < (2 : ℝ) ^ j by positivity])
  have hrf_lo : ∀ j : ℕ, B / 4 ≤ rf j := fun j =>
    le_min (by linarith only [hB0]) (by have hnn : 0 ≤ (2 : ℝ) ^ j * W0 := (by positivity); linarith only [hB0, hnn])
  have hlf_hi : ∀ j : ℕ, lf j ≤ 2 * B := fun j => max_le (by linarith only [hB0]) (by nlinarith only [hv0_hi, hB0, hW0_pos, show (0 : ℝ) < (2 : ℝ) ^ j by positivity])
  have hright_step : ∀ j : ℕ, ∫ t in Icc (rf j) (rf (j + 1)), Kpos t * g t ≤ 2 * M := fun j => by
    by_cases heq : rf j = rf (j + 1)
    · rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; positivity
    · have hlt : rf j < rf (j + 1) := lt_of_le_of_ne (hrf_mono j) heq
      have hrf_eq : rf j = B + (2 : ℝ) ^ j * W0 := by
        dsimp [rf]; rw [min_eq_right]; by_contra hgt; push_neg at hgt
        have h1 : rf j = 2 * B := min_eq_left hgt.le
        have h2 : rf (j + 1) ≤ 2 * B := min_le_left ..
        linarith only [hlt, h1, h2]
      have hK_le : ∀ t ∈ Icc (rf j) (rf (j + 1)), Kpos t ≤ 1 / ((2 : ℝ) ^ j * W0) := fun t ht => by
        refine (min_le_right ..).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
        have hd : t - B ≤ max 0 (max (B * v0 - t) (t - B)) := (le_max_right _ _).trans (le_max_right _ _)
        linarith only [ht.1, hrf_eq, hd]
      have h1 : ∫ t in Icc (rf j) (rf (j + 1)), Kpos t * g t ≤
          (1 / ((2 : ℝ) ^ j * W0)) * ∫ t in Icc (rf j) (rf (j + 1)), g t := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hK_cont.mul hg_cont).integrableOn_Icc (continuous_const.mul hg_cont).integrableOn_Icc
          measurableSet_Icc fun t ht => mul_le_mul_of_nonneg_right (hK_le t ht) (hg_nn t)
      have hlen : rf (j + 1) - rf j + b_min ≤ 2 * ((2 : ℝ) ^ j * W0) := by
        have hup : rf (j + 1) ≤ B + (2 : ℝ) ^ (j + 1) * W0 := min_le_right ..
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ] at hup
        nlinarith only [hup, hrf_eq, hW0_ge_b, hW0_pos, h2j]
      have h2 := hgrid (rf j) (rf (j + 1)) (hrf_lo j) (hrf_mono j) (min_le_left ..)
      calc ∫ t in Icc (rf j) (rf (j + 1)), Kpos t * g t
          ≤ (1 / ((2 : ℝ) ^ j * W0)) * ((rf (j + 1) - rf j + b_min) * M) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / ((2 : ℝ) ^ j * W0)) * ((2 * ((2 : ℝ) ^ j * W0)) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM) (by positivity)
        _ = 2 * M := by field_simp [(ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ j * W0))]
  have hleft_step : ∀ j : ℕ, ∫ t in Icc (lf (j + 1)) (lf j), Kpos t * g t ≤ 2 * M := fun j => by
    by_cases heq : lf (j + 1) = lf j
    · rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; positivity
    · have hlt : lf (j + 1) < lf j := lt_of_le_of_ne (hlf_anti j) heq
      have hlf_eq : lf j = B * v0 - (2 : ℝ) ^ j * W0 := by
        dsimp [lf]; rw [max_eq_right]; by_contra hlt'
        have h1 : lf j = B / 4 := max_eq_left (le_of_not_ge hlt')
        have h2 : B / 4 ≤ lf (j + 1) := le_max_left ..
        linarith only [hlt, h1, h2]
      have hK_le : ∀ t ∈ Icc (lf (j + 1)) (lf j), Kpos t ≤ 1 / ((2 : ℝ) ^ j * W0) := fun t ht => by
        refine (min_le_right ..).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
        have hd : B * v0 - t ≤ max 0 (max (B * v0 - t) (t - B)) := (le_max_left _ _).trans (le_max_right _ _)
        linarith only [ht.2, hlf_eq, hd]
      have h1 : ∫ t in Icc (lf (j + 1)) (lf j), Kpos t * g t ≤
          (1 / ((2 : ℝ) ^ j * W0)) * ∫ t in Icc (lf (j + 1)) (lf j), g t := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hK_cont.mul hg_cont).integrableOn_Icc (continuous_const.mul hg_cont).integrableOn_Icc
          measurableSet_Icc fun t ht => mul_le_mul_of_nonneg_right (hK_le t ht) (hg_nn t)
      have hlen : lf j - lf (j + 1) + b_min ≤ 2 * ((2 : ℝ) ^ j * W0) := by
        have hlo : B * v0 - (2 : ℝ) ^ (j + 1) * W0 ≤ lf (j + 1) := le_max_right ..
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ] at hlo
        nlinarith only [hlo, hlf_eq, hW0_ge_b, hW0_pos, h2j]
      have h2 := hgrid (lf (j + 1)) (lf j) (le_max_left ..) (hlf_anti j) (hlf_hi j)
      calc ∫ t in Icc (lf (j + 1)) (lf j), Kpos t * g t
          ≤ (1 / ((2 : ℝ) ^ j * W0)) * ((lf j - lf (j + 1) + b_min) * M) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / ((2 : ℝ) ^ j * W0)) * ((2 * ((2 : ℝ) ^ j * W0)) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM) (by positivity)
        _ = 2 * M := by field_simp [(ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ j * W0))]
  have htel_r : ∀ n : ℕ, ∫ t in Icc q0 (rf n), Kpos t * g t ≤ 2 * (n : ℝ) * M := by
    intro n; induction n with
    | zero =>
      have h0 : rf 0 = q0 := by simp [rf, q0]
      rw [h0, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; simp
    | succ k ih =>
      have hq_le : q0 ≤ rf k := by
        have h0 : rf 0 = q0 := by simp [rf, q0]
        rw [← h0]; clear ih h0; induction k with
        | zero => exact le_rfl
        | succ m ihm => exact ihm.trans (hrf_mono m)
      have hsplit : ∫ t in Icc q0 (rf (k + 1)), Kpos t * g t =
          (∫ t in Icc q0 (rf k), Kpos t * g t) + (∫ t in Icc (rf k) (rf (k + 1)), Kpos t * g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (hq_le.trans (hrf_mono k)),
          ← intervalIntegral.integral_of_le hq_le, ← intervalIntegral.integral_of_le (hrf_mono k)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hKg_cont.intervalIntegrable (μ := volume) _ _)
          (hKg_cont.intervalIntegrable (μ := volume) _ _)).symm
      rw [hsplit]; push_cast; linarith only [ih, hright_step k]
  have htel_l : ∀ n : ℕ, ∫ t in Icc (lf n) p0, Kpos t * g t ≤ 2 * (n : ℝ) * M := by
    intro n; induction n with
    | zero =>
      have h0 : lf 0 = p0 := by simp [lf, p0]
      rw [h0, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; simp
    | succ k ih =>
      have hp_ge : lf k ≤ p0 := by
        have h0 : lf 0 = p0 := by simp [lf, p0]
        rw [← h0]; clear ih h0; induction k with
        | zero => exact le_rfl
        | succ m ihm => exact (hlf_anti m).trans ihm
      have hsplit : ∫ t in Icc (lf (k + 1)) p0, Kpos t * g t =
          (∫ t in Icc (lf (k + 1)) (lf k), Kpos t * g t) + (∫ t in Icc (lf k) p0, Kpos t * g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le ((hlf_anti k).trans hp_ge),
          ← intervalIntegral.integral_of_le (hlf_anti k), ← intervalIntegral.integral_of_le hp_ge]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hKg_cont.intervalIntegrable (μ := volume) _ _)
          (hKg_cont.intervalIntegrable (μ := volume) _ _)).symm
      rw [hsplit]; push_cast; linarith only [ih, hleft_step k]
  have hrf_end : rf M_side = 2 * B := min_eq_left (by linarith only [hM_side, hB0])
  have hlf_end : lf M_side = B / 4 := max_eq_left (by nlinarith only [hM_side, hv0_hi, hB0])
  have hfull : ∫ t in Icc (B / 4) (2 * B), Kpos t * g t =
      (∫ t in Icc (lf M_side) p0, Kpos t * g t) + (∫ t in Icc p0 q0, Kpos t * g t) +
      (∫ t in Icc q0 (rf M_side), Kpos t * g t) := by
    rw [hlf_end, hrf_end]
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by linarith only [hB0] : B / 4 ≤ 2 * B),
      ← intervalIntegral.integral_of_le hp0_lo, ← intervalIntegral.integral_of_le hp0_le_q0,
      ← intervalIntegral.integral_of_le hq0_hi]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hKg_cont.intervalIntegrable (μ := volume) (B / 4) p0)
      (hKg_cont.intervalIntegrable (μ := volume) p0 q0)
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hKg_cont.intervalIntegrable (μ := volume) (B / 4) q0)
      (hKg_cont.intervalIntegrable (μ := volume) q0 (2 * B))
    linarith only [ha, hb]
  rw [hfull]
  linarith only [htel_l M_side, hcore, htel_r M_side]

private lemma low_omega_shell_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) :
    ∃ C_lo x0_lo : ℝ, 0 < C_lo ∧ Real.exp 2 ≤ x0_lo ∧
      ∀ (x y β η : ℝ), x0_lo ≤ x → Real.sqrt x ≤ y → y ≤ x → |β| ≤ 1 →
        100 / Real.log x ≤ η → η ≤ 1 / 4 →
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          let H := shortH x y
          let v0 := shortV0 x y
          let ω := 2 * Real.pi * β * z2 x y
          |ω| < 100 →
          let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
          Real.sqrt (l : ℝ) *
            ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
          2000000 * deltaY x y * x ^ (4 / 100 : ℝ) +
            Real.sqrt (l : ℝ) * C_lo * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_sharp, D0, hC_sharp, _, hBlock, hLowBlk⟩ := expsum_sharp_blocks hGRH flag
  obtain ⟨x0_sm, hx0_sm_e2, hSmall⟩ := SmallBlockPointwise.small_block_pointwise_any_eta hGRH flag
  let X0 : ℝ := max 400 (100 * D0)
  let x0_lo : ℝ := max x0_sm (Real.exp X0)
  let C_lo : ℝ := 2404 * 600 * C_sharp
  refine ⟨C_lo, x0_lo, by positivity, hx0_sm_e2.trans (le_max_left ..), ?_⟩
  intro x y β η hx hy_lo hy_hi hβ hη_lo hη_hi l _ hcard_pos H v0 ω hΩ100 g
  have hx_sm : x0_sm ≤ x := (le_max_left ..).trans hx
  have hx_e2 : Real.exp 2 ≤ x := (hx0_sm_e2.trans (le_max_left ..)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
  have hX_400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp X; rw [Real.exp_log hx_pos] at this; linarith only [this, hX_400]
  have hX_D0 : 100 * D0 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith only [hX_400]
  have hη_lo1 : 1 / X ≤ η := (div_le_div_of_nonneg_right (by norm_num) hX0_pos.le).trans hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hX0_pos) hη_lo1
  have hgeom := short_geom hx4 hy_lo hy_hi
  have hΩH := omega_div_H_le_pi_div_two hx4 hy_lo hy_hi hβ
  have hl1 : 1 ≤ l := by have := NeZero.ne l; omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp [g]; refine congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·) ?_
    have h1 : ∀ χ : DirichletCharacter ℂ l,
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
        ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ => by
      have := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t)
        (by linarith only [hη0])
        (Or.inr fun h => by have hre := congrArg Complex.re h; simp at hre; linarith only [hη_hi, hre])
      simpa [SingleModulusHybrid.lineS] using this
    simp_rw [h1]
    exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hKV_delta : ∀ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ ≤ 2404 * deltaY x y := fun t => by
    have h := KV_four_bounds (ω := ω) (σ := 1 / 2 + η) (t := t) hx4 hy_lo hy_hi (by linarith only [hη0]) (by linarith only [hη_hi]) hΩH
    have hline : SingleModulusHybrid.lineS η t = (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      simp [SingleModulusHybrid.lineS]
    rw [hline]
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  have hKV_cont : Continuous (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖) := by
    have hline : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by unfold SingleModulusHybrid.lineS; fun_prop
    have hv0_le1 : v0 ≤ 1 := by linarith only [hgeom.2.2.2.2.1, div_pos one_pos (by linarith only [hgeom.2.2.1] : (0 : ℝ) < H)]
    exact ((KV_differentiableOn (by linarith only [hgeom.2.2.1]) (by linarith only [hgeom.2.2.2.1]) hv0_le1).continuousOn.comp_continuous
      hline (fun t => by simp [SingleModulusHybrid.lineS]; linarith only [hη0])).norm
  have hsub_256 : statShell ω ⊆ Icc (-256 : ℝ) 256 := by
    intro t ht; unfold statShell at ht; split_ifs at ht
    · exact ⟨by linarith only [ht.1, abs_nonneg ω], by linarith only [ht.2, hΩ100]⟩
    · exact ⟨by linarith only [ht.1, hΩ100], by linarith only [ht.2, abs_nonneg ω]⟩
  have hmono_256 : ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
      (2404 * deltaY x y) * ∫ t in Icc (-256 : ℝ) 256, g t := by
    have h1 : ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
        ∫ t in Icc (-256 : ℝ) 256, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t :=
      setIntegral_mono_set (hKV_cont.mul hg_cont).integrableOn_Icc
        (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (hg_nn t)) (Eventually.of_forall hsub_256)
    refine h1.trans ?_
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on (hKV_cont.mul hg_cont).integrableOn_Icc
      (continuous_const.mul hg_cont).integrableOn_Icc measurableSet_Icc
      fun t _ => mul_le_mul_of_nonneg_right (hKV_delta t) (hg_nn t)
  have hdyad_piece : ∀ B : ℝ, 10 ≤ B → B ≤ 128 →
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * ∫ t in Icc B (2 * B), g t) ≤
        4808 * deltaY x y * x ^ (4 / 100 : ℝ) + Real.sqrt (l : ℝ) * (2404 * 2 * B * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by
    intro B hB10 hB128
    have hB0 : 0 < B := by linarith only [hB10]
    have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
    by_cases hsm : (l : ℝ) * B < x ^ (1 / 100 : ℝ)
    · have hpt : ∀ t ∈ Icc B (2 * B), g t ≤ x ^ (3 / 100 : ℝ) := fun t ht => by
        dsimp [g]
        have hlt : (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) := by
          rw [abs_of_pos (by linarith only [ht.1, hB0])]; nlinarith only [hl0, ht.2, hB10, hsm]
        have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
            ∑ _χ ∈ ApAllModuli.primSet l, x ^ (3 / 100 : ℝ) :=
          Finset.sum_le_sum fun χ hχ => hSmall x η hx_sm hη_lo1 hη_hi l χ t hχ hlt
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard_ne])
      have hintB : ∫ t in Icc B (2 * B), g t ≤ B * x ^ (3 / 100 : ℝ) := by
        have h1 := setIntegral_mono_on (μ := volume) hg_cont.integrableOn_Icc (continuous_const (y := x ^ (3 / 100 : ℝ))).integrableOn_Icc measurableSet_Icc hpt
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
        linarith only [h1]
      have hsq_id : Real.sqrt (l : ℝ) = (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) := by
        symm; rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hl0).ne', Real.mul_self_sqrt hl0.le]
      have hinv1 : (Real.sqrt (l : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hl1))
      have hprod : Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * (B * x ^ (3 / 100 : ℝ))) ≤
          4808 * deltaY x y * x ^ (4 / 100 : ℝ) := by
        have h1 : Real.sqrt (l : ℝ) * B ≤ x ^ (1 / 100 : ℝ) := by
          rw [hsq_id, mul_assoc]
          exact (mul_le_of_le_one_left (by positivity) hinv1).trans hsm.le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (3 / 100 : ℝ))
        rw [← Real.rpow_add hx_pos] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4808 * deltaY x y)
        refine (le_of_eq (by ring)).trans (h3.trans_eq ?_); norm_num
      have hbig_nn : 0 ≤ Real.sqrt (l : ℝ) * (2404 * 2 * B * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by positivity
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hintB (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2404 * deltaY x y)), hprod, hbig_nn]
    · have hlg : x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B := le_of_not_gt hsm
      have hlog_lB : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * B) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlg
        rwa [Real.log_rpow hx_pos] at h1
      have hη_lB : 1 / Real.log ((l : ℝ) * B) ≤ η :=
        ((div_le_div_iff₀ (by linarith only [hlog_lB, hX0_pos]) hX0_pos).mpr (by linarith only [hlog_lB])).trans hη_lo
      have hbg := hBlock l B η hcard_pos hB10 (by linarith only [hX_D0, hlog_lB]) hη_lB hη_hi
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbg (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2404 * deltaY x y))
      have hdy1 : deltaY x y ≤ 1 := hgeom.2.2.2.2.2.2.2.2.2
      have hbig : Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * (B * C_sharp * η ^ (-(1 / 4 : ℝ)))) ≤
          Real.sqrt (l : ℝ) * (2404 * 2 * B * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy1 (by positivity : 0 ≤ Real.sqrt (l : ℝ) * 2404))
          (by positivity : 0 ≤ 2 * (B * C_sharp * η ^ (-(1 / 4 : ℝ))))
        linarith only [ha, show Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * (B * C_sharp * η ^ (-(1 / 4 : ℝ)))) =
          Real.sqrt (l : ℝ) * 2404 * deltaY x y * (2 * (B * C_sharp * η ^ (-(1 / 4 : ℝ)))) by ring,
          show Real.sqrt (l : ℝ) * 2404 * 1 * (2 * (B * C_sharp * η ^ (-(1 / 4 : ℝ)))) =
          Real.sqrt (l : ℝ) * (2404 * 2 * B * C_sharp) * η ^ (-(1 / 4 : ℝ)) by ring]
      have hsm_nn : 0 ≤ 4808 * deltaY x y * x ^ (4 / 100 : ℝ) := by positivity
      linarith only [hmul, hbig, hsm_nn]
  have hg_neg_Icc : ∀ a b : ℝ, a ≤ b → ∫ t in Icc (-b) (-a), g t = ∫ t in Icc a b, g t := fun a b hab => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hab] : -b ≤ -a), ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := a) (b := b)
    rw [intervalIntegral.integral_congr fun t _ => hg_even t] at hcomp; exact hcomp.symm
  have hcenter16 : Real.sqrt (l : ℝ) * (2404 * deltaY x y) * ∫ t in Icc (-16 : ℝ) 16, g t ≤
      100000 * deltaY x y * x ^ (4 / 100 : ℝ) + Real.sqrt (l : ℝ) * (2404 * 40 * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by
    have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
    by_cases hsm : (l : ℝ) * 10 < x ^ (1 / 100 : ℝ)
    · have hpt : ∀ t ∈ Icc (-16 : ℝ) 16, g t ≤ x ^ (3 / 100 : ℝ) := fun t ht => by
        dsimp [g]
        have hlt : (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) := by
          have := abs_le.mpr ht; nlinarith only [hl0, this, hsm]
        have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
            ∑ _χ ∈ ApAllModuli.primSet l, x ^ (3 / 100 : ℝ) :=
          Finset.sum_le_sum fun χ hχ => hSmall x η hx_sm hη_lo1 hη_hi l χ t hχ hlt
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard_ne])
      have hint16 : ∫ t in Icc (-16 : ℝ) 16, g t ≤ 32 * x ^ (3 / 100 : ℝ) := by
        have h1 := setIntegral_mono_on (μ := volume) hg_cont.integrableOn_Icc (continuous_const (y := x ^ (3 / 100 : ℝ))).integrableOn_Icc measurableSet_Icc hpt
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
        linarith only [h1]
      have hsql : Real.sqrt (l : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
        have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        have h1 : Real.sqrt (l : ℝ) ≤ (l : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hl0], by nlinarith only [hl1r]⟩
        linarith only [h1, hsm, hl0]
      have h1 : Real.sqrt (l : ℝ) * x ^ (3 / 100 : ℝ) ≤ x ^ (4 / 100 : ℝ) := by
        refine (mul_le_mul_of_nonneg_right hsql (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
        rw [← Real.rpow_add hx_pos]; norm_num
      have hprod := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * 2404 * deltaY x y)
      have hmul := mul_le_mul_of_nonneg_left hint16 (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2404 * deltaY x y))
      have hbig_nn : 0 ≤ Real.sqrt (l : ℝ) * (2404 * 40 * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by positivity
      nlinarith only [hmul, hprod, hbig_nn, hdy, Real.rpow_nonneg hx_pos.le (4 / 100 : ℝ)]
    · have hlg : x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * 10 := le_of_not_gt hsm
      have hl3 : 3 ≤ l := by
        by_contra hlt3
        by_cases hl2 : l = 2
        · subst hl2
          have hcard0 : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
            rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]; unfold ApAllModuli.primCount
            rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
            simp only [Nat.div_one, Nat.div_self (by norm_num : 0 < 2), Nat.totient_one, Nat.totient_two,
              ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num
          have : (0 : ℝ) < ((ApAllModuli.primSet 2).card : ℝ) := by exact_mod_cast hcard_pos
          linarith
        · have hl1' : l = 1 := by omega
          subst hl1'
          have h10_lt : (10 : ℝ) < x ^ (1 / 100 : ℝ) := by
            rw [Real.rpow_def_of_pos hx_pos]
            have h4 : (4 : ℝ) ≤ X * (1 / 100 : ℝ) := by linarith only [hX_400]
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have he4 : (10 : ℝ) < Real.exp 4 := by
              have heq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
              have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
              nlinarith only [h2, heq]
            exact he4.trans_le (Real.exp_le_exp.mpr h4)
          simp at hlg; linarith only [h10_lt, hlg]
      have hsplit : ∫ t in Icc (-16 : ℝ) 16, g t =
          (∫ t in Icc (-16 : ℝ) (-10), g t) + (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 16, g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
          ← intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ -10),
          ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
          ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 16)]
        have ha := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-16) (-10))
          (hg_cont.intervalIntegrable (μ := volume) (-10) 10)
        have hb := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-16) 10)
          (hg_cont.intervalIntegrable (μ := volume) 10 16)
        linarith only [ha, hb]
      have hlog10 : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * 10) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlg; rwa [Real.log_rpow hx_pos] at h1
      have hη10 : 1 / Real.log ((l : ℝ) * 10) ≤ η :=
        ((div_le_div_iff₀ (by linarith only [hlog10, hX0_pos]) hX0_pos).mpr (by linarith only [hlog10])).trans hη_lo
      have hlog20 : (1 / 100 : ℝ) * X ≤ Real.log ((l : ℝ) * 20) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (hlg.trans (show (l : ℝ) * 10 ≤ (l : ℝ) * 20 by linarith only [hl0]))
        rwa [Real.log_rpow hx_pos] at h1
      have hη20 : 1 / Real.log ((l : ℝ) * 20) ≤ η :=
        ((div_le_div_iff₀ (by linarith only [hlog20, hX0_pos]) hX0_pos).mpr (by linarith only [hlog20])).trans hη_lo
      have h1016 : ∫ t in Icc (10 : ℝ) 16, g t ≤ 10 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        have hsub : ∫ t in Icc (10 : ℝ) 16, g t ≤ ∫ t in Icc (10 : ℝ) 20, g t :=
          setIntegral_mono_set hg_cont.integrableOn_Icc (Eventually.of_forall hg_nn)
            (Eventually.of_forall fun t ht => ⟨ht.1, by linarith only [ht.2]⟩)
        exact hsub.trans (by simpa [g, show (2 : ℝ) * 10 = 20 by norm_num] using hBlock l 10 η hcard_pos le_rfl (by linarith only [hX_D0, hlog10]) hη10 hη_hi)
      have hlow10 := hLowBlk l η hl3 hcard_pos (by linarith only [hX_D0, hlog20]) hη20 hη_hi
      have hg16 : ∫ t in Icc (-16 : ℝ) 16, g t ≤ 40 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        rw [hsplit, hg_neg_Icc 10 16 (by norm_num)]; linarith only [h1016, hlow10]
      have hmul := mul_le_mul_of_nonneg_left hg16 (by positivity : 0 ≤ Real.sqrt (l : ℝ) * (2404 * deltaY x y))
      have hdy1 : deltaY x y ≤ 1 := hgeom.2.2.2.2.2.2.2.2.2
      have hbig : Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (40 * C_sharp * η ^ (-(1 / 4 : ℝ))) ≤
          Real.sqrt (l : ℝ) * (2404 * 40 * C_sharp) * η ^ (-(1 / 4 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy1 (by positivity : 0 ≤ Real.sqrt (l : ℝ) * 2404))
          (by positivity : 0 ≤ 40 * C_sharp * η ^ (-(1 / 4 : ℝ)))
        linarith only [ha, show Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (40 * C_sharp * η ^ (-(1 / 4 : ℝ))) =
          Real.sqrt (l : ℝ) * 2404 * deltaY x y * (40 * C_sharp * η ^ (-(1 / 4 : ℝ))) by ring,
          show Real.sqrt (l : ℝ) * 2404 * 1 * (40 * C_sharp * η ^ (-(1 / 4 : ℝ))) =
          Real.sqrt (l : ℝ) * (2404 * 40 * C_sharp) * η ^ (-(1 / 4 : ℝ)) by ring]
      have hsm_nn : 0 ≤ 100000 * deltaY x y * x ^ (4 / 100 : ℝ) := by positivity
      linarith only [hmul, hbig, hsm_nn]
  have hsplit256 : ∫ t in Icc (-256 : ℝ) 256, g t =
      (∫ t in Icc (-16 : ℝ) 16, g t) +
      2 * (∫ t in Icc (16 : ℝ) 32, g t) + 2 * (∫ t in Icc (32 : ℝ) 64, g t) +
      2 * (∫ t in Icc (64 : ℝ) 128, g t) + 2 * (∫ t in Icc (128 : ℝ) 256, g t) := by
    have hstep : ∀ a : ℝ, 0 ≤ a →
        ∫ t in Icc (-(2 * a)) (2 * a), g t = (∫ t in Icc (-a) a, g t) + 2 * ∫ t in Icc a (2 * a), g t := fun a ha => by
      have h1 : ∫ t in Icc (-(2 * a)) (2 * a), g t =
          (∫ t in Icc (-(2 * a)) (-a), g t) + (∫ t in Icc (-a) a, g t) + (∫ t in Icc a (2 * a), g t) := by
        simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by linarith only [ha] : -(2 * a) ≤ 2 * a),
          ← intervalIntegral.integral_of_le (by linarith only [ha] : -(2 * a) ≤ -a),
          ← intervalIntegral.integral_of_le (by linarith only [ha] : -a ≤ a),
          ← intervalIntegral.integral_of_le (by linarith only [ha] : a ≤ 2 * a)]
        have ha1 := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-(2 * a)) (-a))
          (hg_cont.intervalIntegrable (μ := volume) (-a) a)
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (μ := volume) (-(2 * a)) a)
          (hg_cont.intervalIntegrable (μ := volume) a (2 * a))
        linarith only [ha1, ha2]
      rw [h1, hg_neg_Icc a (2 * a) (by linarith only [ha])]; ring
    have s1 := hstep 128 (by norm_num); norm_num at s1
    have s2 := hstep 64 (by norm_num); norm_num at s2
    have s3 := hstep 32 (by norm_num); norm_num at s3
    have s4 := hstep 16 (by norm_num); norm_num at s4
    linarith only [s1, s2, s3, s4]
  have hp1 := hdyad_piece 16 (by norm_num) (by norm_num); norm_num at hp1
  have hp2 := hdyad_piece 32 (by norm_num) (by norm_num); norm_num at hp2
  have hp3 := hdyad_piece 64 (by norm_num) (by norm_num); norm_num at hp3
  have hp4 := hdyad_piece 128 (by norm_num) (by norm_num); norm_num at hp4
  have htot := mul_le_mul_of_nonneg_left hmono_256 (Real.sqrt_nonneg (l : ℝ))
  rw [hsplit256] at htot
  have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
  have hC_ge : Real.sqrt (l : ℝ) * (2404 * 40 * C_sharp) * η ^ (-(1 / 4 : ℝ)) +
      Real.sqrt (l : ℝ) * (76928 * C_sharp) * η ^ (-(1 / 4 : ℝ)) +
      Real.sqrt (l : ℝ) * (153856 * C_sharp) * η ^ (-(1 / 4 : ℝ)) +
      Real.sqrt (l : ℝ) * (307712 * C_sharp) * η ^ (-(1 / 4 : ℝ)) +
      Real.sqrt (l : ℝ) * (615424 * C_sharp) * η ^ (-(1 / 4 : ℝ)) ≤
      Real.sqrt (l : ℝ) * C_lo * η ^ (-(1 / 4 : ℝ)) := by
    dsimp [C_lo]
    have hnn : 0 ≤ Real.sqrt (l : ℝ) * C_sharp * η ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hnn]
  have hsm_ge : 100000 * deltaY x y * x ^ (4 / 100 : ℝ) +
      4 * (4808 * deltaY x y * x ^ (4 / 100 : ℝ)) ≤ 2000000 * deltaY x y * x ^ (4 / 100 : ℝ) := by
    have hnn : 0 ≤ deltaY x y * x ^ (4 / 100 : ℝ) := by positivity
    nlinarith only [hnn]
  linarith only [htot, hcenter16, hp1, hp2, hp3, hp4, hC_ge, hsm_ge,
    show Real.sqrt (l : ℝ) * (2404 * deltaY x y * ((∫ t in Icc (-16 : ℝ) 16, g t) +
        2 * (∫ t in Icc (16 : ℝ) 32, g t) + 2 * (∫ t in Icc (32 : ℝ) 64, g t) +
        2 * (∫ t in Icc (64 : ℝ) 128, g t) + 2 * (∫ t in Icc (128 : ℝ) 256, g t))) =
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (∫ t in Icc (-16 : ℝ) 16, g t) +
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * ∫ t in Icc (16 : ℝ) 32, g t) +
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * ∫ t in Icc (32 : ℝ) 64, g t) +
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * ∫ t in Icc (64 : ℝ) 128, g t) +
      Real.sqrt (l : ℝ) * (2404 * deltaY x y) * (2 * ∫ t in Icc (128 : ℝ) 256, g t) by ring]

private lemma stationary_shell_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {τ : ℝ} (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1) :
    ∃ K_τ C_st x0_st : ℝ, 100 ≤ K_τ ∧ 0 < C_st ∧ Real.exp 2 ≤ x0_st ∧
      ∀ (x y β : ℝ), x0_st ≤ x → Real.sqrt x ≤ y → y ≤ x → |β| ≤ 1 →
        let X : ℝ := Real.log x
        let η : ℝ := K_τ * X ^ (-τ) / Real.log X
        let H := shortH x y
        let v0 := shortV0 x y
        let ω := 2 * Real.pi * β * z2 x y
        100 / X ≤ η ∧ η ≤ 1 / 4 ∧
        ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
          let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
          Real.sqrt (l : ℝ) *
            ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
          2000000 * deltaY x y * x ^ (4 / 100 : ℝ) +
            C_st * η ^ (-(1 / 4 : ℝ)) *
              (Real.sqrt (l : ℝ) * (1 + X) +
                if 100 ≤ |ω| then
                  Real.sqrt ((l : ℝ) * |ω|) * deltaY x y + ((l : ℝ) * |ω|) ^ (τ - 1 / 2)
                else 0) := by
  obtain ⟨K_τ, C_sup, x0_w, hK_τ, hC_sup, hx0_w, hWin⟩ := short_window_avg_bound hGRH flag hτ_lo hτ_hi
  obtain ⟨C_lo, x0_lo, hC_lo, hx0_lo, hLo⟩ := low_omega_shell_bound hGRH flag
  obtain ⟨x0_sm, hx0_sm, hSmall⟩ := SmallBlockPointwise.small_block_pointwise_any_eta hGRH flag
  have h1mτ_pos : 0 < 1 - τ := by linarith only [hτ_hi]
  let X0_b : ℝ := max 400 ((100 / (1 - τ)) * Real.log 1000)
  let x0_st : ℝ := max (max x0_w x0_lo) (max x0_sm (Real.exp X0_b))
  let C_st : ℝ := max C_lo (2404 * 100 * C_sup)
  refine ⟨K_τ, C_st, x0_st, hK_τ, by positivity, hx0_w.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro x y β hx hy_lo hy_hi hβ X η H v0 ω
  have hx_w : x0_w ≤ x := ((le_max_left ..).trans (le_max_left ..)).trans hx
  have hx_lo : x0_lo ≤ x := ((le_max_right ..).trans (le_max_left ..)).trans hx
  have hx_sm : x0_sm ≤ x := ((le_max_left ..).trans (le_max_right ..)).trans hx
  have hx_e2 : Real.exp 2 ≤ x := hx0_w.trans hx_w
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_ge : X0_b ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0_b) ((le_max_right ..).trans ((le_max_right ..).trans hx))
    rwa [Real.log_exp] at this
  have hX_400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp X; rw [Real.exp_log hx_pos] at this; linarith only [this, hX_400]
  have hX0_pos : 0 < X := by linarith only [hX_400]
  obtain ⟨hη_lo, hη_hi, hSup⟩ := hWin x hx_w
  have hη_lo1 : 1 / X ≤ η := (div_le_div_of_nonneg_right (by norm_num) hX0_pos.le).trans hη_lo
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hX0_pos) hη_lo1
  refine ⟨hη_lo, hη_hi, ?_⟩
  intro l _ hcard_pos g
  have hgeom := short_geom hx4 hy_lo hy_hi
  have hΩH := omega_div_H_le_pi_div_two hx4 hy_lo hy_hi hβ
  have hl1 : 1 ≤ l := by have := NeZero.ne l; omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  by_cases hΩ100 : |ω| < 100
  · simp only [not_le.mpr hΩ100, ite_false, add_zero]
    have h1 := hLo x y β η hx_lo hy_lo hy_hi hβ hη_lo hη_hi l hcard_pos hΩ100
    have h2 : Real.sqrt (l : ℝ) * C_lo * η ^ (-(1 / 4 : ℝ)) ≤
        C_st * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * (1 + X)) := by
      have hC : C_lo ≤ C_st := le_max_left ..
      have h1X : 1 ≤ 1 + X := by linarith only [hX0_pos]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (Real.sqrt_nonneg (l : ℝ)))
        (Real.rpow_nonneg hη0.le (-(1 / 4 : ℝ)))
      have hb := le_mul_of_one_le_right (by positivity : 0 ≤ Real.sqrt (l : ℝ) * C_st * η ^ (-(1 / 4 : ℝ))) h1X
      exact (ha.trans hb).trans_eq (by ring)
    linarith only [h1, h2]
  · have hB100 : 100 ≤ |ω| := le_of_not_gt hΩ100
    simp only [hB100, ite_true]
    set B : ℝ := |ω|
    have hB0 : 0 < B := by linarith only [hB100]
    have hKV_cont : Continuous (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖) := by
      have hline : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by unfold SingleModulusHybrid.lineS; fun_prop
      have hv0_le1 : v0 ≤ 1 := by linarith only [hgeom.2.2.2.2.1, div_pos one_pos (by linarith only [hgeom.2.2.1] : (0 : ℝ) < H)]
      exact ((KV_differentiableOn (by linarith only [hgeom.2.2.1]) (by linarith only [hgeom.2.2.2.1]) hv0_le1).continuousOn.comp_continuous
        hline (fun t => by simp [SingleModulusHybrid.lineS]; linarith only [hη0])).norm
    have hg_cont : Continuous g :=
      continuous_const.mul (continuous_finsetSum _ fun χ _ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    by_cases hsm : (l : ℝ) * B < x ^ (1 / 100 : ℝ)
    · have hpt : ∀ t ∈ statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
          2404 * deltaY x y * x ^ (3 / 100 : ℝ) := fun t ht => by
        have habs_le : |t| ≤ 2 * B := by
          unfold statShell at ht; split_ifs at ht
          · rw [abs_of_pos (by linarith only [ht.1, hB0])]; exact ht.2
          · rw [abs_of_neg (by linarith only [ht.2, hB0])]; linarith only [ht.1]
        have hlt : (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) := by nlinarith only [hl0, habs_le, hB100, hsm]
        have hgt : g t ≤ x ^ (3 / 100 : ℝ) := by
          dsimp [g]
          have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
              ∑ _χ ∈ ApAllModuli.primSet l, x ^ (3 / 100 : ℝ) :=
            Finset.sum_le_sum fun χ hχ => hSmall x η hx_sm hη_lo1 hη_hi l χ t hχ hlt
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          have hcard_ne : ((ApAllModuli.primSet l).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
          exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard_ne])
        have hK : ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ ≤ 2404 * deltaY x y := by
          have h := KV_four_bounds (ω := ω) (σ := 1 / 2 + η) (t := t) hx4 hy_lo hy_hi (by linarith only [hη0]) (by linarith only [hη_hi]) hΩH
          have hline : SingleModulusHybrid.lineS η t = (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            simp [SingleModulusHybrid.lineS]
          rw [hline]
          exact h.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
        exact mul_le_mul hK hgt (hg_nn t) (by have := hgeom.2.2.2.2.2.2.2.2.1; positivity)
      have hint_le : ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
          2 * B * (2404 * deltaY x y * x ^ (3 / 100 : ℝ)) := by
        unfold statShell at hpt ⊢; split_ifs at hpt ⊢
        · have h1 := setIntegral_mono_on (μ := volume) (hKV_cont.mul hg_cont).integrableOn_Icc
            (continuous_const (y := 2404 * deltaY x y * x ^ (3 / 100 : ℝ))).integrableOn_Icc measurableSet_Icc hpt
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
          have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
          have hnn : 0 ≤ 2404 * deltaY x y * x ^ (3 / 100 : ℝ) := by positivity
          have hB_def : |ω| = B := rfl; rw [hB_def] at h1 ⊢
          dsimp only [Pi.mul_apply] at h1
          nlinarith only [h1, hB0, hnn]
        · have h1 := setIntegral_mono_on (μ := volume) (hKV_cont.mul hg_cont).integrableOn_Icc
            (continuous_const (y := 2404 * deltaY x y * x ^ (3 / 100 : ℝ))).integrableOn_Icc measurableSet_Icc hpt
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB0])] at h1
          have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
          have hnn : 0 ≤ 2404 * deltaY x y * x ^ (3 / 100 : ℝ) := by positivity
          have hB_def : |ω| = B := rfl; rw [hB_def] at h1 ⊢
          dsimp only [Pi.mul_apply] at h1
          nlinarith only [h1, hB0, hnn]
      have hsq_id : Real.sqrt (l : ℝ) = (Real.sqrt (l : ℝ))⁻¹ * (l : ℝ) := by
        symm; rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hl0).ne', Real.mul_self_sqrt hl0.le]
      have hinv1 : (Real.sqrt (l : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hl1))
      have h1 : Real.sqrt (l : ℝ) * B ≤ x ^ (1 / 100 : ℝ) := by
        rw [hsq_id, mul_assoc]; exact (mul_le_of_le_one_left (by positivity) hinv1).trans hsm.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (3 / 100 : ℝ))
      rw [← Real.rpow_add hx_pos] at h2
      have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4808 * deltaY x y)
      have hmul := mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg (l : ℝ))
      have hbig_nn : 0 ≤ C_st * η ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (l : ℝ) * (1 + X) + (Real.sqrt ((l : ℝ) * B) * deltaY x y + ((l : ℝ) * B) ^ (τ - 1 / 2))) := by
        have : 0 ≤ ((l : ℝ) * B) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
        positivity
      have hnum : (1 / 100 : ℝ) + 3 / 100 = 4 / 100 := by norm_num
      rw [hnum] at h3
      nlinarith only [hmul, h3, hbig_nn, hdy, Real.rpow_nonneg hx_pos.le (4 / 100 : ℝ)]
    · have hlB : x ^ (1 / 100 : ℝ) ≤ (l : ℝ) * B := le_of_not_gt hsm
      set U : ℝ := (10 * (l : ℝ) * B) ^ τ / (l : ℝ)
      set b_min : ℝ := max 1 U
      have hb1 : 1 ≤ b_min := le_max_left ..
      have hb_le : b_min ≤ B / 10 := by
        refine max_le (by linarith only [hB100]) ?_
        dsimp [U]
        rw [div_le_iff₀ hl0]
        have h1 : (10 * (l : ℝ) * B) ^ τ ≤ 10 * ((l : ℝ) * B) ^ τ := by
          rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
          exact mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hτ_hi.le)
            (Real.rpow_nonneg (by positivity) _)
        have h2 : 100 ≤ ((l : ℝ) * B) ^ (1 - τ) := by
          have ha : (1000 : ℝ) ≤ (x ^ (1 / 100 : ℝ)) ^ (1 - τ) := by
            rw [← Real.rpow_mul hx_pos.le, Real.rpow_def_of_pos hx_pos]
            have hXb : (100 / (1 - τ)) * Real.log 1000 ≤ X := (le_max_right ..).trans hX_ge
            have hlog_le : Real.log 1000 ≤ X * ((1 / 100 : ℝ) * (1 - τ)) := by
              have := mul_le_mul_of_nonneg_right hXb (by positivity : 0 ≤ (1 - τ) / 100)
              have heq : (100 / (1 - τ)) * Real.log 1000 * ((1 - τ) / 100) = Real.log 1000 := by
                field_simp [h1mτ_pos.ne']
              linarith only [this, heq]
            rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1000)]
            exact Real.exp_le_exp.mpr hlog_le
          have hb := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hlB h1mτ_pos.le
          linarith only [ha, hb]
        have h3 : 10 * ((l : ℝ) * B) ^ τ ≤ ((l : ℝ) * B) / 10 := by
          have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity : 0 ≤ (l : ℝ) * B) τ)
          rw [← Real.rpow_add (by positivity : 0 < (l : ℝ) * B), sub_add_cancel, Real.rpow_one] at hm
          linarith only [hm]
        linarith only [h1, h3]
      have hlb_ge : (10 * (l : ℝ) * B) ^ τ ≤ (l : ℝ) * b_min := by
        have h1 : U ≤ b_min := le_max_right ..
        have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
        rwa [mul_div_cancel₀ _ hl0.ne'] at h2
      have hgrid : ∀ p q : ℝ, B / 4 ≤ p → p ≤ q → q ≤ 2 * B →
          ∫ t in Icc p q, g t ≤ (q - p + b_min) * (C_sup * η ^ (-(1 / 4 : ℝ))) := fun p q hp hpq hq =>
        grid_interval_bound hg_cont hg_nn (by linarith only [hb1]) (by positivity)
          (fun T hT_lo hT_hi => (hSup l hcard_pos B T b_min hB100 hlB (by linarith only [hT_lo, hB0])
            (by linarith only [hT_hi, hB0]) hb1 hb_le hlb_ge).trans_eq (by ring))
          hp hpq hq
      have hB_le_20x : B ≤ 20 * x := by
        have hz2_le : z2 x y ≤ 3 * x := by
          unfold z2; have := Nat.floor_le (by linarith only [hx4, hy_lo, Real.sqrt_nonneg x] : 0 ≤ x + y); linarith only [this, hx4, hy_hi]
        dsimp [B, ω]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_pos (by linarith only [hgeom.1, hgeom.2.1] : 0 < z2 x y)]
        have h2pi : 2 * Real.pi ≤ 20 / 3 := by linarith only [Real.pi_lt_d2]
        have h1 : 2 * Real.pi * |β| ≤ 20 / 3 := by nlinarith only [h2pi, hβ, abs_nonneg β]
        nlinarith only [h1, hz2_le, hgeom.1, hgeom.2.1]
      set M_side : ℕ := ⌊Real.log (4 * B) / Real.log 2⌋₊ + 1
      have hM_side_cov : 2 * B ≤ (2 : ℝ) ^ M_side * max b_min (B * (1 - v0)) := by
        have h2M : 4 * B < (2 : ℝ) ^ M_side := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlt := Nat.lt_floor_add_one (Real.log (4 * B) / Real.log 2)
          have h1 : Real.log (4 * B) < (M_side : ℝ) * Real.log 2 := by
            have := (div_lt_iff₀ hlog2).mp hlt; dsimp [M_side]; push_cast; linarith only [this]
          rw [← Real.exp_log (by positivity : 0 < 4 * B),
            show (2 : ℝ) ^ M_side = Real.exp ((M_side : ℝ) * Real.log 2) by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
          exact Real.exp_lt_exp.mpr h1
        have hW1 : 1 ≤ max b_min (B * (1 - v0)) := hb1.trans (le_max_left ..)
        nlinarith only [h2M, hW1, hB0]
      have hM_side_le : (M_side : ℝ) ≤ 4 * (1 + X) := by
        have hfl : (⌊Real.log (4 * B) / Real.log 2⌋₊ : ℝ) ≤ Real.log (4 * B) / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith only [hB100])) (Real.log_pos (by norm_num)).le)
        have h4B : 4 * B ≤ x ^ 2 := by
          have hx80 : (80 : ℝ) ≤ x := le_trans (by norm_num) (le_trans (Real.add_one_le_exp 400)
            (Real.exp_le_exp.mpr hX_400 |>.trans_eq (Real.exp_log hx_pos)))
          nlinarith only [hB_le_20x, hx80]
        have hlog4B : Real.log (4 * B) ≤ 2 * X := by
          have := Real.log_le_log (by positivity) h4B; rw [Real.log_pow] at this; push_cast at this; exact this
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
        have hdiv : Real.log (4 * B) / Real.log 2 ≤ 4 * X := by
          rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog4B, hlog2, hX0_pos]
        dsimp [M_side]; push_cast; linarith only [hfl, hdiv]
      let Kpos (t : ℝ) : ℝ := min (1 / Real.sqrt B) (1 / (1 + max 0 (max (B * v0 - t) (t - B))))
      have hv0_le1 : v0 ≤ 1 := by linarith only [hgeom.2.2.2.2.1, div_pos one_pos (by linarith only [hgeom.2.2.1] : (0 : ℝ) < H)]
      have hadapt := adaptive_positive_shell_bound hg_cont hg_nn hB100 hgeom.2.2.2.1 hv0_le1 hb1 (by positivity) hgrid hM_side_cov
      have hshell_le : ∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t ≤
          2404 * ∫ t in Icc (B / 4) (2 * B), Kpos t * g t := by
        have hKV_min : ∀ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ ≤
            2404 * min (1 / Real.sqrt B) (1 / (1 + distI0 ω v0 t)) := fun t => by
          have h := KV_four_bounds (ω := ω) (σ := 1 / 2 + η) (t := t) hx4 hy_lo hy_hi (by linarith only [hη0]) (by linarith only [hη_hi]) hΩH
          have hline : SingleModulusHybrid.lineS η t = (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            simp [SingleModulusHybrid.lineS]
          rw [hline]
          have h1 := h.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
          refine h1.trans (mul_le_mul_of_nonneg_left (min_le_min ?_ (min_le_left ..)) (by norm_num))
          exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hB0) (Real.sqrt_le_sqrt (by linarith only [hB0]))
        have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
          dsimp [g]; refine congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·) ?_
          have h1 : ∀ χ : DirichletCharacter ℂ l,
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
              ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ := fun χ => by
            have := ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t) (by linarith only [hη0])
              (Or.inr fun h => by have hre := congrArg Complex.re h; simp at hre; linarith only [hη_hi, hre])
            simpa [SingleModulusHybrid.lineS] using this
          simp_rw [h1]
          exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
        have hKpos_cont : Continuous Kpos := continuous_Kpos B v0
        unfold statShell; split_ifs with hω
        · rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_mono_on (hKV_cont.mul hg_cont).integrableOn_Icc
            (continuous_const.mul (hKpos_cont.mul hg_cont)).integrableOn_Icc measurableSet_Icc fun t _ => ?_
          have hdist : distI0 ω v0 t = max 0 (max (B * v0 - t) (t - B)) := by
            unfold distI0; have hB_eq : -ω = B := (abs_of_neg hω).symm
            rw [hB_eq, show min B (B * v0) = B * v0 from min_eq_right (by nlinarith only [hv0_le1, hB0]),
              show max B (B * v0) = B from max_eq_left (by nlinarith only [hv0_le1, hB0])]
          have h1 := hKV_min t; rw [hdist] at h1
          exact (mul_le_mul_of_nonneg_right h1 (hg_nn t)).trans_eq (by ring)
        · have hω0 : 0 ≤ ω := le_of_not_gt hω
          have href : ∫ t in Icc (-(2 * B)) (-(B / 4)), Kpos (-t) * g t = ∫ t in Icc (B / 4) (2 * B), Kpos t * g t := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith only [hB0] : -(2 * B) ≤ -(B / 4)),
              ← intervalIntegral.integral_of_le (by linarith only [hB0] : B / 4 ≤ 2 * B)]
            have hcomp := intervalIntegral.integral_comp_neg (f := fun t => Kpos t * g t) (a := B / 4) (b := 2 * B)
            have hcongr : ∫ t in (B / 4)..(2 * B), Kpos (-t) * g (-t) = ∫ t in (B / 4)..(2 * B), Kpos (-t) * g t :=
              intervalIntegral.integral_congr fun t _ => by rw [hg_even t]
            have hcomp2 := intervalIntegral.integral_comp_neg (f := fun t => Kpos (-t) * g t) (a := B / 4) (b := 2 * B)
            have hcongr2 : ∫ t in (B / 4)..(2 * B), Kpos (- -t) * g (-t) = ∫ t in (B / 4)..(2 * B), Kpos t * g t :=
              intervalIntegral.integral_congr fun t _ => by rw [neg_neg, hg_even t]
            rw [hcongr2] at hcomp2; exact hcomp2.symm
          rw [← href, ← MeasureTheory.integral_const_mul]
          refine setIntegral_mono_on (hKV_cont.mul hg_cont).integrableOn_Icc
            (continuous_const.mul ((hKpos_cont.comp continuous_neg).mul hg_cont)).integrableOn_Icc measurableSet_Icc fun t _ => ?_
          have hdist : distI0 ω v0 t = max 0 (max (B * v0 - (-t)) ((-t) - B)) := by
            unfold distI0; have hB_eq : ω = B := (abs_of_nonneg hω0).symm
            rw [hB_eq, show min (-B) (-B * v0) = -B from min_eq_left (by nlinarith only [hv0_le1, hB0]),
              show max (-B) (-B * v0) = -(B * v0) from by rw [max_eq_right (by nlinarith only [hv0_le1, hB0])]; ring]
            congr 1; rw [max_comm]; congr 1 <;> ring
          have h1 := hKV_min t; rw [hdist] at h1
          exact (mul_le_mul_of_nonneg_right h1 (hg_nn t)).trans_eq (by ring)
      have hW0_exp : Real.sqrt (l : ℝ) * (max b_min (B * (1 - v0)) / Real.sqrt B) ≤
          Real.sqrt (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * B) * deltaY x y + 10 * ((l : ℝ) * B) ^ (τ - 1 / 2) := by
        have h1mv0 : 1 - v0 ≤ 2 * deltaY x y := by
          have ha := hgeom.2.2.2.2.2.2.2.1
          have hlt := hgeom.2.2.2.2.1
          have hv0_pos : 0 < v0 := by linarith only [hgeom.2.2.2.1]
          have hH_pos : 0 < H := by linarith only [hgeom.2.2.1]
          have ha_le_v0 : v0 * (1 - 1 / H) ≤ v0 := mul_le_of_le_one_right hv0_pos.le (by linarith only [div_pos one_pos hH_pos])
          linarith only [ha, ha_le_v0]
        have hmax_le : max b_min (B * (1 - v0)) ≤ 1 + 2 * B * deltaY x y + U := by
          have hdy := hgeom.2.2.2.2.2.2.2.2.1.le
          have hBdy_nn : 0 ≤ 2 * B * deltaY x y := by positivity
          have hU_nn : 0 ≤ U := by positivity
          refine max_le (max_le (by linarith only [hBdy_nn, hU_nn]) (by linarith only [hBdy_nn])) (by nlinarith only [h1mv0, hB0, hU_nn])
        have h1_le : Real.sqrt (l : ℝ) * (1 / Real.sqrt B) ≤ Real.sqrt (l : ℝ) :=
          mul_le_of_le_one_right (Real.sqrt_nonneg _) (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by linarith only [hB100])) (Real.sqrt_nonneg _))
        have h2_eq : Real.sqrt (l : ℝ) * (2 * B * deltaY x y / Real.sqrt B) = 2 * Real.sqrt ((l : ℝ) * B) * deltaY x y := by
          rw [Real.sqrt_mul hl0.le]
          field_simp [(Real.sqrt_pos.mpr hB0).ne']
          rw [Real.sq_sqrt hB0.le]; ring
        have h3_le : Real.sqrt (l : ℝ) * (U / Real.sqrt B) ≤ 10 * ((l : ℝ) * B) ^ (τ - 1 / 2) := by
          dsimp [U]
          have h10τ : (10 * (l : ℝ) * B) ^ τ ≤ 10 * ((l : ℝ) * B) ^ τ := by
            rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
            exact mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hτ_hi.le)
              (Real.rpow_nonneg (by positivity) _)
          have hrew : Real.sqrt (l : ℝ) * (((l : ℝ) * B) ^ τ / (l : ℝ) / Real.sqrt B) = ((l : ℝ) * B) ^ (τ - 1 / 2) := by
            rw [Real.rpow_sub (by positivity : 0 < (l : ℝ) * B), ← Real.sqrt_eq_rpow, Real.sqrt_mul hl0.le]
            have hsql : Real.sqrt (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) := Real.mul_self_sqrt hl0.le
            field_simp [(Real.sqrt_pos.mpr hl0).ne', (Real.sqrt_pos.mpr hB0).ne', hl0.ne']
            nlinarith only [hsql]
          calc Real.sqrt (l : ℝ) * ((10 * (l : ℝ) * B) ^ τ / (l : ℝ) / Real.sqrt B)
              ≤ Real.sqrt (l : ℝ) * ((10 * ((l : ℝ) * B) ^ τ) / (l : ℝ) / Real.sqrt B) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h10τ hl0.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            _ = 10 * (Real.sqrt (l : ℝ) * (((l : ℝ) * B) ^ τ / (l : ℝ) / Real.sqrt B)) := by ring
            _ = 10 * ((l : ℝ) * B) ^ (τ - 1 / 2) := by rw [hrew]
        have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmax_le (Real.sqrt_nonneg B)) (Real.sqrt_nonneg (l : ℝ))
        linarith only [hm, h1_le, h2_eq, h3_le,
          show Real.sqrt (l : ℝ) * ((1 + 2 * B * deltaY x y + U) / Real.sqrt B) =
            Real.sqrt (l : ℝ) * (1 / Real.sqrt B) + Real.sqrt (l : ℝ) * (2 * B * deltaY x y / Real.sqrt B) +
            Real.sqrt (l : ℝ) * (U / Real.sqrt B) by ring]
      have htot := mul_le_mul_of_nonneg_left (hshell_le.trans (mul_le_mul_of_nonneg_left hadapt (by norm_num))) (Real.sqrt_nonneg (l : ℝ))
      have hC_ge : 2404 * 100 * C_sup ≤ C_st := le_max_right ..
      have hsm_nn : 0 ≤ 2000000 * deltaY x y * x ^ (4 / 100 : ℝ) := by
        have := hgeom.2.2.2.2.2.2.2.2.1; positivity
      have hcomb : Real.sqrt (l : ℝ) * (2404 * ((4 * max b_min (B * (1 - v0)) / Real.sqrt B + 4 * (M_side : ℝ)) * (C_sup * η ^ (-(1 / 4 : ℝ))))) ≤
          C_st * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * (1 + X) + (Real.sqrt ((l : ℝ) * B) * deltaY x y + ((l : ℝ) * B) ^ (τ - 1 / 2))) := by
        have hbr : Real.sqrt (l : ℝ) * (4 * max b_min (B * (1 - v0)) / Real.sqrt B + 4 * (M_side : ℝ)) ≤
            100 * (Real.sqrt (l : ℝ) * (1 + X) + (Real.sqrt ((l : ℝ) * B) * deltaY x y + ((l : ℝ) * B) ^ (τ - 1 / 2))) := by
          have h1 : Real.sqrt (l : ℝ) * (4 * (M_side : ℝ)) ≤ 16 * Real.sqrt (l : ℝ) * (1 + X) := by
            have := mul_le_mul_of_nonneg_left hM_side_le (by positivity : 0 ≤ 4 * Real.sqrt (l : ℝ))
            linarith only [this]
          have h2 : 4 * Real.sqrt (l : ℝ) ≤ 4 * Real.sqrt (l : ℝ) * (1 + X) := by
            nlinarith only [Real.sqrt_nonneg (l : ℝ), hX0_pos]
          have h3 : 0 ≤ Real.sqrt ((l : ℝ) * B) * deltaY x y := by have := hgeom.2.2.2.2.2.2.2.2.1; positivity
          have h4 : 0 ≤ ((l : ℝ) * B) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
          have h5 : 0 ≤ Real.sqrt (l : ℝ) * (1 + X) := by positivity
          linarith only [hW0_exp, h1, h2, h3, h4, h5,
            show Real.sqrt (l : ℝ) * (4 * max b_min (B * (1 - v0)) / Real.sqrt B + 4 * (M_side : ℝ)) =
              4 * (Real.sqrt (l : ℝ) * (max b_min (B * (1 - v0)) / Real.sqrt B)) + Real.sqrt (l : ℝ) * (4 * (M_side : ℝ)) by ring]
        have h6 := mul_le_mul_of_nonneg_right hbr (by positivity : 0 ≤ 2404 * C_sup * η ^ (-(1 / 4 : ℝ)))
        have h7 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hη0.le (-(1 / 4 : ℝ))))
          (by have := hgeom.2.2.2.2.2.2.2.2.1; have : 0 ≤ ((l : ℝ) * B) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _; positivity :
            0 ≤ Real.sqrt (l : ℝ) * (1 + X) + (Real.sqrt ((l : ℝ) * B) * deltaY x y + ((l : ℝ) * B) ^ (τ - 1 / 2)))
        linarith only [h6, h7]
      linarith only [htot, hcomb, hsm_nn]

/-! ### Section 5: Master `τ`-parameterized closure and Target 1C theorems -/

private lemma twistedV_sum_tau_bound {τ : ℝ} (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1) :
    ∃ C_rat : ℝ, 1 ≤ C_rat ∧ ∀ x : ℝ, Real.exp 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x →
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) ≤
        Real.exp (C_rat * (Real.log x) ^ (1 - τ) / Real.log (Real.log x)) := by
  obtain ⟨_, hRat2⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  obtain ⟨C_raw, hCraw⟩ := hRat2 τ hτ_lo hτ_hi
  refine ⟨max 1 C_raw, le_max_left .., fun x hx_e2 q hq1 hq_le => ?_⟩
  have h2 := hCraw x hx_e2 q hq1 hq_le
  dsimp only at h2
  have hrew : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) =
      letI := Classical.propDecidable
      ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        (let h := q / d
         if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
           ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
             ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
               (Nat.totient h : ℝ)) *
             (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
         else 0) * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) := by
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_
    unfold twistedV ApAllModuli.primCount ApAllModuli.Aql; dsimp only; split_ifs
    · congr 2; refine Finset.prod_congr ?_ fun _ _ => rfl; ext p; simp
    · rfl
  rw [hrew]
  have hX2 : (2 : ℝ) ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith only [hX2])
  exact h2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C_raw) (Real.rpow_nonneg (by linarith only [hX2]) _)) hll_pos.le))

private lemma poly_X_le_exp_tau {α : ℝ} (hα : 0 < α) :
    ∃ X0 : ℝ, 400 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → (1 + X) * X ^ (1 / 4 : ℝ) ≤ Real.exp (X ^ α / Real.log X) := by
  let δ : ℝ := α / 4
  have hδ0 : 0 < δ := by positivity
  let X0 : ℝ := max 400 ((4 / δ) ^ (1 / δ) + 1)
  refine ⟨X0, le_max_left .., fun X hX => ?_⟩
  have hX400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX
  have hX0 : 0 < X := by linarith only [hX400]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX400])
  have hlogX_le : Real.log X ≤ (1 / δ) * X ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0 δ)
    rw [Real.log_rpow hX0] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ0]; linarith only [h1]
  have h4δ_le : 4 / δ ≤ X ^ δ := by
    have h1 : (4 / δ) ^ (1 / δ) ≤ X := le_trans (by linarith) ((le_max_right ..).trans hX)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne'] at h2; simpa using h2
  have hsq : 4 * (Real.log X) ^ 2 ≤ X ^ α := by
    have h1 : Real.log X ≤ X ^ (2 * δ) := by
      have hm := mul_le_mul_of_nonneg_right (le_trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hδ0.le) h4δ_le)
        (Real.rpow_nonneg hX0.le δ)
      rw [← Real.rpow_add hX0, show δ + δ = 2 * δ by ring] at hm
      exact hlogX_le.trans hm
    have h2 : 4 * Real.log X ≤ X ^ (2 * δ) := by
      have hm := mul_le_mul_of_nonneg_right h4δ_le (Real.rpow_nonneg hX0.le δ)
      rw [← Real.rpow_add hX0, show δ + δ = 2 * δ by ring] at hm
      have h3 : 4 * Real.log X ≤ (4 / δ) * X ^ δ := by
        have := mul_le_mul_of_nonneg_left hlogX_le (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [this, show (4 : ℝ) * (1 / δ * X ^ δ) = 4 / δ * X ^ δ by ring]
      exact h3.trans hm
    have hm := mul_le_mul h2 h1 hlogX_pos.le (Real.rpow_nonneg hX0.le _)
    rw [← Real.rpow_add hX0, show 2 * δ + 2 * δ = α by dsimp [δ]; ring] at hm
    linarith only [hm]
  have hpoly : (1 + X) * X ^ (1 / 4 : ℝ) ≤ X ^ 4 := by
    have h1 : 1 + X ≤ 2 * X := by linarith only [hX400]
    have h2 : X ^ (1 / 4 : ℝ) ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hX400] : (1 : ℝ) ≤ X) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have h3 : (1 + X) * X ^ (1 / 4 : ℝ) ≤ 2 * X * X := mul_le_mul h1 h2 (Real.rpow_nonneg hX0.le _) (by positivity)
    have hsq : X ≤ X * X := by nlinarith only [hX400]
    have hcube : 2 * X * X ≤ X * X * X := by nlinarith only [hX400, hsq]
    have h4 : 2 * X * X ≤ X * X * X * X := by nlinarith only [hX400, hcube]
    have h5 : X ^ 4 = X * X * X * X := by ring
    linarith only [h3, h4, h5]
  refine hpoly.trans ?_
  rw [← Real.exp_log (pow_pos hX0 4), Real.log_pow]; push_cast
  exact Real.exp_le_exp.mpr ((le_div_iff₀ hlogX_pos).mpr (by nlinarith only [hsq]))

private lemma short_interval_master_tau
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (flag : Bool) {τ : ℝ} (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ < 1) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x y α : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤
          K * (Real.sqrt y * x ^ (1 / 4 : ℝ) +
              Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)) *
            Real.exp (C * X ^ (1 - τ) / Real.log X) := by
  obtain ⟨C_off, x0_off, hC_off, hx0_off, hOff⟩ := off_shell_vertical_bound hGRH flag
  obtain ⟨K_τ, C_st, x0_st, hK_τ, hC_st, hx0_st, hStat⟩ := stationary_shell_bound hGRH flag hτ_lo hτ_hi
  obtain ⟨⟨C_v_raw, hCv_raw⟩, _⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  obtain ⟨C_rat_half, hCrat_half, hSumHalf⟩ := twistedV_sum_tau_bound (τ := 1 / 2) le_rfl (by norm_num)
  obtain ⟨C_rat_τ, hCrat_τ, hSumTau⟩ := twistedV_sum_tau_bound hτ_lo hτ_hi
  obtain ⟨X0_p, hX0_p, hPoly⟩ := poly_X_le_exp_tau (α := 1 - τ) (by linarith only [hτ_hi])
  let C_v : ℝ := max 1 C_v_raw
  let C : ℝ := 2 * K_τ + C_rat_τ + 2
  let K : ℝ := (Real.sqrt 3 * 3 / (2 * Real.pi)) * (2200000 + (C_off + C_st) * (C_v + 6 * C_v + 20))
  let X0 : ℝ := max (max X0_p 400) ((100 * C_rat_half) ^ 2)
  let x0 : ℝ := max (max x0_off x0_st) (Real.exp X0)
  refine ⟨C, K, x0, by positivity, by positivity, hx0_off.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro x y α hx hy_lo hy_hi X
  have hx_off : x0_off ≤ x := ((le_max_left ..).trans (le_max_left ..)).trans hx
  have hx_st : x0_st ≤ x := ((le_max_right ..).trans (le_max_left ..)).trans hx
  have hx_e2 : Real.exp 2 ≤ x := hx0_off.trans hx_off
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
  have hX_400 : (400 : ℝ) ≤ X := ((le_max_right ..).trans (le_max_left ..)).trans hX_ge
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp X; rw [Real.exp_log hx_pos] at this; linarith only [this, hX_400]
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr hx_pos) hy_lo
  have hX_p : X0_p ≤ X := ((le_max_left ..).trans (le_max_left ..)).trans hX_ge
  have hX_half : (100 * C_rat_half) ^ 2 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith only [hX_400]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX_400])
  -- Dirichlet approximation with J = ⌊y / √x⌋₊ ≥ 1
  have hJ_ge1 : (1 : ℝ) ≤ y / Real.sqrt x := (one_le_div (Real.sqrt_pos.mpr hx_pos)).mpr hy_lo
  set J : ℕ := ⌊y / Real.sqrt x⌋₊
  have hJ_pos : 0 < J := Nat.floor_pos.mpr hJ_ge1
  obtain ⟨r, hr_approx, hr_den⟩ := exists_rat_abs_sub_le_and_den_le α hJ_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hq_le_J : (q : ℝ) ≤ (J : ℝ) := by exact_mod_cast hr_den
  have hJ_le : (J : ℝ) ≤ y / Real.sqrt x := Nat.floor_le (by positivity)
  have hq_le_ysq : (q : ℝ) ≤ y / Real.sqrt x := hq_le_J.trans hJ_le
  have hq_le_x : (q : ℝ) ≤ x := by
    have h1 : y / Real.sqrt x ≤ x / 1 := div_le_div₀ hx_pos.le hy_hi zero_lt_one (Real.one_le_sqrt.mpr (by linarith only [hx4]))
    linarith only [hq_le_ysq, h1]
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / (((J : ℝ) + 1) * (q : ℝ)) := by
    have hr_cast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
    simpa only [β, hr_cast] using hr_approx
  have hβ_le1 : |β| ≤ 1 := hβ_le.trans (div_le_one_of_le₀ (by nlinarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq1, show (1 : ℝ) ≤ J by exact_mod_cast hJ_pos]) (by positivity))
  set z := z2 x y
  set H := shortH x y
  set v0 := shortV0 x y
  set ω : ℝ := 2 * Real.pi * β * z
  set η : ℝ := K_τ * X ^ (-τ) / Real.log X
  obtain ⟨hη_lo, hη_hi, hSt⟩ := hStat x y β hx_st hy_lo hy_hi hβ_le1
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos (by norm_num) hX0_pos) hη_lo
  have hred := short_interval_divisor_reduction hGRH flag (α := α) (η := η) hx4 hy_lo hy_hi hq1 hcop hη0 hη_hi
  dsimp only at hred
  refine hred.trans ?_
  -- Combine off-shell + stationary-shell bounds for every l
  have hvert_l : ∀ (l : ℕ) [NeZero l], 0 < (ApAllModuli.primSet l).card →
      Real.sqrt (l : ℝ) * ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l,
          ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
      2200000 * deltaY x y * x ^ (4 / 100 : ℝ) +
        (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (l : ℝ) * (1 + X) +
            if 100 ≤ |ω| then
              Real.sqrt ((l : ℝ) * |ω|) * deltaY x y + ((l : ℝ) * |ω|) ^ (τ - 1 / 2)
            else 0) := by
    intro l _ hcard_pos
    let g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
    have hint_each : ∀ χ ∈ ApAllModuli.primSet l,
        Integrable (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := fun χ _ => by
      have hcs := (short_interval_contour_shift_exact hGRH flag χ (β := β) hx4 hy_lo hy_hi le_rfl hη0 hη_hi).1
      have hgeom := short_geom hx4 hy_lo hy_hi
      have hz0 : 0 < z := by linarith only [hgeom.1, hgeom.2.1]
      have hpos_c : 0 < (z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos (by simp; exact hz0) _
      have heq : (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
          fun t : ℝ => ((z / ((1 : ℕ) : ℝ)) ^ (1 / 2 + η))⁻¹ *
            ‖(((z / ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
              KV H v0 ω (SingleModulusHybrid.lineS η t) *
              ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
        ext t
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by simp; exact hz0)]
        have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
        rw [hre, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
      rw [heq]; exact hcs.norm.const_mul _
    have havg_eq : ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t := by
      rw [← MeasureTheory.integral_finsetSum _ hint_each, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [havg_eq]
    have hint_Kg : Integrable (fun t : ℝ => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t) := by
      have h1 := (MeasureTheory.integrable_finsetSum _ hint_each).const_mul (1 / ((ApAllModuli.primSet l).card : ℝ))
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp [g]; rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    have hsplit : ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t =
        (∫ t : ℝ, (statShell ω)ᶜ.indicator (fun t => ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t) t) +
        (∫ t in statShell ω, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ * g t) := by
      rw [← MeasureTheory.integral_indicator (measurableSet_statShell ω),
        ← MeasureTheory.integral_add (hint_Kg.indicator (measurableSet_statShell ω).compl)
          (hint_Kg.indicator (measurableSet_statShell ω))]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ statShell ω <;> simp [Set.indicator, ht]
    rw [hsplit, mul_add]
    have h1 := hOff x y β η hx_off hy_lo hy_hi hβ_le1 hη_lo hη_hi l hcard_pos
    have h2 := hSt l hcard_pos
    have hstat_nn : 0 ≤ (if 100 ≤ |ω| then Real.sqrt ((l : ℝ) * |ω|) * deltaY x y + ((l : ℝ) * |ω|) ^ (τ - 1 / 2) else 0) := by
      split_ifs
      · have hdy := (short_geom hx4 hy_lo hy_hi).2.2.2.2.2.2.2.2.1.le
        have : 0 ≤ ((l : ℝ) * |ω|) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
        positivity
      · exact le_rfl
    have h3 : Real.sqrt (l : ℝ) * C_off * (1 + X) * η ^ (-(1 / 4 : ℝ)) ≤
        C_off * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * (1 + X) +
          if 100 ≤ |ω| then Real.sqrt ((l : ℝ) * |ω|) * deltaY x y + ((l : ℝ) * |ω|) ^ (τ - 1 / 2) else 0) := by
      have := mul_le_mul_of_nonneg_left hstat_nn (by positivity : 0 ≤ C_off * η ^ (-(1 / 4 : ℝ)))
      linarith only [this]
    linarith only [h1, h2, h3]
  -- Sum over (d, l)
  have hqΩ_le : (q : ℝ) * |ω| ≤ 20 * (x ^ (3 / 2 : ℝ) / y) := by
    have hz_le : z ≤ 3 * x := by
      unfold z z2; have := Nat.floor_le (by linarith only [hx4, hy_pos] : 0 ≤ x + y); linarith only [this, hx4, hy_hi]
    have hJ1 : y / Real.sqrt x < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have hqβ : (q : ℝ) * |β| ≤ Real.sqrt x / y := by
      have h1 := mul_le_mul_of_nonneg_left hβ_le hq0.le
      have h2 : (q : ℝ) * (1 / (((J : ℝ) + 1) * (q : ℝ))) = 1 / ((J : ℝ) + 1) := by field_simp [hq0.ne']
      rw [h2] at h1
      have h3 : 1 / ((J : ℝ) + 1) ≤ 1 / (y / Real.sqrt x) :=
        one_div_le_one_div_of_le (by positivity) hJ1.le
      exact h1.trans (h3.trans_eq (one_div_div y (Real.sqrt x)))
    have h2pi : 2 * Real.pi ≤ 20 / 3 := by linarith only [Real.pi_lt_d2]
    have hω_eq : (q : ℝ) * |ω| = (2 * Real.pi * z) * ((q : ℝ) * |β|) := by
      dsimp [ω]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_pos (by linarith only [(short_geom hx4 hy_lo hy_hi).1, (short_geom hx4 hy_lo hy_hi).2.1] : 0 < z)]; ring
    rw [hω_eq]
    have h1 := mul_le_mul (mul_le_mul h2pi hz_le (by linarith only [(short_geom hx4 hy_lo hy_hi).1, (short_geom hx4 hy_lo hy_hi).2.1]) (by positivity))
      hqβ (by positivity) (by positivity)
    refine h1.trans_eq ?_
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hsum_vsqrt : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ) ≤
      C_v * Real.sqrt (q : ℝ) := by
    have h1 := hCv_raw q hq1; dsimp only at h1
    have hrew : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) =
        Real.sqrt (q : ℝ) * (letI := Classical.propDecidable
          ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
            (let h := q / d
             if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
               ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
                 ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) /
                   (Nat.totient h : ℝ)) *
                 (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
             else 0) * Real.sqrt ((l : ℝ) / (q : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Real.sqrt_div (Nat.cast_nonneg l)]
      have hAql_eq : ApAllModuli.Aql q l =
          letI := Classical.propDecidable
          ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
        unfold ApAllModuli.Aql; refine Finset.prod_congr ?_ fun _ _ => rfl; ext p; simp
      unfold twistedV ApAllModuli.primCount; rw [hAql_eq]; dsimp only; split_ifs
      · field_simp [(Real.sqrt_pos.mpr hq0).ne']
      · simp
    rw [hrew]; exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_right 1 C_v_raw)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsum_v1 : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l ≤ x ^ (1 / 100 : ℝ) := by
    have h1 := hSumHalf x hx_e2 q hq1 hq_le_x
    simp only [sub_self, Real.rpow_zero, mul_one] at h1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have hlogX1 : 1 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith only [Real.exp_one_lt_d9]) hX_400)
      rwa [Real.log_exp] at this
    have hdiv : C_rat_half * Real.sqrt X / Real.log X ≤ C_rat_half * Real.sqrt X := div_le_self (by positivity) hlogX1
    have hsq_ge : 100 * C_rat_half ≤ Real.sqrt X := by
      have := Real.sqrt_le_sqrt hX_half; rwa [Real.sqrt_sq (by positivity)] at this
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0_pos.le
    nlinarith only [hdiv, hsq_ge, hsq, Real.sqrt_nonneg X, hCrat_half]
  have hsum_vtau := hSumTau x hx_e2 q hq1 hq_le_x
  have hsum_inner :
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        twistedV q d l * Real.sqrt (l : ℝ) *
          (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            else 0
          else 0)) ≤
      2200000 * deltaY x y * x ^ (5 / 100 : ℝ) +
        (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
          (C_v * Real.sqrt (q : ℝ) * (1 + X) +
            6 * C_v * Real.sqrt (y / Real.sqrt x) +
            20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X)) := by
    have h1 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV q d l * Real.sqrt (l : ℝ) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              else 0
            else 0)) ≤
        (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) +
        (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
          ((∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (1 + X) +
           (if 100 ≤ |ω| then
             (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y) +
             (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
               ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
           else 0)) := by
      have hrewrite_rhs : ∀ d ∈ q.divisors,
          (∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              else 0
            else 0)) ≤
          (∑ l ∈ (q / d).divisors, twistedV q d l) * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) +
          (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
            ((∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (1 + X) +
             if 100 ≤ |ω| then
               (∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y) +
               (∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) * ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
             else 0) := by
        intro d hd
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
        have hterm_le : ∀ l ∈ (q / d).divisors,
            twistedV q d l * Real.sqrt (l : ℝ) *
              (if hl0 : l ≠ 0 then
                haveI : NeZero l := ⟨hl0⟩
                if 0 < (ApAllModuli.primSet l).card then
                  (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                    ∑ χ ∈ ApAllModuli.primSet l,
                      ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
                else 0
              else 0) ≤
            twistedV q d l * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) +
            (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
              (twistedV q d l * Real.sqrt (l : ℝ) * (1 + X) +
               if 100 ≤ |ω| then
                 twistedV q d l * Real.sqrt (l : ℝ) * (Real.sqrt |ω| * deltaY x y) +
                 twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
               else 0) := by
          intro l hl
          have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
          have : NeZero l := ⟨hl_pos.ne'⟩
          have hv_nn : 0 ≤ twistedV q d l := twistedV_nonneg hl_pos
          have hpow_eq : (100 : ℝ) ≤ |ω| → ((l : ℝ) * |ω|) ^ (τ - 1 / 2) =
              ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * ((q : ℝ) * |ω|) ^ (τ - 1 / 2) := fun _ => by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; field_simp [hq0.ne']
          rw [dif_pos (Nat.ne_of_gt hl_pos)]
          by_cases hcp : 0 < (ApAllModuli.primSet l).card
          · simp only [hcp, ite_true]
            have hvl := mul_le_mul_of_nonneg_left (hvert_l l hcp) hv_nn
            refine (le_of_eq (by ring)).trans (hvl.trans_eq ?_)
            split_ifs with hΩ
            · rw [Real.sqrt_mul (Nat.cast_nonneg l), hpow_eq hΩ]; ring
            · ring
          · simp only [hcp, ite_false, mul_zero]
            have hdy := (short_geom hx4 hy_lo hy_hi).2.2.2.2.2.2.2.2.1.le
            have hstat_nn : 0 ≤ (if 100 ≤ |ω| then
                twistedV q d l * Real.sqrt (l : ℝ) * (Real.sqrt |ω| * deltaY x y) +
                twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
              else 0) := by
              split_ifs
              · have : 0 ≤ ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
                have : 0 ≤ ((q : ℝ) * |ω|) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
                positivity
              · exact le_rfl
            have h1 : 0 ≤ twistedV q d l * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) := by positivity
            have h2 : 0 ≤ twistedV q d l * Real.sqrt (l : ℝ) * (1 + X) := by positivity
            have h3 : 0 ≤ (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) * (twistedV q d l * Real.sqrt (l : ℝ) * (1 + X) +
                if 100 ≤ |ω| then
                  twistedV q d l * Real.sqrt (l : ℝ) * (Real.sqrt |ω| * deltaY x y) +
                  twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
                else 0) := mul_nonneg (by positivity) (add_nonneg h2 hstat_nn)
            linarith only [h1, h3]
        refine (Finset.sum_le_sum hterm_le).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 2; split_ifs
        · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        · simp
      refine (Finset.sum_le_sum hrewrite_rhs).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 2; split_ifs
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      · simp
    refine h1.trans ?_
    have hsm_bd : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l) * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) ≤
        2200000 * deltaY x y * x ^ (5 / 100 : ℝ) := by
      have hdy := (short_geom hx4 hy_lo hy_hi).2.2.2.2.2.2.2.2.1.le
      refine (mul_le_mul_of_nonneg_right hsum_v1 (by positivity)).trans_eq ?_
      rw [show x ^ (1 / 100 : ℝ) * (2200000 * deltaY x y * x ^ (4 / 100 : ℝ)) =
        2200000 * deltaY x y * (x ^ (1 / 100 : ℝ) * x ^ (4 / 100 : ℝ)) by ring, ← Real.rpow_add hx_pos]; norm_num
    have hbig_bd : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (1 + X) +
          (if 100 ≤ |ω| then
            (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y) +
            (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
              ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
          else 0) ≤
        C_v * Real.sqrt (q : ℝ) * (1 + X) + 6 * C_v * Real.sqrt (y / Real.sqrt x) +
        20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X) := by
      have ha : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (1 + X) ≤
          C_v * Real.sqrt (q : ℝ) * (1 + X) := mul_le_mul_of_nonneg_right hsum_vsqrt (by positivity)
      have hb : (if 100 ≤ |ω| then
            (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y) +
            (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
              ((q : ℝ) * |ω|) ^ (τ - 1 / 2)
          else 0) ≤
          6 * C_v * Real.sqrt (y / Real.sqrt x) +
          20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X) := by
        split_ifs
        · have hdy := (short_geom hx4 hy_lo hy_hi).2.2.2.2.2.2.2.2.1.le
          have ht1 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y) ≤
              6 * C_v * Real.sqrt (y / Real.sqrt x) := by
            have h1 := mul_le_mul_of_nonneg_right hsum_vsqrt (by positivity : 0 ≤ Real.sqrt |ω| * deltaY x y)
            have h2 : Real.sqrt (q : ℝ) * Real.sqrt |ω| ≤ 6 * Real.sqrt (x ^ (3 / 2 : ℝ) / y) := by
              rw [← Real.sqrt_mul hq0.le]
              have := Real.sqrt_le_sqrt hqΩ_le
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)] at this
              have hsq20 : Real.sqrt 20 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
              exact this.trans (mul_le_mul_of_nonneg_right hsq20 (Real.sqrt_nonneg (x ^ (3 / 2 : ℝ) / y)))
            have h3 : Real.sqrt (x ^ (3 / 2 : ℝ) / y) * deltaY x y = Real.sqrt (y / Real.sqrt x) := by
              unfold deltaY
              rw [Real.sqrt_div (by positivity), Real.sqrt_div hy_pos.le,
                Real.sqrt_eq_rpow (x ^ (3 / 2 : ℝ)), ← Real.rpow_mul hx_pos.le,
                Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le]
              have hx_split : x = x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              have he1 : (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 := by norm_num
              have he2 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
              rw [he1, he2]
              field_simp [(Real.sqrt_pos.mpr hy_pos).ne', hx_pos.ne', (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ)).ne']
              rw [show x ^ (3 / 4 : ℝ) * y * x ^ (1 / 4 : ℝ) = (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) * y by ring,
                ← hx_split, Real.sq_sqrt hy_pos.le]; ring
            calc (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * Real.sqrt (l : ℝ)) * (Real.sqrt |ω| * deltaY x y)
                ≤ C_v * (Real.sqrt (q : ℝ) * Real.sqrt |ω|) * deltaY x y := by linarith only [h1]
              _ ≤ C_v * (6 * Real.sqrt (x ^ (3 / 2 : ℝ) / y)) * deltaY x y :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hdy
              _ = 6 * C_v * (Real.sqrt (x ^ (3 / 2 : ℝ) / y) * deltaY x y) := by ring
              _ = 6 * C_v * Real.sqrt (y / Real.sqrt x) := by rw [h3]
          have ht2 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
                ((q : ℝ) * |ω|) ^ (τ - 1 / 2) ≤
              20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X) := by
            have hpow : ((q : ℝ) * |ω|) ^ (τ - 1 / 2) ≤ 20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) := by
              have h1 := Real.rpow_le_rpow (by positivity) hqΩ_le (by linarith only [hτ_lo] : 0 ≤ τ - 1 / 2)
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20) (by positivity)] at h1
              have h20 : (20 : ℝ) ^ (τ - 1 / 2) ≤ 20 := by
                simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20) (by linarith only [hτ_hi] : τ - 1 / 2 ≤ 1)
              exact h1.trans (mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg (by positivity : 0 ≤ x ^ (3 / 2 : ℝ) / y) (τ - 1 / 2)))
            exact (mul_le_mul hsum_vtau hpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le).trans_eq (by ring)
          exact add_le_add ht1 ht2
        · have : 0 ≤ (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) := Real.rpow_nonneg (by positivity) _
          positivity
      linarith only [ha, hb]
    exact add_le_add hsm_bd (mul_le_mul_of_nonneg_left hbig_bd (by positivity))
  -- Combine prefactor √z/(2π) * z^η with hsum_inner
  have hsqz : Real.sqrt z ≤ Real.sqrt 3 * Real.sqrt x := by
    have hz_le : z ≤ 3 * x := by
      unfold z z2; have := Nat.floor_le (by linarith only [hx4, hy_pos] : 0 ≤ x + y); linarith only [this, hx4, hy_hi]
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hz_le
  have hzη : z ^ η ≤ 3 * Real.exp (K_τ * X ^ (1 - τ) / Real.log X) := by
    have hz_pos : 0 < z := by linarith only [(short_geom hx4 hy_lo hy_hi).1, (short_geom hx4 hy_lo hy_hi).2.1]
    have hz_le : z ≤ 3 * x := by
      unfold z z2; have := Nat.floor_le (by linarith only [hx4, hy_pos] : 0 ≤ x + y); linarith only [this, hx4, hy_hi]
    have h1 := Real.rpow_le_rpow hz_pos.le hz_le hη0.le
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
    have h3p : (3 : ℝ) ^ η ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith only [hη_hi] : η ≤ 1)
    have hxη : x ^ η = Real.exp (K_τ * X ^ (1 - τ) / Real.log X) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1
      dsimp [η, X]
      have hpow : X * X ^ (-τ) = X ^ (1 - τ) := by
        rw [show (1 : ℝ) - τ = 1 + (-τ) by ring, Real.rpow_add hX0_pos, Real.rpow_one]
      rw [show X * (K_τ * X ^ (-τ) / Real.log X) = K_τ * (X * X ^ (-τ)) / Real.log X by ring, hpow]
    rw [hxη] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3p (Real.exp_pos _).le)
  have hη_pow : η ^ (-(1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 : 1 / X ≤ η := (div_le_div_of_nonneg_right (by norm_num) hX0_pos.le).trans hη_lo
    rw [Real.rpow_neg hη0.le]
    have h2 : η⁻¹ ≤ X := by have := inv_anti₀ (div_pos zero_lt_one hX0_pos) h1; rwa [one_div, inv_inv] at this
    rw [← Real.inv_rpow hη0.le]; exact Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hpoly_bd := hPoly X hX_p
  have hsqq : Real.sqrt (q : ℝ) ≤ Real.sqrt (y / Real.sqrt x) := Real.sqrt_le_sqrt hq_le_ysq
  have hsq_xy : Real.sqrt x * Real.sqrt (y / Real.sqrt x) = Real.sqrt y * x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_div hy_pos.le, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le]
    have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [heq]
    have hx_split : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    field_simp [(Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ)).ne']; rw [hx_split]; ring
  have hsm_absorb : Real.sqrt x * (deltaY x y * x ^ (5 / 100 : ℝ)) ≤ Real.sqrt y * x ^ (1 / 4 : ℝ) := by
    unfold deltaY
    have hsqy : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy_pos.le).symm
    have hsq_le : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hy_hi
    have h1 : Real.sqrt x * (y / x * x ^ (5 / 100 : ℝ)) = Real.sqrt y * (Real.sqrt y * x ^ (-(9 / 20 : ℝ))) := by
      conv_lhs => rw [hsqy, Real.sqrt_eq_rpow x]
      have hpow : x ^ (1 / 2 : ℝ) * x ^ (5 / 100 : ℝ) / x = x ^ (-(9 / 20 : ℝ)) := by
        rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1; norm_num
      calc x ^ (1 / 2 : ℝ) * (Real.sqrt y * Real.sqrt y / x * x ^ (5 / 100 : ℝ))
          = Real.sqrt y * (Real.sqrt y * (x ^ (1 / 2 : ℝ) * x ^ (5 / 100 : ℝ) / x)) := by ring
        _ = Real.sqrt y * (Real.sqrt y * x ^ (-(9 / 20 : ℝ))) := by rw [hpow]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg y)
    have h2 : Real.sqrt y * x ^ (-(9 / 20 : ℝ)) ≤ x ^ (1 / 2 : ℝ) * x ^ (-(9 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by rwa [← Real.sqrt_eq_rpow]) (Real.rpow_nonneg hx_pos.le _)
    refine h2.trans ?_
    rw [← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by norm_num)
  have hsum_nn : 0 ≤ ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
      twistedV q d l * Real.sqrt (l : ℝ) *
        (if hl0 : l ≠ 0 then
          haveI : NeZero l := ⟨hl0⟩
          if 0 < (ApAllModuli.primSet l).card then
            (1 / ((ApAllModuli.primSet l).card : ℝ)) *
              ∑ χ ∈ ApAllModuli.primSet l,
                ∫ t : ℝ, ‖KV H v0 ω (SingleModulusHybrid.lineS η t)‖ *
                  ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
          else 0
        else 0) :=
    Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => by
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hh_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
      have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
      refine mul_nonneg (mul_nonneg (twistedV_nonneg hl_pos) (Real.sqrt_nonneg _)) ?_
      split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · exact le_rfl
      · exact le_rfl
  have hpref : (Real.sqrt z / (2 * Real.pi)) * z ^ η ≤
      (Real.sqrt 3 * 3 / (2 * Real.pi)) * Real.sqrt x * Real.exp (K_τ * X ^ (1 - τ) / Real.log X) := by
    have h1 := mul_le_mul (div_le_div_of_nonneg_right hsqz (by positivity : 0 ≤ 2 * Real.pi)) hzη
      (Real.rpow_nonneg (by linarith only [(short_geom hx4 hy_lo hy_hi).1, (short_geom hx4 hy_lo hy_hi).2.1]) η) (by positivity)
    exact h1.trans_eq (by ring)
  set A_main : ℝ := Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)
  have hA_nn : 0 ≤ A_main := add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hE1 : (1 : ℝ) ≤ Real.exp (X ^ (1 - τ) / Real.log X) := Real.one_le_exp (by positivity)
  have hE_rat : (1 : ℝ) ≤ Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X) := Real.one_le_exp (by positivity)
  have hinner_scaled : Real.sqrt x * (2200000 * deltaY x y * x ^ (5 / 100 : ℝ) +
        (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
          (C_v * Real.sqrt (q : ℝ) * (1 + X) + 6 * C_v * Real.sqrt (y / Real.sqrt x) +
            20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X))) ≤
      (2200000 + (C_off + C_st) * (C_v + 6 * C_v + 20)) * A_main *
        Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
    have ht0 : Real.sqrt x * (2200000 * deltaY x y * x ^ (5 / 100 : ℝ)) ≤
        2200000 * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      have h1 : Real.sqrt x * (2200000 * deltaY x y * x ^ (5 / 100 : ℝ)) ≤ 2200000 * (Real.sqrt y * x ^ (1 / 4 : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_left hsm_absorb (by norm_num : (0 : ℝ) ≤ 2200000)]
      have h2 : Real.sqrt y * x ^ (1 / 4 : ℝ) ≤ A_main := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
      have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 2200000 * A_main) (Real.one_le_exp (by positivity : 0 ≤ (C_rat_τ + 1) * X ^ (1 - τ) / Real.log X))
      linarith only [h1, h2, h3]
    have hη_exp : η ^ (-(1 / 4 : ℝ)) * (1 + X) ≤ Real.exp (X ^ (1 - τ) / Real.log X) :=
      (mul_le_mul_of_nonneg_right hη_pow (by positivity)).trans (by linarith only [hpoly_bd])
    have hη_exp1 : η ^ (-(1 / 4 : ℝ)) ≤ Real.exp (X ^ (1 - τ) / Real.log X) :=
      (le_mul_of_one_le_right (Real.rpow_nonneg hη0.le _) (by linarith only [hX_400] : 1 ≤ 1 + X)).trans hη_exp
    have hprod_exp : Real.exp (X ^ (1 - τ) / Real.log X) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X) =
        Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE_le : Real.exp (X ^ (1 - τ) / Real.log X) ≤ Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      apply Real.exp_le_exp.mpr
      have h1 : 1 * X ^ (1 - τ) ≤ (C_rat_τ + 1) * X ^ (1 - τ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hCrat_τ]) (Real.rpow_nonneg hX0_pos.le _)
      rw [one_mul] at h1
      exact div_le_div_of_nonneg_right h1 hlogX_pos.le
    have ht1 : Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (C_v * Real.sqrt (q : ℝ) * (1 + X))) ≤
        C_v * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      have h1 : Real.sqrt x * Real.sqrt (q : ℝ) ≤ A_main :=
        (mul_le_mul_of_nonneg_left hsqq (Real.sqrt_nonneg x)).trans (hsq_xy.le.trans
          (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))))
      calc Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (C_v * Real.sqrt (q : ℝ) * (1 + X)))
          = C_v * (Real.sqrt x * Real.sqrt (q : ℝ)) * (η ^ (-(1 / 4 : ℝ)) * (1 + X)) := by ring
        _ ≤ C_v * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hη_exp.trans hE_le) (by positivity) (by positivity)
    have ht2 : Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (6 * C_v * Real.sqrt (y / Real.sqrt x))) ≤
        6 * C_v * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      have h1 : Real.sqrt x * Real.sqrt (y / Real.sqrt x) ≤ A_main :=
        hsq_xy.le.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)))
      calc Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (6 * C_v * Real.sqrt (y / Real.sqrt x)))
          = 6 * C_v * (Real.sqrt x * Real.sqrt (y / Real.sqrt x)) * η ^ (-(1 / 4 : ℝ)) := by ring
        _ ≤ 6 * C_v * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hη_exp1.trans hE_le) (by positivity) (by positivity)
    have ht3 : Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X))) ≤
        20 * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by
      have h1 : Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) ≤ A_main := le_add_of_nonneg_left (by positivity)
      calc Real.sqrt x * (η ^ (-(1 / 4 : ℝ)) * (20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X)))
          = 20 * (Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)) * (η ^ (-(1 / 4 : ℝ)) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X)) := by ring
        _ ≤ 20 * A_main * (Real.exp (X ^ (1 - τ) / Real.log X) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_right hη_exp1 (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = 20 * A_main * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) := by rw [hprod_exp]
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) (by positivity : 0 ≤ C_off + C_st)
    linarith only [ht0, hcomb]
  have hprod := mul_le_mul hpref hsum_inner hsum_nn (by positivity)
  have hC_exp : Real.exp (K_τ * X ^ (1 - τ) / Real.log X) * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X) ≤
      Real.exp (C * X ^ (1 - τ) / Real.log X) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show K_τ * X ^ (1 - τ) / Real.log X + (C_rat_τ + 1) * X ^ (1 - τ) / Real.log X =
      (K_τ + C_rat_τ + 1) * X ^ (1 - τ) / Real.log X by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hK_τ]) (Real.rpow_nonneg hX0_pos.le _)) hlogX_pos.le
  calc (Real.sqrt z / (2 * Real.pi)) * z ^ η * _
      ≤ (Real.sqrt 3 * 3 / (2 * Real.pi)) * Real.exp (K_τ * X ^ (1 - τ) / Real.log X) *
          (Real.sqrt x * (2200000 * deltaY x y * x ^ (5 / 100 : ℝ) +
            (C_off + C_st) * η ^ (-(1 / 4 : ℝ)) *
              (C_v * Real.sqrt (q : ℝ) * (1 + X) + 6 * C_v * Real.sqrt (y / Real.sqrt x) +
                20 * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) * Real.exp (C_rat_τ * X ^ (1 - τ) / Real.log X)))) :=
        hprod.trans_eq (by ring)
    _ ≤ (Real.sqrt 3 * 3 / (2 * Real.pi)) * Real.exp (K_τ * X ^ (1 - τ) / Real.log X) *
          ((2200000 + (C_off + C_st) * (C_v + 6 * C_v + 20)) * A_main *
            Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X)) :=
        mul_le_mul_of_nonneg_left hinner_scaled (by positivity)
    _ = K * A_main * (Real.exp (K_τ * X ^ (1 - τ) / Real.log X) * Real.exp ((C_rat_τ + 1) * X ^ (1 - τ) / Real.log X)) := by
        dsimp [K]; ring
    _ ≤ K * A_main * Real.exp (C * X ^ (1 - τ) / Real.log X) :=
        mul_le_mul_of_nonneg_left hC_exp (by positivity)

/-- Target 1C-1 — Theorem 1.7 (Dirichlet GRH): fixed-`φ` short-interval exponential sum bound
for `1/2 < φ < 1`, `y = x^φ`. -/
theorem thm1_7_expsum_short_interval_fixed_phi_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (φ : ℝ) (hφ0 : (1 / 2 : ℝ) < φ) (hφ1 : φ < 1) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x α : ℝ, x0 ≤ x →
        let y : ℝ := x ^ φ
        let X : ℝ := Real.log x
        let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
          Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X)
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs := by
  let τ : ℝ := 1 / (3 - 2 * φ)
  have hden_pos : 0 < 3 - 2 * φ := by linarith only [hφ1]
  have hτ_lo : 1 / 2 ≤ τ := by dsimp [τ]; rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith only [hφ0]
  have hτ_hi : τ < 1 := by dsimp [τ]; rw [div_lt_one hden_pos]; linarith only [hφ1]
  have h1mτ : 1 - τ = (2 - 2 * φ) / (3 - 2 * φ) := by dsimp [τ]; field_simp [hden_pos.ne']; ring
  obtain ⟨C1, K1, x1, hC1, hK1, hx1, hM⟩ := short_interval_master_tau hGRH false hτ_lo hτ_hi
  obtain ⟨C2, K2, x2, hC2, hK2, hx2, hL⟩ := short_interval_master_tau hGRH true hτ_lo hτ_hi
  refine ⟨max C1 C2, 2 * max K1 K2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..),
    by positivity, hx1.trans (le_max_left ..), ?_⟩
  intro x α hx y X rhs
  have hx_e2 : Real.exp 2 ≤ x := hx1.trans ((le_max_left ..).trans hx)
  have hx1_le : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_e2
  have hx_pos : 0 < x := by linarith only [hx1_le]
  have hX_ge2 : (2 : ℝ) ≤ X := by have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX_ge2])
  have hy_lo : Real.sqrt x ≤ y := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1_le hφ0.le
  have hy_hi : y ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1_le hφ1.le
  have hbal : Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) = Real.sqrt y * x ^ (1 / 4 : ℝ) := by
    dsimp [y]
    rw [Real.sqrt_eq_rpow x, Real.sqrt_eq_rpow (x ^ φ), ← Real.rpow_sub hx_pos, ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    congr 1; dsimp [τ]; field_simp [hden_pos.ne']; ring
  have hmono : ∀ C' K' : ℝ, C' ≤ max C1 C2 → K' ≤ max K1 K2 →
      K' * (Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)) *
        Real.exp (C' * X ^ (1 - τ) / Real.log X) ≤ rhs := by
    intro C' K' hC' hK'
    rw [hbal, h1mτ]
    have h1 : K' * (Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt y * x ^ (1 / 4 : ℝ)) *
          Real.exp (C' * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X) ≤
        max K1 K2 * (Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt y * x ^ (1 / 4 : ℝ)) *
          Real.exp (max C1 C2 * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hK' (by positivity))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (by linarith only [hX_ge2]) ((2 - 2 * φ) / (3 - 2 * φ))))
          hlogX_pos.le))
        (Real.exp_pos _).le (by positivity)
    exact h1.trans_eq (by dsimp [rhs]; ring)
  refine ⟨?_, ?_⟩
  · have h1 := hM x y α ((le_max_left ..).trans hx) hy_lo hy_hi
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (hmono C1 K1 (le_max_left ..) (le_max_left ..))
  · have h2 := hL x y α ((le_max_right ..).trans hx) hy_lo hy_hi
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (hmono C2 K2 (le_max_right ..) (le_max_right ..))

/-- Target 1C-2 — Theorem 1.7 (Dirichlet GRH): uniform short-interval exponential sum bound
for all `√x ≤ y ≤ x` and all `α : ℝ`. -/
theorem thm1_7_expsum_short_interval_uniform_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x y α : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
          Real.exp (C * Real.sqrt X / Real.log X)
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs := by
  obtain ⟨C1, K1, x1, hC1, hK1, hx1, hM⟩ := short_interval_master_tau hGRH false (τ := 1 / 2) le_rfl (by norm_num)
  obtain ⟨C2, K2, x2, hC2, hK2, hx2, hL⟩ := short_interval_master_tau hGRH true (τ := 1 / 2) le_rfl (by norm_num)
  refine ⟨max C1 C2, 2 * max K1 K2, max x1 x2, lt_of_lt_of_le hC1 (le_max_left ..),
    by positivity, hx1.trans (le_max_left ..), ?_⟩
  intro x y α hx hy_lo hy_hi X rhs
  have hx_e2 : Real.exp 2 ≤ x := hx1.trans ((le_max_left ..).trans hx)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  have hX_ge2 : (2 : ℝ) ≤ X := by have := Real.log_le_log (Real.exp_pos 2) hx_e2; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX_ge2])
  have hsq_le : Real.sqrt x ≤ Real.sqrt y * x ^ (1 / 4 : ℝ) := by
    have h1 : x ^ (1 / 4 : ℝ) ≤ Real.sqrt y := by
      have ha := Real.sqrt_le_sqrt hy_lo
      rwa [Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at ha
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (1 / 4 : ℝ))
    refine (le_of_eq ?_).trans h2
    rw [Real.sqrt_eq_rpow x, ← Real.rpow_add hx_pos]; norm_num
  have hmono : ∀ C' K' : ℝ, C' ≤ max C1 C2 → K' ≤ max K1 K2 →
      K' * (Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt x * (x ^ (3 / 2 : ℝ) / y) ^ ((1 / 2 : ℝ) - 1 / 2)) *
        Real.exp (C' * X ^ (1 - (1 / 2 : ℝ)) / Real.log X) ≤ rhs := by
    intro C' K' hC' hK'
    rw [sub_self, Real.rpow_zero, mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsum : Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt x ≤ 2 * (Real.sqrt y * x ^ (1 / 4 : ℝ)) := by linarith only [hsq_le]
    have h1 : K' * (Real.sqrt y * x ^ (1 / 4 : ℝ) + Real.sqrt x) *
          Real.exp (C' * Real.sqrt X / Real.log X) ≤
        max K1 K2 * (2 * (Real.sqrt y * x ^ (1 / 4 : ℝ))) *
          Real.exp (max C1 C2 * Real.sqrt X / Real.log X) :=
      mul_le_mul (mul_le_mul hK' hsum (by positivity) (by positivity))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg X)) hlogX_pos.le))
        (Real.exp_pos _).le (by positivity)
    exact h1.trans_eq (by dsimp [rhs]; ring)
  refine ⟨?_, ?_⟩
  · have h1 := hM x y α ((le_max_left ..).trans hx) hy_lo hy_hi
    simp only [ApAllModuli.arithCoeff, Bool.false_eq_true, ite_false] at h1
    exact h1.trans (hmono C1 K1 (le_max_left ..) (le_max_left ..))
  · have h2 := hL x y α ((le_max_right ..).trans hx) hy_lo hy_hi
    simp only [ApAllModuli.arithCoeff, ite_true] at h2
    exact h2.trans (hmono C2 K2 (le_max_right ..) (le_max_right ..))

/-- Target 1C-3 — Theorem 1.7 (Dirichlet GRH): uniform `o(y)` cancellation down to
`y ≥ √x exp(A √X / log X)` for any fixed `A > 2C`. -/
theorem thm1_7_expsum_short_interval_littleO_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 * C < A → ∀ ε : ℝ, 0 < ε →
      ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
        ∀ x y α : ℝ, x0 ≤ x →
          Real.sqrt x * Real.exp (A * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤ y →
          y ≤ x →
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y ∧
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y := by
  obtain ⟨C, K, x0_u, hC, hK, hx0_u, hU⟩ := thm1_7_expsum_short_interval_uniform_grh hGRH
  refine ⟨C, hC, fun A hA ε hε => ?_⟩
  set δ : ℝ := A / 2 - C
  have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hA]
  set M_req : ℝ := max 1 (Real.log (K / ε) / δ)
  let X0 : ℝ := max 400 ((4 * M_req) ^ 4)
  refine ⟨max x0_u (Real.exp X0), hx0_u.trans (le_max_left ..), fun x y α hx hy_lo hy_hi => ?_⟩
  have hx_u : x0_u ≤ x := (le_max_left ..).trans hx
  have hx_e2 : Real.exp 2 ≤ x := hx0_u.trans hx_u
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_e2
  set X : ℝ := Real.log x
  have hX_ge : X0 ≤ X := by
    have := Real.log_le_log (Real.exp_pos X0) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
  have hX_400 : (400 : ℝ) ≤ X := (le_max_left ..).trans hX_ge
  have hX_M : (4 * M_req) ^ 4 ≤ X := (le_max_right ..).trans hX_ge
  have hX0_pos : 0 < X := by linarith only [hX_400]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX_400])
  have hA_pos : 0 < A := by linarith only [hA, hC]
  have hy_sqrt : Real.sqrt x ≤ y :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg x) (Real.one_le_exp (by positivity))).trans hy_lo
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr hx_pos) hy_sqrt
  have hEX_ge : M_req ≤ Real.sqrt X / Real.log X := by
    have hlog_le : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hX0_pos] at h1; linarith only [h1]
    have h4M_le : 4 * M_req ≤ X ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_M (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((4 * M_req) ^ 4) ^ (1 / 4 : ℝ) = 4 * M_req := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith only [h1, h2]
    rw [le_div_iff₀ hlogX_pos]
    have hmul := mul_le_mul_of_nonneg_right h4M_le (Real.rpow_nonneg hX0_pos.le (1 / 4 : ℝ))
    rw [← Real.rpow_add hX0_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hmul
    have h3 : M_req * Real.log X ≤ M_req * (4 * X ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith only [h3, hmul]
  have hKexp_le : K * Real.exp (-(δ * (Real.sqrt X / Real.log X))) ≤ ε := by
    have h1 : Real.log (K / ε) ≤ δ * (Real.sqrt X / Real.log X) := by
      have ha : Real.log (K / ε) / δ ≤ M_req := le_max_right ..
      exact (div_le_iff₀ hδ0).mp (ha.trans hEX_ge) |>.trans_eq (by ring)
    have h2 : K / ε ≤ Real.exp (δ * (Real.sqrt X / Real.log X)) := by
      rw [← Real.exp_log (div_pos hK hε)]; exact Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h3 := (div_le_iff₀ hε).mp h2
    linarith only [h3]
  have hratio : Real.sqrt y * x ^ (1 / 4 : ℝ) ≤ y * Real.exp (-(A / 2 * (Real.sqrt X / Real.log X))) := by
    have h1 : Real.sqrt (Real.sqrt x * Real.exp (A * Real.sqrt X / Real.log X)) ≤ Real.sqrt y :=
      Real.sqrt_le_sqrt hy_lo
    rw [Real.sqrt_mul (Real.sqrt_nonneg x), Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x,
      ← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul] at h1
    have h2 : x ^ (1 / 4 : ℝ) ≤ Real.sqrt y * Real.exp (-(A / 2 * (Real.sqrt X / Real.log X))) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(A / 2 * (Real.sqrt X / Real.log X)))).le
      rw [mul_assoc, ← Real.exp_add, show A * Real.sqrt X / Real.log X * (1 / 2) + -(A / 2 * (Real.sqrt X / Real.log X)) = 0 by ring,
        Real.exp_zero, mul_one] at hm
      exact hm
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg y)
    refine h3.trans_eq ?_
    rw [← mul_assoc, Real.mul_self_sqrt hy_pos.le]
  have hrhs_le : K * Real.sqrt y * x ^ (1 / 4 : ℝ) * Real.exp (C * Real.sqrt X / Real.log X) ≤ ε * y := by
    calc K * Real.sqrt y * x ^ (1 / 4 : ℝ) * Real.exp (C * Real.sqrt X / Real.log X)
        = K * (Real.sqrt y * x ^ (1 / 4 : ℝ)) * Real.exp (C * Real.sqrt X / Real.log X) := by ring
      _ ≤ K * (y * Real.exp (-(A / 2 * (Real.sqrt X / Real.log X)))) * Real.exp (C * Real.sqrt X / Real.log X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hK.le) (Real.exp_pos _).le
      _ = (K * Real.exp (-(δ * (Real.sqrt X / Real.log X)))) * y := by
          rw [show K * (y * Real.exp (-(A / 2 * (Real.sqrt X / Real.log X)))) * Real.exp (C * Real.sqrt X / Real.log X) =
            K * (Real.exp (-(A / 2 * (Real.sqrt X / Real.log X))) * Real.exp (C * Real.sqrt X / Real.log X)) * y by ring,
            ← Real.exp_add]
          congr 3; dsimp [δ]; ring
      _ ≤ ε * y := mul_le_mul_of_nonneg_right hKexp_le hy_pos.le
  obtain ⟨h1, h2⟩ := hU x y α hx_u hy_sqrt hy_hi
  exact ⟨h1.trans hrhs_le, h2.trans hrhs_le⟩

end ExpsumShortInterval

/-! ### Top-level bundled theorem (`Conjectures.NegMoments.ExpsumShortIntervalGrhClosure`) -/

theorem Conjectures.NegMoments.ExpsumShortIntervalGrhClosure :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      (∀ φ : ℝ, (1 / 2 : ℝ) < φ → φ < 1 →
        ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
          ∀ x α : ℝ, x0 ≤ x →
            let y : ℝ := x ^ φ
            let X : ℝ := Real.log x
            let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
              Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X)
            ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
              ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
            ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
              ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs) ∧
      (∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
        ∀ x y α : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
          let X : ℝ := Real.log x
          let rhs : ℝ := K * Real.sqrt y * x ^ (1 / 4 : ℝ) *
            Real.exp (C * Real.sqrt X / Real.log X)
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs ∧
          ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ rhs) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 * C < A → ∀ ε : ℝ, 0 < ε →
        ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
          ∀ x y α : ℝ, x0 ≤ x →
            Real.sqrt x * Real.exp (A * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤ y →
            y ≤ x →
            ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
              ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y ∧
            ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊,
              ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ ε * y)) :=
  fun hGRH =>
    ⟨fun φ hφ0 hφ1 => ExpsumShortInterval.thm1_7_expsum_short_interval_fixed_phi_grh hGRH φ hφ0 hφ1,
     ExpsumShortInterval.thm1_7_expsum_short_interval_uniform_grh hGRH,
     ExpsumShortInterval.thm1_7_expsum_short_interval_littleO_grh hGRH⟩


