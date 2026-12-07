import Mathlib
import Conjectures.NegMoments.PrimitiveCharGramIdentity

open MeasureTheory Set FourierTransform
open scoped Convolution

namespace Conjectures.NegMoments.FejerFourierHybridIdentity_aux

private noncomputable def box : ℝ → ℂ := (Icc (-1) 1).indicator (fun _ => 1)

private lemma int_box : Integrable box :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma fourier_box (w : ℝ) : 𝓕 box w = 2 * (Real.sinc (2 * Real.pi * w) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [box, smul_eq_mul, ← indicator_mul_right _ (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I)), mul_one,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let c := -2 * Real.pi * w
  change (∫ v in (-1 : ℝ)..1, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I)) = _
  by_cases hw : w = 0
  · simp [hw]
    norm_num
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (by positivity) hw
  have he (v : ℝ) : -2 * Real.pi * v * w = v * c := by dsimp [c]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp (t * Complex.I)) hc]
  simp only [neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul,
    Complex.ofReal_inv]
  have hs : Real.sinc c = Real.sinc (2 * Real.pi * w) := by
    rw [show c = -(2 * Real.pi * w) by dsimp [c]; ring, Real.sinc_neg]
  rw [hs]
  field_simp [show (c : ℂ) ≠ 0 by exact_mod_cast hc]

private noncomputable def tent (x : ℝ) : ℂ := (max 0 (2 - |x|) : ℝ)

private lemma box_conv : box ⋆[ContinuousLinearMap.mul ℂ ℂ] box = tent := by
  funext x
  change (∫ y, box y * box (x - y)) = _
  let s := Icc (max (-1) (x-1)) (min 1 (x+1))
  have hi (y : ℝ) : box y * box (x-y) = s.indicator (fun _ => (1 : ℂ)) y := by
    simp only [box, indicator_apply, mem_Icc, s, max_le_iff, le_min_iff]
    split_ifs <;> norm_num <;> grind
  simp_rw [hi]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  simp only [Complex.real_smul, mul_one, tent]
  congr 1
  grind [abs_le', abs_of_nonneg, abs_of_nonpos]

private lemma sinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h₁ : Real.sinc x ^ 2 ≤ 1 := by
    nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
  have h₂ : (Real.sinc x * x) ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  nlinarith

private lemma ft_tent : 𝓕 tent = fun w : ℝ => (4 : ℂ) * ↑(Real.sinc (2 * Real.pi * w) ^ 2) := by
  funext w
  rw [← box_conv, Real.fourier_mul_convolution_eq int_box int_box, fourier_box]
  push_cast
  ring

private noncomputable def win (x : ℝ) := Real.sinc (x / 4) ^ 2

private lemma win_int : Integrable win := by
  unfold win
  simpa [div_eq_mul_inv, mul_comm] using sinc_int.comp_mul_left' (by norm_num : (4 : ℝ)⁻¹ ≠ 0)

private noncomputable def osc (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private lemma norm_osc (x : ℝ) : ‖osc x‖ = 1 := by simp [osc]

private lemma win_transform (k : ℝ) :
    (∫ u : ℝ, osc (u*k) * (win u : ℂ)) = ↑(4 * Real.pi * max 0 (1-2*|k|)) := by
  have ht : Integrable tent := by
    rw [← box_conv]
    exact int_box.integrable_convolution _ int_box
  have hf : Integrable (𝓕 tent) := by
    rw [ft_tent]
    exact ((sinc_int.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).ofReal).const_mul _
  have hc : Continuous tent := by unfold tent; fun_prop
  have h := ht.fourierInv_fourier_eq hf (hc.continuousAt (x := 4*k))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, ft_tent] at h
  let f (u : ℝ) := osc (u*k) * (win u : ℂ)
  have he (v : ℝ) : Complex.exp (↑(-2 * Real.pi * v * -(4*k)) * Complex.I) •
      ((4 : ℂ) * ↑(Real.sinc (2 * Real.pi * v) ^ 2)) = 4 * f ((8 * Real.pi) * v) := by
    simp only [smul_eq_mul, f, osc, win]
    rw [show -2 * Real.pi * v * -(4*k) = 8*Real.pi*v*k by ring,
      show 8*Real.pi*v/4 = 2*Real.pi*v by ring]
    ring
  simp_rw [he] at h
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (by positivity),
    Complex.real_smul] at h
  change ∫ u, f u = _
  have ha : max 0 (2 - |4*k|) = 2 * max 0 (1-2*|k|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
    grind
  simp only [tent, ha, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] at h ⊢
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero] at h
  linear_combination h / 4

private lemma osc_add (x y : ℝ) : osc (x+y) = osc x * osc y := by
  simp [osc, add_mul, Complex.exp_add]

private lemma osc_star (x : ℝ) : star (osc x) = osc (-x) := by
  simp [osc, ← Complex.exp_conj]

private lemma nat_wave (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) = osc (-t * Real.log n) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
    ← Complex.natCast_log]
  unfold osc
  push_cast
  ring_nf

private lemma shift_scale (f : ℝ → ℝ) (B tc : ℝ) (hB : 0 < B) :
    (∫ t : ℝ, f t) = B * ∫ u : ℝ, f (B*u+tc) := by
  rw [Measure.integral_comp_mul_left (fun t => f (t+tc)), integral_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hB), smul_eq_mul]
  field_simp

private lemma pair_int (z : ℂ) (k : ℝ) :
    Integrable (fun u => win u * (z * osc (u*k)).re) := by
  apply win_int.mul_bdd (c := ‖z‖) (by unfold osc; fun_prop)
  filter_upwards with u
  simpa [norm_mul, norm_osc] using Complex.abs_re_le_norm (z * osc (u*k))

private lemma pair_eval (z : ℂ) (k : ℝ) :
    (∫ u : ℝ, win u * (z * osc (u*k)).re) =
      (4 * Real.pi * max 0 (1-2*|k|)) * z.re := by
  have hi : Integrable (fun u : ℝ => osc (u*k) * (win u : ℂ)) := by
    apply win_int.ofReal.bdd_mul (c := 1) (by unfold osc; fun_prop)
    simp [norm_osc]
  have hh := integral_re (hi.const_mul z)
  change (∫ u : ℝ, (z * (osc (u*k) * (win u : ℂ))).re) = _ at hh
  rw [integral_const_mul, win_transform] at hh
  simpa [← mul_assoc, Complex.mul_re, mul_comm] using hh

private lemma sum_int (S : Finset ℕ) (c : ℕ → ℂ) (l : ℕ → ℝ) :
    Integrable (fun u : ℝ => win u * ‖∑ n ∈ S, c n * osc (u*l n)‖ ^ 2) := by
  apply win_int.mul_bdd (c := (∑ n ∈ S, ‖c n‖)^2) (by unfold osc; fun_prop)
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa [norm_mul, norm_osc] using norm_sum_le S (fun n => c n * osc (u*l n))

end Conjectures.NegMoments.FejerFourierHybridIdentity_aux

open Conjectures.NegMoments.FejerFourierHybridIdentity_aux

theorem Conjectures.NegMoments.FejerFourierHybridIdentity :
    open MeasureTheory in letI := Classical.propDecidable; ∀ (q : ℕ) (B tc : ℝ) (S : Finset ℕ) (a : ℕ → ℂ), 1 ≤ q → 1 ≤ B → (∀ n ∈ S, 1 ≤ n ∧ Nat.Coprime n q) → let W (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2; let gramEntry (m n : ℕ) : ℝ := ∑ d ∈ q.divisors, if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (q / d) : ℝ) * (Nat.totient d : ℝ) else 0; let fejerMult (m n : ℕ) : ℝ := max 0 (1 - 2 * B * |Real.log ((n : ℝ) / (m : ℝ))|); (1 / (4 * Real.pi * B)) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), ∫ t : ℝ, W ((t - tc) / B) * ‖∑ n ∈ S, a n * χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) = ∑ m ∈ S, ∑ n ∈ S, (gramEntry m n * fejerMult m n) * ((a m * ((m : ℂ) ^ (-(tc : ℂ) * Complex.I))) * star (a n * ((n : ℂ) ^ (-(tc : ℂ) * Complex.I)))).re := by
  classical
  intro q B tc S a hq hB hS W G M
  have hB' : 0 < B := by linarith
  have hW (u : ℝ) : W u = win u := by
    by_cases hu : u = 0 <;> simp [W, win, Real.sinc, hu]
  let P := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  let c (n : ℕ) := a n * (n : ℂ) ^ (-(tc : ℂ)*Complex.I)
  let l (n : ℕ) := -B * Real.log n
  let v (u : ℝ) (n : ℕ) := c n * osc (u*l n)
  let N (χ : DirichletCharacter ℂ q) (u : ℝ) :=
    ‖∑ n ∈ S, v u n * χ (n : ZMod q)‖ ^ 2
  let K (m n : ℕ) (u : ℝ) := win u * ((c m * star (c n)) * osc (u*(l m-l n))).re
  have hleft (χ : DirichletCharacter ℂ q) :
      (∫ t : ℝ, W ((t-tc)/B) *
        ‖∑ n ∈ S, a n * χ (n : ZMod q) * (n : ℂ)^(-(t : ℂ)*Complex.I)‖^2) =
        B * ∫ u : ℝ, win u * N χ u := by
    rw [shift_scale _ B tc hB']
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    rw [show (B*u+tc-tc)/B = u by field_simp; ring, hW]
    unfold N
    congr 3
    apply Finset.sum_congr rfl
    intro n hn
    simp only [v, c, nat_wave n (hS n hn).1]
    rw [show -(B*u+tc)*Real.log n = -tc*Real.log n + u*l n by dsimp [l]; ring, osc_add]
    ring
  have hiN (χ : DirichletCharacter ℂ q) : Integrable (fun u => win u * N χ u) := by
    simpa only [N, v, mul_right_comm (c _) (osc _) _] using
      sum_int S (fun n => c n * χ (n : ZMod q)) l
  have hiK (m n : ℕ) : Integrable (fun u => G m n * K m n u) :=
    (pair_int _ _).const_mul _
  have hgram (u : ℝ) :
      (∑ χ ∈ P, win u * N χ u) = ∑ m ∈ S, ∑ n ∈ S, G m n * K m n u := by
    rw [← Finset.mul_sum]
    have hg := Conjectures.NegMoments.PrimitiveCharGramIdentity q S (v u) hq
      (fun n hn => (hS n hn).2)
    change (∑ χ ∈ P, N χ u) = ∑ m ∈ S, ∑ n ∈ S, G m n * (v u m * star (v u n)).re at hg
    rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : v u m * star (v u n) = (c m * star (c n)) * osc (u*(l m-l n)) := by
      rw [show u*(l m-l n) = u*l m + -(u*l n) by ring, osc_add]
      simp only [v, star_mul, osc_star]
      ring
    rw [he]
    dsimp only [K]
    ring
  have hswap :
      (∑ χ ∈ P, ∫ u : ℝ, win u * N χ u) =
        ∑ m ∈ S, ∑ n ∈ S, G m n * ∫ u : ℝ, K m n u := by
    rw [← integral_finsetSum _ (fun χ _ => hiN χ)]
    simp_rw [hgram]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hiK m n))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => hiK m n)]
    simp only [integral_const_mul]
  simp_rw [hleft]
  change _ * (∑ χ ∈ P, B * ∫ u : ℝ, win u * N χ u) = _
  rw [← Finset.mul_sum, hswap, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (hS m hm).1; omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := (hS n hn).1; omega)
  have hd : l m - l n = B * Real.log ((n : ℝ)/(m : ℝ)) := by
    rw [Real.log_div hn' hm']; dsimp [l]; ring
  dsimp only [K]
  rw [pair_eval, hd, abs_mul, abs_of_pos hB']
  simp only [M, c]
  rw [← mul_assoc 2 B]
  field_simp
