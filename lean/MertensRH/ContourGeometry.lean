import MertensRH.HFunction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Pointwise contour geometry and the Euler--Maclaurin disk. -/
namespace MertensRH

theorem top_edge_exponent {r L : ℝ} (hr : 0 < r) (hL : 4 * (1 + r / 2) ≤ L) :
    -(1 / 2 : ℝ) + (1 + r / 2) / L ≤ -(1 / 4 : ℝ) := by
  have hp : 0 < L := by linarith only [hr, hL]
  have h : (1 + r / 2) / L ≤ (1 / 4 : ℝ) :=
    (div_le_iff₀ hp).mpr (by linarith only [hL])
  linarith only [h]

theorem top_edge_split {r L x : ℝ} (hr : 0 < r)
    (hL : 4 * (1 + r / 2) ≤ L) (hx : 1 ≤ x) :
    x ^ (-(1 / 2 : ℝ) + (1 + r / 2) / L) ≤ x ^ (-(1 / 4 : ℝ)) ∧
      x ^ (-(1 / 4 : ℝ)) ≤ 1 := by
  exact ⟨Real.rpow_le_rpow_of_exponent_le hx (top_edge_exponent hr hL),
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)⟩

theorem zero_free_disk_geometry {s : ℂ} (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ)) :
    (1 / 4 : ℝ) ≤ s.re ∧ ‖s‖ ≤ (7 / 4 : ℝ) ∧ ‖s + 1‖ ≤ (11 / 4 : ℝ) := by
  have hre := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)).1
  simp only [Complex.sub_re, Complex.one_re] at hre
  have hn : ‖s‖ ≤ (7 / 4 : ℝ) := calc
    ‖s‖ = ‖(s - 1) + 1‖ := by congr 1; ring
    _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 7 / 4 := by norm_num; linarith only [hs]
  refine ⟨by linarith only [hre], hn, ?_⟩
  calc
    ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 11 / 4 := by norm_num; linarith only [hn]

theorem euler_maclaurin_numeric {s : ℂ} (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ)) :
    1 / 2 + ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1)) ≤ (29 / 30 : ℝ) := by
  obtain ⟨hre, hn, hn1⟩ := zero_free_disk_geometry hs
  have hd : (15 : ℝ) ≤ 12 * (s.re + 1) := by linarith only [hre]
  have hm : ‖s * (s + 1)‖ ≤ (77 / 16 : ℝ) := by
    rw [norm_mul]
    nlinarith only [mul_le_mul hn hn1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 4)]
  have hf : ‖s * (s + 1)‖ / (12 * (s.re + 1)) ≤ (77 / 16 : ℝ) / 15 :=
    div_le_div₀ (by norm_num) hm (by norm_num) hd
  linarith only [hf, hn]

theorem euler_maclaurin_disk_bound {s ζval : ℂ}
    (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ))
    (hEM : ‖ζval - (s - 1)⁻¹‖ ≤
      1 / 2 + ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) :
    ‖(s - 1) * (ζval - (s - 1)⁻¹)‖ ≤ (29 / 40 : ℝ) := by
  rw [norm_mul]
  have hb := hEM.trans (euler_maclaurin_numeric hs)
  nlinarith only [mul_le_mul hs hb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 4)]

theorem euler_maclaurin_zero_free {s ζval : ℂ}
    (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ)) (hne : s ≠ 1)
    (hEM : ‖ζval - (s - 1)⁻¹‖ ≤
      1 / 2 + ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) :
    (s - 1) * ζval ≠ 0 := by
  have hb := euler_maclaurin_disk_bound hs hEM
  have hid : (s - 1) * (ζval - (s - 1)⁻¹) = (s - 1) * ζval - 1 := by
    rw [mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  rw [hid] at hb
  intro hzero
  rw [hzero] at hb
  norm_num at hb

/-- The sole analytic input for this disk argument, including the removable center. -/
structure EulerMaclaurinInputs (ζ G : ℂ → ℂ) : Prop where
  center : G 1 = 1
  off_center : ∀ s, s ≠ 1 → G s = (s - 1) * ζ s
  remainder : ∀ s, ‖s - 1‖ ≤ (3 / 4 : ℝ) → s ≠ 1 →
    ‖ζ s - (s - 1)⁻¹‖ ≤
      1 / 2 + ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))

theorem disk_G_ne_zero {ζ G : ℂ → ℂ} (h : EulerMaclaurinInputs ζ G)
    {s : ℂ} (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ)) : G s ≠ 0 := by
  by_cases he : s = 1
  · simpa only [he, h.center] using (one_ne_zero : (1 : ℂ) ≠ 0)
  · rw [h.off_center s he]
    exact euler_maclaurin_zero_free hs he (h.remainder s hs he)

theorem euler_maclaurin_model :
    EulerMaclaurinInputs (fun s : ℂ => (s - 1)⁻¹) (fun _ => 1) := by
  constructor
  · rfl
  · intro s hs
    exact (mul_inv_cancel₀ (sub_ne_zero.mpr hs)).symm
  · intro s hs _
    rw [sub_self, norm_zero]
    have hre := (zero_free_disk_geometry hs).1
    have hd : 0 ≤ 12 * (s.re + 1) := by linarith only [hre]
    positivity

theorem hankel_exponent_lt : (1 / 2 : ℝ) + (1 / 2) * Real.log (2 / 3 : ℝ) < 0.30 := by
  have hlog : Real.log (2 / 3 : ℝ) < -(2 / 5 : ℝ) := by
    have he : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 2 / 5)
        (by norm_num : (2 / 5 : ℝ) ≤ 1) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ] at hb
      linarith only [hb]
    have h' := Real.log_lt_log (Real.exp_pos (2 / 5 : ℝ)) he
    rw [Real.log_exp] at h'
    have hi : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_inv]; congr 1; norm_num
    rw [hi]
    linarith only [h']
  linarith only [hlog]

theorem hankel_sign : -Real.sin (Real.pi * (1 / 2 : ℝ)) / Real.pi = -1 / Real.pi ∧
    -1 / Real.pi < 0 := by
  constructor
  · rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · exact div_neg_of_neg_of_pos (by norm_num) Real.pi_pos

end MertensRH
