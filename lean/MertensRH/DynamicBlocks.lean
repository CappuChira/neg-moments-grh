import MertensRH.HFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Author: Anon. Least successful integer bandwidth; no upper bound on y. -/
namespace MertensRH
open Filter

noncomputable def blockCriterion (a y V : ℝ) (J : ℕ) : Prop :=
  4 ≤ J ∧ 2 ≤ (J : ℝ) - H (Real.exp (-a) * y * J / V)

theorem exists_blockCriterion (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V) :
    ∃ J : ℕ, blockCriterion a y V J := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 4 (2 + H (Real.exp (-a) * y * 4 / V)))
  have h4 : (4 : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
  have ht := lt_of_le_of_lt (le_max_right _ _) hJ
  have hp : 0 < Real.exp (-a) * y * 4 / V := by positivity
  have hb : Real.exp (-a) * y * 4 / V < Real.exp (-a) * y * J / V := by
    gcongr
  refine ⟨J, ?_, ?_⟩
  · exact_mod_cast h4.le
  · have hh : H (Real.exp (-a) * y * J / V) < H (Real.exp (-a) * y * 4 / V) :=
      H_strictAnti hp (lt_trans hp hb) hb
    linarith only [hh, ht]

noncomputable def leastJ (a y V : ℝ) (hy : 0 < y) (hV : 0 < V) : ℕ :=
  by
    classical
    exact Nat.find (exists_blockCriterion a hy hV)

theorem leastJ_spec (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V) :
    blockCriterion a y V (leastJ a y V hy hV) :=
  by
    classical
    exact Nat.find_spec (exists_blockCriterion a hy hV)

theorem leastJ_min (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    {j : ℕ} (hj : j < leastJ a y V hy hV) : ¬blockCriterion a y V j :=
  by
    classical
    exact Nat.find_min (exists_blockCriterion a hy hV) hj

theorem leastJ_eq_four (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hsmall : V ≤ Real.exp (-a) * y) : leastJ a y V hy hV = 4 := by
  classical
  have harg : (4 : ℝ) ≤ Real.exp (-a) * y * 4 / V := by
    apply (le_div_iff₀ hV).mpr
    nlinarith only [hsmall]
  have hh : H (Real.exp (-a) * y * 4 / V) ≤ H 4 :=
    H_strictAnti.antitoneOn (by norm_num) (show 0 < Real.exp (-a) * y * 4 / V by linarith only [harg]) harg
  have hs : blockCriterion a y V 4 := ⟨le_rfl, by linarith only [hh, H_four_lt]⟩
  exact le_antisymm (Nat.find_min' (exists_blockCriterion a hy hV) hs)
    (leastJ_spec a hy hV).1

theorem dynamic_previous (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hJ : 4 < leastJ a y V hy hV) :
    Real.exp (-a) * y * ((leastJ a y V hy hV : ℝ) - 1) / V <
      H ((leastJ a y V hy hV : ℝ) - 3) := by
  let J := leastJ a y V hy hV
  have hprev : 4 ≤ J - 1 := by omega
  have hfail := leastJ_min a hy hV (j := J - 1) (by omega)
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J)]; norm_num
  have hf : (J : ℝ) - 3 < H (Real.exp (-a) * y * ((J : ℝ) - 1) / V) := by
    by_contra! hn
    apply hfail
    refine ⟨hprev, ?_⟩
    rw [hcast]
    linarith only [hn]
  have hJreal : (4 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : 0 < (J : ℝ) - 1 := by linarith only [hJreal]
  have hu : 0 < Real.exp (-a) * y * ((J : ℝ) - 1) / V := by positivity
  have hh : H (H (Real.exp (-a) * y * ((J : ℝ) - 1) / V)) < H ((J : ℝ) - 3) :=
    H_strictAnti (show 0 < (J : ℝ) - 3 by linarith only [hJreal]) (H_pos hu) hf
  rw [H_involutive hu] at hh
  exact hh

theorem dynamic_H_upper {J : ℕ} (hJ : 4 < J) :
    H ((J : ℝ) - 3) ≤ Real.exp (3 - J) / (1 - Real.exp (-2)) := by
  have hJ5 : (5 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  have he : Real.exp (-((J : ℝ) - 3)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith only [hJ5])
  calc
    H ((J : ℝ) - 3) ≤ Real.exp (-((J : ℝ) - 3)) /
        (1 - Real.exp (-((J : ℝ) - 3))) := H_le_exp_div (by linarith only [hJ5])
    _ ≤ Real.exp (-((J : ℝ) - 3)) / (1 - Real.exp (-2)) := by
      apply div_le_div_of_nonneg_left (Real.exp_nonneg _) hp
      linarith only [he]
    _ = Real.exp (3 - J) / (1 - Real.exp (-2)) := by congr 2; ring

noncomputable def bandwidthConstant (C0 : ℝ) : ℝ :=
  (5 / 4) * (Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0)

theorem dynamic_bandwidth (a : ℝ) {y V C0 : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hVmax : V ≤ 2 * C0 * y) (hJ : 4 < leastJ a y V hy hV) :
    (leastJ a y V hy hV : ℝ) * Real.exp (leastJ a y V hy hV) ≤
      bandwidthConstant C0 * Real.exp a := by
  let J := leastJ a y V hy hV
  have hJ5 : (5 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  have hp := (dynamic_previous a hy hV hJ).le.trans (dynamic_H_upper hJ)
  have hp' := (div_le_div_iff₀ hV hd).mp hp
  have hm := mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg (J : ℝ))
  have hex : Real.exp (3 - (J : ℝ)) * Real.exp J = Real.exp 3 := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (-a) * y * ((J : ℝ) - 1) *
      (1 - Real.exp (-2)) * Real.exp J ≤ Real.exp 3 * V := by
    calc
      _ ≤ Real.exp (3 - (J : ℝ)) * V * Real.exp J := hm
      _ = Real.exp 3 * V := by linear_combination V * hex
  have hmain : y * ((J : ℝ) - 1) * Real.exp J * (1 - Real.exp (-2)) ≤
      Real.exp 3 * V * Real.exp a :=
    (div_le_iff₀ (Real.exp_pos a)).mp (by
      simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hbase : ((J : ℝ) - 1) * Real.exp J ≤
      (Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hy hd)).mp
    calc
      ((J : ℝ) - 1) * Real.exp J * (y * (1 - Real.exp (-2))) ≤
          Real.exp 3 * V * Real.exp a := by convert hmain using 1; ring
      _ ≤ Real.exp 3 * (2 * C0 * y) * Real.exp a := by gcongr
      _ = ((Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a) *
          (y * (1 - Real.exp (-2))) := by field_simp

  calc
    (J : ℝ) * Real.exp J ≤ (5 / 4) * (((J : ℝ) - 1) * Real.exp J) := by
      nlinarith only [mul_nonneg (by linarith only [hJ5] : 0 ≤ (J : ℝ) - 5)
        (Real.exp_nonneg (J : ℝ))]
    _ ≤ (5 / 4) * ((Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a) := by
      gcongr
    _ = bandwidthConstant C0 * Real.exp a := by unfold bandwidthConstant; ring

/-- A reusable, proved threshold fact, rather than an assumed asymptotic interface. -/
theorem eventually_linear_log {c : ℝ} (hc : 0 < c) (d e : ℝ) :
    ∀ᶠ a : ℝ in atTop, d * Real.log a + e ≤ c * a := by
  have hl : Tendsto (fun a : ℝ => Real.log a / a) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he : Tendsto (fun a : ℝ => e / a) atTop (nhds 0) :=
    tendsto_id.const_div_atTop e
  have ht : Tendsto (fun a : ℝ => d * (Real.log a / a) + e / a) atTop (nhds 0) := by
    simpa using (hl.const_mul d).add he
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hc)] with a ha h
  apply (div_le_iff₀ ha).mp
  convert h.le using 1; ring

theorem bandwidth_log_upper {a B t : ℝ} (ha : 0 < a) (hB : 0 < B)
    (_ht : 0 ≤ t) (hbound : t * Real.exp t ≤ B * Real.exp a)
    (hhalf : a / 2 ≤ a - Real.log a + Real.log (2 * B)) :
    t ≤ a - Real.log a + Real.log (2 * B) := by
  let u := a - Real.log a + Real.log (2 * B)
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < a / 2) hhalf
  have hex : Real.exp u = Real.exp a / a * (2 * B) := by
    dsimp [u]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log ha, Real.exp_log (by positivity)]
  have hbase : B * Real.exp a ≤ u * Real.exp u := by
    rw [hex]
    have hm := mul_le_mul_of_nonneg_right hhalf
      (le_of_lt (mul_pos (div_pos (Real.exp_pos a) ha) (by positivity : 0 < 2 * B)))
    have hid : a / 2 * (Real.exp a / a * (2 * B)) = B * Real.exp a := by
      field_simp
    rw [hid] at hm
    exact hm

  by_contra! hn
  have hx := Real.exp_lt_exp.mpr hn
  have : u * Real.exp u < t * Real.exp t :=
    mul_lt_mul hn hx.le (Real.exp_pos _) (lt_of_lt_of_le hu hn.le).le
  linarith only [this, hbound, hbase]

theorem exists_bandwidth_threshold {B : ℝ} (hB : 0 < B) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ t : ℝ, 0 ≤ t →
      t * Real.exp t ≤ B * Real.exp a → t ≤ a - Real.log a + Real.log (2 * B) := by
  obtain ⟨a0, h0⟩ := eventually_atTop.mp
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1 / 2) 1 (-Real.log (2 * B)))
  refine ⟨max 1 a0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha t ht hb
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have h := h0 a ((le_max_right _ _).trans ha)
  exact bandwidth_log_upper (by linarith only [ha1]) hB ht hb (by linarith only [h])

lemma bandwidthConstant_pos {C0 : ℝ} (hC0 : 0 < C0) : 0 < bandwidthConstant C0 := by
  have hd : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  unfold bandwidthConstant
  positivity

theorem exists_dynamic_log_threshold {C0 : ℝ} (hC0 : 0 < C0) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ y V : ℝ, ∀ hy : 0 < y, ∀ hV : 0 < V,
      V ≤ 2 * C0 * y → (leastJ a y V hy hV : ℝ) ≤
        a - Real.log a + Real.log (2 * bandwidthConstant C0) := by
  obtain ⟨a1, ha1, h1⟩ := exists_bandwidth_threshold (bandwidthConstant_pos hC0)
  obtain ⟨a2, h2⟩ := eventually_atTop.mp
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1) 1
      (4 - Real.log (2 * bandwidthConstant C0)))
  refine ⟨max a1 a2, lt_of_lt_of_le ha1 (le_max_left _ _), ?_⟩
  intro a ha y V hy hV hmax
  have ha1' := (le_max_left _ _).trans ha
  have ha2' := (le_max_right _ _).trans ha
  by_cases hJ : 4 < leastJ a y V hy hV
  · exact h1 a ha1' _ (Nat.cast_nonneg _) (dynamic_bandwidth a hy hV hmax hJ)
  · have heq : leastJ a y V hy hV = 4 :=
      le_antisymm (by omega) (leastJ_spec a hy hV).1
    rw [heq]
    norm_num only [Nat.cast_ofNat]
    have hh := h2 a ha2'
    linarith only [hh]

theorem exists_uniform_slope_threshold {r : ℝ} (hr : 0 < r) (b C' : ℝ) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ s : ℝ, ∀ J : ℕ, 0 < J →
      (J : ℝ) ≤ a - Real.log a + b → r * a - (r + 1) * Real.log a ≤ s →
      min (r / 2) (1 / 3) ≤ (s - C') / J := by
  let κ := min (r / 2) (1 / 3 : ℝ)
  have hk : 0 < κ := lt_min (by linarith only [hr]) (by norm_num)
  have hkr : 0 < r - κ := by
    have h := min_le_left (r / 2) (1 / 3 : ℝ)
    dsimp [κ]; linarith only [h, hr]
  obtain ⟨a0, h0⟩ := eventually_atTop.mp
    (eventually_linear_log hkr (r + 1 - κ) (C' + κ * b))
  refine ⟨max 1 a0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha s J hJ hupper hslow
  have hh := h0 a ((le_max_right _ _).trans ha)
  have hm := mul_le_mul_of_nonneg_left hupper hk.le
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (le_div_iff₀ hJr).mpr
  dsimp [κ] at hh hm
  nlinarith only [hh, hm, hslow]

end MertensRH
