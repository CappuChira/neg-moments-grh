import MertensRH.ContourGeometry
import MertensRH.GramOperator
import MertensRH.HybridFejerKernel
import Conjectures.NegMoments.EulerMaclaurinZetaDisk
import Conjectures.NegMoments.PrimitiveCharGramIdentity
import Conjectures.NegMoments.FejerFourierHybridIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Discharges all four unconditional analytic input interfaces of `MertensRH`
(`EulerMaclaurinInputs`, `PrimitiveGramInputs`, `NormalizedGramOperatorInputs`,
and `HybridFejerIdentityInputs`) using Apache-2.0 machine-verified community proofs
from `CGandGameEngineLearner/goldbach-proofs` (`Conjectures.NegMoments.*`,
contributed by `Haor` and `taco2815`; see `lean/Conjectures/NegMoments/ATTRIBUTION.md`).
-/
namespace MertensRH
open Finset MeasureTheory
open scoped InnerProductSpace

noncomputable def removableZetaG (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

/-- Unconditional discharge of `EulerMaclaurinInputs` for `riemannZeta`. -/
theorem riemannZeta_eulerMaclaurinInputs :
    EulerMaclaurinInputs riemannZeta removableZetaG := by
  refine ⟨?_, ?_, ?_⟩
  · simp [removableZetaG]
  · intro s hs
    simp [removableZetaG, hs]
  · exact Conjectures.NegMoments.EulerMaclaurinZetaDisk

/-- Interface-free unconditional nonvanishing of `(s - 1) ζ(s)` on `‖s - 1‖ ≤ 3/4`. -/
theorem riemannZeta_disk_zero_free {s : ℂ} (hs : ‖s - 1‖ ≤ (3 / 4 : ℝ)) :
    removableZetaG s ≠ 0 :=
  disk_G_ne_zero riemannZeta_eulerMaclaurinInputs hs

noncomputable def primitiveMeanSquare (q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  letI := Classical.propDecidable
  (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
    ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) / primitiveCount q

/-- Unconditional discharge of `PrimitiveGramInputs` for the actual primitive mean square. -/
theorem primitiveGramInputs_of_coprime {q : ℕ} {S : Finset ℕ}
    (hq : 1 ≤ q) (hphi : 0 < primitiveCount q) (hS : ∀ n ∈ S, Nat.Coprime n q) :
    PrimitiveGramInputs q S (primitiveMeanSquare q S) := by
  classical
  refine ⟨hS, ?_, ?_⟩
  · intro a
    unfold primitiveMeanSquare
    refine div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hphi.le
  · intro a
    unfold primitiveMeanSquare
    have hid := Conjectures.NegMoments.PrimitiveCharGramIdentity q S a hq hS
    dsimp only at hid
    rw [hid]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    unfold gramEntry
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ m.dist n <;> simp [hd]

/-- Interface-free unconditional single-conductor density-free Schur bound. -/
theorem single_conductor_density_free_unconditional {q N : ℕ} {S : Finset ℕ}
    (hq : 3 ≤ q) (hS : S ⊆ Icc 1 N) (hU : ∀ n ∈ S, Nat.Coprime n q)
    (hphi : 0 < primitiveCount q)
    (hshort : (N : ℝ) * squarefreeMass q ≤ primitiveCount q) (a : ℕ → ℂ) :
    primitiveMeanSquare q S a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 :=
  single_conductor_density_free
    (primitiveGramInputs_of_coprime (by omega) hphi hU) hq hS hphi hshort a

/-- Explicit Hilbert-space normalized primitive Gram operator on `EuclideanSpace ℂ S`. -/
noncomputable def primitiveGramOperator (q : ℕ) (S : Finset ℕ) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun m : S =>
        (((primitiveCount q)⁻¹ : ℝ) : ℂ) *
          ∑ n : S, ((gramEntry q m.1 n.1 : ℝ) : ℂ) * v n)
      map_add' := fun u v => by
        ext m
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext m
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← mul_assoc c, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring }

private lemma primitiveGramOperator_apply (q : ℕ) (S : Finset ℕ)
    (v : EuclideanSpace ℂ S) (m : S) :
    primitiveGramOperator q S v m =
      (((primitiveCount q)⁻¹ : ℝ) : ℂ) *
        ∑ n : S, ((gramEntry q m.1 n.1 : ℝ) : ℂ) * v n := rfl

private lemma star_ofReal_complex (r : ℝ) : star ((r : ℝ) : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- Unconditional discharge of `NormalizedGramOperatorInputs` for `primitiveGramOperator`. -/
theorem normalizedGramOperatorInputs_of_coprime {q : ℕ} {S : Finset ℕ}
    (hq : 1 ≤ q) (hphi : 0 < primitiveCount q) (hS : ∀ n ∈ S, Nat.Coprime n q) :
    NormalizedGramOperatorInputs S (primitiveMeanSquare q S) (primitiveGramOperator q S) := by
  refine ⟨?_, ?_⟩
  · intro u v
    change inner ℂ (primitiveGramOperator q S u) v = inner ℂ u (primitiveGramOperator q S v)
    simp only [PiLp.inner_apply, RCLike.inner_apply, primitiveGramOperator_apply,
      starRingEnd_apply, star_mul', star_sum, star_ofReal_complex]
    calc
      (∑ m : S, v m * ((((primitiveCount q)⁻¹ : ℝ) : ℂ) *
          ∑ n : S, ((gramEntry q m.1 n.1 : ℝ) : ℂ) * star (u n)))
        = ∑ m : S, ∑ n : S,
            (((primitiveCount q)⁻¹ : ℝ) : ℂ) * ((gramEntry q m.1 n.1 : ℝ) : ℂ) *
              (v m * star (u n)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n : S, ∑ m : S,
            (((primitiveCount q)⁻¹ : ℝ) : ℂ) * ((gramEntry q n.1 m.1 : ℝ) : ℂ) *
              (v m * star (u n)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            rw [gram_symmetric q m.1 n.1]
      _ = ∑ n : S,
            ((((primitiveCount q)⁻¹ : ℝ) : ℂ) *
              ∑ m : S, ((gramEntry q n.1 m.1 : ℝ) : ℂ) * v m) * star (u n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
  · intro v
    rw [(primitiveGramInputs_of_coprime hq hphi hS).identity (extendColumns v)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, primitiveGramOperator_apply,
      starRingEnd_apply, star_mul', star_sum, star_ofReal_complex]
    rw [Complex.re_sum]
    have hcoe : (∑ m ∈ S, ∑ n ∈ S, gramEntry q m n *
        (extendColumns v m * star (extendColumns v n)).re) =
        ∑ m : S, ∑ n : S, gramEntry q m.1 n.1 * (v m * star (v n)).re := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [extendColumns, m.property, n.property]
    rw [hcoe, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmul : v m * (((primitiveCount q)⁻¹ : ℝ) : ℂ) *
        (((gramEntry q m.1 n.1 : ℝ) : ℂ) * star (v n)) =
        (((primitiveCount q)⁻¹ * gramEntry q m.1 n.1 : ℝ) : ℂ) * (v m * star (v n)) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
    ring

/-- Interface-free unconditional Hilbert-space operator norm bound `‖G‖ ≤ 2`. -/
theorem normalized_primitive_gram_norm_le_two_unconditional {q N : ℕ} {S : Finset ℕ}
    (hq : 3 ≤ q) (hS : S ⊆ Icc 1 N) (hU : ∀ n ∈ S, Nat.Coprime n q)
    (hphi : 0 < primitiveCount q)
    (hshort : (N : ℝ) * squarefreeMass q ≤ primitiveCount q) :
    ‖primitiveGramOperator q S‖ ≤ 2 :=
  normalized_primitive_gram_norm_le_two
    (primitiveGramInputs_of_coprime (by omega) hphi hU)
    (normalizedGramOperatorInputs_of_coprime (by omega) hphi hU)
    hq hS hphi hshort

noncomputable def fejerWindow (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2

noncomputable def hybridFejerMeanSquare (q : ℕ) (B : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  letI := Classical.propDecidable
  ((1 / (4 * Real.pi * B)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
      ∫ t : ℝ, fejerWindow (t / B) *
        ‖∑ n ∈ S, a n * χ (n : ZMod q) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) /
    primitiveCount q

/-- Unconditional discharge of `HybridFejerIdentityInputs` at center `t_c = 0`. -/
theorem hybridFejerIdentityInputs_of_coprime {q : ℕ} {B : ℝ} {S : Finset ℕ}
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hS : ∀ n ∈ S, 1 ≤ n ∧ Nat.Coprime n q) :
    HybridFejerIdentityInputs q B S (hybridFejerMeanSquare q B S) := by
  classical
  refine ⟨fun n hn => (hS n hn).2, ?_⟩
  intro a
  unfold hybridFejerMeanSquare fejerWindow
  have hid := Conjectures.NegMoments.FejerFourierHybridIdentity q B 0 S a hq hB hS
  dsimp only at hid
  simp only [sub_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero,
    mul_one] at hid
  rw [hid]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  unfold gramEntry fejerMultiplier
  congr 2
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ m.dist n <;> simp [hd]

/-- Interface-free unconditional hybrid Fejér-Schur mean-square bound for all composite moduli. -/
theorem hybrid_fejer_density_free_unconditional {q N : ℕ} {B : ℝ} {S : Finset ℕ}
    (hq : 3 ≤ q) (hB : 1 ≤ B) (hS : S ⊆ Icc 1 N) (hU : ∀ n ∈ S, Nat.Coprime n q)
    (hphi : 0 < primitiveCount q)
    (hD : 100 ≤ Real.log (Real.log ((q : ℝ) * B)))
    (hN : Real.log N ≤ Real.log ((q : ℝ) * B) -
      (4 / 5 : ℝ) * Real.log ((q : ℝ) * B) / Real.log (Real.log ((q : ℝ) * B)))
    (a : ℕ → ℂ) :
    hybridFejerMeanSquare q B S a ≤ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 :=
  hybrid_fejer_density_free
    (hybridFejerIdentityInputs_of_coprime (by omega) hB
      fun n hn => ⟨(mem_Icc.mp (hS hn)).1, hU n hn⟩)
    hq hB hS hphi hD hN a

end MertensRH
