import Mathlib
import Conjectures.NegMoments.TruncatedPerronMobiusR
import Conjectures.NegMoments.ZetaSingleLineMoment
import Conjectures.NegMoments.ZetaUnweightedGoodHeight

section
/- The Euler coefficient identity is adapted from ArithmeticCoefficients by
Anon, Visio-Vanitas/neg-moments-grh. SPDX-License-Identifier: Apache-2.0. -/

namespace NegMomentClosure
open Finset Complex Real Set MeasureTheory Filter
open scoped Topology

noncomputable def generalizedMobius (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (-1 : ℝ) ^ (n.factorization p) * Ring.choose r (n.factorization p)

theorem generalizedMobius_at_one (n : ℕ) :
    generalizedMobius 1 n = (ArithmeticFunction.moebius n : ℝ) := by
  by_cases hn : n = 0
  · subst n; simp [generalizedMobius]
  rw [generalizedMobius, ite_eq_right hn]
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    have hprod : (∏ p ∈ n.primeFactors,
        (-1 : ℝ) ^ (n.factorization p) * Ring.choose (1 : ℝ) (n.factorization p)) =
        (-1 : ℝ) ^ n.primeFactors.card := by
      calc
        _ = ∏ _p ∈ n.primeFactors, (-1 : ℝ) := by
          apply prod_congr rfl
          intro p hp
          rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)]
          norm_num [Ring.choose_natCast]
        _ = _ := by simp
    rw [hprod]
    have hcard : n.primeFactors.card = ArithmeticFunction.cardFactors n :=
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors.symm.trans
        ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsf)
    rw [hcard]
    push_cast
    rfl
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
    have hnot : ¬∀ p, n.factorization p ≤ 1 := by
      intro h; exact hsf ((Nat.squarefree_iff_factorization_le_one hn).mpr h)
    push Not at hnot
    obtain ⟨p, hp⟩ := hnot
    have hpmem : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    apply prod_eq_zero_iff.mpr
    refine ⟨p, hpmem, ?_⟩
    have hchoose : Ring.choose (1 : ℝ) (n.factorization p) = 0 := by
      have ht := Ring.choose_natCast (R := ℝ) 1 (n.factorization p)
      simpa only [Nat.cast_one, Nat.choose_eq_zero_of_lt hp, Nat.cast_zero] using ht
    rw [hchoose, mul_zero]

private theorem znonzero (rh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases he : s = 1
  · simpa [he] using riemannZeta_one_ne_zero
  intro h
  have := rh s h (by
    rintro ⟨n,rfl⟩
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]) he
  linarith

private theorem zone_nonzero (rh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl|h
  · simp
  intro hz
  exact znonzero rh hs (by rw [riemannZeta_eq_inv_sub_mul h,hz,mul_zero])

private noncomputable def kernel (x : ℝ) (s : ℂ) :=
  ((x : ℂ)^s * (s-1)) / (riemannZeta₁ s * s)

private lemma kernel_diff (rh : RiemannHypothesis) {x : ℝ} (hx : 0<x) {s : ℂ}
    (hs : 1/2 < s.re) : DifferentiableAt ℂ (kernel x) s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  unfold kernel
  exact (((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul
    (differentiableAt_id.sub_const 1))).div ((differentiable_riemannZeta₁ s).mul
      differentiableAt_id) (mul_ne_zero (zone_nonzero rh hs) hs0)

private lemma kernel_eq {x : ℝ} {s : ℂ} (h : s ≠ 1) :
    kernel x s = (riemannZeta s)⁻¹ * (x : ℂ)^s / s := by
  rw [inv_riemannZeta_eq_sub_mul_of_ne_one h]
  simp only [kernel,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma dirichlet_series {s : ℂ} (hs : 1<s.re) :
    (∑' n : ℕ, if 1 ≤ n then ((generalizedMobius 1 n : ℝ):ℂ) * (n:ℂ)^(-s) else 0) =
      (riemannZeta s)⁻¹ := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  have e := eq_inv_of_mul_eq_one_right h
  rw [← e]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [LSeries.term]
  | succ n =>
    simp [LSeries.term,generalizedMobius_at_one,Complex.cpow_neg,div_eq_mul_inv]

end NegMomentClosure
end

section
open Complex Real Set MeasureTheory Filter
open scoped Topology

namespace NegMomentClosure

private lemma compact_lower (rh : RiemannHypothesis) {S : Set ℂ} (hc : IsCompact S)
    (hs : ∀ z ∈ S, 1/2 ≤ z.re) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z ∈ S, 1/2 < z.re → z.re ≤ 3/2 →
      (z.re-1/2)^k ≤ C*‖riemannZeta₁ z‖ := by
  let P := fun U : Set ℂ => ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z ∈ U,
    1/2 < z.re → z.re ≤ 3/2 → (z.re-1/2)^k ≤ C*‖riemannZeta₁ z‖
  change P S
  apply hc.induction_on (p := P)
  · exact ⟨0,1,zero_lt_one,by simp⟩
  · intro U V huv
    rintro ⟨k,C,hC,H⟩
    exact ⟨k,C,hC,fun z hz => H z (huv hz)⟩
  · intro U V
    rintro ⟨k,C,hC,H⟩ ⟨j,D,hD,G⟩
    refine ⟨k+j,C+D,by positivity,fun z hz hz₁ hz₂ => ?_⟩
    have h0 : 0 ≤ z.re-1/2 := by linarith
    have h1 : z.re-1/2 ≤ 1 := by linarith
    rcases hz with hz|hz
    · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right k j)).trans
        ((H z hz hz₁ hz₂).trans (by gcongr; linarith))
    · exact (pow_le_pow_of_le_one h0 h1 (Nat.le_add_left j k)).trans
        ((G z hz hz₁ hz₂).trans (by gcongr; linarith))
  · intro w hw
    let f := riemannZeta₁
    have hf : AnalyticOnNhd ℂ f univ := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
    have horder : analyticOrderAt f w ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (1:ℂ))
        (mem_univ w) (by rw [analyticOrderAt_eq_zero.mpr (.inr (by simp [f]))]; simp)
    let k := analyticOrderNatAt f w
    have ht := (hf w trivial).isTheta_pow_sub horder
    obtain ⟨C,hC,H⟩ := ht.2.exists_pos
    have hb : ∀ᶠ z in 𝓝 w, ‖z-w‖^k ≤ C*‖f z‖ := by
      simpa only [k,Asymptotics.IsBigOWith,norm_pow] using H
    rcases (hs w hw).eq_or_lt with he|hl
    · let U := {z : ℂ | ‖z-w‖^k ≤ C*‖f z‖}
      refine ⟨U,mem_nhdsWithin_of_mem_nhds hb,k,C,hC,fun z hz hzr _ => ?_⟩
      apply le_trans _ hz
      apply pow_le_pow_left₀ (by linarith)
      simpa [sub_re,← he] using (re_le_norm (z-w))
    · have hne : f w ≠ 0 := NegMomentClosure.zone_nonzero rh hl
      let δ := ‖f w‖/2
      have hδ : 0<δ := by dsimp [δ]; positivity
      have hmem : ∀ᶠ z in 𝓝 w, δ < ‖f z‖ :=
        (hf w trivial).continuousAt.norm (lt_mem_nhds (by dsimp [δ]; linarith [norm_pos_iff.mpr hne] : δ < ‖f w‖))
      refine ⟨{z | δ < ‖f z‖},mem_nhdsWithin_of_mem_nhds hmem,0,δ⁻¹,inv_pos.mpr hδ,
        fun z hz _ _ => ?_⟩
      rw [pow_zero,← div_eq_inv_mul]
      exact (one_le_div hδ).mpr hz.le

end NegMomentClosure
end

section
open Complex Real Set MeasureTheory Filter
open scoped Topology
open private NegMomentsGW.finished NegMomentsGW.line NegMomentsGW.dt NegMomentsGW.L
  NegMomentsGW.poleError NegMomentsGW.primes NegMomentsGW.E NegMomentsGW.weight NegMomentsGW.L_nonpos
  from Conjectures.NegMoments.ZetaGuinandWeilInequality
open private NegMomentsHeight.w_bounds NegMomentsHeight.primes_bound NegMomentsHeight.loss
  NegMomentsHeight.loss_near NegMomentsHeight.eventual_exp from Conjectures.NegMoments.ZetaUnweightedGoodHeight
namespace NegMomentClosure
private noncomputable def energy (a : ℝ) := Real.exp a/a^2

private lemma middle (rh : RiemannHypothesis) : ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℝ in atTop,
    ∀ t : ℝ, 10≤|t| → |t|≤Real.exp (energy a) →
    -Real.log ‖riemannZeta (NegMomentsGW.line (Real.exp (-a)) t)‖ ≤ K*energy a := by
  obtain ⟨C,hC,H⟩ := NegMomentsGW.finished rh
  refine ⟨10+10*C, by positivity, ?_⟩
  have hbound := NegMomentsHeight.eventual_exp 1000 4 (show (1/2:ℝ)<1 by norm_num) zero_lt_one
  filter_upwards [eventually_ge_atTop (2:ℝ),hbound] with a ha hB
  have ha0 : 0<a := by linarith
  let η := Real.exp (-a)
  let L := NegMomentsHeight.loss η a
  let B := Real.exp (a/2)
  have hB1 : 1≤B := Real.one_le_exp (by linarith)
  have hB0 : 0<B := Real.exp_pos _
  have hE : 1000*a^2*B ≤ energy a := by
    apply (le_div_iff₀ (sq_pos_of_pos ha0)).mpr
    convert hB using 1 <;> simp [B]; ring_nf
  have hA : 1 ≤ a^2 := by nlinarith [sq_nonneg (a-1)]
  have hE1 : 1≤energy a := by nlinarith [one_le_mul_of_one_le_of_one_le hA hB1]
  have hη := Real.exp_pos (-a)
  have hη1 : η≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL0 : 0≤L := neg_nonneg.mpr (NegMomentsGW.L_nonpos hη ha0)
  have hL : L ≤ 1+a := by
    have := NegMomentsHeight.loss_near (l := a) (by linarith) (b := 1) zero_lt_one
      (k := 1) le_rfl (a := η) (by simpa [η] using div_le_self hη.le (show 1≤a by linarith)) (h := a) (by ring)
    simpa using this
  have hL2 : L/a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith)
  have hL3 : (1+L)/a^2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos ha0)).mpr (by nlinarith [sq_nonneg (a-1)])
  intro t ht hte
  have hG := H η a t hη hη1 ha0 ht
  change -Real.log _ ≤ NegMomentsGW.dt t*L/a - (NegMomentsGW.primes η a t).re +
    C*(1+L/a+(1+L)/a^2+NegMomentsGW.poleError η a t) at hG
  have hw (y : ℝ) (hy : 0<y) (hy' : y≤a) := NegMomentsHeight.w_bounds hη hη1 ha0 hy hy'
  have hp := NegMomentsHeight.primes_bound (a := η) (h := a) (p := 0) (B := 8*(1+L))
    (by linarith) (by positivity) (fun y hy hy' => by
      simpa [L,η] using And.intro (hw y hy hy').1 (hw y hy hy').2.1) t
  rw [show 1+max (1/2-0) 0*a=1+a/2 by rw [max_eq_left (by norm_num)];ring,Real.exp_add] at hp
  have hlg := Real.log_le_sub_one_of_pos (by linarith : 0<a+2)
  have hp' : -(NegMomentsGW.primes η a t).re ≤ energy a := by
    apply hp.trans
    calc
      _ ≤ 8*(1+(1+a))*(3*B)*(a+1) := by
        have hnon := Real.log_nonneg (by linarith : 1≤a+2)
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        gcongr; linarith
      _ ≤ 1000*a^2*B := by
        apply le_of_sub_nonneg
        ring_nf
        nlinarith [mul_nonneg (show 0≤a^2-2*a by nlinarith) hB0.le,
          mul_nonneg (show 0≤a-2 by linarith) hB0.le]
      _ ≤ _ := hE
  have hdt : NegMomentsGW.dt t ≤ energy a+2 := by
    apply (Real.log_le_iff_le_exp (by positivity : 0<2+|t|)).mpr
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 2,Real.one_le_exp (show 0≤energy a by linarith)]
  have hmain : NegMomentsGW.dt t*L/a ≤ (energy a+2)*2 := by
    rw [mul_div_assoc]
    gcongr
  have hpo : NegMomentsGW.poleError η a t ≤ 1+(1+B)*2 := by
    change |t|^(-2:ℤ)*(1+(1+B)*(1+L)/a^2) ≤ _
    rw [mul_div_assoc,zpow_neg,zpow_ofNat]
    apply mul_le_of_le_one_left (by positivity) ?_ |>.trans ?_
    · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (|t|-1)])
    · gcongr
  have hBE : B ≤ energy a := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hB0.le]
  linarith only [hG,hmain,hp',hE1,hC,mul_le_mul_of_nonneg_left
    (show 1+L/a+(1+L)/a^2+NegMomentsGW.poleError η a t ≤ 10*energy a by linarith) hC.le]
end NegMomentClosure
end

section
open Complex Real Set MeasureTheory Filter
open scoped Topology ComplexOrder
open private NegMomentsGW.line from Conjectures.NegMoments.ZetaGuinandWeilInequality
open private NegMomentsHeight.eventual_exp from Conjectures.NegMoments.ZetaUnweightedGoodHeight
namespace NegMomentClosure
private lemma low (rh : RiemannHypothesis) : ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℝ in atTop,
    ∀ t : ℝ, |t|≤Real.exp (NegMomentClosure.energy a) →
    ‖riemannZeta (NegMomentsGW.line (Real.exp (-a)) t)‖⁻¹ ≤
      Real.exp (K*NegMomentClosure.energy a) := by
  let S := Icc (1/2:ℝ) (3/4) ×ℂ Icc (-10:ℝ) 10
  obtain ⟨k,C,hC,hk⟩ := NegMomentClosure.compact_lower rh (S := S) (isCompact_Icc.reProdIm isCompact_Icc)
    (fun _ hz => hz.1.1)
  obtain ⟨D,hD,hm⟩ := NegMomentClosure.middle rh
  have he := NegMomentsHeight.eventual_exp 1 3 (show (0:ℝ)<1 by norm_num) zero_lt_one
  refine ⟨D+k+|Real.log (20*C)|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),hm,he] with a ha hm he
  simp at he
  let E := NegMomentClosure.energy a
  have haE : a ≤ E := (le_div_iff₀ (sq_pos_of_pos (by linarith : 0<a))).mpr (by nlinarith only [he])
  have hE : 1≤E := by linarith
  let η := Real.exp (-a)
  have hη : 0<η := Real.exp_pos _
  have hη' : η ≤ 1/4 := by
    dsimp [η]; rw [Real.exp_neg,←one_div,one_div_le_one_div]
    · linarith [Real.add_one_le_exp a]
    all_goals positivity
  intro t ht
  let z := NegMomentsGW.line η t
  have hzr : z.re = 1/2+η := by simp [z,NegMomentsGW.line]
  have hzi : z.im = t := by simp [z,NegMomentsGW.line]
  have hzp : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr (NegMomentClosure.znonzero rh (by rw [hzr]; linarith))
  change ‖riemannZeta z‖⁻¹ ≤ Real.exp ((D+k+|Real.log (20*C)|+1)*E)
  rcases le_total 10 |t| with hlarge|hsmall
  · rw [← Real.exp_log hzp,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    exact (hm t hlarge ht).trans (by apply mul_le_mul_of_nonneg_right _ (by linarith); linarith [Nat.cast_nonneg (α := ℝ) k,abs_nonneg (Real.log (20*C))])
  have hzS : z ∈ S := ⟨⟨by rw [hzr];linarith,by rw [hzr];linarith⟩, by change -10 ≤ z.im ∧ z.im ≤ 10; rw [hzi]; exact abs_le.mp hsmall⟩
  have hne : z ≠ 1 := by intro h; rw [h] at hzr; norm_num at hzr;linarith
  have hz20 : ‖z-1‖ ≤ 20 := by
    calc
      _ ≤ ‖z‖ + ‖(1:ℂ)‖ := norm_sub_le ..
      _ ≤ |z.re| + |z.im| + 1 := by simpa using (Complex.norm_le_abs_re_add_abs_im z)
      _ ≤ _ := by rw [hzr,hzi,abs_of_pos (by linarith : 0<1/2+η)];linarith
  have hlow := hk z hzS (by rw [hzr];linarith) (by rw [hzr];linarith)
  have hzone : riemannZeta₁ z = (z-1)*riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hne,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  rw [hzone,norm_mul,hzr,add_sub_cancel_left] at hlow
  have hlow' : Real.exp (-a*(k:ℝ)) ≤ 20*C*‖riemannZeta z‖ := by
    rw [Real.exp_mul,Real.rpow_natCast]
    exact hlow.trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz20 hC.le) hzp.le])
  have hbound : ‖riemannZeta z‖⁻¹ ≤ 20*C*Real.exp (a*k) := by
    rw [←one_div,div_le_iff₀ hzp]
    rw [neg_mul,Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)] at hlow'
    linarith only [hlow']
  apply hbound.trans
  rw [←Real.exp_log (by positivity : 0<20*C),←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  have h1 := mul_le_mul_of_nonneg_right haE (Nat.cast_nonneg k : (0:ℝ)≤k)
  have h2 := le_mul_of_one_le_right (abs_nonneg (Real.log (20*C))) hE
  nlinarith only [h1,h2,le_abs_self (Real.log (20*C)),mul_nonneg hD.le (by linarith : 0≤E),hE]
end NegMomentClosure
end

section
open Set Filter MeasureTheory Real
namespace NegMomentClosure

private lemma blocks {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ s, 0 ≤ f s)
    {T B H : ℝ} (hT : 1 ≤ T) (hH : 1 ≤ H) (hB : 0 ≤ B)
    (h : ∀ u : ℝ, T ≤ u → ∫ t in u..2*u, f t ≤ B) :
    (∫ t in 0..H, f t) ≤ (∫ t in 0..T, f t) + (Real.log H/Real.log 2+1)*B := by
  let n := ⌈Real.log H/Real.log 2⌉₊
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu (j : ℕ) : T ≤ (2:ℝ)^j*T := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hb (j : ℕ) : (∫ t in 0..(2:ℝ)^j*T, f t) ≤ (∫ t in 0..T, f t)+(j:ℝ)*B := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (2:ℝ)^(j+1)*T=2*(2^j*T) by rw [pow_succ];ring,
        ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (2^j*T))
          (hf.intervalIntegrable (2^j*T) (2*(2^j*T)))]
      push_cast
      linarith [h _ (hu j)]
  have hge : H ≤ (2:ℝ)^n*T := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hT)
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
    apply (Real.log_le_iff_le_exp (by linarith)).mp
    linarith only [(div_le_iff₀ hlog).mp (Nat.le_ceil (Real.log H/Real.log 2))]
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hH) hlog.le)
  have hc : (n:ℝ) ≤ Real.log H/Real.log 2+1 := hceil.le
  calc
    _ ≤ ∫ t in 0..(2:ℝ)^n*T, f t := by
      rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ)≤H),
        intervalIntegral.integral_of_le (by linarith : (0:ℝ)≤2^n*T)]
      apply setIntegral_mono_set (hf.integrableOn_Ioc ..)
        (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hge))
    _ ≤ _ := (hb n).trans (by gcongr)
end NegMomentClosure
end

section
open Real Complex Set MeasureTheory Filter
open scoped Topology
open private NegMomentsGW.riemannZeta_conj from Conjectures.NegMoments.ZetaGuinandWeilInequality
namespace NegMomentClosure

noncomputable def pt (v t : ℝ) : ℂ := (v:ℂ)+(t:ℂ)*I
private lemma pt_re (v t : ℝ) : (pt v t).re=v := by simp [pt]
private lemma pt_im (v t : ℝ) : (pt v t).im=t := by simp [pt]
private lemma eqconj (v t : ℝ) : pt v (-t) = starRingEnd ℂ (pt v t) := by apply Complex.ext <;> simp [pt]
private lemma kernel_norm {x v t : ℝ} (hx : 0<x) (hs : pt v t ≠ 1) :
    ‖NegMomentClosure.kernel x (pt v t)‖ = x^v*‖riemannZeta (pt v t)‖⁻¹/‖pt v t‖ := by
  rw [NegMomentClosure.kernel_eq hs,norm_div,norm_mul,norm_inv,Complex.norm_cpow_eq_rpow_re_of_pos hx,pt_re,mul_comm]
private lemma pt_ne_one {v t : ℝ} (ht : t≠0) : pt v t ≠ 1 := by
  intro e
  exact ht (by simpa only [pt_im,one_im] using congrArg im e)
private lemma kernel_even {x : ℝ} (hx : 0<x) (v t : ℝ) :
    ‖NegMomentClosure.kernel x (pt v (-t))‖ = ‖NegMomentClosure.kernel x (pt v t)‖ := by
  rcases eq_or_ne t 0 with rfl|hnt
  · simp
  rw [kernel_norm hx (pt_ne_one (neg_ne_zero.mpr hnt)),kernel_norm hx (pt_ne_one hnt),eqconj,
    NegMomentsGW.riemannZeta_conj (pt_ne_one hnt)]
  simp
private lemma norm_vertical_cont (rh : RiemannHypothesis) {x v : ℝ} (hx : 0<x) (hv : 1/2<v) :
    Continuous (fun t => ‖NegMomentClosure.kernel x (pt v t)‖) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((NegMomentClosure.kernel_diff rh hx (s := pt v t) (by rwa [pt_re])).continuousAt.comp
    (show ContinuousAt (pt v) t by unfold pt; fun_prop)).norm

private lemma horizontal (rh : RiemannHypothesis) {x d c H : ℝ} (hx : 0<x) (hd : 1/2<d)
    (hdc : d≤c) (hH : 0<H) (t : ℝ) (ht : t=H ∨ t= -H) :
    ‖∫ v in d..c, NegMomentClosure.kernel x (pt v t)‖ ≤
      ∫ v in Icc d c, x^v * ‖riemannZeta (pt v H)‖^(-(1:ℝ))/H := by
  rw [intervalIntegral.integral_of_le hdc,←integral_Icc_eq_integral_Ioc]
  apply norm_integral_le_of_norm_le
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.div_const
    apply ContinuousOn.mul (Real.continuous_const_rpow hx.ne').continuousOn
    apply ContinuousOn.rpow_const
    · apply ContinuousOn.norm
      apply ContinuousOn.comp (t := {z : ℂ | z ≠ 1}) differentiableOn_riemannZeta.continuousOn
        (by unfold pt; fun_prop) (fun _ _ => pt_ne_one hH.ne')
    · intro v hv
      exact .inl (norm_ne_zero_iff.mpr (NegMomentClosure.znonzero rh (by rw [pt_re]; exact hd.trans_le hv.1)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v _
    rcases ht with ht|ht <;> rw [ht]
    all_goals
      try rw [kernel_even hx]
      rw [kernel_norm hx (pt_ne_one hH.ne'),Real.rpow_neg_one]
      apply div_le_div_of_nonneg_left (by positivity) hH
      simpa only [pt_im] using Complex.im_le_norm (pt v H)

set_option maxHeartbeats 1200000 in
private lemma shift (rh : RiemannHypothesis) {x d c H A : ℝ} (hx : 0<x) (hd : 1/2<d)
    (hdc : d≤c) (hH : 0<H)
    (hA : (∫ v in Icc d c, x^v*‖riemannZeta (pt v H)‖^(-(1:ℝ))/H) ≤ A) :
    ‖∫ t in Icc (-H) H, NegMomentClosure.kernel x (pt c t)‖ ≤
      2*(∫ t in 0..H, ‖NegMomentClosure.kernel x (pt d t)‖)+2*A := by
  let f := NegMomentClosure.kernel x
  have eqn := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (pt d (-H)) (pt c H)
    (fun z hz => (NegMomentClosure.kernel_diff rh hx (by
      have hzre := hz.1
      change z.re ∈ uIcc (pt d (-H)).re (pt c H).re at hzre
      rw [pt_re,pt_re,uIcc_of_le hdc] at hzre
      exact hd.trans_le hzre.1)).differentiableWithinAt)
  simp only [pt_re,pt_im] at eqn
  let V := fun v : ℝ => ∫ t in -H..H, f (pt v t)
  let U := fun t : ℝ => ∫ v in d..c, f (pt v t)
  change U (-H)-U H+I • V c-I • V d=0 at eqn
  have hv : I • V c = I • V d + U H - U (-H) := by linear_combination eqn
  have h1 := (horizontal rh hx hd hdc hH H (.inl rfl)).trans hA
  have h2 := (horizontal rh hx hd hdc hH (-H) (.inr rfl)).trans hA
  have hin : ‖V d‖ ≤ 2*∫ t in 0..H, ‖f (pt d t)‖ := by
    let g := fun t => ‖f (pt d t)‖
    have hg := norm_vertical_cont rh hx hd
    have he : (∫ t in -H..0, g t) = ∫ t in 0..H, g t := by
      have hz := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := H) g
      simp only [neg_zero] at hz
      calc
        _ = ∫ t in (0:ℝ)..H, g (-t) := hz.symm
        _ = _ := intervalIntegral.integral_congr (fun t _ => kernel_even hx d t)
    apply (intervalIntegral.norm_integral_le_integral_norm (by linarith : -H≤H)).trans
    change (∫ t in -H..H, g t) ≤ _
    rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-H) 0)
      (hg.intervalIntegrable 0 H),he]
    exact le_of_eq (two_mul _).symm
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -H≤H)]
  change ‖V c‖ ≤ _
  calc
    _ = ‖I • V c‖ := by simp
    _ ≤ (‖I • V d‖ + ‖U H‖) + ‖U (-H)‖ := by
      rw [hv]
      exact (norm_sub_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := by simp only [norm_smul,norm_I,one_mul];change ‖U H‖ ≤ A at h1;change ‖U (-H)‖ ≤ A at h2;linarith
end NegMomentClosure
end

section
open Complex Real Set MeasureTheory Filter
open scoped Topology
open private NegMomentsHeight.eventual_exp from Conjectures.NegMoments.ZetaUnweightedGoodHeight
open private NegMomentsGW.line from Conjectures.NegMoments.ZetaGuinandWeilInequality
namespace NegMomentClosure
private lemma vertical (rh : RiemannHypothesis) : ∃ D : ℝ, 0<D ∧ ∀ᶠ a : ℝ in atTop,
    ∀ x H : ℝ, 0<x → 1≤H → let d := 1/2+Real.exp (-a)
    (∫ t in 0..H, ‖NegMomentClosure.kernel x (pt d t)‖) ≤
      x^d * (3+Real.log H/Real.log 2)*Real.exp (D*NegMomentClosure.energy a) := by
  obtain ⟨K,hK,hl⟩ := NegMomentClosure.low rh
  obtain ⟨C,a₀,hC,_,hc⟩ := Conjectures.NegMoments.ZetaSingleLineMoment rh 1 zero_lt_one
  refine ⟨K+C+1,by positivity,?_⟩
  have he := NegMomentsHeight.eventual_exp 1 3 (show (0:ℝ)<1 by norm_num) zero_lt_one
  filter_upwards [hl,eventually_ge_atTop a₀,eventually_ge_atTop (10:ℝ),he] with a hl ha ha10 he
  simp at he
  let E := NegMomentClosure.energy a
  have hE : a≤E := (le_div_iff₀ (sq_pos_of_pos (by linarith : 0<a))).mpr (by nlinarith only [he])
  let T := Real.exp E
  have hT : 10≤T := by linarith [Real.add_one_le_exp E]
  let d := 1/2+Real.exp (-a)
  have hd : 1/2<d := lt_add_of_pos_right _ (Real.exp_pos _)
  have hd1 : d<1 := by
    dsimp [d]; rw [Real.exp_neg]
    have h := Real.add_one_le_exp a
    have : (Real.exp a)⁻¹ < 1/2 := by rw [←one_div,one_div_lt_one_div (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  intro x H hx hH
  let f := fun t => ‖NegMomentClosure.kernel x (pt d t)‖
  let q := fun t => ‖riemannZeta (pt d t)‖⁻¹
  have hne (t : ℝ) : pt d t ≠ 1 := by
    intro hh;have eqn := congrArg Complex.re hh;rw [NegMomentClosure.pt_re,one_re] at eqn;linarith
  have f_eq (t : ℝ) : f t = x^d*q t/‖pt d t‖ := NegMomentClosure.kernel_norm hx (hne t)
  have hf := NegMomentClosure.norm_vertical_cont rh hx hd
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr;intro t
    have hpt : ContinuousAt (pt d) t := by unfold pt; fun_prop
    exact (((differentiableAt_riemannZeta (hne t)).continuousAt.comp hpt).norm).inv₀
      (norm_ne_zero_iff.mpr (NegMomentClosure.znonzero rh (by rwa [NegMomentClosure.pt_re])))
  have hx0 : 0< x^d := Real.rpow_pos_of_pos hx _
  have hD1 : K+1 ≤ K+C+1 := by linarith
  have hD2 : C ≤ K+C+1 := by linarith
  let B := x^d*Real.exp ((K+C+1)*E)
  have hinit : (∫ t in 0..T, f t) ≤ 2*B := by
    let M := 2*x^d*Real.exp (K*E)
    have hb (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ M := by
      have hq' : q t ≤ Real.exp (K*E) := hl t (by rw [abs_of_nonneg ht.1];exact ht.2)
      have hn : 1/2 ≤ ‖pt d t‖ := hd.le.trans (by simpa only [NegMomentClosure.pt_re] using re_le_norm (pt d t))
      rw [f_eq]; apply (div_le_iff₀ (by linarith)).mpr
      dsimp [M]
      nlinarith only [mul_le_mul_of_nonneg_left hq' hx0.le,
        mul_le_mul_of_nonneg_left hn (mul_nonneg hx0.le (Real.exp_pos (K*E)).le)]
    calc
      _ ≤ ∫ _ in (0:ℝ)..T, M := intervalIntegral.integral_mono_on (by linarith)
        (hf.intervalIntegrable ..) intervalIntegrable_const hb
      _ = 2*x^d*Real.exp ((K+1)*E) := by
        simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,M,T]
        rw [add_mul,one_mul,Real.exp_add];ring
      _ ≤ _ := by dsimp [B];rw [←mul_assoc];gcongr;linarith
  have step (u : ℝ) (hu : T≤u) : (∫ t in u..2*u, f t) ≤ B := by
    have hu0 : 0<u := by linarith
    have HH := hc a u ha (by linarith) (by
      simpa only [E,NegMomentClosure.energy,one_mul,show (1:ℝ)+1=2 by norm_num,Real.rpow_two] using
        (Real.le_log_iff_exp_le hu0).mpr hu)
    change (∫ t in Icc u (2*u), ‖riemannZeta (pt d t)‖ ^ (-(1:ℝ)))/u ≤ _ at HH
    simp only [Real.rpow_neg_one,one_mul,show (1:ℝ)+1=2 by norm_num,Real.rpow_two] at HH
    change (∫ t in Icc u (2*u), q t)/u ≤ Real.exp (C*E) at HH
    rw [intervalIntegral.integral_of_le (by linarith : u ≤ 2*u),←integral_Icc_eq_integral_Ioc]
    calc
      _ ≤ ∫ t in Icc u (2*u), x^d*q t/u := by
        apply setIntegral_mono_on (hf.continuousOn.integrableOn_compact isCompact_Icc)
          (((continuous_const.mul hq).div_const u).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
        intro t ht
        change f t ≤ x^d*q t/u
        rw [f_eq]
        apply div_le_div_of_nonneg_left (by dsimp [q];positivity) hu0
        exact ht.1.trans (by simpa only [NegMomentClosure.pt_im] using im_le_norm (pt d t))
      _ ≤ _ := by
        rw [integral_div,integral_const_mul,mul_div_assoc]
        dsimp [B]
        exact mul_le_mul_of_nonneg_left (HH.trans (Real.exp_le_exp.mpr (by gcongr;linarith))) hx0.le
  have hh := NegMomentClosure.blocks hf (fun t => norm_nonneg _) (by linarith : 1≤T) hH
    (by dsimp [B];positivity) step
  change (∫ t in 0..H, f t) ≤ _
  linarith only [hh,hinit,show (2*B+(Real.log H/Real.log 2+1)*B) =
    x^d*(3+Real.log H/Real.log 2)*Real.exp ((K+C+1)*E) by dsimp [B];ring]
end NegMomentClosure
end

section
open Real Filter Set
open scoped Topology
open private NegMomentsHeight.eventual_exp from Conjectures.NegMoments.ZetaUnweightedGoodHeight
namespace NegMomentClosure
noncomputable def scale (x : ℝ) := Real.sqrt (Real.log x)/Real.log (Real.log x)
noncomputable def par (x : ℝ) := Real.log (Real.log x)/2+Real.log (Real.log (Real.log x))

private lemma parameters : Tendsto par atTop atTop := by
  exact ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_div_const (by norm_num : (0:ℝ)<2)).atTop_add_atTop
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

private lemma scale_facts : ∀ᶠ x : ℝ in atTop,
    0<x ∧ 0<Real.log x ∧ 0<scale x ∧
    (Real.log x)^(-(1/((1:ℝ)+1))) / Real.log (Real.log x) = Real.exp (-par x) ∧
    NegMomentClosure.energy (par x) ≤ 4*scale x ∧
    x^(1/2+Real.exp (-par x))=Real.sqrt x*Real.exp (scale x) ∧
    1/2+Real.exp (-par x) ≤ 1+1/Real.log x ∧
    Real.log x ≤ Real.exp (scale x) ∧ 1 ≤ Real.sqrt x ∧ x^(1/4:ℝ) ≤ Real.sqrt x := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have he := NegMomentsHeight.eventual_exp 1 2 (show (0:ℝ)<1/2 by norm_num) zero_lt_one
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (eventually_ge_atTop (4:ℝ)),ht.eventually he] with x hx hl he
  let X := Real.log x
  let l := Real.log X
  change 4≤l at hl
  change 1*l^2*Real.exp (0*l) ≤ 1*Real.exp ((1/2)*l) at he
  simp only [one_mul,zero_mul,Real.exp_zero,mul_one] at he
  have hx0 : 0<x := by linarith
  have hX : 0<X := Real.log_pos (by linarith)
  have hXl : Real.exp l=X := Real.exp_log hX
  have hl0 : 0<l := by linarith
  have hlog0 : 0≤Real.log l := Real.log_nonneg (by linarith)
  have hp : l/2 ≤ par x := by change _ ≤ l/2+Real.log l; linarith
  have hp0 : 0<par x := by linarith
  have hs : Real.sqrt X = Real.exp (l/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hX];congr 1;ring
  have hη : Real.exp (-par x)=1/(Real.sqrt X*l) := by
    rw [Real.exp_neg,par,Real.exp_add,Real.exp_log hl0,hs,one_div]
  have heq : Real.exp (par x)=Real.sqrt X*l := by rw [par,Real.exp_add,Real.exp_log hl0,hs]
  have hs0 := Real.sqrt_pos.mpr hX
  have hs2 := Real.sq_sqrt hX.le
  have hS : 0<scale x := div_pos hs0 hl0
  have hS2 : l ≤ scale x := by
    apply (le_div_iff₀ hl0).mpr
    rw [hs,←sq,show l/2=(1/2)*l by ring];exact he
  have hbig : 1 ≤ Real.sqrt X := by rw [hs];apply Real.one_le_exp;linarith
  refine ⟨hx0,hX,hS,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (1:ℝ)+1=2 by norm_num,Real.rpow_neg (by exact hX.le),←Real.sqrt_eq_rpow,hη]
    simp [div_eq_mul_inv,X,l,mul_comm]
  · change Real.exp (par x)/(par x)^2 ≤ 4*(Real.sqrt X/l)
    rw [heq,div_le_iff₀ (sq_pos_of_pos hp0)]
    have HH := mul_self_le_mul_self (by linarith : 0 ≤ l/2) hp
    field_simp [hl0.ne']
    nlinarith only [HH]
  · rw [Real.rpow_add hx0,←Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0,hη]
    congr 2
    change X*(1/(Real.sqrt X*l))=Real.sqrt X/l
    field_simp;linarith
  · rw [hη];have he2 : 1/(Real.sqrt X*l) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hbig hl0.le]
    change _ ≤ 1+1/X
    linarith [div_pos zero_lt_one hX]
  · exact (Real.log_le_iff_le_exp hX).mp hS2
  · exact Real.one_le_sqrt.mpr (by linarith)
  · rw [Real.sqrt_eq_rpow];apply Real.rpow_le_rpow_of_exponent_le (by linarith);norm_num
end NegMomentClosure
end

section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace NegMomentClosure
noncomputable def M (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)
private lemma mertens (rh : RiemannHypothesis) : ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ᶠ x : ℝ in atTop,
    |M x| ≤ K*Real.sqrt x*Real.exp (C*scale x) := by
  obtain ⟨A,p,hA,_,hp⟩ := Conjectures.NegMoments.TruncatedPerronMobiusR 1 zero_lt_one
  obtain ⟨B,b,hB,_,hg⟩ := Conjectures.NegMoments.ZetaUnweightedGoodHeight rh 1 zero_lt_one
  obtain ⟨D,hD,hd⟩ := NegMomentClosure.vertical rh
  let N := ‖1/(2*(Real.pi:ℂ))‖
  let J := 4+1/Real.log 2
  have hl2 := Real.log_pos (by norm_num : 1<(2:ℝ))
  have hJ : 0<J := by dsimp [J];positivity
  refine ⟨2+4*D,A+1+N*(2*J+2*B),by positivity,by dsimp [N];positivity,?_⟩
  filter_upwards [NegMomentClosure.scale_facts,NegMomentClosure.parameters.eventually hd,
      eventually_ge_atTop p,eventually_ge_atTop b,eventually_ge_atTop (2:ℝ)] with x hf hv hxp hxb hx2
  obtain ⟨hx,hX,hS,hpar,hE,hpow,hdc,hlog,hsqrt,herr⟩ := hf
  let d := 1/2+Real.exp (-par x)
  let c := 1+1/Real.log x
  have hd' : 1/2<d := lt_add_of_pos_right _ (Real.exp_pos _)
  have hc : 1<c := lt_add_of_pos_right _ (by positivity)
  have gh := hg x hxb
  dsimp only at gh
  rw [hpar] at gh
  obtain ⟨H,hxH,hHx,_,hhor⟩ := gh
  change (∫ v in Icc d c, x^v*‖riemannZeta (pt v H)‖^(-(1:ℝ))/H) ≤ B at hhor
  have hH : 0<H := hx.trans_le hxH
  have vbound := hv x H hx (by linarith)
  let W := Real.sqrt x*Real.exp ((2+4*D)*scale x)
  have hW : Real.sqrt x ≤ W := le_mul_of_one_le_right (Real.sqrt_nonneg x) (Real.one_le_exp (by positivity))
  have hW1 : 1≤W := hsqrt.trans hW
  have hL : 3+Real.log H/Real.log 2 ≤ J*Real.exp (scale x) := by
    have hl := Real.log_le_log hH hHx
    rw [Real.log_mul (by norm_num) hx.ne'] at hl
    have hE1 := Real.one_le_exp hS.le
    dsimp [J];field_simp [hl2.ne'];nlinarith [mul_le_mul_of_nonneg_right hE1 hl2.le]
  have hbvert : (∫ t in 0..H, ‖NegMomentClosure.kernel x (pt d t)‖) ≤ J*W := by
    apply vbound.trans
    change x^d*(3+Real.log H/Real.log 2)*Real.exp (D*NegMomentClosure.energy (par x)) ≤ J*W
    calc
      _ ≤ x^d*(J*Real.exp (scale x))*Real.exp (D*(4*scale x)) := by
        gcongr
      _ = _ := by
        rw [hpow];dsimp [W]
        have e : (2+4*D)*scale x = scale x+scale x+D*(4*scale x) := by ring
        rw [e,Real.exp_add,Real.exp_add];ring
  have hcontour := NegMomentClosure.shift rh hx hd' hdc hH hhor
  have hp' := hp x H hxp hxH hHx
  let V := ∫ t in Icc (-H) H, NegMomentClosure.kernel x (pt c t)
  change ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedMobius 1 n : ℝ):ℂ) -
    1/(2*(Real.pi:ℂ)) * ∫ t in Icc (-H) H, (∑' n : ℕ, if 1≤n then
      ((generalizedMobius 1 n:ℝ):ℂ)*(n:ℂ)^(-(pt c t)) else 0) * (x:ℂ)^(pt c t)/(pt c t)‖ ≤ _ at hp'
  have heq (t : ℝ) := NegMomentClosure.dirichlet_series (s := pt c t) (by rwa [NegMomentClosure.pt_re])
  simp_rw [heq,generalizedMobius_at_one] at hp'
  have hk (t : ℝ) : (riemannZeta (pt c t))⁻¹*(x:ℂ)^(pt c t)/(pt c t) = NegMomentClosure.kernel x (pt c t) :=
    (NegMomentClosure.kernel_eq (by
      intro e;have z := congrArg Complex.re e;rw [NegMomentClosure.pt_re,one_re] at z;linarith)).symm
  simp_rw [hk] at hp'
  change ‖((M x:ℝ):ℂ) - 1/(2*(Real.pi:ℂ))*V‖ ≤ A*x^(1/4:ℝ) at hp'
  have hV : ‖V‖ ≤ (2*J+2*B)*W := by
    change ‖V‖ ≤ _ at hcontour
    nlinarith only [hcontour,hbvert,mul_le_mul_of_nonneg_left hW1 hB.le]
  have hM : ‖((M x:ℝ):ℂ)‖ ≤ ‖((M x:ℝ):ℂ)-1/(2*(Real.pi:ℂ))*V‖+‖1/(2*(Real.pi:ℂ))*V‖ :=
    by simpa [dist_eq_norm] using dist_triangle ((M x:ℝ):ℂ) (1/(2*(Real.pi:ℂ))*V) 0
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul] at hM
  change |M x| ≤ ‖_‖ + N*‖V‖ at hM
  calc
    _ ≤ A*W + N*((2*J+2*B)*W) :=
      hM.trans (add_le_add (hp'.trans (mul_le_mul_of_nonneg_left (herr.trans hW) hA.le))
        (mul_le_mul_of_nonneg_left hV (norm_nonneg _)))
    _ ≤ _ := by rw [mul_assoc (A+1+N*(2*J+2*B))]; change _ ≤ (A+1+N*(2*J+2*B))*W; nlinarith only [hW1]
end NegMomentClosure
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace NegMomentClosure
private noncomputable def squares : ArithmeticFunction ℤ := liouville * (ζ : ArithmeticFunction ℤ)

private lemma square_value {n : ℕ} (hn : n ≠ 0) : squares n = if IsSquare n then 1 else 0 := by
  classical
  have H (p k : ℕ) (hp : p.Prime) : squares (p^k) = if Even k then 1 else 0 := by
    rw [squares,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero),cardFactors_apply_prime_pow hp,
      neg_one_geom_sum,Nat.even_add_one,ite_not]
  have hm : squares.IsMultiplicative := isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  rw [IsMultiplicative.multiplicative_factorization squares hm hn]
  change (∏ p ∈ n.primeFactors, squares (p ^ n.factorization p)) = _
  split_ifs with hsq
  · apply prod_eq_one
    intro p hp
    simp [H _ _ (Nat.prime_of_mem_primeFactors hp),
      Nat.isSquare_iff_even_factorization.mp hsq p (Nat.prime_of_mem_primeFactors hp)]
  · rw [Nat.isSquare_iff_even_factorization] at hsq
    push Not at hsq
    obtain ⟨p,hp,hk⟩ := hsq
    apply prod_eq_zero_iff.mpr
    have hpm : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact fun he => (Nat.not_even_iff_odd.mpr hk) (he ▸ (Even.zero (α := ℕ)))
    exact ⟨p,hpm,by simp [H _ _ hp,Nat.not_even_iff_odd.mpr hk]⟩

private lemma square_conv {n N : ℕ} (hn : n ≠ 0) (hnN : n≤N) :
    liouville n = ∑ k ∈ Finset.Icc 1 N, if k^2 ∣ n then moebius (n/k^2) else 0 := by
  classical
  have hf : squares * moebius = liouville := by simp [squares,mul_assoc]
  rw [←hf,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun u v => squares u*moebius v)]
  calc
    _ = ∑ d ∈ n.divisors.filter IsSquare, moebius (n/d) := by
      rw [sum_filter];apply sum_congr rfl;intro d hd
      rw [square_value (Nat.pos_of_mem_divisors hd).ne']
      split_ifs <;> simp
    _ = _ := by
      rw [←sum_filter]
      apply sum_nbij' Nat.sqrt (·^2)
      · intro d hd
        obtain ⟨hd,⟨k,rfl⟩⟩ := mem_filter.mp hd
        simp only [Nat.sqrt_eq,mem_filter,mem_Icc]
        have hpos := Nat.pos_of_mem_divisors hd
        have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)).trans hnN
        exact ⟨⟨by by_contra! h;interval_cases k;omega,
          (Nat.le_mul_self k).trans hle⟩,by simpa [pow_two] using Nat.dvd_of_mem_divisors hd⟩
      · intro k hk
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,hn⟩,⟨k,pow_two k⟩⟩
      · intro d hd;obtain ⟨k,rfl⟩ := (mem_filter.mp hd).2;rw [Nat.sqrt_eq,pow_two]
      · intro k _;exact Nat.sqrt_eq' k
      · intro d hd;obtain ⟨k,rfl⟩ := (mem_filter.mp hd).2;rw [Nat.sqrt_eq,pow_two]

private lemma multiples (N k : ℕ) (hk : 0<k) :
    (∑ n ∈ Finset.Icc 1 N, if k ∣ n then moebius (n/k) else 0) =
      ∑ m ∈ Finset.Icc 1 (N/k), moebius m := by
  rw [←sum_filter]
  apply sum_nbij' (·/k) (·*k)
  · intro n hn
    obtain ⟨hn,hkn⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hk).mpr (by simpa using Nat.le_of_dvd h1 hkn),
      Nat.div_le_div_right h2⟩
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hk,(Nat.le_div_iff_mul_le hk).mp h2⟩,
      dvd_mul_left ..⟩
  · intro n hn; exact Nat.div_mul_cancel (mem_filter.mp hn).2
  · intro m _; exact Nat.mul_div_cancel _ hk
  · intros; rfl

private lemma square_sum (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ)) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x/(k:ℝ)^2⌋₊, (moebius m : ℝ) := by
  simp_rw [←Nat.cast_pow,Nat.floor_div_natCast]
  exact_mod_cast (calc
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liouville n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          if k^2 ∣ n then moebius (n/k^2) else 0 :=
      sum_congr rfl (fun n hn => square_conv (by have := (mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2)
    _ = _ := by rw [sum_comm];apply sum_congr rfl;intro k hk
                exact multiples _ _ (pow_pos (mem_Icc.mp hk).1 _))
end NegMomentClosure
end

section
open Real Set MeasureTheory Filter Finset
open scoped Topology
namespace NegMomentClosure
private lemma scale_mono {x y : ℝ} (hy : Real.exp (Real.exp 2)≤y) (hyx : y≤x) : scale y ≤ scale x := by
  let u := Real.log (Real.log y)
  let v := Real.log (Real.log x)
  have hy0 := (Real.exp_pos _).trans_le hy
  have hly := (Real.le_log_iff_exp_le hy0).mpr hy
  have hly0 := (Real.exp_pos _).trans_le hly
  have hu : 2 ≤ u := (Real.le_log_iff_exp_le hly0).mpr hly
  have hv : u≤v := Real.log_le_log hly0 (Real.log_le_log hy0 hyx)
  have hv0 : 0<v := by linarith
  have e {z : ℝ} (hz : 0<Real.log z) : Real.sqrt (Real.log z)=Real.exp (Real.log (Real.log z)/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hz];congr 1;ring
  unfold scale
  rw [e hly0,e (hly0.trans_le (Real.log_le_log hy0 hyx))]
  change Real.exp (u/2)/u ≤ Real.exp (v/2)/v
  apply (div_le_div_iff₀ (by linarith) hv0).mpr
  rw [show v/2 = u/2+(v-u)/2 by ring,Real.exp_add]
  have he := Real.add_one_le_exp ((v-u)/2)
  have h : v ≤ Real.exp ((v-u)/2)*u := by
    nlinarith only [mul_le_mul_of_nonneg_right he (by linarith : 0≤u),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (u/2)).le]

private lemma M_trivial {y : ℝ} (hy : 0≤y) : |M y| ≤ y := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1:ℝ) := by
      apply sum_le_sum;intro n _
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
    _ ≤ _ := by simpa using Nat.floor_le hy

private lemma joint (rh : RiemannHypothesis) : ∃ C K x0 : ℝ, 0<C ∧ 0<K ∧ Real.exp 2≤x0 ∧
    ∀ x : ℝ, x0≤x → |M x| ≤ K*Real.sqrt x*Real.exp (C*scale x) ∧
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ)| ≤
        K*Real.sqrt x*Real.exp (C*scale x) := by
  obtain ⟨C,K,hC,hK,hm⟩ := NegMomentClosure.mertens rh
  obtain ⟨m,hm⟩ := eventually_atTop.mp hm
  let R := max m (Real.exp (Real.exp 2))
  let B := K+Real.sqrt R
  have hR : 0<R := (Real.exp_pos _).trans_le (le_max_right ..)
  have hB : 0<B := add_pos_of_pos_of_nonneg hK (Real.sqrt_nonneg _)
  obtain ⟨w,hw⟩ := eventually_atTop.mp NegMomentClosure.scale_facts
  refine ⟨C+1,2*B,max (Real.exp 2) (max R w),by linarith,by positivity,le_max_left ..,?_⟩
  intro x hx
  have hRx : R≤x := (le_max_left ..).trans ((le_max_right ..).trans hx)
  have hwx : w≤x := (le_max_right ..).trans ((le_max_right ..).trans hx)
  obtain ⟨hx0,_,hS,_,_,_,_,hlog,_,_⟩ := hw x hwx
  have hx1 : 1≤x := by linarith [Real.add_one_le_exp 2,(le_max_left (Real.exp 2) (max R w)).trans hx]
  have hex : 1≤Real.exp (C*scale x) := Real.one_le_exp (mul_nonneg hC.le hS.le)
  have bound {y : ℝ} (hy : 0≤y) (hyx : y≤x) :
      |M y| ≤ B*Real.sqrt y*Real.exp (C*scale x) := by
    rcases le_total R y with h|h
    · exact (hm y ((le_max_left ..).trans h)).trans (by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (scale_mono ((le_max_right ..).trans h) hyx) hC.le))
          (Real.exp_pos _).le (mul_nonneg hB.le (Real.sqrt_nonneg _)))
    · apply (M_trivial hy).trans
      have hs : y ≤ B*Real.sqrt y := by
        calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
             _ ≤ _ := ?_
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_sqrt h).trans (le_add_of_nonneg_left hK.le)
      exact hs.trans (le_mul_of_one_le_right (mul_nonneg hB.le (Real.sqrt_nonneg _)) hex)
  have hprod : Real.exp ((C+1)*scale x) = Real.exp (C*scale x)*Real.exp (scale x) := by rw [add_mul,one_mul,Real.exp_add]
  constructor
  · apply (bound hx0.le le_rfl).trans
    have hB2 : B≤2*B := by linarith
    gcongr
    linarith
  · rw [NegMomentClosure.square_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    let F := B*Real.sqrt x*Real.exp (C*scale x)
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, F*(k:ℝ)⁻¹ := by
        apply sum_le_sum;intro k hk
        have hk1 : 1≤(k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        have hk0 : 0<(k:ℝ) := by linarith
        have hky : x/(k:ℝ)^2 ≤ x := div_le_self hx0.le (one_le_pow₀ hk1)
        apply (bound (div_nonneg hx0.le (sq_nonneg _)) hky).trans_eq
        rw [Real.sqrt_div hx0.le,Real.sqrt_sq hk0.le];dsimp [F];ring
      _ = F*(harmonic ⌊x⌋₊ : ℝ) := by simp [harmonic_eq_sum_Icc,mul_sum]
      _ ≤ F*(1+Real.log x) := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log x hx1) (by dsimp [F];positivity)
      _ ≤ F*(2*Real.exp (scale x)) := by gcongr;linarith [Real.one_le_exp hS.le]
      _ = _ := by dsimp [F];rw [hprod];ring
end NegMomentClosure

theorem Conjectures.NegMoments.MertensLiouvilleRhClosure :
RiemannHypothesis → ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) ∧ |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ)| ≤ K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) := by
  simpa only [NegMomentClosure.M,NegMomentClosure.scale,mul_div_assoc] using NegMomentClosure.joint
end
