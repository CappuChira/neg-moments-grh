import Mathlib
import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

section
open Complex MeasureTheory Set Filter Bornology Metric
open scoped Topology
open private norm_riemannZeta_le mem_zetaAbelContinuationDomain_of_re zetaAbelContinuationReLower from Conjectures.NegMoments.ZetaHadamardVerticalDeriv
open private NegMomentsGW.Landau.tsum_inv_sq_from_two_le_three_quarters from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace NegMomentsHeight

private lemma far {z : ℂ} (hz : 4 ≤ z.re) : ‖riemannZeta z - 1‖ ≤ 3/16 := by
  let χ : DirichletCharacter ℂ 1 := 1
  rw [←DirichletCharacter.LFunction_modOne_eq]
  change ‖DirichletCharacter.LFunction χ z - 1‖ ≤ _
  have hr : 1 < z.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hr]
  have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hr
  change ‖(∑' n : ℕ, LSeries.term (χ ·) z n) - 1‖ ≤ _
  rw [←hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    LSeries.term_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero]
  simp only [Nat.cast_one, one_cpow, div_one, map_one, add_sub_cancel_left]
  have hsn := (hs.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))).norm
  have hsg : Summable (fun k : ℕ => 1 / ((k+2:ℕ):ℝ)^2) := by
    have H := Real.summable_nat_rpow.mpr (show (-2:ℝ) < -1 by norm_num)
    refine Summable.congr (H.comp_injective (fun _ _ h => Nat.succ.inj (Nat.succ.inj h))) fun k => ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity), Real.rpow_two, one_div]
  have hd (k : ℕ) : ‖LSeries.term (χ ·) z (k+2)‖ ≤ 1/4 * (1 / ((k+2:ℕ):ℝ)^2) := by
    rw [LSeries.term_of_ne_zero (by omega), norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    set n : ℝ := ((k+2:ℕ):ℝ)
    have hn : 2 ≤ n := by dsimp [n]; norm_num
    have hpow : n^4 ≤ n^z.re := by
      rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hz)
    apply (div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity : 0 < n^4) hpow).trans
    field_simp
    nlinarith [sq_nonneg (n-2), mul_nonneg (sq_nonneg n) (show 0 ≤ n^2-4 by nlinarith [sq_nonneg (n-2)])]
  apply (norm_tsum_le_tsum_norm hsn).trans
  apply (Summable.tsum_le_tsum hd hsn (hsg.mul_left (1/4))).trans
  rw [tsum_mul_left]
  linarith [NegMomentsGW.Landau.tsum_inv_sq_from_two_le_three_quarters]

private theorem exists_height {x d : ℝ} (hx : 1000000 ≤ x) (hd : 1/2 ≤ d) (hd1 : d ≤ 1) :
    ∃ H : ℝ, x ≤ H ∧ H ≤ 2*x ∧ 1/2 ≤ ‖riemannZeta ((d:ℂ)+(H:ℂ)*I)‖ := by
  by_contra! bad
  let m := 3*x/2
  let w : ℂ := ⟨4,m⟩
  let D (s : ℂ) := s + 100 - (m:ℂ)*I
  let F (s : ℂ) := riemannZeta s / (D s)^2
  let U := Ioo d 100 ×ℂ Ioo x (2*x)
  have hdr : d < 100 := by linarith
  have hxx : x < 2*x := by linarith
  have hcl : closure U = Icc d 100 ×ℂ Icc x (2*x) := by
    dsimp only [U]; rw [closure_reProdIm, closure_Ioo hdr.ne, closure_Ioo hxx.ne]
  have hD (s : ℂ) : (D s).re = s.re+100 := by simp [D]
  have hi (s : ℂ) : (D s).im = s.im-m := by simp [D]
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_Ioo d 100).reProdIm (isBounded_Ioo x (2*x)))
      (f := F) (C := 1/16000) (z := w)
  have hw : w ∈ closure U := by rw [hcl]; exact ⟨⟨by dsimp [w]; linarith, by norm_num [w]⟩,
                                                      ⟨by dsimp [w,m]; linarith, by dsimp [w,m]; linarith⟩⟩
  have hF : DiffContOnCl ℂ F U := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    intro s hs
    obtain ⟨⟨hsd,_⟩,⟨hsx,_⟩⟩ := hs
    have h1 : s ≠ 1 := by intro e; simp [e] at hsx; linarith
    have hre := hD s
    have hn : D s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hden : DifferentiableAt ℂ (fun z => (D z)^2) s := by dsimp [D]; fun_prop
    exact ((differentiableAt_riemannZeta h1).div hden (pow_ne_zero 2 hn)).differentiableWithinAt
  have hb := H hF (fun s hs => ?_) hw
  · have he : D w = 104 := by apply Complex.ext <;> norm_num [hD,hi,w]
    have hf := far (z := w) (by norm_num [w])
    have ht := norm_sub_norm_le (1:ℂ) (1-riemannZeta w)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at ht
    simp only [F,he,norm_div,norm_pow,Complex.norm_ofNat] at hb
    norm_num at hb
    linarith
  · have hc : s ∈ closure U := frontier_subset_closure hs
    rw [hcl] at hc
    obtain ⟨⟨hds,hsr⟩,⟨hxs,hst⟩⟩ := hc
    have hnr := (hD s) ▸ Complex.re_le_norm (D s)
    have hdpos : 0 < ‖D s‖ := by linarith
    change ‖riemannZeta s / (D s)^2‖ ≤ _
    rw [norm_div,norm_pow,div_le_div_iff₀ (sq_pos_of_pos hdpos) (by norm_num : (0:ℝ)<16000),one_mul]
    rw [frontier_reProdIm,closure_Ioo hxx.ne,frontier_Ioo hdr,closure_Ioo hdr.ne,frontier_Ioo hxx] at hs
    rcases hs with h | h
    · have ha := Complex.abs_im_le_norm (D s)
      rw [hi] at ha
      have he : s.im = x ∨ s.im = 2*x := h.2
      have hy : x/2 ≤ ‖D s‖ := by rcases he with e | e <;> rw [e] at ha <;> dsimp [m] at ha <;> exact (by rcases abs_le.mp ha with ⟨a,b⟩; linarith)
      have hne : s ≠ 1 := by intro e; simp [e] at hxs; linarith
      have hz := norm_riemannZeta_le s (mem_zetaAbelContinuationDomain_of_re hne (by change 1/10 < s.re; linarith))
      have hsub := Complex.im_le_norm (s-1)
      simp only [sub_im,one_im,sub_zero] at hsub
      have hinv : ‖1/(s-1)‖ ≤ 1 := by rw [norm_div,norm_one,div_le_one (by linarith)]; linarith
      have hsle := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re),abs_of_nonneg (by linarith : 0 ≤ s.im)] at hsle
      have hdiv : ‖s‖ / s.re ≤ (100+2*x)*2 := by
        apply (div_le_iff₀ (by linarith)).mpr
        nlinarith [mul_nonneg (show 0 ≤ 100+2*x by linarith) (show 0 ≤ 2*s.re-1 by linarith)]
      nlinarith only [hz,hinv,hdiv,sq_le_sq' (by linarith : -(‖D s‖) ≤ x/2) hy,
        mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-1000000 by linarith),hx]
    · have he : s.re = d ∨ s.re = 100 := h.1
      rcases he with e | e
      · have eqn : (d:ℂ)+(s.im:ℂ)*I = s := by rw [←e]; exact Complex.re_add_im s
        have hh := bad s.im hxs hst
        rw [eqn] at hh
        nlinarith [sq_nonneg (‖D s‖-100)]
      · have hf := far (z := s) (by linarith)
        have hz := norm_sub_norm_le (riemannZeta s) (1:ℂ)
        rw [norm_one] at hz
        nlinarith [sq_nonneg (‖D s‖-200)]

end NegMomentsHeight

end

section
open Complex MeasureTheory Set Filter Bornology Metric
open scoped Topology
open private norm_riemannZeta_le mem_zetaAbelContinuationDomain_of_re zetaAbelContinuationReLower from Conjectures.NegMoments.ZetaHadamardVerticalDeriv
open private NegMomentsGW.Landau.tsum_inv_sq_from_two_le_three_quarters from Conjectures.NegMoments.ZetaGuinandWeilInequality

open private NegMomentsGW.primes NegMomentsGW.weight NegMomentsGW.finished NegMomentsGW.L NegMomentsGW.L_nonpos NegMomentsGW.E NegMomentsGW.dt NegMomentsGW.poleError NegMomentsGW.line from Conjectures.NegMoments.ZetaGuinandWeilInequality
open private Conjectures.NegMoments.bineq from Conjectures.NegMoments.BeurlingSelbergMajorant

namespace NegMomentsHeight
open NegMomentsGW
open Real
private noncomputable def loss (a h : ℝ) := -Real.log (1-Real.exp (-(a*h)))

private lemma w_bounds {a h y : ℝ} (ha : 0<a) (ha1 : a≤1) (hh : 0<h)
    (hy : 0<y) (hyh : y≤h) :
    0 ≤ NegMomentsGW.weight a h y ∧ NegMomentsGW.weight a h y ≤ 8*(1+loss a h) ∧
      NegMomentsGW.weight a h y ≤ (1-Real.exp (-(a*h)))^(-2:ℤ)*Real.exp (-(a*y)) := by
  have H := Conjectures.NegMoments.bineq ha (by linarith) hh hy hyh
  simp only [NegMomentsGW.weight,abs_of_pos hy,hyh,ite_true]
  change 0 ≤ _ ∧ _ ≤ 8*(1+(y/h)*(1-y/h)*loss a h) ∧ _ ∧ _ at H
  refine ⟨H.1,H.2.1.trans ?_,H.2.2.2⟩
  have ht := (div_le_one hh).mpr hyh
  have hy0 := div_pos hy hh
  have hb : (y/h)*(1-y/h) ≤ 1 := by nlinarith [sq_nonneg (y/h)]
  have hL : 0 ≤ loss a h := neg_nonneg.mpr (NegMomentsGW.L_nonpos ha hh)
  linarith [mul_le_mul_of_nonneg_right hb hL]

private lemma dirichlet {h : ℝ} (hh : 1≤h) (S : Finset ℕ) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / ((n:ℝ)^(1+1/h) * Real.log n) ≤
      Real.log (h+2) := by
  let s : ℝ := 1+1/h
  have hh0 : 0 < h := by linarith
  have hs : 1<s := by dsimp [s]; linarith [one_div_pos.mpr hh0]
  let f := fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n)
  have hnon (n : ℕ) : 0 ≤ f n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [f]
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast hn)))
  have hsum : Summable f := by
    apply Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (n:ℝ)^(-s))
      (Real.summable_nat_rpow.mpr (by linarith))
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn1 : (1:ℝ)<n := by exact_mod_cast hn
    have hlog := Real.log_pos hn1
    rw [Real.norm_of_nonneg (hnon n),Real.rpow_neg (by positivity)]
    change _ / (_ * _) ≤ _
    rw [div_le_iff₀ (by positivity),inv_mul_cancel_left₀ (by positivity)]
    exact ArithmeticFunction.vonMangoldt_le_log
  apply (hsum.sum_le_tsum S (fun n _ => hnon n)).trans
  change (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n)) ≤ _
  rw [←log_riemannZeta_eq hs]
  apply Real.log_le_log (riemannZeta_re_pos_of_one_lt hs)
  apply (Complex.re_le_norm _).trans
  have hne : (s:ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  have H := norm_riemannZeta_le (s:ℂ) (mem_zetaAbelContinuationDomain_of_re hne (by change 1/10<s; linarith))
  have hs0 : 0 < s := by linarith
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,norm_div,Complex.ofReal_one,norm_one,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hs.le),Complex.norm_real,Real.norm_of_nonneg hs0.le,
    Complex.ofReal_re,div_self hs0.ne'] at H
  simp only [s,add_sub_cancel_left,one_div,inv_inv] at H ⊢; linarith

private lemma primes_bound {a h p B : ℝ} (hh : 1 ≤ h) (hB : 0 ≤ B)
    (hw : ∀ y : ℝ, 0<y → y≤h → 0≤NegMomentsGW.weight a h y ∧ NegMomentsGW.weight a h y ≤ B*Real.exp (-(p*y)))
    (t : ℝ) :
    -(NegMomentsGW.primes a h t).re ≤ B*Real.exp (1+max (1/2-p) 0*h)*Real.log (h+2) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let s : ℝ := 1+1/h
  let T := B*Real.exp (1+max (1/2-p) 0*h)
  have hh0 : 0<h := by linarith
  calc
    _ ≤ ‖NegMomentsGW.primes a h t‖ := by simpa using Complex.re_le_norm (-(NegMomentsGW.primes a h t))
    _ ≤ ∑ n ∈ S, ‖((NegMomentsGW.weight a h (Real.log n)*ArithmeticFunction.vonMangoldt n /
        (Real.log n * Real.sqrt n) : ℝ):ℂ) * (n:ℂ)^(-(t:ℂ)*I)‖ := norm_sum_le ..
    _ ≤ ∑ n ∈ S, T*(ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn2,hnM⟩ := Finset.mem_Icc.mp hn
      have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
      have hn0 : 0<(n:ℝ) := by linarith
      let y := Real.log n
      have hy : 0<y := Real.log_pos hn1
      have hyh : y ≤ h := Real.log_le_iff_le_exp hn0 |>.mpr
        ((Nat.cast_le.mpr hnM).trans (Nat.floor_le (by positivity)))
      obtain ⟨hwb,hwB⟩ := hw y hy hyh
      have hnphase : ‖(n:ℂ)^(-(t:ℂ)*I)‖ = 1 := by
        rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn0]; simp
      rw [norm_mul,hnphase,mul_one,Complex.norm_real,Real.norm_of_nonneg (by
        exact div_nonneg (mul_nonneg hwb ArithmeticFunction.vonMangoldt_nonneg) (by positivity))]
      have hyd : y/h ≤ 1 := (div_le_one hh0).mpr hyh
      have hey : Real.exp (-(p*y)) * ((n:ℝ)^s) ≤ Real.exp (1+max (1/2-p) 0*h)*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,←Real.exp_add,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have H := mul_le_mul (le_max_left (1/2-p) 0) hyh hy.le (le_max_right _ _)
        change -(p*y)+y*s ≤ 1+max (1/2-p) 0*h+y*(1/2)
        dsimp only [s]
        rw [mul_add,mul_one,mul_one_div]
        linarith only [H,hyd]
      dsimp only [T]
      have hspos := Real.rpow_pos_of_pos hn0 s
      have hnrt := Real.sqrt_pos.mpr hn0
      have H := (mul_le_mul_of_nonneg_right hwB hspos.le).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hey hB)
      have hv := mul_le_mul_of_nonneg_right H (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      change _ / (y*Real.sqrt n) ≤ _ * (_ / ((n:ℝ)^s*y))
      rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos hy hnrt) (mul_pos hspos hy)]
      simpa only [y,one_div,mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right hv hy.le
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (dirichlet hh S) (by dsimp [T]; positivity)

private lemma loss_small {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1/2) :
    -Real.log (1-q) ≤ 2*q := by
  have h : 0 < 1-q := by linarith
  rw [←Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr h)).trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ h]
  nlinarith [mul_nonneg hq (show 0 ≤ 1-2*q by linarith)]

private lemma loss_near {a h l b k : ℝ} (hl : 1≤l) (hb : 0<b) (hk : 1≤k)
    (ha : Real.exp (-(b*l))/l ≤ a) (he : h=k*l) :
    loss a h ≤ 1+b*l := by
  have hl0 : 0<l := by linarith
  have h1 : Real.exp (-(b*l)) ≤ a*h := by
    have H := (div_le_iff₀ hl0).mp ha
    have ha0 : 0 ≤ a := (div_pos (Real.exp_pos _) hl0).le.trans ha
    nlinarith [mul_nonneg (mul_nonneg ha0 hl0.le) (sub_nonneg.mpr hk)]
  have hu : 0<a*h := (Real.exp_pos _).trans_le h1
  have hd := Real.add_one_le_exp (a*h)
  have hq : 0 < 1-Real.exp (-(a*h)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdinv : (1-Real.exp (-(a*h)))⁻¹ ≤ 1 + (a*h)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hq,Real.exp_neg]
    rw [inv_eq_one_div]
    have e : 1 ≤ (1+1/(a*h))*(1-(Real.exp (a*h))⁻¹) := by
      calc 1 = (a*h+1)*(a*h) / ((a*h)*(a*h+1)) := by rw [mul_comm (a*h+1),div_self (by positivity)]
           _ ≤ (1+1/(a*h))*(1-(Real.exp (a*h))⁻¹) := by
             have hh : (Real.exp (a*h))⁻¹ ≤ (a*h+1)⁻¹ := inv_anti₀ (by positivity) hd
             calc _ = (1+1/(a*h))*(1-(a*h+1)⁻¹) := by generalize a*h = u at hu ⊢; field_simp; ring
                  _ ≤ _ := by gcongr
    simpa [one_div,mul_comm] using e
  have hei : (a*h)⁻¹ ≤ Real.exp (b*l) := by
    rw [Real.exp_neg] at h1
    exact inv_le_of_inv_le₀ (Real.exp_pos _) h1
  have he1 : 1 ≤ Real.exp (b*l) := Real.one_le_exp (by positivity)
  have H := Real.log_le_log (inv_pos.mpr hq)
    (hdinv.trans (show 1+(a*h)⁻¹ ≤ 2*Real.exp (b*l) by linarith))
  rw [Real.log_inv,Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at H
  dsimp only [loss]; linarith [Real.log_two_lt_d9]

private lemma gw_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ a h t X p B : ℝ, 0<a → a≤1 → 1≤h → h≤2*Real.log X →
      10≤X → Real.exp X≤t → t≤2*Real.exp X → 0≤B →
      (∀ y : ℝ, 0<y → y≤h → 0≤NegMomentsGW.weight a h y ∧
        NegMomentsGW.weight a h y ≤ B*Real.exp (-(p*y))) →
      -Real.log ‖riemannZeta (NegMomentsGW.line a t)‖ ≤
        (X+2)*loss a h/h + B*Real.exp (1+max (1/2-p) 0*h)*Real.log (h+2) + C*(1+loss a h) := by
  obtain ⟨C,hC,H⟩ := NegMomentsGW.finished rh
  refine ⟨10*C,by positivity,fun a h t X p B ha ha1 hh hhX hX hXt htX hB hw => ?_⟩
  have he := Real.add_one_le_exp X
  have ht : 10≤t := by linarith
  have ht0 : 0<t := by linarith
  have hhn : 0<h := by linarith
  have hl : 0≤loss a h := neg_nonneg.mpr (NegMomentsGW.L_nonpos ha hhn)
  have hv := H a h t ha ha1 hhn (by rwa [abs_of_pos ht0])
  have hr : Real.exp (h/2) ≤ X := by
    calc Real.exp (h/2) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
         _ = X := Real.exp_log (by linarith)
  have hlog : NegMomentsGW.dt t ≤ X+2 := by
    change Real.log (2+|t|) ≤ _
    rw [abs_of_pos ht0]
    apply (Real.log_le_iff_le_exp (by linarith)).mpr
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  have hs : (1+loss a h)/h^2 ≤ 1+loss a h := div_le_self (by linarith) (by nlinarith [sq_nonneg (h-1)])
  have hi : loss a h/h ≤ loss a h := div_le_self hl hh
  have hP : NegMomentsGW.poleError a h t ≤ 4*(1+loss a h) := by
    change |t|^(-2:ℤ)*(1+(1+Real.exp (h/2))*(1+loss a h)/h^2) ≤ _
    rw [abs_of_pos ht0,zpow_neg,zpow_ofNat,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
    rw [mul_div_assoc]
    have H1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+Real.exp (h/2))
    have H2 := mul_le_mul_of_nonneg_right hr (by linarith : 0≤1+loss a h)
    have H3 : 2+X ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
    nlinarith only [H1,H2,mul_le_mul_of_nonneg_right H3 (by linarith : 0≤1+loss a h),hl,
      mul_nonneg (sq_nonneg t) (by linarith : 0≤1+loss a h)]
  have hG := (primes_bound hh hB hw t)
  have hM := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hl) hhn.le
  change -Real.log _ ≤ NegMomentsGW.dt t*loss a h/h - _ +
    C*(1+loss a h/h+(1+loss a h)/h^2+NegMomentsGW.poleError a h t) at hv
  linarith only [hv,hG,hM,mul_le_mul_of_nonneg_left (show
    1+loss a h/h+(1+loss a h)/h^2+NegMomentsGW.poleError a h t ≤ 10*(1+loss a h) by linarith) hC.le]
end NegMomentsHeight

end

section
open Complex MeasureTheory Set Filter Real
open scoped Topology
open private NegMomentsGW.line NegMomentsGW.weight NegMomentsGW.L_nonpos from Conjectures.NegMoments.ZetaGuinandWeilInequality
namespace NegMomentsHeight

private lemma bounds (rh : RiemannHypothesis) : ∃ A : ℝ, 1≤A ∧ ∀ a l t : ℝ,
    0<a → a≤1 → 10≤l → Real.exp (Real.exp l)≤t → t≤2*Real.exp (Real.exp l) →
    (1≤a*(2*l) →
      -Real.log ‖riemannZeta (NegMomentsGW.line a t)‖ ≤
        A*(1+Real.log (2*l+2))*Real.exp (max (1/2-a) 0*(2*l))) ∧
    (∀ b k : ℝ, 0<b → b≤1 → 1≤k → k≤2 → Real.exp (-(b*l))/l≤a →
      -Real.log ‖riemannZeta (NegMomentsGW.line a t)‖ ≤
        (Real.exp l+2)*(1+b*l)/(k*l) + A*l^2*Real.exp (k*l/2)) := by
  obtain ⟨C,hC,HG⟩ := NegMomentsHeight.gw_bound rh
  refine ⟨100*(C+1),by linarith,fun a l t ha ha1 hl ht ht' => ?_⟩
  have hl0 : 0<l := by linarith
  have hX := Real.add_one_le_exp l
  have hbig : 10≤Real.exp l := by linarith
  have hlog : 0≤Real.log (2*l+2) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (2*l+2) ≤ 3*l := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<2*l+2)]
  have he1 := Real.exp_one_lt_d9
  constructor
  · intro hcut
    let q := Real.exp (-(a*(2*l)))
    have hq : 0<q := Real.exp_pos _
    have hq' : q ≤ 1/2 := by
      dsimp [q]; rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      linarith [Real.add_one_le_exp (a*(2*l))]
    have hw := fun y (hy : 0<y) (hyh : y≤2*l) => NegMomentsHeight.w_bounds ha ha1 (by linarith : 0<2*l) hy hyh
    have hpo : (1-q)^(-2:ℤ) ≤ 4 := by
      rw [zpow_neg,zpow_ofNat,inv_le_comm₀ (sq_pos_of_pos (by linarith : 0<1-q)) (by norm_num)]
      nlinarith [sq_nonneg (1/2-q)]
    have H := HG a (2*l) t (Real.exp l) a 4 ha ha1 (by linarith) (by rw [Real.log_exp])
      hbig ht ht' (by norm_num) (fun y hy hyh => ⟨(hw y hy hyh).1,
        (hw y hy hyh).2.2.trans (mul_le_mul_of_nonneg_right hpo (Real.exp_pos _).le)⟩)
    let E := Real.exp (max (1/2-a) 0*(2*l))
    have hE : 1≤E := Real.one_le_exp (mul_nonneg (le_max_right ..) (by linarith))
    have hEq : Real.exp l*q ≤ E := by
      dsimp [E,q]; rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right (le_max_left (1/2-a) 0) (by linarith : 0≤2*l)]
    have hL := NegMomentsHeight.loss_small hq.le hq'
    change NegMomentsHeight.loss a (2*l) ≤ 2*q at hL
    have hL0 : 0 ≤ NegMomentsHeight.loss a (2*l) := neg_nonneg.mpr (NegMomentsGW.L_nonpos ha (by linarith))
    have hG : (Real.exp l+2)*NegMomentsHeight.loss a (2*l)/(2*l) ≤ 4*E := by
      apply (div_le_self (by positivity) (by linarith)).trans
      nlinarith only [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ Real.exp l+2), hEq,hq',hE]
    rw [Real.exp_add] at H
    have hZ := mul_nonneg (sub_nonneg.mpr hE) hlog
    have hQ := mul_nonneg (show 0≤3-Real.exp 1 by linarith) (mul_nonneg (Real.exp_pos _).le hlog : 0≤E*Real.log (2*l+2))
    change _ ≤ _ + 4*(Real.exp 1*E)*Real.log (2*l+2) + _ at H
    have HC := mul_le_mul_of_nonneg_left (show 1+NegMomentsHeight.loss a (2*l)≤2 by linarith) hC.le
    have Hlarge : 1≤(1+Real.log (2*l+2))*E := one_le_mul_of_one_le_of_one_le (by linarith) hE
    change _ ≤ 100*(C+1)*(1+Real.log (2*l+2))*E
    nlinarith only [H,hG,hQ,HC,hZ,hE,hlog,hC,mul_le_mul_of_nonneg_left Hlarge hC.le]
  · intro b k hb hb1 hk hk2 ha'
    have hkl : l≤k*l := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hl0.le]
    have hkl2 : k*l≤2*l := by nlinarith [mul_nonneg (sub_nonneg.mpr hk2) hl0.le]
    have hL := NegMomentsHeight.loss_near (by linarith : 1≤l) hb hk ha' (h := k*l) rfl
    have hL' : NegMomentsHeight.loss a (k*l) ≤ 1+l := by nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hl0.le]
    have hL0 : 0 ≤ NegMomentsHeight.loss a (k*l) := neg_nonneg.mpr (NegMomentsGW.L_nonpos ha (by linarith))
    have H := HG a (k*l) t (Real.exp l) 0 (8*(1+NegMomentsHeight.loss a (k*l))) ha ha1 (by linarith)
      (by rwa [Real.log_exp]) hbig ht ht' (by positivity) (fun y hy hyh => by
        simpa using And.intro (NegMomentsHeight.w_bounds ha ha1 (by linarith : 0<k*l) hy hyh).1
          (NegMomentsHeight.w_bounds ha ha1 (by linarith : 0<k*l) hy hyh).2.1)
    rw [show max (1/2-(0:ℝ)) 0*(k*l) = k*l/2 by rw [max_eq_left (by norm_num)]; ring,Real.exp_add] at H
    have hterm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity : 0≤Real.exp l+2)) (by linarith : 0≤k*l)
    have hlg := (Real.log_le_log (by linarith : 0<k*l+2) (by linarith : k*l+2≤2*l+2)).trans hlog'
    have he : 1≤Real.exp (k*l/2) := Real.one_le_exp (by positivity)
    have hlg0 : 0 ≤ Real.log (k*l+2) := Real.log_nonneg (by linarith)
    have hprod : 8*(1+NegMomentsHeight.loss a (k*l))*(Real.exp 1*Real.exp (k*l/2))*Real.log (k*l+2) ≤
        96*l^2*Real.exp (k*l/2) := by
      calc _ ≤ 8*(4/3*l)*(3*Real.exp (k*l/2))*(3*l) := by gcongr <;> linarith
           _ = _ := by ring
    have hbnd : 1+NegMomentsHeight.loss a (k*l) ≤ 100*l^2*Real.exp (k*l/2) := by
      nlinarith only [hL',hl,sq_nonneg (l-1),mul_le_mul_of_nonneg_left he (sq_nonneg l)]
    linarith only [H,hterm,hprod,mul_le_mul_of_nonneg_left hbnd hC.le,
      mul_nonneg (sq_nonneg l) (Real.exp_pos (k*l/2)).le]

end NegMomentsHeight

end

section
open Real Filter
open scoped Topology
namespace NegMomentsHeight

private lemma eventual_exp (D : ℝ) (n : ℕ) {a b : ℝ} (hab : a<b) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ l : ℝ in atTop, D*l^n*Real.exp (a*l) ≤ ε*Real.exp (b*l) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (b-a) (sub_pos.mpr hab)
  have H := (h.const_mul D).eventually_le_const (show D*0 < ε by linarith)
  filter_upwards [H] with l hl
  rw [Real.rpow_natCast] at hl
  have heq : Real.exp (a*l) = Real.exp (-(b-a)*l)*Real.exp (b*l) := by rw [←Real.exp_add]; congr 1; ring
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos (b*l)).le]

private lemma scales {A r : ℝ} (hA : 1≤A) (hr : 0<r) :
    let b := 1/(r+1)
    let k := 2-b
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ᶠ l : ℝ in atTop,
      10≤l ∧ 1≤δ*(2*l) ∧
      r*((Real.exp l+2)*(1+b*l)/(k*l)+A*l^2*Real.exp (k*l/2)) ≤ (1/2-δ)*Real.exp l ∧
      r*A*(1+Real.log (2*l+2))*Real.exp ((1-2*δ)*l) ≤ Real.exp l/8 ∧
      r*A*(1+Real.log (2*l+2))*Real.exp ((1/4)*l) ≤ Real.exp (l/2) ∧
      2*l*Real.exp (-(l/2)) ≤ 1 ∧
      r*A*(1+Real.log (2*l+2))*Real.exp 1 ≤ l/4 := by
  let b := 1/(r+1)
  let k := 2-b
  change ∃ δ : ℝ, _ ∧ _ ∧ ∀ᶠ l : ℝ in atTop, _ ∧ _ ∧
    r*((Real.exp l+2)*(1+b*l)/(k*l)+A*l^2*Real.exp (k*l/2)) ≤ _ ∧ _
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hk : 0<k := by dsimp [k]; linarith
  have hbr : b*(r+1)=1 := by dsimp [b]; field_simp
  have hgap : r*b/k < 1/2 := (div_lt_iff₀ hk).mpr (by dsimp [k]; linarith)
  let δ := (1/2-r*b/k)/2
  have hd : 0<δ := by dsimp [δ]; linarith
  refine ⟨δ,hd,by dsimp [δ]; linarith [div_pos (mul_pos hr hb) hk],?_⟩
  have hnear : ∀ᶠ l : ℝ in atTop, r*((1+2/(Real.exp l))*(1/l+b)/k) ≤ 1/2-δ-δ/2 := by
    have h1 : Tendsto (fun l : ℝ => 1+2/(Real.exp l)) atTop (𝓝 (1+0 : ℝ)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop)
    have h2 : Tendsto (fun l : ℝ => 1/l+b) atTop (𝓝 (0+b)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add_const b
    exact (((h1.mul h2).div_const k).const_mul r).eventually_le_const (by dsimp [δ]; simp only [add_zero,zero_add,one_mul]; rw [←mul_div_assoc]; linarith)
  have hex := eventual_exp (r*A) 2 (a := k/2) (b := 1) (by dsimp [k]; linarith) (show 0<δ/2 by positivity)
  have hmid := eventual_exp (4*r*A) 1 (a := 1-2*δ) (b := 1) (by linarith) (show 0<(1/8:ℝ) by norm_num)
  have hmid' := eventual_exp (4*r*A) 1 (a := 1/4) (b := 1/2) (by norm_num) zero_lt_one
  have hsh := eventual_exp 2 1 (a := -(1/2)) (b := 0) (by norm_num) zero_lt_one
  have hend : ∀ᶠ l : ℝ in atTop, (r*A*Real.exp 1)*((1+Real.log 4)/l+Real.log l/l) ≤ 1/4 := by
    have h1 : Tendsto (fun l : ℝ => (1+Real.log 4)/l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun l : ℝ => Real.log l/l) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact ((h1.add h2).const_mul _).eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop (10:ℝ), eventually_ge_atTop (1/δ),hnear,hex,hmid,hmid',hsh,hend]
    with l hl hδ hn he hm hm' hs hf
  have hl0 : 0<l := by linarith
  have he0 := Real.exp_pos l
  have hlg : 1+Real.log (2*l+2) ≤ 4*l := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<2*l+2)]
  have hcommon := mul_le_mul_of_nonneg_left hlg (by positivity : 0≤r*A)
  have hnear' := mul_le_mul_of_nonneg_right hn he0.le
  have eqn : r*((1+2/Real.exp l)*(1/l+b)/k)*Real.exp l = r*((Real.exp l+2)*(1+b*l)/(k*l)) := by
    field_simp
  rw [eqn] at hnear'
  simp only [one_mul,pow_one,zero_mul,Real.exp_zero] at he hm hm' hs
  rw [show k/2*l=k*l/2 by ring] at he
  refine ⟨hl,by nlinarith [(div_le_iff₀ hd).mp hδ],by linarith only [hnear',he],
    by linarith only [mul_le_mul_of_nonneg_right hcommon (Real.exp_pos ((1-2*δ)*l)).le,hm],?_,?_,?_⟩
  · rw [show l/2 = 1/2*l by ring]
    linarith only [mul_le_mul_of_nonneg_right hcommon (Real.exp_pos ((1/4)*l)).le,hm']
  · convert hs using 2; congr 1; ring
  · have h := Real.log_le_log (by linarith : 0<2*l+2) (by linarith : 2*l+2 ≤ 4*l)
    rw [Real.log_mul (by norm_num) hl0.ne'] at h
    rw [←add_div,←mul_div_assoc, div_le_iff₀ hl0] at hf
    linarith only [hf,mul_le_mul_of_nonneg_left h (by positivity : 0≤r*A*Real.exp 1)]

end NegMomentsHeight

end

section
open Complex MeasureTheory Set Filter Real
open scoped Topology
open private NegMomentsGW.line from Conjectures.NegMoments.ZetaGuinandWeilInequality

namespace NegMomentsHeight

private lemma integral_split {f : ℝ → ℝ} {d m c B : ℝ} (hdm : d≤ m) (hmc : m≤c)
    (hf : ContinuousOn f (Icc d c)) (hl : ∀ v ∈ Icc d m, f v ≤ 1)
    (hr : ∀ v ∈ Icc m c, f v ≤ B) :
    ∫ v in Icc d c, f v ≤ m-d + (c-m)*B := by
  have hi {a b : ℝ} (hab : a≤b) (ha : d≤a) (hb : b≤c) : IntervalIntegrable f volume a b := (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have aux {a b K : ℝ} (hab : a≤b) (ha : d≤a) (hb : b≤c) (H : ∀ v ∈ Icc a b, f v≤K) :
      ∫ v in a..b, f v ≤ (b-a)*K := by
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,
      ←Real.volume_real_Icc_of_le hab,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on ((hf.mono (Icc_subset_Icc ha hb)).integrableOn_compact isCompact_Icc)
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc H
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hdm.trans hmc),
    ←intervalIntegral.integral_add_adjacent_intervals (hi hdm le_rfl hmc) (hi hmc hdm le_rfl)]
  simpa using add_le_add (aux hdm le_rfl hmc hl) (aux hmc hdm le_rfl hr)

private lemma nonzero (rh : RiemannHypothesis) {v t : ℝ} (hv : 1/2<v) (ht : 0<t) :
    riemannZeta ((v:ℂ)+(t:ℂ)*I) ≠ 0 := by
  intro he
  have h := rh _ he (by rintro ⟨n,e⟩; have H := congrArg Complex.im e; simp at H; linarith)
    (by intro e; have H := congrArg Complex.im e; simp at H; linarith)
  simp at h; linarith

end NegMomentsHeight

theorem Conjectures.NegMoments.ZetaUnweightedGoodHeight :
open MeasureTheory in RiemannHypothesis → ∀ r : ℝ, 0 < r → ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → let X : ℝ := Real.log x; let α : ℝ := X ^ (-(1 / (r + 1))) / Real.log X; let d : ℝ := 1 / 2 + α; let c : ℝ := 1 + 1 / X; ∃ H : ℝ, x ≤ H ∧ H ≤ 2 * x ∧ (1 / 2 : ℝ) ≤ ‖riemannZeta ((d : ℂ) + (H : ℂ) * Complex.I)‖ ∧ (∫ v in Set.Icc d c, x ^ v * ‖riemannZeta ((v : ℂ) + (H : ℂ) * Complex.I)‖ ^ (-r) / H) ≤ C := by
  intro rh r hr
  obtain ⟨A,hA,hB⟩ := NegMomentsHeight.bounds rh
  let b := 1/(r+1)
  let k := 2-b
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hk : 1≤k := by dsimp [k]; linarith
  have hk2 : k≤2 := by dsimp [k]; linarith
  obtain ⟨δ,hδ,hδ',hsc⟩ := NegMomentsHeight.scales hA hr
  have hlim := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually hsc
  obtain ⟨x0,hx0⟩ := eventually_atTop.mp hlim
  refine ⟨2+2*Real.exp 1, max (max x0 1000000) (Real.exp 2), by positivity,le_max_right ..,
    fun x hx => ?_⟩
  let X := Real.log x
  let l := Real.log X
  have hx1 : 1000000≤x := (le_max_right ..).trans ((le_max_left ..).trans hx)
  have hxpos : 0<x := by linarith
  have hX : 0<X := Real.log_pos (by linarith)
  have hXe : Real.exp l = X := Real.exp_log hX
  have hxe : Real.exp X = x := Real.exp_log hxpos
  obtain ⟨hl,hcut,hn,hm,hm',hs,hend⟩ := hx0 x ((le_max_left ..).trans ((le_max_left ..).trans hx))
  change 10≤l at hl
  change 1≤δ*(2*l) at hcut
  change r*((Real.exp l+2)*(1+b*l)/(k*l)+A*l^2*Real.exp (k*l/2)) ≤ (1/2-δ)*Real.exp l at hn
  change r*A*(1+Real.log (2*l+2))*Real.exp ((1-2*δ)*l) ≤ Real.exp l/8 at hm
  change r*A*(1+Real.log (2*l+2))*Real.exp ((1/4)*l) ≤ Real.exp (l/2) at hm'
  change 2*l*Real.exp (-(l/2))≤1 at hs
  change r*A*(1+Real.log (2*l+2))*Real.exp 1≤l/4 at hend
  let α := X^(-b)/l
  let d := 1/2+α
  let c := 1+1/X
  let u := Real.exp (-(l/2))
  let m := 1-u
  have hl0 : 0<l := by linarith
  have hu : 0<u := Real.exp_pos _
  change 2*l*u ≤ 1 at hs
  have hα : 0<α := div_pos (Real.rpow_pos_of_pos hX _) hl0
  have hαe : α = Real.exp (-(b*l))/l := by dsimp [α]; rw [Real.rpow_def_of_pos hX]; congr 2; dsimp [l]; ring
  have hαs : α ≤ 1/10 := by
    rw [hαe,div_le_iff₀ hl0]
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(b*l)≤0)]
  have hu1 : u≤1/10 := by nlinarith only [hs,mul_le_mul_of_nonneg_right hl hu.le]
  have hdm : d≤ m := by dsimp [d,m]; linarith
  have hmc : m≤c := by dsimp [m,c]; linarith [one_div_pos.mpr hX]
  have hXL : 10 ≤ X := by linarith [Real.add_one_le_exp l]
  obtain ⟨t,hxt,htx,hgood⟩ := NegMomentsHeight.exists_height hx1 (d := d)
    (by dsimp [d]; linarith) (by dsimp [d]; linarith)
  refine ⟨t,hxt,htx,hgood,?_⟩
  let z (v : ℝ) := (v:ℂ)+(t:ℂ)*I
  let f (v : ℝ) := x^v*‖riemannZeta (z v)‖^(-r)/t
  change ∫ v in Icc d c, f v ≤ _
  have ht : 0<t := hxpos.trans_le hxt
  have hz (v : ℝ) (hv : d≤v) := NegMomentsHeight.nonzero (t := t) rh (by dsimp [d] at hv; linarith : 1/2<v) ht
  have hf : ContinuousOn f (Icc d c) := by
    intro v hv
    have h1 : z v ≠ 1 := by intro e; have H := congrArg Complex.im e; simp [z] at H; linarith
    have hzcont : ContinuousAt (fun w : ℝ => riemannZeta (z w)) v :=
      (differentiableAt_riemannZeta h1).continuousAt.comp (by dsimp [z]; fun_prop)
    exact (((continuousAt_const.rpow continuousAt_id (.inl hxpos.ne')).mul
      (hzcont.norm.rpow_const (.inl (norm_ne_zero_iff.mpr (hz v hv.1))))).div_const t).continuousWithinAt
  have hab (v : ℝ) (hdv : d≤v) (hvc : v≤c) := hB (v-1/2) l t
    (by dsimp [d] at hdv; linarith) (by dsimp [c] at hvc; linarith [(div_le_iff₀ hX).mpr (by linarith : 1≤(1/2)*X)])
    hl (by rwa [hXe,hxe]) (by rwa [hXe,hxe])
  have hline (v : ℝ) : NegMomentsGW.line (v-1/2) t = z v := by simp [NegMomentsGW.line,z]
  have fbound (v : ℝ) (hv : d≤v) : f v ≤ Real.exp ((v-1)*X+r*(-Real.log ‖riemannZeta (z v)‖)) := by
    have hp := norm_pos_iff.mpr (hz v hv)
    have hn := div_le_div_of_nonneg_left (by positivity : 0≤x^v*‖riemannZeta (z v)‖^(-r)) hxpos hxt
    apply hn.trans
    rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hp, ←Real.exp_add]
    conv_lhs => rw [show x = Real.exp X from hxe.symm]
    rw [←Real.exp_sub]
    apply le_of_eq; congr 1; simp only [Real.log_exp]; dsimp only [X,z]; ring
  have hmid (v : ℝ) (hv : d≤v) (hvc : v≤c) (hdv : δ≤v-1/2) :
      r*(-Real.log ‖riemannZeta (z v)‖) ≤
        r*A*(1+Real.log (2*l+2))*Real.exp (max (1-v) 0*(2*l)) := by
    have H := (hab v hv hvc).1 (hcut.trans (mul_le_mul_of_nonneg_right hdv (by positivity)))
    rw [hline,show 1/2-(v-1/2)=1-v by ring] at H
    linarith only [mul_le_mul_of_nonneg_left H hr.le]
  have hfac : 0≤r*A*(1+Real.log (2*l+2)) := by have := Real.log_nonneg (by linarith : 1≤2*l+2); positivity
  have hleft (v : ℝ) (hv : v ∈ Icc d m) : f v ≤ 1 := by
    apply (fbound v hv.1).trans (Real.exp_le_one_iff.mpr ?_)
    rcases le_total (v-1/2) δ with hsmall | hnot
    · have H := (hab v hv.1 (hv.2.trans hmc)).2 b k hb hb1 hk hk2 (by rw [←hαe]; have := hv.1; dsimp [d] at this; linarith)
      rw [hline] at H
      have H' := (mul_le_mul_of_nonneg_left H hr.le).trans hn
      rw [hXe] at H'
      nlinarith only [H',mul_le_mul_of_nonneg_right hsmall hX.le]
    have H := hmid v hv.1 (hv.2.trans hmc) hnot
    by_cases hv7 : v≤7/8
    · have hy : max (1-v) 0*(2*l)≤(1-2*δ)*l := by
        have := max_le (by linarith : 1-v≤1/2-δ) (by linarith : 0≤1/2-δ)
        linarith only [mul_le_mul_of_nonneg_right this (by linarith : 0≤2*l)]
      rw [hXe] at hm
      nlinarith only [H,hm,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hfac,
        mul_le_mul_of_nonneg_right hv7 hX.le]
    · have hy : max (1-v) 0*(2*l)≤(1/4)*l := by
        have := max_le (by linarith : 1-v≤1/8) (by norm_num : (0:ℝ)≤1/8)
        linarith only [mul_le_mul_of_nonneg_right this (by linarith : 0≤2*l)]
      have hprod : u*X = Real.exp (l/2) := by rw [←hXe]; dsimp [u]; rw [←Real.exp_add]; congr 1; ring
      have hvm : v≤1-u := hv.2
      nlinarith only [H,hm',mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hfac,
        hprod,mul_le_mul_of_nonneg_right hvm hX.le]
  have hright (v : ℝ) (hv : v ∈ Icc m c) : f v ≤ Real.exp (1+l/4) := by
    have hm1 : 1-u ≤ v := hv.1
    have H := hmid v (hdm.trans hv.1) hv.2 (by linarith)
    have hy := (mul_le_mul_of_nonneg_right (max_le (by linarith : 1-v≤u) hu.le) (by positivity : 0≤2*l)).trans (by linarith : u*(2*l)≤1)
    have hvc : v≤1+1/X := hv.2
    have hvv : (v-1)*X≤1 := (le_div_iff₀ hX).mp (by linarith)
    exact (fbound v (hdm.trans hv.1)).trans (Real.exp_le_exp.mpr (by
      linarith only [hvv,H,hend,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hfac]))
  apply (NegMomentsHeight.integral_split hdm hmc hf hleft hright).trans
  have hinv : 1/X≤u := by rw [←hXe,one_div,←Real.exp_neg]; apply Real.exp_le_exp.mpr; linarith
  have hcm : c-m ≤ 2*u := by dsimp [c,m]; linarith
  have hprod : u*Real.exp (1+l/4) ≤ Real.exp 1 := by dsimp [u]; rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have hmd : m-d≤2 := by dsimp [m,d]; linarith
  linarith only [hmd,hprod,mul_le_mul_of_nonneg_right hcm (Real.exp_pos (1+l/4)).le]

end
