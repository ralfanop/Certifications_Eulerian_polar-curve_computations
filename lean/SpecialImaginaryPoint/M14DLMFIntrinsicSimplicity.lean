import SpecialImaginaryPoint.SpheroidalDLMFIdentification
import SpecialImaginaryPoint.M14DLMFWronskian
import Mathlib.Analysis.ODE.ExistUnique

/-! Intrinsic classification of regular oblate solutions. The already
proved Wronskian is used, not reproved. Interior Cauchy uniqueness
is applied on compact subintervals avoiding the singular endpoints.
No OblateInput is assumed in these results. -/
noncomputable section
namespace Manuscript14Gram.DLMF30
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
open Manuscript14Gram.Theorem52 Manuscript14Gram.Prop54
open Manuscript14.DLMFWronskian

def odeP (c l t : ℝ) : ℂ :=
  ((-(l-c^2*(1-t^2))/(1-t^2):ℝ):ℂ)

def odeQ (t : ℝ) : ℂ := ((2*t/(1-t^2):ℝ):ℂ)

def odeField (c l t : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ) +
    odeP c l t • (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ) +
    odeQ t • (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)

def odeState (w : ℝ → ℂ) (t : ℝ) : ℂ × ℂ := (w t,deriv w t)

theorem expr_bridge (c l : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    expr c l w t = spheroidalExpr (-c^2) l w t := by
  unfold expr spheroidalExpr
  push_cast
  ring

theorem interior_den_pos (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    0 < 1-t^2 := by
  nlinarith [mul_pos (show 0 < 1-t by linarith [ht.2])
    (show 0 < 1+t by linarith [ht.1])]

theorem odeState_hasDerivAt (c l : ℝ) (w : ℝ → ℂ)
    (hw : ContDiff ℝ 2 w) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1)
    (he : expr c l w t=0) :
    HasDerivAt (odeState w) (odeField c l t (odeState w t)) t := by
  have hw2 : ContDiff ℝ (1+1) w := by norm_num; exact hw
  have h1 : HasDerivAt w (deriv w t) t :=
    (hw.differentiable (by norm_num) t).hasDerivAt
  have h2 : HasDerivAt (deriv w) (deriv (deriv w) t) t :=
    (hw2.deriv'.differentiable one_ne_zero t).hasDerivAt
  have hd : ((1-t^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (interior_den_pos t ht).ne'
  have hz : deriv (deriv w) t = odeP c l t*w t+odeQ t*deriv w t := by
    unfold odeP odeQ
    push_cast
    have hd' : (1-(t:ℂ)^2) ≠ 0 := by simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using hd
    field_simp [hd']
    unfold expr at he
    push_cast at he
    linear_combination he
  have hh : odeField c l t (odeState w t) = (deriv w t, deriv (deriv w) t) := by
    simp [odeField, odeState, hz, smul_eq_mul]
  rw [hh]
  exact h1.prodMk h2

theorem odeField_continuousOn (c l : ℝ) :
    ContinuousOn (odeField c l) (Ioo (-1:ℝ) 1) := by
  have hp : ContinuousOn (odeP c l) (Ioo (-1:ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((by fun_prop : ContinuousOn (fun t : ℝ => -(l-c^2*(1-t^2))) (Ioo (-1:ℝ) 1)).div
        (by fun_prop) (fun t ht => (interior_den_pos t ht).ne'))
  have hq : ContinuousOn odeQ (Ioo (-1:ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((by fun_prop : ContinuousOn (fun t : ℝ => 2*t) (Ioo (-1:ℝ) 1)).div
        (by fun_prop) (fun t ht => (interior_den_pos t ht).ne'))
  unfold odeField
  exact (continuousOn_const.add (hp.smul continuousOn_const)).add (hq.smul continuousOn_const)

theorem odeField_uniform_lipschitz (c l a b : ℝ)
    (hab : Icc a b ⊆ Ioo (-1:ℝ) 1) :
    ∃ K : NNReal, ∀ t ∈ Icc a b, LipschitzWith K (odeField c l t) := by
  have h := isCompact_Icc.bddAbove_image
    ((continuous_norm.comp_continuousOn (odeField_continuousOn c l)).mono hab)
  obtain ⟨C,hC⟩ := h
  refine ⟨Real.toNNReal C,fun t ht => ?_⟩
  apply ContinuousLinearMap.opNorm_le_iff_lipschitzWith.mp
  exact (hC (Set.mem_image_of_mem _ ht)).trans (Real.le_coe_toNNReal C)

theorem regular_cauchy_unique (c l : ℝ) (u v : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (heu : ∀ x ∈ Icc (-1:ℝ) 1, expr c l u x=0)
    (hev : ∀ x ∈ Icc (-1:ℝ) 1, expr c l v x=0)
    (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1)
    (h0 : u x=v x) (h1 : deriv u x=deriv v x) :
    EqOn u v (Icc (-1:ℝ) 1) := by
  have hu2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
  have hv2 : ContDiff ℝ (1+1) v := by norm_num; exact hv
  have huc : Continuous (odeState u) := hu.continuous.prodMk hu2.deriv'.continuous
  have hvc : Continuous (odeState v) := hv.continuous.prodMk hv2.deriv'.continuous
  have hi : EqOn u v (Ioo (-1:ℝ) 1) := by
    intro y hy
    let a := (min x y-1)/2
    let b := (max x y+1)/2
    have ha : -1 < a := by dsimp [a]; linarith [lt_min hx.1 hy.1]
    have hb : b < 1 := by dsimp [b]; linarith [max_lt hx.2 hy.2]
    have hxa : a < x := by dsimp [a]; linarith [min_le_left x y,hx.1]
    have hxb : x < b := by dsimp [b]; linarith [le_max_left x y,hx.2]
    have hya : a < y := by dsimp [a]; linarith [min_le_right x y,hy.1]
    have hyb : y < b := by dsimp [b]; linarith [le_max_right x y,hy.2]
    have hsub : Icc a b ⊆ Ioo (-1:ℝ) 1 :=
      fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    obtain ⟨K,hK⟩ := odeField_uniform_lipschitz c l a b hsub
    have h := ODE_solution_unique_of_mem_Icc
      (v:=fun t z => odeField c l t z) (s:=fun _ => Set.univ)
      (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
      (show x ∈ Ioo a b from ⟨hxa,hxb⟩) huc.continuousOn
      (fun t ht => odeState_hasDerivAt c l u hu t
        (hsub (Ioo_subset_Icc_self ht))
        (heu t (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self ht)))))
      (fun _ _ => Set.mem_univ _) hvc.continuousOn
      (fun t ht => odeState_hasDerivAt c l v hv t
        (hsub (Ioo_subset_Icc_self ht))
        (hev t (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self ht)))))
      (fun _ _ => Set.mem_univ _) (show odeState u x=odeState v x by simp [odeState,h0,h1])
    exact congrArg Prod.fst (h (show y ∈ Icc a b from ⟨hya.le,hyb.le⟩))
  exact hi.of_subset_closure hu.continuous.continuousOn hv.continuous.continuousOn
    Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)).ge

theorem regular_solution_smul (c l : ℝ) (u : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (a : ℂ)
    (heu : ∀ x ∈ Icc (-1:ℝ) 1, expr c l u x=0) :
    ∀ x ∈ Icc (-1:ℝ) 1, expr c l (fun t => a*u t) x=0 := by
  have hu2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
  have h1 : deriv (fun t => a*u t) = fun t => a*deriv u t := by
    funext t
    exact (((hu.differentiable (by norm_num) t).hasDerivAt).const_mul a).deriv
  have h2 : ∀ t, deriv (fun t => a*deriv u t) t = a*deriv (deriv u) t := by
    intro t
    exact (((hu2.deriv'.differentiable one_ne_zero t).hasDerivAt).const_mul a).deriv
  intro t ht
  unfold expr
  rw [h1,h2]
  have he := heu t ht
  unfold expr at he
  linear_combination a*he

theorem regular_solution_proportional (c l : ℝ) (u v : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (heu : ∀ x ∈ Icc (-1:ℝ) 1, expr c l u x=0)
    (hev : ∀ x ∈ Icc (-1:ℝ) 1, expr c l v x=0)
    (hne : ∃ x ∈ Icc (-1:ℝ) 1, u x≠0) :
    ∃ a : ℂ, EqOn v (fun t => a*u t) (Icc (-1:ℝ) 1) := by
  have hi : ∃ x ∈ Ioo (-1:ℝ) 1, u x≠0 := by
    by_contra h
    push_neg at h
    have he : EqOn u (fun _ => (0:ℂ)) (Ioo (-1:ℝ) 1) := h
    have he' := he.of_subset_closure hu.continuous.continuousOn continuous_const.continuousOn
      Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)).ge
    obtain ⟨x,hx,hx0⟩ := hne
    exact hx0 (he' hx)
  obtain ⟨x,hx,hx0⟩ := hi
  let a := v x/u x
  have hW := interior_wronskian_zero c l u v hu hv heu hev x hx
  have h0 : v x=a*u x := by dsimp [a]; field_simp [hx0]
  have h1 : deriv v x=deriv (fun t => a*u t) x := by
    rw [(((hu.differentiable (by norm_num) x).hasDerivAt).const_mul a).deriv]
    dsimp [a]
    field_simp [hx0]
    linear_combination hW
  exact ⟨a,regular_cauchy_unique c l v (fun t => a*u t) hv
    (contDiff_const.mul hu) hev (regular_solution_smul c l u hu a heu) x hx h0 h1⟩

/-- Convert an actual regular solution to a nonzero eigenvector of the
already constructed closed operator, without any spheroidal input. -/
theorem regular_solution_eigen (c l : ℝ) (w : ℝ → ℂ)
    (hw : ContDiff ℝ 2 w)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, spheroidalExpr (-c^2) l w x=0) :
    ∃ hm : cLp w hw.continuous ∈ (AClosed c).domain,
      AClosed c ⟨cLp w hw.continuous,hm⟩ =
        ((l-c^2:ℝ):ℂ) • cLp w hw.continuous := by
  obtain ⟨hm,hv⟩ := AClosed_cLp c w hw
  refine ⟨hm,Lp.ext ?_⟩
  filter_upwards [hv,Lp.coeFn_smul ((l-c^2:ℝ):ℂ) (cLp w hw.continuous),
    cLp_ae_eq w hw.continuous,ae_mem_Icc] with t h1 h2 h3 ht
  rw [h1,h2,Pi.smul_apply,h3,smul_eq_mul,AExpr_eq,DExpr_eq _ hw]
  have h := he t ht
  unfold spheroidalExpr at h
  push_cast at h ⊢
  linear_combination -h

/-- Every regular nonzero solution has a characteristic value from the
actual joint Hilbert basis; no external enumeration or uniqueness axiom. -/
theorem regular_spectrum_complete (c : ℝ) (hc : 0 < c) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
      (g : κ → ℝ → ℂ) (hg : ∀ i, ContDiff ℝ 2 (g i)),
      Function.Injective lam ∧
      (∀ i, b i = cLp (g i) (hg i).continuous) ∧
      (∀ i x, x ∈ Icc (-1:ℝ) 1 → spheroidalExpr (-c^2) (lam i) (g i) x=0) ∧
      (∀ i, ∃ x ∈ Icc (-1:ℝ) 1, g i x≠0) ∧
      (∀ l w, ContDiff ℝ 2 w →
        (∀ x ∈ Icc (-1:ℝ) 1, spheroidalExpr (-c^2) l w x=0) →
        (∃ x ∈ Icc (-1:ℝ) 1, w x≠0) →
        ∃ i, l=lam i ∧ ∃ a : ℂ, EqOn w (fun t => a*g i t) (Icc (-1:ℝ) 1)) := by
  obtain ⟨κ,b,χ,σ,e,hd,hA,hS,hσ,hPar,hsum⟩ := spheroidal_joint_eigenbasis c hc
  have h : ∀ i, ∃ (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g),
      b i = cLp g hg.continuous ∧ ∀ x ∈ Icc (-1:ℝ) 1,
        spheroidalExpr (-c^2) (χ i+c^2) g x=0 :=
    fun i => basis_ode hc (b i) (hd i) (χ i) (σ i) (hσ i) (hA i) (hS i)
  choose g hg hbg hode using h
  have hn : ∀ i, ∃ x ∈ Icc (-1:ℝ) 1, g i x≠0 := by
    intro i
    by_contra hh
    push_neg at hh
    apply b.orthonormal.ne_zero i
    rw [hbg i,cLp_congr_Icc (g i) (fun _ => (0:ℂ)) (hg i).continuous continuous_const hh]
    exact cLp_zero
  refine ⟨κ,b,fun i => χ i+c^2,g,hg,?_,hbg,hode,hn,?_⟩
  · intro i j hij
    change χ i+c^2 = χ j+c^2 at hij
    by_contra hne
    obtain ⟨a,ha⟩ := regular_solution_proportional c (χ i+c^2) (g i) (g j)
      (hg i) (hg j) (fun x hx => (expr_bridge c _ _ x).trans (hode i x hx))
      (fun x hx => by rw [expr_bridge,hij]; exact hode j x hx) (hn i)
    have hb : b j = a • b i := by
      rw [hbg j,hbg i,cLp_smul]
      exact cLp_congr_Icc _ _ _ _ ha
    have ho := b.orthonormal.inner_eq_zero hne
    rw [hb,inner_smul_right] at ho
    have ha0 : a=0 := (mul_eq_zero.mp ho).resolve_right
      (inner_self_ne_zero.mpr (b.orthonormal.ne_zero i))
    exact b.orthonormal.ne_zero j (by rw [hb,ha0,zero_smul])
  · intro l w hw he hne
    let P := cLp w hw.continuous
    have hp : P ≠ 0 := cLp_ne_zero w hw.continuous hne
    obtain ⟨hm,hAP⟩ := regular_solution_eigen c l w hw he
    have hex : ∃ i, ⟪b i,P⟫_ℂ ≠ 0 := by
      by_contra hh
      push_neg at hh
      apply hp
      have hs := b.hasSum_repr P
      have hz : (fun i => b.repr P i • b i) = fun _ => (0:H) := by
        funext i
        rw [HilbertBasis.repr_apply_apply,hh i,zero_smul]
      rw [hz] at hs
      exact hs.unique hasSum_zero
    obtain ⟨i,hi⟩ := hex
    have hsym := AClosed_symm c ⟨b i,hd i⟩ ⟨P,hm⟩
    change AClosed c ⟨P,hm⟩ = ((l-c^2:ℝ):ℂ) • P at hAP
    rw [hA i,hAP,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hsym
    have hc' : ((χ i:ℝ):ℂ)=((l-c^2:ℝ):ℂ) := mul_right_cancel₀ hi hsym
    have hr : χ i=l-c^2 := by exact_mod_cast hc'
    have hl : l=χ i+c^2 := by linarith
    refine ⟨i,hl,?_⟩
    exact regular_solution_proportional c l (g i) w (hg i) hw
      (fun x hx => by rw [expr_bridge,hl]; exact hode i x hx)
      (fun x hx => (expr_bridge c _ _ x).trans (he x hx)) (hn i)


/-- Real projection commutes with the spheroidal differential expression:
all its coefficients are real. This is a statement about the actual
derivatives of the projected function, not formal symbols. -/
theorem real_projection_solution (c l : ℝ) (w : ℝ → ℂ)
    (hw : ContDiff ℝ 2 w)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, expr c l w x = 0) :
    ContDiff ℝ 2 (fun x => ((w x).re : ℂ)) ∧
      ∀ x ∈ Icc (-1:ℝ) 1, expr c l (fun t => ((w t).re : ℂ)) x = 0 := by
  let P : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hP (z : ℂ) : P z = (z.re : ℂ) := rfl
  have hp : ContDiff ℝ 2 (P ∘ w) := P.contDiff.comp hw
  have hw2 : ContDiff ℝ (1+1) w := by norm_num; exact hw
  have h1 : deriv (P ∘ w) = P ∘ deriv w := by
    funext x
    exact (P.hasFDerivAt.comp_hasDerivAt x
      (hw.differentiable (by norm_num) x).hasDerivAt).deriv
  have h2 : deriv (P ∘ deriv w) = P ∘ deriv (deriv w) := by
    funext x
    exact (P.hasFDerivAt.comp_hasDerivAt x
      (hw2.deriv'.differentiable one_ne_zero x).hasDerivAt).deriv
  change ContDiff ℝ 2 (P ∘ w) ∧
    ∀ x ∈ Icc (-1:ℝ) 1, expr c l (P ∘ w) x = 0
  refine ⟨hp, ?_⟩
  intro x hx
  have hr := congrArg Complex.re (he x hx)
  unfold expr at hr ⊢
  rw [h1,h2]
  simp only [Function.comp_apply,hP]
  apply Complex.ext
  · simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] using hr
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, zero_add, sub_zero, Complex.zero_im]

/-- Every nonzero complex regular solution yields a nonzero real
regular solution with the same characteristic value. Choose the real
part unless it vanishes at a witness; otherwise rotate by I first.
This is sufficient for the reality and nonvanishing fields of OblateInput. -/
theorem regular_solution_real (c l : ℝ) (w : ℝ → ℂ)
    (hw : ContDiff ℝ 2 w)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, expr c l w x = 0)
    (hne : ∃ x ∈ Icc (-1:ℝ) 1, w x ≠ 0) :
    ∃ v : ℝ → ℂ, (∀ x, (v x).im = 0) ∧ ContDiff ℝ 2 v ∧
      (∀ x ∈ Icc (-1:ℝ) 1, expr c l v x = 0) ∧
      ∃ x ∈ Icc (-1:ℝ) 1, v x ≠ 0 := by
  obtain ⟨x,hx,hxne⟩ := hne
  by_cases h : (w x).re = 0
  · have hi : (w x).im ≠ 0 := by
      intro hi
      apply hxne
      apply Complex.ext <;> simp [h,hi]
    have hu : ContDiff ℝ 2 (fun t => Complex.I*w t) := contDiff_const.mul hw
    obtain ⟨hd,hode⟩ := real_projection_solution c l (fun t => Complex.I*w t) hu
      (regular_solution_smul c l w hw Complex.I he)
    refine ⟨fun t => (((Complex.I*w t).re : ℝ) : ℂ), fun _ => Complex.ofReal_im _, hd,hode,x,hx,?_⟩
    intro hz
    have hz' := congrArg Complex.re hz
    exact hi (by simpa [Complex.mul_re] using hz')
  · obtain ⟨hd,hode⟩ := real_projection_solution c l w hw he
    refine ⟨fun t => ((w t).re : ℂ),fun _ => Complex.ofReal_im _,hd,hode,x,hx,?_⟩
    intro hz
    exact h (by simpa using congrArg Complex.re hz)

end Manuscript14Gram.DLMF30

#print axioms Manuscript14Gram.DLMF30.expr_bridge
#print axioms Manuscript14Gram.DLMF30.interior_den_pos
#print axioms Manuscript14Gram.DLMF30.odeState_hasDerivAt
#print axioms Manuscript14Gram.DLMF30.odeField_continuousOn
#print axioms Manuscript14Gram.DLMF30.odeField_uniform_lipschitz
#print axioms Manuscript14Gram.DLMF30.regular_cauchy_unique
#print axioms Manuscript14Gram.DLMF30.regular_solution_smul
#print axioms Manuscript14Gram.DLMF30.regular_solution_proportional
#print axioms Manuscript14Gram.DLMF30.regular_solution_eigen
#print axioms Manuscript14Gram.DLMF30.regular_spectrum_complete
#print axioms Manuscript14Gram.DLMF30.real_projection_solution
#print axioms Manuscript14Gram.DLMF30.regular_solution_real
