import SpecialImaginaryPoint.M14WeakDifferentialModes
import SpecialImaginaryPoint.M14DifferentialGreen

/-! The manuscript DD and DN Green realization on an interval of
length L. Rescale the already certified unit-interval Green solution,
then identify its literal L² weak graph. No spectral completeness
or full Sobolev-domain surjectivity is claimed. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ScaledGreenCore
open Manuscript14.DifferentialGreen Manuscript14.DifferentialModes
open Manuscript14.WeakSobolev Manuscript14.SobolevCoreIdentification
open Manuscript14.WeakDifferentialModes
open Set MeasureTheory
open scoped ENNReal InnerProductSpace

def scaledSource (L : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun t=>f (L*t)

theorem scaledSource_continuous (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (scaledSource L f) := hf.comp (continuous_const.mul continuous_id)

def scaledGreen (L : ℝ) (f : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  L^2*green (scaledSource L f) a (x/L)

def scaledSlope (L : ℝ) (f : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  L*(a-primitive (scaledSource L f) (x/L))

theorem scaledGreen_hasDerivAt (L : ℝ) (hL : L≠0) (f : ℝ → ℝ)
    (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (scaledGreen L f a) (scaledSlope L f a x) x := by
  have he := ((green_hasDerivAt (scaledSource L f) (scaledSource_continuous L f hf) a (x/L)).comp x
    ((hasDerivAt_id x).div_const L)).const_mul (L^2)
  convert he using 1
  · rfl
  · unfold scaledSlope
    field_simp [hL] <;> ring

theorem scaledGreen_deriv (L : ℝ) (hL : L≠0) (f : ℝ → ℝ)
    (hf : Continuous f) (a : ℝ) : deriv (scaledGreen L f a)=scaledSlope L f a :=
  funext fun x=>(scaledGreen_hasDerivAt L hL f hf a x).deriv

theorem scaledSlope_hasDerivAt (L : ℝ) (hL : L≠0) (f : ℝ → ℝ)
    (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (scaledSlope L f a) (-f x) x := by
  have he := (((primitive_hasDerivAt (scaledSource L f)
    (scaledSource_continuous L f hf) (x/L)).comp x
    ((hasDerivAt_id x).div_const L)).const_sub a).const_mul L
  convert he using 1
  · rfl
  · simp only [scaledSource]
    have hx : L*(x/L)=x := by field_simp [hL]
    rw [hx]
    field_simp [hL] <;> ring

theorem scaledGreen_second (L : ℝ) (hL : L≠0) (f : ℝ → ℝ)
    (hf : Continuous f) (a x : ℝ) :
    -deriv (deriv (scaledGreen L f a)) x=f x := by
  rw [scaledGreen_deriv L hL f hf a,(scaledSlope_hasDerivAt L hL f hf a x).deriv,neg_neg]

theorem scaledGreen_smooth (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    ContDiff ℝ 2 (scaledGreen L f a) := by
  unfold scaledGreen
  exact contDiff_const.mul ((green_contDiff (scaledSource L f)
    (scaledSource_continuous L f hf) a).comp (contDiff_id.div_const L))

def DD (L : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  scaledGreen L f (dirichletSlope (scaledSource L f))

def DN (L : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  scaledGreen L f (mixedSlope (scaledSource L f))

theorem DD_boundary (L : ℝ) (hL : L≠0) (f : ℝ → ℝ) :
    DD L f 0=0 ∧ DD L f L=0 := by
  have he := dirichlet_boundary (scaledSource L f)
  constructor
  · unfold DD scaledGreen
    rw [zero_div]
    exact mul_eq_zero_of_right _ he.1
  · unfold DD scaledGreen
    rw [div_self hL]
    exact mul_eq_zero_of_right _ he.2

theorem DN_boundary (L : ℝ) (hL : L≠0) (f : ℝ → ℝ) (hf : Continuous f) :
    DN L f 0=0 ∧ deriv (DN L f) L=0 := by
  constructor
  · unfold DN scaledGreen
    simp [green_zero]
  · unfold DN
    rw [scaledGreen_deriv L hL f hf]
    simp [scaledSlope,div_self hL,mixedSlope]

theorem DD_second (L : ℝ) (hL : L≠0) (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    -deriv (deriv (DD L f)) x=f x :=
  scaledGreen_second L hL f hf _ x

theorem DN_second (L : ℝ) (hL : L≠0) (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    -deriv (deriv (DN L f)) x=f x :=
  scaledGreen_second L hL f hf _ x

theorem DD_smooth (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : ContDiff ℝ 2 (DD L f) :=
  scaledGreen_smooth L f hf _

theorem DN_smooth (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : ContDiff ℝ 2 (DN L f) :=
  scaledGreen_smooth L f hf _

def complexify (u : ℝ → ℝ) : ℝ → ℂ := fun x=>(u x:ℂ)

theorem complexify_smooth (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (complexify u) := Complex.ofRealCLM.contDiff.comp hu

theorem complexify_deriv (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    deriv (complexify u)=complexify (deriv u) := by
  funext x
  exact ((hu.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv

theorem complexify_second (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) :
    deriv (deriv (complexify u))=complexify (deriv (deriv u)) := by
  rw [complexify_deriv u (hu.of_le (by norm_num))]
  exact complexify_deriv _ (show ContDiff ℝ (1+1) u by norm_num; exact hu).deriv'

theorem DD_complex_jet (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (hf : Continuous f) :
    smoothJet L (complexify (DD L f)) (complexify_smooth _ (DD_smooth L f hf)) ∈ dirichletGraph L := by
  rw [smooth_dirichlet_iff L hL]
  obtain ⟨ha,hb⟩ := DD_boundary L hL.ne' f
  exact ⟨by simp [complexify,ha],by simp [complexify,hb]⟩

theorem DN_complex_jet (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (hf : Continuous f) :
    smoothJet L (complexify (DN L f)) (complexify_smooth _ (DN_smooth L f hf)) ∈
      secondGraph L .rightZero .leftZero := by
  have hs := complexify_smooth _ (DN_smooth L f hf)
  change ((smoothJet L (complexify (DN L f)) hs).1,(smoothJet L (complexify (DN L f)) hs).2.1) ∈ weakGraph L .rightZero ∧
    ((smoothJet L (complexify (DN L f)) hs).2.1,(smoothJet L (complexify (DN L f)) hs).2.2) ∈ weakGraph L .leftZero
  unfold smoothJet
  rw [smooth_rightZero_iff L hL _ (hs.of_le (by norm_num)),
    smooth_leftZero_iff L hL _ (show ContDiff ℝ (1+1) (complexify (DN L f)) from hs).deriv']
  obtain ⟨ha,hb⟩ := DN_boundary L hL.ne' f hf
  rw [complexify_deriv _ ((DN_smooth L f hf).of_le (by norm_num))]
  simp [complexify,ha,hb]

def rhs (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : H L :=
  repr L (complexify f) (Complex.continuous_ofReal.comp hf)

theorem DD_actual_graph (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (hf : Continuous f) :
    (repr L (complexify (DD L f)) (complexify_smooth _ (DD_smooth L f hf)).continuous,
      rhs L f hf) ∈ differentialGraph L .all .bothZero := by
  let u := complexify (DD L f)
  have hs : ContDiff ℝ 2 u := complexify_smooth _ (DD_smooth L f hf)
  let p := smoothJet L u hs
  have hp : p ∈ dirichletGraph L := DD_complex_jet L hL f hf
  have he : p.2.2= -rhs L f hf := by
    apply Lp.ext
    have hh : deriv (deriv u)=fun x=> -(complexify f x) := by
      rw [complexify_second _ (DD_smooth L f hf)]
      funext x
      have h := DD_second L hL.ne' f hf x
      unfold complexify
      exact_mod_cast (neg_eq_iff_eq_neg.mp h)
    have hc2 : Continuous (deriv (deriv u)) := (show ContDiff ℝ (0+1) (deriv u) from (show ContDiff ℝ (1+1) u from hs).deriv').deriv'.continuous
    filter_upwards [repr_ae L (deriv (deriv u)) hc2,repr_ae L (complexify f) (Complex.continuous_ofReal.comp hf),Lp.coeFn_neg (rhs L f hf)] with x ha hb hc
    change p.2.2 x = (-rhs L f hf) x
    rw [show p.2.2 x=deriv (deriv u) x from ha,hc,hh]
    exact congrArg Neg.neg hb.symm
  refine ⟨p.2.1,?_⟩
  rw [← he]
  exact hp

theorem DN_actual_graph (L : ℝ) (hL : 0<L) (f : ℝ → ℝ) (hf : Continuous f) :
    (repr L (complexify (DN L f)) (complexify_smooth _ (DN_smooth L f hf)).continuous,
      rhs L f hf) ∈ differentialGraph L .rightZero .leftZero := by
  let u := complexify (DN L f)
  have hs : ContDiff ℝ 2 u := complexify_smooth _ (DN_smooth L f hf)
  let p := smoothJet L u hs
  have hp : p ∈ secondGraph L .rightZero .leftZero := DN_complex_jet L hL f hf
  have he : p.2.2= -rhs L f hf := by
    apply Lp.ext
    have hh : deriv (deriv u)=fun x=> -(complexify f x) := by
      rw [complexify_second _ (DN_smooth L f hf)]
      funext x
      have h := DN_second L hL.ne' f hf x
      unfold complexify
      exact_mod_cast (neg_eq_iff_eq_neg.mp h)
    have hc2 : Continuous (deriv (deriv u)) := (show ContDiff ℝ (0+1) (deriv u) from (show ContDiff ℝ (1+1) u from hs).deriv').deriv'.continuous
    filter_upwards [repr_ae L (deriv (deriv u)) hc2,repr_ae L (complexify f) (Complex.continuous_ofReal.comp hf),Lp.coeFn_neg (rhs L f hf)] with x ha hb hc
    change p.2.2 x = (-rhs L f hf) x
    rw [show p.2.2 x=deriv (deriv u) x from ha,hc,hh]
    exact congrArg Neg.neg hb.symm
  refine ⟨p.2.1,?_⟩
  rw [← he]
  exact hp

theorem DD_unit (f : ℝ → ℝ) : DD 1 f=dirichletGreen f := by
  funext x
  have h : scaledSource 1 f=f := by funext t; simp [scaledSource]
  simp [DD,scaledGreen,h,dirichletGreen]

theorem DN_unit (f : ℝ → ℝ) : DN 1 f=mixedGreen f := by
  funext x
  have h : scaledSource 1 f=f := by funext t; simp [scaledSource]
  simp [DN,scaledGreen,h,mixedGreen]

end Manuscript14.ScaledGreenCore

#print axioms Manuscript14.ScaledGreenCore.scaledSource
#print axioms Manuscript14.ScaledGreenCore.scaledSource_continuous
#print axioms Manuscript14.ScaledGreenCore.scaledGreen
#print axioms Manuscript14.ScaledGreenCore.scaledSlope
#print axioms Manuscript14.ScaledGreenCore.scaledGreen_hasDerivAt
#print axioms Manuscript14.ScaledGreenCore.scaledGreen_deriv
#print axioms Manuscript14.ScaledGreenCore.scaledSlope_hasDerivAt
#print axioms Manuscript14.ScaledGreenCore.scaledGreen_second
#print axioms Manuscript14.ScaledGreenCore.scaledGreen_smooth
#print axioms Manuscript14.ScaledGreenCore.DD
#print axioms Manuscript14.ScaledGreenCore.DN
#print axioms Manuscript14.ScaledGreenCore.DD_boundary
#print axioms Manuscript14.ScaledGreenCore.DN_boundary
#print axioms Manuscript14.ScaledGreenCore.DD_second
#print axioms Manuscript14.ScaledGreenCore.DN_second
#print axioms Manuscript14.ScaledGreenCore.DD_smooth
#print axioms Manuscript14.ScaledGreenCore.DN_smooth
#print axioms Manuscript14.ScaledGreenCore.complexify
#print axioms Manuscript14.ScaledGreenCore.complexify_smooth
#print axioms Manuscript14.ScaledGreenCore.complexify_deriv
#print axioms Manuscript14.ScaledGreenCore.complexify_second
#print axioms Manuscript14.ScaledGreenCore.DD_complex_jet
#print axioms Manuscript14.ScaledGreenCore.DN_complex_jet
#print axioms Manuscript14.ScaledGreenCore.rhs
#print axioms Manuscript14.ScaledGreenCore.DD_actual_graph
#print axioms Manuscript14.ScaledGreenCore.DN_actual_graph
#print axioms Manuscript14.ScaledGreenCore.DD_unit
#print axioms Manuscript14.ScaledGreenCore.DN_unit
