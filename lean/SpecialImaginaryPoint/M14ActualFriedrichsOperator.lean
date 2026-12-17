import SpecialImaginaryPoint.M14ConcreteFriedrichsForm

/-! Theorem 7.5: actual unshifted magnetic realization, identified with
the closed covariant energy form, including graph self-adjointness,
resolvent contraction and the exact second-order smooth differential core.
Reuse the previously certified shifted inverse and its adjoint. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ActualFriedrichsOperator
open Manuscript14.ConcreteFriedrichsForm Manuscript14.FriedrichsForm
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.MagneticWeakOperator MeasureTheory Set
open scoped InnerProductSpace ENNReal

def A (h : ℝ) (a1 a2 : Plane → ℝ) : H →ₗ.[ℂ] H where
  domain := (shiftedOperator h a1 a2).domain
  toFun := (shiftedOperator h a1 a2).toFun-(shiftedOperator h a1 a2).domain.subtype

theorem A_domain (h : ℝ) (a1 a2 : Plane → ℝ) :
    (A h a1 a2).domain=(shiftedOperator h a1 a2).domain := rfl

theorem A_apply (h : ℝ) (a1 a2 : Plane → ℝ) (u : (A h a1 a2).domain) :
    A h a1 a2 u=shiftedOperator h a1 a2 u-u.val := rfl

theorem A_graph_shift (h : ℝ) (a1 a2 : Plane → ℝ) (u w : H) :
    (u,w) ∈ (A h a1 a2).graph ↔
      (u,w+u) ∈ (shiftedOperator h a1 a2).graph := by
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨v,hv,hw⟩
    refine ⟨v,hv,?_⟩
    change v.val=u at hv
    change shiftedOperator h a1 a2 v-v.val=w at hw
    change shiftedOperator h a1 a2 v=w+u
    rw [← hv,← hw]
    abel
  · rintro ⟨v,hv,hw⟩
    refine ⟨v,hv,?_⟩
    change v.val=u at hv
    change shiftedOperator h a1 a2 v=w+u at hw
    change shiftedOperator h a1 a2 v-v.val=w
    rw [hw,hv]
    abel

theorem A_graph_exact (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u w : H) :
    (u,w) ∈ (A h a1 a2).graph ↔ (u,w) ∈ weakOperatorGraph h a1 a2 := by
  rw [A_graph_shift,shifted_operator_graph h a1 a2 ha1 ha2]
  simp only [add_sub_cancel_right]

theorem A_domain_exact (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u : H) :
    u ∈ (A h a1 a2).domain ↔ ∃ w,(u,w) ∈ weakOperatorGraph h a1 a2 := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (A_graph_exact h a1 a2 ha1 ha2 u)

theorem A_dense (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    Dense ((A h a1 a2).domain : Set H) :=
  shifted_operator_dense h a1 a2 ha1 ha2

theorem A_selfAdjoint (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    (A h a1 a2).adjoint=A h a1 a2 := by
  have hd := A_dense h a1 a2 ha1 ha2
  have hs := shifted_operator_selfAdjoint h a1 a2 ha1 ha2
  have hsd := shifted_operator_dense h a1 a2 ha1 ha2
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
  ext p
  rcases p with ⟨u,w⟩
  rw [Submodule.mem_adjoint_iff,A_graph_shift]
  constructor
  · intro hp
    have hmem : (u,w+u) ∈ (shiftedOperator h a1 a2).adjoint.graph := by
      rw [LinearPMap.adjoint_graph_eq_graph_adjoint hsd,Submodule.mem_adjoint_iff]
      intro x y hxy
      have hA : (x,y-x) ∈ (A h a1 a2).graph := by
        apply (A_graph_shift h a1 a2 x (y-x)).2
        simpa only [sub_add_cancel] using hxy
      have he := hp x (y-x) hA
      change ⟪y-x,u⟫_ℂ-⟪x,w⟫_ℂ=0 at he
      rw [inner_sub_left] at he
      change ⟪y,u⟫_ℂ-⟪x,w+u⟫_ℂ=0
      rw [inner_add_right]
      linear_combination he
    rw [hs] at hmem
    exact hmem
  · intro hp
    have hmem : (u,w+u) ∈ (shiftedOperator h a1 a2).adjoint.graph := by
      rw [hs]
      exact hp
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hsd,Submodule.mem_adjoint_iff] at hmem
    intro x y hxy
    have he := hmem x (y+x) ((A_graph_shift h a1 a2 x y).1 hxy)
    change ⟪y+x,u⟫_ℂ-⟪x,w+u⟫_ℂ=0 at he
    rw [inner_add_left,inner_add_right] at he
    change ⟪y,u⟫_ℂ-⟪x,w⟫_ℂ=0
    linear_combination he

theorem A_closed (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) : (A h a1 a2).IsClosed := by
  rw [← A_selfAdjoint h a1 a2 ha1 ha2]
  exact LinearPMap.adjoint_isClosed (A_dense h a1 a2 ha1 ha2)

theorem A_energy (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u : (A h a1 a2).domain) :
    ∃ d1 d2,(u.val,d1,d2) ∈ closedJoint h a1 a2 ∧
      (⟪A h a1 a2 u,u.val⟫_ℂ).re=‖d1‖^2+‖d2‖^2 :=
  weak_operator_energy h a1 a2 u.val (A h a1 a2 u)
    ((A_graph_exact h a1 a2 ha1 ha2 _ _).1 ((A h a1 a2).mem_graph u))

theorem A_nonnegative (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u : (A h a1 a2).domain) :
    0 ≤ (⟪A h a1 a2 u,u.val⟫_ℂ).re := by
  obtain ⟨d1,d2,_,he⟩ := A_energy h a1 a2 ha1 ha2 u
  rw [he]
  positivity

theorem R_graph (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) :
    (R h a1 a2 f,f-R h a1 a2 f) ∈ (A h a1 a2).graph :=
  (A_graph_exact h a1 a2 ha1 ha2 _ _).2
    ((resolvent_graph_iff h a1 a2 _ f).1 rfl)

def Rdomain (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) : (A h a1 a2).domain :=
  ⟨R h a1 a2 f,LinearPMap.mem_domain_of_mem_graph (R_graph h a1 a2 ha1 ha2 f)⟩

theorem R_solves (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) :
    A h a1 a2 (Rdomain h a1 a2 ha1 ha2 f)+R h a1 a2 f=f := by
  have hp := LinearPMap.mem_graph_snd_inj (A h a1 a2) ((A h a1 a2).mem_graph (Rdomain h a1 a2 ha1 ha2 f))
    (R_graph h a1 a2 ha1 ha2 f) rfl
  rw [hp]
  abel

theorem R_left_inverse (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u : (A h a1 a2).domain) :
    R h a1 a2 (A h a1 a2 u+u.val)=u.val := by
  have he := (A_graph_exact h a1 a2 ha1 ha2 _ _).1 ((A h a1 a2).mem_graph u)
  have he' : (u.val,A h a1 a2 u+u.val-u.val) ∈ weakOperatorGraph h a1 a2 := by simpa using he
  exact ((resolvent_graph_iff h a1 a2 _ _).2 he').symm

theorem R_range_exact (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    Set.range (R h a1 a2)=((A h a1 a2).domain : Set H) := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact (Rdomain h a1 a2 ha1 ha2 f).property
  · intro hx
    exact ⟨A h a1 a2 ⟨x,hx⟩+x,R_left_inverse h a1 a2 ha1 ha2 ⟨x,hx⟩⟩

theorem R_energy_bound (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) :
    ∃ d1 d2,(R h a1 a2 f,d1,d2) ∈ closedJoint h a1 a2 ∧
      ‖R h a1 a2 f‖^2+‖d1‖^2+‖d2‖^2=(⟪f,R h a1 a2 f⟫_ℂ).re := by
  obtain ⟨d1,d2,hd,he⟩ := A_energy h a1 a2 ha1 ha2 (Rdomain h a1 a2 ha1 ha2 f)
  have hrep : (Rdomain h a1 a2 ha1 ha2 f).val=R h a1 a2 f := rfl
  rw [hrep] at hd he
  refine ⟨d1,d2,hd,?_⟩
  have hh := congrArg (fun z : H => (⟪z,R h a1 a2 f⟫_ℂ).re) (R_solves h a1 a2 ha1 ha2 f)
  have hn : (⟪R h a1 a2 f,R h a1 a2 f⟫_ℂ).re=‖R h a1 a2 f‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [inner_add_left,Complex.add_re,he,hn] at hh
  linarith

theorem R_contractive (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) :
    ‖R h a1 a2 f‖ ≤ ‖f‖ := by
  obtain ⟨d1,d2,_,he⟩ := R_energy_bound h a1 a2 ha1 ha2 f
  have hle : (⟪f,R h a1 a2 f⟫_ℂ).re ≤ ‖f‖*‖R h a1 a2 f‖ :=
    re_inner_le_norm (𝕜:=ℂ) _ _
  by_contra! hc
  have hp := mul_pos (sub_pos.mpr hc) (lt_of_le_of_lt (norm_nonneg f) hc)
  nlinarith [sq_nonneg ‖d1‖,sq_nonneg ‖d2‖]

theorem R_lipschitz (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f g : H) :
    ‖R h a1 a2 f-R h a1 a2 g‖≤‖f-g‖ := by
  rw [← map_sub]
  exact R_contractive h a1 a2 ha1 ha2 _

theorem R_operator_norm (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    ‖R h a1 a2‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa using R_contractive h a1 a2 ha1 ha2 f

theorem R_form_gradient_bound (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (f : H) :
    ∃ d1 d2,(R h a1 a2 f,d1,d2) ∈ closedJoint h a1 a2 ∧
      ‖d1‖^2+‖d2‖^2≤‖f‖^2/4 := by
  obtain ⟨d1,d2,hd,he⟩ := R_energy_bound h a1 a2 ha1 ha2 f
  refine ⟨d1,d2,hd,?_⟩
  have hh : (⟪f,R h a1 a2 f⟫_ℂ).re≤‖f‖*‖R h a1 a2 f‖ :=
    re_inner_le_norm (𝕜:=ℂ) _ _
  nlinarith [sq_nonneg (‖R h a1 a2 f‖-‖f‖/2)]

theorem A_smooth_core (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (f : Field) (hf : Smooth f) (hc : HasCompactSupport f)
    (u d1 d2 w1 w2 : H)
    (hu : (u : Plane → ℂ)=ᵐ[volume] f)
    (hd1 : (d1 : Plane → ℂ)=ᵐ[volume] mag h e1 a1 f)
    (hd2 : (d2 : Plane → ℂ)=ᵐ[volume] mag h e2 a2 f)
    (hw1 : (w1 : Plane → ℂ)=ᵐ[volume] mag h e1 a1 (mag h e1 a1 f))
    (hw2 : (w2 : Plane → ℂ)=ᵐ[volume] mag h e2 a2 (mag h e2 a2 f)) :
    (u,w1+w2) ∈ (A h a1 a2).graph :=
  (A_graph_exact h a1 a2 ha1.continuous ha2.continuous _ _).2
    (actual_second_core_in_weak_graph h a1 a2 ha1 ha2 f hf hc u d1 d2 w1 w2 hu hd1 hd2 hw1 hw2)

theorem A_smooth_core_value (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (f : Field) (hf : Smooth f) (hc : HasCompactSupport f)
    (u : (A h a1 a2).domain) (d1 d2 w1 w2 : H)
    (hu : (u.val : Plane → ℂ)=ᵐ[volume] f)
    (hd1 : (d1 : Plane → ℂ)=ᵐ[volume] mag h e1 a1 f)
    (hd2 : (d2 : Plane → ℂ)=ᵐ[volume] mag h e2 a2 f)
    (hw1 : (w1 : Plane → ℂ)=ᵐ[volume] mag h e1 a1 (mag h e1 a1 f))
    (hw2 : (w2 : Plane → ℂ)=ᵐ[volume] mag h e2 a2 (mag h e2 a2 f)) :
    A h a1 a2 u=w1+w2 :=
  LinearPMap.mem_graph_snd_inj (A h a1 a2) ((A h a1 a2).mem_graph u)
    (A_smooth_core h a1 a2 ha1 ha2 f hf hc u.val d1 d2 w1 w2 hu hd1 hd2 hw1 hw2) rfl

end Manuscript14.ActualFriedrichsOperator

#print axioms Manuscript14.ActualFriedrichsOperator.A
#print axioms Manuscript14.ActualFriedrichsOperator.A_domain
#print axioms Manuscript14.ActualFriedrichsOperator.A_apply
#print axioms Manuscript14.ActualFriedrichsOperator.A_graph_shift
#print axioms Manuscript14.ActualFriedrichsOperator.A_graph_exact
#print axioms Manuscript14.ActualFriedrichsOperator.A_domain_exact
#print axioms Manuscript14.ActualFriedrichsOperator.A_dense
#print axioms Manuscript14.ActualFriedrichsOperator.A_selfAdjoint
#print axioms Manuscript14.ActualFriedrichsOperator.A_closed
#print axioms Manuscript14.ActualFriedrichsOperator.A_energy
#print axioms Manuscript14.ActualFriedrichsOperator.A_nonnegative
#print axioms Manuscript14.ActualFriedrichsOperator.R_graph
#print axioms Manuscript14.ActualFriedrichsOperator.Rdomain
#print axioms Manuscript14.ActualFriedrichsOperator.R_solves
#print axioms Manuscript14.ActualFriedrichsOperator.R_left_inverse
#print axioms Manuscript14.ActualFriedrichsOperator.R_range_exact
#print axioms Manuscript14.ActualFriedrichsOperator.R_energy_bound
#print axioms Manuscript14.ActualFriedrichsOperator.R_contractive
#print axioms Manuscript14.ActualFriedrichsOperator.R_lipschitz
#print axioms Manuscript14.ActualFriedrichsOperator.R_operator_norm
#print axioms Manuscript14.ActualFriedrichsOperator.R_form_gradient_bound
#print axioms Manuscript14.ActualFriedrichsOperator.A_smooth_core
#print axioms Manuscript14.ActualFriedrichsOperator.A_smooth_core_value
