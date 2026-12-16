import SpecialImaginaryPoint.M14MagneticWeakOperator
import SpecialImaginaryPoint.Section74FriedrichsForm
import SpecialImaginaryPoint.Section74FriedrichsInverse

/-! M14 Theorem 7.5. Identify the actual closed covariant graph with
a Hilbert form space and apply the previously certified form resolvent.
The shift is +1. Compactness and diamagnetic comparison remain separate. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ConcreteFriedrichsForm
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.MagneticWeakOperator Manuscript14.FriedrichsForm
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology BigOperators

theorem mag_smul (h : ℝ) (v : Plane) (a : Plane → ℝ) (c : ℂ)
    (f : Field) (hf : ContDiff ℝ 1 f) :
    mag h v a (c • f)=c • mag h v a f := by
  funext x
  have he : (c • f : Field)=fun y=>c*f y := rfl
  have hd := partial_product v (fun _ : Plane=>c) f x
    differentiableAt_const (hf.differentiable one_ne_zero x)
  simp only [directional,fderiv_const,ContinuousLinearMap.zero_apply,zero_mul,zero_add] at hd
  rw [he]
  unfold mag momentum directional
  change -(h:ℂ)*Complex.I*fderiv ℝ (fun y=>c*f y) x v-(a x:ℂ)*(c*f x) =
    c*(-(h:ℂ)*Complex.I*fderiv ℝ f x v-(a x:ℂ)*f x)
  rw [hd]
  ring

private theorem core_zero (h : ℝ) (a1 a2 : Plane → ℝ) :
    (0 : H × H × H) ∈ jointGraph h a1 a2 := by
  have hz (v : Plane) (a : Plane → ℝ) : mag h v a (0 : Field)=0 := by
    funext x
    simp [mag,momentum,directional]
  refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_⟩
  · exact Lp.coeFn_zero ℂ 2 volume
  · rw [hz]
    exact Lp.coeFn_zero ℂ 2 volume
  · rw [hz]
    exact Lp.coeFn_zero ℂ 2 volume

theorem core_smul (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℂ) (p : H × H × H)
    (hp : p ∈ jointGraph h a1 a2) : c • p ∈ jointGraph h a1 a2 := by
  obtain ⟨f,hf,hfc,h0,h1,h2⟩ := hp
  have hs : HasCompactSupport (c • f : Field) := hfc.comp_left (g:=fun z : ℂ=>c*z) (by simp)
  refine ⟨c • f,hf.const_smul c,hs,?_,?_,?_⟩
  · change ((c • p.1 : H) : Plane → ℂ) =ᵐ[volume] c • f
    filter_upwards [Lp.coeFn_smul c p.1,h0] with x hx hy
    simpa only [Pi.smul_apply,hy] using hx
  · change ((c • p.2.1 : H) : Plane → ℂ) =ᵐ[volume] mag h e1 a1 (c • f)
    rw [mag_smul h e1 a1 c f (hf.of_le (by norm_num))]
    filter_upwards [Lp.coeFn_smul c p.2.1,h1] with x hx hy
    simpa only [Pi.smul_apply,hy] using hx
  · change ((c • p.2.2 : H) : Plane → ℂ) =ᵐ[volume] mag h e2 a2 (c • f)
    rw [mag_smul h e2 a2 c f (hf.of_le (by norm_num))]
    filter_upwards [Lp.coeFn_smul c p.2.2,h2] with x hx hy
    simpa only [Pi.smul_apply,hy] using hx

theorem core_add (h : ℝ) (a1 a2 : Plane → ℝ) (p q : H × H × H)
    (hp : p ∈ jointGraph h a1 a2) (hq : q ∈ jointGraph h a1 a2) :
    p+q ∈ jointGraph h a1 a2 := by
  have hh := joint_core_sub h a1 a2 _ _ hp
    (joint_core_sub h a1 a2 _ _ (core_zero h a1 a2) hq)
  simpa only [zero_sub,sub_neg_eq_add] using hh

def coreSubmodule (h : ℝ) (a1 a2 : Plane → ℝ) : Submodule ℂ (H × H × H) where
  carrier := jointGraph h a1 a2
  zero_mem' := core_zero h a1 a2
  add_mem' := core_add h a1 a2 _ _
  smul_mem' := fun c p hp=>core_smul h a1 a2 c p hp

def closedSubmodule (h : ℝ) (a1 a2 : Plane → ℝ) : Submodule ℂ (H × H × H) :=
  (coreSubmodule h a1 a2).topologicalClosure

theorem closed_mem (h : ℝ) (a1 a2 : Plane → ℝ) (p : H × H × H) :
    p ∈ closedSubmodule h a1 a2 ↔ p ∈ closedJoint h a1 a2 := Iff.rfl

abbrev Ambient := PiLp 2 (fun _ : Fin 3 => H)

def unpack : Ambient →L[ℂ] (H × H × H) :=
  (PiLp.proj 2 (fun _ : Fin 3 => H) 0).prod
    ((PiLp.proj 2 (fun _ : Fin 3 => H) 1).prod (PiLp.proj 2 (fun _ : Fin 3 => H) 2))

def pack (p : H × H × H) : Ambient := WithLp.toLp 2 ![p.1,p.2.1,p.2.2]

theorem unpack_pack (p : H × H × H) : unpack (pack p)=p := by
  rcases p with ⟨u,v,w⟩
  rfl

theorem pack_unpack (p : Ambient) : pack (unpack p)=p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def formSubmodule (h : ℝ) (a1 a2 : Plane → ℝ) : Submodule ℂ Ambient :=
  (closedSubmodule h a1 a2).comap unpack.toLinearMap

abbrev V (h : ℝ) (a1 a2 : Plane → ℝ) := formSubmodule h a1 a2

theorem form_closed (h : ℝ) (a1 a2 : Plane → ℝ) :
    IsClosed (formSubmodule h a1 a2 : Set Ambient) := by
  change IsClosed (unpack ⁻¹' closure (jointGraph h a1 a2))
  exact isClosed_closure.preimage unpack.continuous

instance form_complete (h : ℝ) (a1 a2 : Plane → ℝ) : CompleteSpace (V h a1 a2) :=
  (form_closed h a1 a2).completeSpace_coe

def intoForm (h : ℝ) (a1 a2 : Plane → ℝ) (p : H × H × H)
    (hp : p ∈ closedJoint h a1 a2) : V h a1 a2 :=
  ⟨pack p,by change unpack (pack p) ∈ closedSubmodule h a1 a2
              rw [unpack_pack]
              exact hp⟩

theorem form_coordinates (h : ℝ) (a1 a2 : Plane → ℝ) (u : V h a1 a2) :
    unpack u.val ∈ closedJoint h a1 a2 := u.property

theorem intoForm_coordinates (h : ℝ) (a1 a2 : Plane → ℝ) (p : H × H × H)
    (hp : p ∈ closedJoint h a1 a2) :
    unpack (intoForm h a1 a2 p hp).val=p := unpack_pack p

theorem form_coordinates_surj (h : ℝ) (a1 a2 : Plane → ℝ)
    (p : H × H × H) (hp : p ∈ closedJoint h a1 a2) :
    ∃ u : V h a1 a2, unpack u.val=p :=
  ⟨intoForm h a1 a2 p hp,intoForm_coordinates h a1 a2 p hp⟩

def inclusion (h : ℝ) (a1 a2 : Plane → ℝ) : V h a1 a2 →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : Fin 3 => H) 0).comp (formSubmodule h a1 a2).subtypeL

theorem inclusion_value (h : ℝ) (a1 a2 : Plane → ℝ) (u : V h a1 a2) :
    inclusion h a1 a2 u=(unpack u.val).1 := rfl

theorem inclusion_norm (h : ℝ) (a1 a2 : Plane → ℝ) (u : V h a1 a2) :
    ‖inclusion h a1 a2 u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val 0

theorem inclusion_range (h : ℝ) (a1 a2 : Plane → ℝ) :
    Set.range (inclusion h a1 a2) = formDomain h a1 a2 := by
  ext u
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(unpack p.val).2.1,(unpack p.val).2.2,form_coordinates h a1 a2 p⟩
  · rintro ⟨d1,d2,hp⟩
    refine ⟨intoForm h a1 a2 (u,d1,d2) hp,?_⟩
    rw [inclusion_value,intoForm_coordinates]

theorem inclusion_dense (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) : DenseRange (inclusion h a1 a2) := by
  unfold DenseRange
  rw [inclusion_range]
  exact actual_form_domain_dense h a1 a2 ha1 ha2

theorem inclusion_injective (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) : Function.Injective (inclusion h a1 a2) := by
  intro u v huv
  rw [inclusion_value,inclusion_value] at huv
  have hu := form_coordinates h a1 a2 u
  have hv := form_coordinates h a1 a2 v
  have hv' : ((unpack u.val).1,(unpack v.val).2.1,(unpack v.val).2.2) ∈ closedJoint h a1 a2 := by
    rw [huv]
    exact hv
  obtain ⟨h1,h2⟩ := closed_joint_unique h a1 a2 ha1 ha2 (unpack u.val).1
    (unpack u.val).2.1 (unpack u.val).2.2 (unpack v.val).2.1 (unpack v.val).2.2 hu hv'
  apply Subtype.ext
  have he : unpack u.val=unpack v.val := Prod.ext huv (Prod.ext h1 h2)
  rw [← pack_unpack u.val,← pack_unpack v.val,he]

theorem form_inner (h : ℝ) (a1 a2 : Plane → ℝ) (u v : V h a1 a2) :
    ⟪u,v⟫_ℂ = ⟪(unpack u.val).1,(unpack v.val).1⟫_ℂ+
      ⟪(unpack u.val).2.1,(unpack v.val).2.1⟫_ℂ+
      ⟪(unpack u.val).2.2,(unpack v.val).2.2⟫_ℂ := by
  change ⟪u.val,v.val⟫_ℂ=_
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  rfl

def R (h : ℝ) (a1 a2 : Plane → ℝ) : H →L[ℂ] H :=
  formResolvent (inclusion h a1 a2)

theorem resolvent_graph_iff (h : ℝ) (a1 a2 : Plane → ℝ) (u f : H) :
    u=R h a1 a2 f ↔ (u,f-u) ∈ weakOperatorGraph h a1 a2 := by
  rw [R,FriedrichsForm.inverse_graph_iff]
  constructor
  · rintro ⟨p,hu,hp⟩
    rw [inclusion_value] at hu
    refine ⟨(unpack p.val).2.1,(unpack p.val).2.2,?_,?_⟩
    · rw [hu]
      exact form_coordinates h a1 a2 p
    · intro q hq
      obtain ⟨v,hv⟩ := form_coordinates_surj h a1 a2 q hq
      have he := hp v
      rw [form_inner,inclusion_value,hv,← hu] at he
      rw [inner_sub_left]
      linear_combination he
  · rintro ⟨d1,d2,hd,hp⟩
    let p := intoForm h a1 a2 (u,d1,d2) hd
    have hcoord : unpack p.val=(u,d1,d2) := intoForm_coordinates h a1 a2 _ hd
    refine ⟨p,by rw [inclusion_value,hcoord],?_⟩
    intro v
    rw [form_inner,inclusion_value,hcoord]
    have he := hp (unpack v.val) (form_coordinates h a1 a2 v)
    rw [inner_sub_left] at he
    change ⟪u,(unpack v.val).1⟫_ℂ+⟪d1,(unpack v.val).2.1⟫_ℂ+
      ⟪d2,(unpack v.val).2.2⟫_ℂ=⟪f,(unpack v.val).1⟫_ℂ
    linear_combination he

theorem shifted_surjective (h : ℝ) (a1 a2 : Plane → ℝ) (f : H) :
    ∃ u : H,(u,f-u) ∈ weakOperatorGraph h a1 a2 :=
  ⟨R h a1 a2 f,(resolvent_graph_iff h a1 a2 _ f).mp rfl⟩

theorem shifted_unique (h : ℝ) (a1 a2 : Plane → ℝ) (f : H) :
    ∃! u : H,(u,f-u) ∈ weakOperatorGraph h a1 a2 :=
  ⟨R h a1 a2 f,(resolvent_graph_iff h a1 a2 _ f).mp rfl,
    fun u hu=>(resolvent_graph_iff h a1 a2 u f).mpr hu⟩

theorem actual_R_injective (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) : Function.Injective (R h a1 a2) :=
  resolvent_injective _ (inclusion_dense h a1 a2 ha1 ha2)

def shiftedOperator (h : ℝ) (a1 a2 : Plane → ℝ) : H →ₗ.[ℂ] H :=
  Manuscript14.FriedrichsInverse.inverseOperator (R h a1 a2)

theorem shifted_operator_graph (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u f : H) :
    (u,f) ∈ (shiftedOperator h a1 a2).graph ↔ (u,f-u) ∈ weakOperatorGraph h a1 a2 :=
  (Manuscript14.FriedrichsInverse.inverse_graph_iff _ (actual_R_injective h a1 a2 ha1 ha2) _ _).trans
    (resolvent_graph_iff h a1 a2 _ _)

theorem shifted_operator_selfAdjoint (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    (shiftedOperator h a1 a2).adjoint=shiftedOperator h a1 a2 :=
  Manuscript14.FriedrichsInverse.inverse_selfAdjoint _ (actual_R_injective h a1 a2 ha1 ha2)
    (resolvent_selfAdjoint _)

theorem shifted_operator_closed (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    (shiftedOperator h a1 a2).IsClosed :=
  Manuscript14.FriedrichsInverse.inverse_closed _ (actual_R_injective h a1 a2 ha1 ha2)
    (resolvent_selfAdjoint _)

theorem shifted_operator_dense (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) :
    Dense ((shiftedOperator h a1 a2).domain : Set H) :=
  Manuscript14.FriedrichsInverse.inverse_domain_dense _ (actual_R_injective h a1 a2 ha1 ha2)
    (resolvent_selfAdjoint _)

end Manuscript14.ConcreteFriedrichsForm

#print axioms Manuscript14.ConcreteFriedrichsForm.mag_smul
#print axioms Manuscript14.ConcreteFriedrichsForm.core_smul
#print axioms Manuscript14.ConcreteFriedrichsForm.core_add
#print axioms Manuscript14.ConcreteFriedrichsForm.coreSubmodule
#print axioms Manuscript14.ConcreteFriedrichsForm.closedSubmodule
#print axioms Manuscript14.ConcreteFriedrichsForm.closed_mem
#print axioms Manuscript14.ConcreteFriedrichsForm.unpack
#print axioms Manuscript14.ConcreteFriedrichsForm.pack
#print axioms Manuscript14.ConcreteFriedrichsForm.unpack_pack
#print axioms Manuscript14.ConcreteFriedrichsForm.pack_unpack
#print axioms Manuscript14.ConcreteFriedrichsForm.formSubmodule
#print axioms Manuscript14.ConcreteFriedrichsForm.form_closed
#print axioms Manuscript14.ConcreteFriedrichsForm.form_complete
#print axioms Manuscript14.ConcreteFriedrichsForm.intoForm
#print axioms Manuscript14.ConcreteFriedrichsForm.form_coordinates
#print axioms Manuscript14.ConcreteFriedrichsForm.intoForm_coordinates
#print axioms Manuscript14.ConcreteFriedrichsForm.form_coordinates_surj
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion_value
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion_norm
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion_range
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion_dense
#print axioms Manuscript14.ConcreteFriedrichsForm.inclusion_injective
#print axioms Manuscript14.ConcreteFriedrichsForm.form_inner
#print axioms Manuscript14.ConcreteFriedrichsForm.R
#print axioms Manuscript14.ConcreteFriedrichsForm.resolvent_graph_iff
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_surjective
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_unique
#print axioms Manuscript14.ConcreteFriedrichsForm.actual_R_injective
#print axioms Manuscript14.ConcreteFriedrichsForm.shiftedOperator
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_operator_graph
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_operator_selfAdjoint
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_operator_closed
#print axioms Manuscript14.ConcreteFriedrichsForm.shifted_operator_dense
