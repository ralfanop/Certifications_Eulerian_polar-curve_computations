import SpecialImaginaryPoint.M14LiftedSpheroidalGraph
import SpecialImaginaryPoint.M14FeffermanClosedGraph

/-! Actual axial operator on the normalized Fefferman cylinder, not
a merely formal coordinate substitution. The sphere pushforward and
closed spheroidal graph have been independently certified. The full
nonaxial wave operator and its Sobolev domain remain to be identified. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.FeffermanAxialOperator
open Manuscript14.FeffermanGlobal M14.EulerianSpin
open Manuscript14.ActualHopfGram
open Manuscript14Gram.Theorem52 (H ν S AClosed S_range_subset_domain gram_commutes_with_perturbed_legendre SFun S_apply_ae)
open MeasureTheory Set Filter
open scoped Quaternion ENNReal InnerProductSpace Topology
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩

variable (μ : Measure C) [IsProbabilityMeasure μ]
abbrev Cylinder := Manuscript14.FeffermanL2.H μ
abbrev Base := Manuscript14Gram.Theorem52.H

def coordinate (p : C × Q) : ℝ := axial p.2

theorem coordinate_preserving : MeasurePreserving coordinate (μ.prod quaternionHaar) ν :=
  axial_preserving.comp (measurePreserving_snd (μ:=μ) (ν:=quaternionHaar))

theorem coordinate_phi (p : C × Q) : coordinate (phi p)=coordinate p :=
  phi_axial_invariant p

theorem coordinate_phiInv (p : C × Q) : coordinate (phiInv p)=coordinate p :=
  phase_axial_invariant _ _

def cylinderLift : Base →ₗᵢ[ℂ] Cylinder μ :=
  Lp.compMeasurePreservingₗᵢ ℂ coordinate (coordinate_preserving μ)

def L : Base →L[ℂ] Cylinder μ := (cylinderLift μ).toContinuousLinearMap

theorem lift_rep (f : Base) :
    (L μ f : C × Q → ℂ)=ᵐ[μ.prod quaternionHaar] f ∘ coordinate :=
  Lp.coeFn_compMeasurePreserving f (coordinate_preserving μ)

theorem lift_inner (f g : Base) :
    ⟪L μ f,L μ g⟫_ℂ=⟪f,g⟫_ℂ :=
  (cylinderLift μ).inner_map_map f g

theorem lift_adjoint_left (f : Base) : (L μ).adjoint (L μ f)=f := by
  apply ext_inner_left ℂ
  intro g
  rw [(L μ).adjoint_inner_right]
  exact lift_inner μ g f

theorem lift_fixed_U (f : Base) : Manuscript14.FeffermanL2.U μ (L μ f)=L μ f := by
  apply Lp.ext
  have h := (phi_measurePreserving μ).quasiMeasurePreserving.ae_eq_comp (lift_rep μ f)
  filter_upwards [Manuscript14.FeffermanL2.U_rep μ (L μ f),h,lift_rep μ f] with p ha hb hc
  change _ = (L μ f : C × Q → ℂ) p
  rw [ha, hb, hc]
  exact congrArg (fun t : ℝ=>f t) (coordinate_phi p)

theorem lift_fixed_V (f : Base) : Manuscript14.FeffermanL2.V μ (L μ f)=L μ f := by
  have h := congrArg (Manuscript14.FeffermanL2.V μ) (lift_fixed_U μ f)
  rw [Manuscript14.FeffermanL2.V_U] at h
  exact h.symm

theorem adjoint_fixed_U (F : Cylinder μ) :
    (L μ).adjoint (Manuscript14.FeffermanL2.U μ F)=(L μ).adjoint F := by
  apply ext_inner_left ℂ
  intro g
  rw [(L μ).adjoint_inner_right,(L μ).adjoint_inner_right]
  have h := (Manuscript14.FeffermanL2.unitary_inner μ (L μ g) F)
  change ⟪Manuscript14.FeffermanL2.U μ (L μ g),Manuscript14.FeffermanL2.U μ F⟫_ℂ=⟪L μ g,F⟫_ℂ at h
  rw [lift_fixed_U] at h
  exact h

theorem adjoint_fixed_V (F : Cylinder μ) :
    (L μ).adjoint (Manuscript14.FeffermanL2.V μ F)=(L μ).adjoint F := by
  have h := adjoint_fixed_U μ (Manuscript14.FeffermanL2.V μ F)
  rw [Manuscript14.FeffermanL2.U_V] at h
  exact h.symm

def axialProjection : Cylinder μ →L[ℂ] Cylinder μ := (L μ).comp (L μ).adjoint

theorem projection_idempotent (F : Cylinder μ) :
    axialProjection μ (axialProjection μ F)=axialProjection μ F := by
  change L μ ((L μ).adjoint (L μ ((L μ).adjoint F)))=_
  rw [lift_adjoint_left]
  rfl

theorem projection_selfAdjoint : IsSelfAdjoint (axialProjection μ) :=
  Manuscript14.FriedrichsForm.resolvent_selfAdjoint (L μ)

def axialSubspace : Submodule ℂ (Cylinder μ) := (L μ).toLinearMap.range

theorem axial_mem_iff (F : Cylinder μ) :
    F ∈ axialSubspace μ ↔ axialProjection μ F=F := by
  constructor
  · rintro ⟨g,rfl⟩
    change L μ ((L μ).adjoint (L μ g))=L μ g
    rw [lift_adjoint_left]
  · intro h
    exact ⟨(L μ).adjoint F,h⟩

theorem axial_closed : IsClosed (axialSubspace μ : Set (Cylinder μ)) := by
  have h : (axialSubspace μ : Set (Cylinder μ))={F | axialProjection μ F=F} := by
    ext F
    exact axial_mem_iff μ F
  rw [h]
  exact isClosed_eq (axialProjection μ).continuous continuous_id

def cylinderGram (c : ℝ) (hc : 0<c) : Cylinder μ →L[ℂ] Cylinder μ :=
  (L μ).comp ((S c hc).comp (L μ).adjoint)

theorem gram_intertwines (c : ℝ) (hc : 0<c) (f : Base) :
    cylinderGram μ c hc (L μ f)=L μ (S c hc f) := by
  change L μ (S c hc ((L μ).adjoint (L μ f)))=_
  rw [lift_adjoint_left]

theorem gram_left_U (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    Manuscript14.FeffermanL2.U μ (cylinderGram μ c hc F)=cylinderGram μ c hc F :=
  lift_fixed_U μ _

theorem gram_right_U (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    cylinderGram μ c hc (Manuscript14.FeffermanL2.U μ F)=cylinderGram μ c hc F := by
  change L μ (S c hc ((L μ).adjoint (Manuscript14.FeffermanL2.U μ F)))=_
  rw [adjoint_fixed_U]

theorem gram_left_V (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    Manuscript14.FeffermanL2.V μ (cylinderGram μ c hc F)=cylinderGram μ c hc F :=
  lift_fixed_V μ _

theorem gram_right_V (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    cylinderGram μ c hc (Manuscript14.FeffermanL2.V μ F)=cylinderGram μ c hc F := by
  change L μ (S c hc ((L μ).adjoint (Manuscript14.FeffermanL2.V μ F)))=_
  rw [adjoint_fixed_V]

theorem gram_conjugation (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    Manuscript14.FeffermanL2.U μ (cylinderGram μ c hc (Manuscript14.FeffermanL2.V μ F))=
      cylinderGram μ c hc F := by rw [gram_right_V,gram_left_U]

theorem cylinder_row_rep (c u : ℝ) :
    (L μ (row c u) : C × Q → ℂ)=ᵐ[μ.prod quaternionHaar]
      fun p=>(Real.exp (c*u*coordinate p):ℂ) :=
  (lift_rep μ (row c u)).trans
    ((coordinate_preserving μ).quasiMeasurePreserving.ae_eq_comp (row_rep c u))

theorem actual_cylinder_row (c u : ℝ) (F : Cylinder μ) :
    SFun c ((L μ).adjoint F : ℝ → ℂ) u =
      ∫ p,(Real.exp (c*u*coordinate p):ℂ)*F p ∂(μ.prod quaternionHaar) := by
  rw [← row_pairing,(L μ).adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinder_row_rep μ c u] with p hp
  rw [RCLike.inner_apply,hp]
  simp only [Complex.conj_ofReal]
  ring

theorem actual_cylinder_kernel (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    (cylinderGram μ c hc F : C × Q → ℂ)=ᵐ[μ.prod quaternionHaar]
      fun p=>∫ q,(Real.exp (c*coordinate p*coordinate q):ℂ)*F q ∂(μ.prod quaternionHaar) := by
  have h := (lift_rep μ (S c hc ((L μ).adjoint F))).trans
    ((coordinate_preserving μ).quasiMeasurePreserving.ae_eq_comp
      (S_apply_ae c hc ((L μ).adjoint F)))
  filter_upwards [h] with p hp
  exact hp.trans (actual_cylinder_row μ c (coordinate p) F)

def cylinderGraph (c : ℝ) : Set (Cylinder μ × Cylinder μ) :=
  {p | ∃ f : (AClosed c).domain, p.1=L μ f.val ∧ p.2=L μ (AClosed c f)}

def cylinderDomain (c : ℝ) : Set (Cylinder μ) :=
  {F | ∃ G,(F,G) ∈ cylinderGraph μ c}

theorem graph_iff (c : ℝ) (F G : Cylinder μ) :
    (F,G) ∈ cylinderGraph μ c ↔
      F ∈ axialSubspace μ ∧ G ∈ axialSubspace μ ∧
        ((L μ).adjoint F,(L μ).adjoint G) ∈ (AClosed c).graph := by
  constructor
  · rintro ⟨f,hf,hg⟩
    refine ⟨⟨f.val,hf.symm⟩,⟨AClosed c f,hg.symm⟩,?_⟩
    rw [hf,hg,lift_adjoint_left,lift_adjoint_left]
    exact (AClosed c).mem_graph f
  · rintro ⟨hf,hg,hp⟩
    obtain ⟨f,h1,h2⟩ := (LinearPMap.mem_graph_iff (AClosed c)).1 hp
    refine ⟨f,?_,?_⟩
    · rw [h1]
      exact ((axial_mem_iff μ F).mp hf).symm
    · rw [h2]
      exact ((axial_mem_iff μ G).mp hg).symm

theorem graph_closed (c : ℝ) : IsClosed (cylinderGraph μ c) := by
  have h : cylinderGraph μ c =
      {p : Cylinder μ × Cylinder μ | p.1∈axialSubspace μ} ∩
      {p : Cylinder μ × Cylinder μ | p.2∈axialSubspace μ} ∩
      (fun p : Cylinder μ × Cylinder μ=>((L μ).adjoint p.1,(L μ).adjoint p.2)) ⁻¹' (AClosed c).graph := by
    ext p
    rcases p with ⟨F,G⟩
    rw [graph_iff]
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage]
    tauto
  rw [h]
  exact (((axial_closed μ).preimage continuous_fst).inter
    ((axial_closed μ).preimage continuous_snd)).inter
      ((Manuscript14.LiftedSpheroidalGraph.original_graph_closed c).preimage
        (((L μ).adjoint.continuous.comp continuous_fst).prodMk
         ((L μ).adjoint.continuous.comp continuous_snd)))

theorem graph_functional (c : ℝ) (F G G' : Cylinder μ)
    (hG : (F,G)∈cylinderGraph μ c) (hG' : (F,G')∈cylinderGraph μ c) : G=G' := by
  obtain ⟨f,hf,hg⟩ := hG
  obtain ⟨f',hf',hg'⟩ := hG'
  have he : f=f' := Subtype.ext ((cylinderLift μ).injective (hf.symm.trans hf'))
  rw [hg,hg',he]

theorem graph_fixed (c : ℝ) (F G : Cylinder μ) (hp : (F,G)∈cylinderGraph μ c) :
    Manuscript14.FeffermanL2.U μ F=F ∧ Manuscript14.FeffermanL2.U μ G=G := by
  obtain ⟨f,hf,hg⟩ := hp
  rw [hf,hg]
  exact ⟨lift_fixed_U μ _,lift_fixed_U μ _⟩

theorem domain_fixed (c : ℝ) (F : Cylinder μ) (hF : F∈cylinderDomain μ c) :
    Manuscript14.FeffermanL2.U μ F=F := by
  obtain ⟨G,hG⟩ := hF
  exact (graph_fixed μ c F G hG).1

theorem graph_transport (c : ℝ) :
    Manuscript14.FeffermanClosedGraph.graphHomeomorph μ '' cylinderGraph μ c=cylinderGraph μ c := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h1,h2⟩ := graph_fixed μ c q.1 q.2 hq
    have he : Manuscript14.FeffermanClosedGraph.graphHomeomorph μ q=q := Prod.ext h1 h2
    rw [he]
    exact hq
  · intro hp
    obtain ⟨h1,h2⟩ := graph_fixed μ c p.1 p.2 hp
    exact ⟨p,hp,Prod.ext h1 h2⟩

theorem gram_range_domain (c : ℝ) (hc : 0<c) (F : Cylinder μ) :
    cylinderGram μ c hc F∈cylinderDomain μ c :=
  ⟨L μ (AClosed c ⟨S c hc ((L μ).adjoint F),S_range_subset_domain c hc _⟩),
    ⟨⟨S c hc ((L μ).adjoint F),S_range_subset_domain c hc _⟩,rfl,rfl⟩⟩

theorem gram_graph_commutes (c : ℝ) (hc : 0<c) (F G : Cylinder μ)
    (hp : (F,G)∈cylinderGraph μ c) :
    (cylinderGram μ c hc F,cylinderGram μ c hc G)∈cylinderGraph μ c := by
  obtain ⟨f,hf,hg⟩ := hp
  refine ⟨⟨S c hc f.val,S_range_subset_domain c hc _⟩,?_,?_⟩
  · rw [hf,gram_intertwines]
    rfl
  · rw [hg,gram_intertwines,gram_commutes_with_perturbed_legendre]
    rfl

end Manuscript14.FeffermanAxialOperator

#print axioms Manuscript14.FeffermanAxialOperator.coordinate
#print axioms Manuscript14.FeffermanAxialOperator.coordinate_preserving
#print axioms Manuscript14.FeffermanAxialOperator.coordinate_phi
#print axioms Manuscript14.FeffermanAxialOperator.coordinate_phiInv
#print axioms Manuscript14.FeffermanAxialOperator.cylinderLift
#print axioms Manuscript14.FeffermanAxialOperator.L
#print axioms Manuscript14.FeffermanAxialOperator.lift_rep
#print axioms Manuscript14.FeffermanAxialOperator.lift_inner
#print axioms Manuscript14.FeffermanAxialOperator.lift_adjoint_left
#print axioms Manuscript14.FeffermanAxialOperator.lift_fixed_U
#print axioms Manuscript14.FeffermanAxialOperator.lift_fixed_V
#print axioms Manuscript14.FeffermanAxialOperator.adjoint_fixed_U
#print axioms Manuscript14.FeffermanAxialOperator.adjoint_fixed_V
#print axioms Manuscript14.FeffermanAxialOperator.axialProjection
#print axioms Manuscript14.FeffermanAxialOperator.projection_idempotent
#print axioms Manuscript14.FeffermanAxialOperator.projection_selfAdjoint
#print axioms Manuscript14.FeffermanAxialOperator.axialSubspace
#print axioms Manuscript14.FeffermanAxialOperator.axial_mem_iff
#print axioms Manuscript14.FeffermanAxialOperator.axial_closed
#print axioms Manuscript14.FeffermanAxialOperator.cylinderGram
#print axioms Manuscript14.FeffermanAxialOperator.gram_intertwines
#print axioms Manuscript14.FeffermanAxialOperator.gram_left_U
#print axioms Manuscript14.FeffermanAxialOperator.gram_right_U
#print axioms Manuscript14.FeffermanAxialOperator.gram_left_V
#print axioms Manuscript14.FeffermanAxialOperator.gram_right_V
#print axioms Manuscript14.FeffermanAxialOperator.gram_conjugation
#print axioms Manuscript14.FeffermanAxialOperator.cylinder_row_rep
#print axioms Manuscript14.FeffermanAxialOperator.actual_cylinder_row
#print axioms Manuscript14.FeffermanAxialOperator.actual_cylinder_kernel
#print axioms Manuscript14.FeffermanAxialOperator.cylinderGraph
#print axioms Manuscript14.FeffermanAxialOperator.cylinderDomain
#print axioms Manuscript14.FeffermanAxialOperator.graph_iff
#print axioms Manuscript14.FeffermanAxialOperator.graph_closed
#print axioms Manuscript14.FeffermanAxialOperator.graph_functional
#print axioms Manuscript14.FeffermanAxialOperator.graph_fixed
#print axioms Manuscript14.FeffermanAxialOperator.domain_fixed
#print axioms Manuscript14.FeffermanAxialOperator.graph_transport
#print axioms Manuscript14.FeffermanAxialOperator.gram_range_domain
#print axioms Manuscript14.FeffermanAxialOperator.gram_graph_commutes
