import SpecialImaginaryPoint.M14ActualHopfGram
import SpecialImaginaryPoint.M14FeffermanL2

/-! M14 Theorem 5.6: closed graph transport on the actual sphere
axial sector, and full-domain commutation there. Uses the actual
uniform-law lift and the original closed Legendre commutant.
No abstract geometric identification of the global round H² domain
is substituted for a proof. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.LiftedSpheroidalGraph
open Manuscript14.ActualHopfGram Manuscript14Gram.Theorem52
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

def axialSpace : Submodule ℂ SphereH := JL.toLinearMap.range

theorem axial_mem_iff (F : SphereH) : F ∈ axialSpace ↔ ∃ f : H,JL f=F := Iff.rfl

theorem axial_fixed_iff (F : SphereH) : F ∈ axialSpace ↔ projection F=F := by
  constructor
  · rintro ⟨f,rfl⟩
    change JL (JL.adjoint (JL f))=JL f
    rw [lift_adjoint_left]
  · intro h
    exact ⟨JL.adjoint F,h⟩

theorem axialSpace_closed : IsClosed (axialSpace : Set SphereH) := by
  have he : (axialSpace : Set SphereH)={F | projection F=F} := by
    ext F
    exact axial_fixed_iff F
  rw [he]
  exact isClosed_eq projection.continuous continuous_id

def axialUnitary : H ≃ₗᵢ[ℂ] axialSpace where
  toLinearEquiv :=
    { toFun := fun f=>⟨JL f,⟨f,rfl⟩⟩
      invFun := fun F=>JL.adjoint F.val
      left_inv := lift_adjoint_left
      right_inv := fun F=>Subtype.ext ((axial_fixed_iff F.val).mp F.property)
      map_add' := fun f g=>Subtype.ext (map_add JL f g)
      map_smul' := fun c f=>Subtype.ext (map_smul JL c f) }
  norm_map' := fun f=>lift.norm_map f

def sphereGraph (c : ℝ) : Set (SphereH × SphereH) :=
  {p | ∃ f : (AClosed c).domain,
      p.1=JL f.val ∧ p.2=JL (AClosed c f)}

def sphereDomain (c : ℝ) : Set SphereH :=
  {F | ∃ G,(F,G) ∈ sphereGraph c}

theorem graph_first_axial (c : ℝ) (F G : SphereH)
    (hp : (F,G) ∈ sphereGraph c) : F ∈ axialSpace := by
  obtain ⟨f,hf,hg⟩ := hp
  exact ⟨f.val,hf.symm⟩

theorem graph_second_axial (c : ℝ) (F G : SphereH)
    (hp : (F,G) ∈ sphereGraph c) : G ∈ axialSpace := by
  obtain ⟨f,hf,hg⟩ := hp
  exact ⟨AClosed c f,hg.symm⟩

theorem sphereGraph_iff (c : ℝ) (F G : SphereH) :
    (F,G) ∈ sphereGraph c ↔
      F ∈ axialSpace ∧ G ∈ axialSpace ∧
      (JL.adjoint F,JL.adjoint G) ∈ (AClosed c).graph := by
  constructor
  · intro hp
    refine ⟨graph_first_axial c F G hp,graph_second_axial c F G hp,?_⟩
    obtain ⟨f,hf,hg⟩ := hp
    change F=JL f.val at hf
    change G=JL (AClosed c f) at hg
    rw [hf,hg,lift_adjoint_left,lift_adjoint_left]
    exact (AClosed c).mem_graph f
  · rintro ⟨hf,hg,hp⟩
    obtain ⟨f,h1,h2⟩ := (LinearPMap.mem_graph_iff (AClosed c)).1 hp
    refine ⟨f,?_,?_⟩
    · rw [h1]
      exact ((axial_fixed_iff F).mp hf).symm
    · rw [h2]
      exact ((axial_fixed_iff G).mp hg).symm

theorem sphereGraph_functional (c : ℝ) (F G G' : SphereH)
    (hG : (F,G) ∈ sphereGraph c) (hG' : (F,G') ∈ sphereGraph c) : G=G' := by
  obtain ⟨f,hf,hg⟩ := hG
  obtain ⟨g,hf',hg'⟩ := hG'
  have he : f=g := Subtype.ext (lift.injective (hf.symm.trans hf'))
  change G=JL (AClosed c f) at hg
  change G'=JL (AClosed c g) at hg'
  rw [hg,hg',he]

theorem domain_image (c : ℝ) :
    sphereDomain c=JL '' ((AClosed c).domain : Set H) := by
  ext F
  constructor
  · rintro ⟨G,f,hf,hg⟩
    exact ⟨f.val,f.property,hf.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨JL (AClosed c ⟨f,hf⟩),⟨⟨f,hf⟩,rfl,rfl⟩⟩

theorem domain_adj_iff (c : ℝ) (F : SphereH) :
    F ∈ sphereDomain c ↔ F ∈ axialSpace ∧ JL.adjoint F ∈ (AClosed c).domain := by
  rw [domain_image]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,rfl⟩,by rw [lift_adjoint_left]; exact hf⟩
  · rintro ⟨hf,hdom⟩
    exact ⟨JL.adjoint F,hdom,(axial_fixed_iff F).mp hf⟩

theorem original_graph_closed (c : ℝ) : IsClosed ((AClosed c).graph : Set (H × H)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp ht
  have hmem : ∀ n, (p n).1 ∈ DClosed.domain := by
    intro n
    obtain ⟨f,hf,_⟩ := (LinearPMap.mem_graph_iff (AClosed c)).1 (hp n)
    rw [← hf]
    exact f.property
  have he : ∀ n, Afun c (p n).1=(p n).2 := by
    intro n
    obtain ⟨f,hf,hg⟩ := (LinearPMap.mem_graph_iff (AClosed c)).1 (hp n)
    rw [Afun_apply c _ (hmem n)]
    have hh : (⟨(p n).1,hmem n⟩ : DClosed.domain)=f := Subtype.ext hf.symm
    rw [hh]
    exact hg
  have h1 : Tendsto (fun n=>(p n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have h2 : Tendsto (fun n=>Afun c (p n).1) atTop (𝓝 q.2) := by
    have hs : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := continuous_snd.continuousAt.tendsto.comp ht
    exact hs.congr (fun n => (he n).symm)
  obtain ⟨hq,hval⟩ := Afun_closed c q.1 q.2 ⟨fun n=>(p n).1,hmem,h1,h2⟩
  rw [Afun_apply c _ hq] at hval
  exact (LinearPMap.mem_graph_iff (AClosed c)).2 ⟨⟨q.1,hq⟩,rfl,hval⟩

theorem sphereGraph_closed (c : ℝ) : IsClosed (sphereGraph c) := by
  have he : sphereGraph c=
      {p : SphereH × SphereH | p.1 ∈ axialSpace} ∩
      {p : SphereH × SphereH | p.2 ∈ axialSpace} ∩
      (fun p : SphereH × SphereH=>(JL.adjoint p.1,JL.adjoint p.2)) ⁻¹' (AClosed c).graph := by
    ext p
    rcases p with ⟨F,G⟩
    rw [sphereGraph_iff]
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage]
    tauto
  rw [he]
  exact ((axialSpace_closed.preimage continuous_fst).inter
    (axialSpace_closed.preimage continuous_snd)).inter
    ((original_graph_closed c).preimage
      ((JL.adjoint.continuous.comp continuous_fst).prodMk
        (JL.adjoint.continuous.comp continuous_snd)))

theorem gram_range_axial_domain (c : ℝ) (hc : 0 < c) (F : SphereH) :
    spatialGram c hc F ∈ sphereDomain c := by
  rw [domain_image]
  exact ⟨S c hc (JL.adjoint F),S_range_subset_domain c hc _,rfl⟩

theorem gram_graph_commutes (c : ℝ) (hc : 0 < c) (F G : SphereH)
    (hp : (F,G) ∈ sphereGraph c) :
    (spatialGram c hc F,spatialGram c hc G) ∈ sphereGraph c := by
  obtain ⟨f,hf,hg⟩ := hp
  refine ⟨⟨S c hc f.val,S_range_subset_domain c hc _⟩,?_,?_⟩
  · change F=JL f.val at hf
    change spatialGram c hc F=JL (S c hc f.val)
    rw [hf,gram_intertwines]
  · change G=JL (AClosed c f) at hg
    change spatialGram c hc G=JL (AClosed c ⟨S c hc f.val,S_range_subset_domain c hc _⟩)
    rw [hg,gram_intertwines,gram_commutes_with_perturbed_legendre]

theorem gram_graph_on_axial (c : ℝ) (hc : 0 < c) (f : (AClosed c).domain) :
    (spatialGram c hc (JL f.val),JL (S c hc (AClosed c f))) ∈ sphereGraph c := by
  rw [← gram_intertwines]
  exact gram_graph_commutes c hc _ _ ⟨f,rfl,rfl⟩

def perpendicular (F : SphereH) : Prop := ∀ f : H,⟪JL f,F⟫_ℂ=0

theorem perp_iff_adjoint_zero (F : SphereH) : perpendicular F ↔ JL.adjoint F=0 := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro f
    rw [inner_zero_right,JL.adjoint_inner_right]
    exact h f
  · intro h f
    rw [← JL.adjoint_inner_right,h,inner_zero_right]

theorem perp_projection_zero (F : SphereH) (hF : perpendicular F) : projection F=0 := by
  change JL (JL.adjoint F)=0
  rw [(perp_iff_adjoint_zero F).mp hF,map_zero]

theorem axial_perp_split (F : SphereH) :
    projection F ∈ axialSpace ∧ perpendicular (F-projection F) := by
  constructor
  · exact ⟨JL.adjoint F,rfl⟩
  · apply (perp_iff_adjoint_zero _).2
    change JL.adjoint (F-JL (JL.adjoint F))=0
    rw [map_sub,lift_adjoint_left,sub_self]

theorem gram_ignores_perp (c : ℝ) (hc : 0 < c) (F G : SphereH)
    (hG : perpendicular G) : spatialGram c hc (F+G)=spatialGram c hc F := by
  rw [map_add,gram_vanishes_perp c hc G hG,add_zero]

theorem axial_perp_intersection (F : SphereH)
    (ha : F ∈ axialSpace) (hp : perpendicular F) : F=0 := by
  rw [← (axial_fixed_iff F).mp ha,perp_projection_zero F hp]

end Manuscript14.LiftedSpheroidalGraph

#print axioms Manuscript14.LiftedSpheroidalGraph.axialSpace
#print axioms Manuscript14.LiftedSpheroidalGraph.axial_mem_iff
#print axioms Manuscript14.LiftedSpheroidalGraph.axial_fixed_iff
#print axioms Manuscript14.LiftedSpheroidalGraph.axialSpace_closed
#print axioms Manuscript14.LiftedSpheroidalGraph.axialUnitary
#print axioms Manuscript14.LiftedSpheroidalGraph.sphereGraph
#print axioms Manuscript14.LiftedSpheroidalGraph.sphereDomain
#print axioms Manuscript14.LiftedSpheroidalGraph.graph_first_axial
#print axioms Manuscript14.LiftedSpheroidalGraph.graph_second_axial
#print axioms Manuscript14.LiftedSpheroidalGraph.sphereGraph_iff
#print axioms Manuscript14.LiftedSpheroidalGraph.sphereGraph_functional
#print axioms Manuscript14.LiftedSpheroidalGraph.domain_image
#print axioms Manuscript14.LiftedSpheroidalGraph.domain_adj_iff
#print axioms Manuscript14.LiftedSpheroidalGraph.original_graph_closed
#print axioms Manuscript14.LiftedSpheroidalGraph.sphereGraph_closed
#print axioms Manuscript14.LiftedSpheroidalGraph.gram_range_axial_domain
#print axioms Manuscript14.LiftedSpheroidalGraph.gram_graph_commutes
#print axioms Manuscript14.LiftedSpheroidalGraph.gram_graph_on_axial
#print axioms Manuscript14.LiftedSpheroidalGraph.perpendicular
#print axioms Manuscript14.LiftedSpheroidalGraph.perp_iff_adjoint_zero
#print axioms Manuscript14.LiftedSpheroidalGraph.perp_projection_zero
#print axioms Manuscript14.LiftedSpheroidalGraph.axial_perp_split
#print axioms Manuscript14.LiftedSpheroidalGraph.gram_ignores_perp
#print axioms Manuscript14.LiftedSpheroidalGraph.axial_perp_intersection
