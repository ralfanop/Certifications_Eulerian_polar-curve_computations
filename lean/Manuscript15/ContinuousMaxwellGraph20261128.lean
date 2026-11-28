import Manuscript15.MaxwellRadiativeKernel20261127
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! M15 Proposition 10.13: infinite-dimensional weak-curl and PEC
graph spaces over an actual restricted Lebesgue measure. The
variational realization is a bounded graph-space Riesz operator.
Physical trace identification, the closed-form unbounded
curl-curl realization and exact radiation conditions are still
separate analytic obligations. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Manuscript15.ContinuousMaxwellGraph20261128
open Manuscript15.MaxwellRadiativeKernel20261127

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Vec := EuclideanSpace ℂ (Fin 3)

def curl (f : Point → Vec) (x : Point) : Vec :=
  WithLp.toLp 2 ![
    (fderiv ℝ f x (PiLp.single 2 (1:Fin 3) (1:ℝ))) 2 -
      (fderiv ℝ f x (PiLp.single 2 (2:Fin 3) (1:ℝ))) 1,
    (fderiv ℝ f x (PiLp.single 2 (2:Fin 3) (1:ℝ))) 0 -
      (fderiv ℝ f x (PiLp.single 2 (0:Fin 3) (1:ℝ))) 2,
    (fderiv ℝ f x (PiLp.single 2 (0:Fin 3) (1:ℝ))) 1 -
      (fderiv ℝ f x (PiLp.single 2 (1:Fin 3) (1:ℝ))) 0]

abbrev FieldL2 (Ω : Set Point) :=
  Lp Vec 2 ((volume : Measure Point).restrict Ω)

abbrev GraphAmbient (Ω : Set Point) :=
  PiLp 2 (fun _ : Fin 2 => FieldL2 Ω)

def graphField (Ω : Set Point) : GraphAmbient Ω →L[ℂ] FieldL2 Ω :=
  PiLp.proj 2 (fun _ : Fin 2 => FieldL2 Ω) 0

def graphCurl (Ω : Set Point) : GraphAmbient Ω →L[ℂ] FieldL2 Ω :=
  PiLp.proj 2 (fun _ : Fin 2 => FieldL2 Ω) 1

structure CurlTest (Ω : Set Point) where
  f : Point → Vec
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support_inside : tsupport f ⊆ Ω
  field_mem : MemLp f 2 ((volume : Measure Point).restrict Ω)
  curl_mem : MemLp (curl f) 2 ((volume : Measure Point).restrict Ω)

def testField {Ω : Set Point} (φ : CurlTest Ω) : FieldL2 Ω :=
  φ.field_mem.toLp φ.f

def testCurl {Ω : Set Point} (φ : CurlTest Ω) : FieldL2 Ω :=
  φ.curl_mem.toLp (curl φ.f)

def testPair {Ω : Set Point} (φ : CurlTest Ω) : GraphAmbient Ω :=
  WithLp.toLp 2 ![testField φ,testCurl φ]

def weakResidual (Ω : Set Point) (φ : CurlTest Ω) :
    GraphAmbient Ω →L[ℂ] ℂ :=
  (innerSL ℂ (testCurl φ)).comp (graphField Ω) -
  (innerSL ℂ (testField φ)).comp (graphCurl Ω)

def weakCurlGraph (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  ⨅ φ : CurlTest Ω, (weakResidual Ω φ).ker

theorem mem_weakCurlGraph_iff (Ω : Set Point) (u : GraphAmbient Ω) :
    u ∈ weakCurlGraph Ω ↔ ∀ φ : CurlTest Ω,
      inner ℂ (testCurl φ) (graphField Ω u) =
        inner ℂ (testField φ) (graphCurl Ω u) := by
  simp [weakCurlGraph,weakResidual,sub_eq_zero]

theorem weakCurlGraph_closed (Ω : Set Point) :
    IsClosed (weakCurlGraph Ω : Set (GraphAmbient Ω)) := by
  have he : (weakCurlGraph Ω : Set (GraphAmbient Ω)) =
      ⋂ φ : CurlTest Ω, {u | weakResidual Ω φ u = 0} := by
    ext u
    simp [weakCurlGraph]
  rw [he]
  exact isClosed_iInter fun φ => isClosed_eq (weakResidual Ω φ).continuous continuous_const

instance weakCurlGraph_complete (Ω : Set Point) :
    CompleteSpace (weakCurlGraph Ω) :=
  (weakCurlGraph_closed Ω).completeSpace_coe

def pecSmoothSpan (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  Submodule.span ℂ (Set.range (testPair (Ω := Ω)))

/-- Graph-norm closure of smooth compactly supported vector fields.
This is the minimal PEC graph construction. Equality with the
tangential-trace characterization on the manuscript domain remains
to be established. -/
def pecGraph (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  (pecSmoothSpan Ω).topologicalClosure

theorem pecGraph_closed (Ω : Set Point) :
    IsClosed (pecGraph Ω : Set (GraphAmbient Ω)) := by
  exact (pecSmoothSpan Ω).isClosed_topologicalClosure

instance pecGraph_complete (Ω : Set Point) : CompleteSpace (pecGraph Ω) :=
  (pecGraph_closed Ω).completeSpace_coe

theorem testPair_mem_pec (Ω : Set Point) (φ : CurlTest Ω) :
    testPair φ ∈ pecGraph Ω := by
  apply (pecSmoothSpan Ω).le_topologicalClosure
  exact Submodule.subset_span ⟨φ,rfl⟩

/- Continuous variational operators on arbitrary closed graph
subspaces. The injections and trace maps are genuine continuous
linear maps, not matrix truncations. -/
section Riesz
variable {H E F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def gram (A : H →L[ℂ] E) : H →L[ℂ] H := A.adjoint.comp A

theorem gram_adjoint (A : H →L[ℂ] E) : (gram A).adjoint=gram A := by
  simp [gram,ContinuousLinearMap.adjoint_comp]

theorem gram_form (A : H →L[ℂ] E) (u v : H) :
    inner ℂ u (gram A v)=inner ℂ (A u) (A v) := by
  exact ContinuousLinearMap.adjoint_inner_right A u (A v)

def hermitianPart (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (ω : ℝ) : H →L[ℂ] H :=
  gram K - (↑(ω^2):ℂ) • gram M + gram T

theorem hermitianPart_adjoint (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (ω : ℝ) :
    (hermitianPart K M T ω).adjoint=hermitianPart K M T ω := by
  simp [hermitianPart,gram_adjoint,map_smulₛₗ]

theorem hermitianPart_form (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (ω : ℝ) (u v : H) :
    inner ℂ u (hermitianPart K M T ω v) =
      inner ℂ (K u) (K v)-(↑(ω^2):ℂ)*inner ℂ (M u) (M v)+
        inner ℂ (T u) (T v) := by
  simp [hermitianPart,inner_add_right,inner_sub_right,inner_smul_right,gram_form]

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]

def continuousRadiative (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (ω : ℝ) : H →L[ℂ] H :=
  hermitianPart K M T ω - Complex.I • gram C

theorem continuousRadiative_kernel (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (ω : ℝ) :
    (continuousRadiative K M T C ω).ker =
      (hermitianPart K M T ω).ker ⊓ C.ker := by
  exact radiative_kernel_intersection _ C (hermitianPart_adjoint K M T ω)

theorem continuousRadiative_form (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (ω : ℝ) (u v : H) :
    inner ℂ u (continuousRadiative K M T C ω v) =
      inner ℂ (K u) (K v)-(↑(ω^2):ℂ)*inner ℂ (M u) (M v)+
      inner ℂ (T u) (T v)-Complex.I*inner ℂ (C u) (C v) := by
  simp [continuousRadiative,hermitianPart_form,inner_sub_right,inner_smul_right,gram_form]

theorem continuousRadiative_exclusion (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (ω δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : H, δ*‖u‖^2 ≤ ‖hermitianPart K M T ω u‖^2+‖C u‖^2)
    (u : H) (hu : continuousRadiative K M T C ω u=0) : u=0 := by
  exact radiative_coercive_exclusion _ C (hermitianPart_adjoint K M T ω) δ hδ hbound u hu

end Riesz

end Manuscript15.ContinuousMaxwellGraph20261128

#print axioms Manuscript15.ContinuousMaxwellGraph20261128.curl
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.mem_weakCurlGraph_iff
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph_closed
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph_complete
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph_closed
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph_complete
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.testPair_mem_pec
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.gram_adjoint
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.gram_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.hermitianPart_adjoint
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.hermitianPart_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_kernel
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_exclusion
