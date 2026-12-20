import Manuscript15.MaxwellGreen20261129

/-! Closed minimal PEC curl on the actual L² domain. This realizes the
graph closure as an operator, not as a bounded operator on all of L².
Density, physical trace characterization and curl-curl form realization
are additional obligations. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Manuscript15.PECClosedOperator20261201
open Manuscript15.ContinuousMaxwellGraph20261128
open Manuscript15.MaxwellGreen20261129

def fieldMap (Ω : Set Point) : pecGraph Ω →ₗ[ℂ] FieldL2 Ω :=
  (graphField Ω).toLinearMap.comp (pecGraph Ω).subtype

def curlMap (Ω : Set Point) : pecGraph Ω →ₗ[ℂ] FieldL2 Ω :=
  (graphCurl Ω).toLinearMap.comp (pecGraph Ω).subtype

theorem ambient_ext (Ω : Set Point) (u v : GraphAmbient Ω)
    (hf : graphField Ω u = graphField Ω v)
    (hc : graphCurl Ω u = graphCurl Ω v) : u = v := by
  ext i : 1
  fin_cases i
  · exact hf
  · exact hc

theorem fieldMap_injective (Ω : Set Point) (hΩ : IsOpen Ω) :
    Function.Injective (fieldMap Ω) := by
  intro u v h
  apply Subtype.ext
  apply ambient_ext Ω
  · exact h
  · exact pec_curl_unique Ω hΩ u v h

def operatorDomain (Ω : Set Point) : Submodule ℂ (FieldL2 Ω) :=
  (fieldMap Ω).range

def domainEquiv (Ω : Set Point) (hΩ : IsOpen Ω) :
    pecGraph Ω ≃ₗ[ℂ] operatorDomain Ω :=
  LinearEquiv.ofInjective (fieldMap Ω) (fieldMap_injective Ω hΩ)

def pecCurl (Ω : Set Point) (hΩ : IsOpen Ω) :
    operatorDomain Ω →ₗ[ℂ] FieldL2 Ω :=
  (curlMap Ω).comp (domainEquiv Ω hΩ).symm.toLinearMap

theorem domainEquiv_field (Ω : Set Point) (hΩ : IsOpen Ω)
    (u : pecGraph Ω) :
    ((domainEquiv Ω hΩ u : operatorDomain Ω) : FieldL2 Ω) =
      graphField Ω u := rfl

theorem pecCurl_on_graph (Ω : Set Point) (hΩ : IsOpen Ω)
    (u : pecGraph Ω) :
    pecCurl Ω hΩ (domainEquiv Ω hΩ u) = graphCurl Ω u := by
  change curlMap Ω ((domainEquiv Ω hΩ).symm (domainEquiv Ω hΩ u)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

def operatorGraph (Ω : Set Point) (hΩ : IsOpen Ω) :
    Set (GraphAmbient Ω) :=
  {p | ∃ u : operatorDomain Ω, graphField Ω p = (u : FieldL2 Ω) ∧
    graphCurl Ω p = pecCurl Ω hΩ u}

theorem operatorGraph_eq (Ω : Set Point) (hΩ : IsOpen Ω) :
    operatorGraph Ω hΩ = (pecGraph Ω : Set (GraphAmbient Ω)) := by
  ext p
  constructor
  · rintro ⟨u, hf, hc⟩
    let v := (domainEquiv Ω hΩ).symm u
    have hv : domainEquiv Ω hΩ v = u := (domainEquiv Ω hΩ).apply_symm_apply u
    have hfv := domainEquiv_field Ω hΩ v
    have hcv := pecCurl_on_graph Ω hΩ v
    rw [hv] at hfv hcv
    have hp : p = (v : GraphAmbient Ω) :=
      ambient_ext Ω p v (hf.trans hfv) (hc.trans hcv)
    rw [hp]
    exact v.property
  · intro hp
    let v : pecGraph Ω := ⟨p,hp⟩
    exact ⟨domainEquiv Ω hΩ v, (domainEquiv_field Ω hΩ v).symm,
      (pecCurl_on_graph Ω hΩ v).symm⟩

theorem operatorGraph_closed (Ω : Set Point) (hΩ : IsOpen Ω) :
    IsClosed (operatorGraph Ω hΩ) := by
  rw [operatorGraph_eq Ω hΩ]
  exact pecGraph_closed Ω

theorem pecCurl_on_test (Ω : Set Point) (hΩ : IsOpen Ω) (φ : CurlTest Ω) :
    ∃ u : operatorDomain Ω, (u : FieldL2 Ω) = testField φ ∧
      pecCurl Ω hΩ u = testCurl φ := by
  let v : pecGraph Ω := ⟨testPair φ,testPair_mem_pec Ω φ⟩
  refine ⟨domainEquiv Ω hΩ v, ?_, ?_⟩
  · exact (domainEquiv_field Ω hΩ v).trans (testPair_projections Ω φ).1
  · exact (pecCurl_on_graph Ω hΩ v).trans (testPair_projections Ω φ).2

end Manuscript15.PECClosedOperator20261201

#print axioms Manuscript15.PECClosedOperator20261201.ambient_ext
#print axioms Manuscript15.PECClosedOperator20261201.fieldMap_injective
#print axioms Manuscript15.PECClosedOperator20261201.domainEquiv
#print axioms Manuscript15.PECClosedOperator20261201.pecCurl
#print axioms Manuscript15.PECClosedOperator20261201.domainEquiv_field
#print axioms Manuscript15.PECClosedOperator20261201.pecCurl_on_graph
#print axioms Manuscript15.PECClosedOperator20261201.operatorGraph_eq
#print axioms Manuscript15.PECClosedOperator20261201.operatorGraph_closed
#print axioms Manuscript15.PECClosedOperator20261201.pecCurl_on_test
