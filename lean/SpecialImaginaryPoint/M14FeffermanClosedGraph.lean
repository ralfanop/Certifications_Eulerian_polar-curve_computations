import SpecialImaginaryPoint.M14FeffermanL2
import SpecialImaginaryPoint.M14HopfFeffermanChart

/-! M14.130 (129–145): apply the actual global pullback to graph
closures. The axial differential graph is built from the exact chart
expression, not an unspecified operator. The full Lorentzian smooth
core and its identification with the global wave operator remain open. -/
noncomputable section
namespace Manuscript14.FeffermanClosedGraph
open Manuscript14.FeffermanL2 Manuscript14.FeffermanGlobal
open M14.EulerianSpin MeasureTheory Set
open scoped Quaternion ENNReal
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

def graphHomeomorph (mu : Measure C) : (H mu × H mu) ≃ₜ (H mu × H mu) where
  toFun p := (U mu p.1,U mu p.2)
  invFun p := (V mu p.1,V mu p.2)
  left_inv p := Prod.ext (V_U mu p.1) (V_U mu p.2)
  right_inv p := Prod.ext (U_V mu p.1) (U_V mu p.2)
  continuous_toFun := ((U mu).continuous.comp continuous_fst).prodMk
    ((U mu).continuous.comp continuous_snd)
  continuous_invFun := ((V mu).continuous.comp continuous_fst).prodMk
    ((V mu).continuous.comp continuous_snd)

def graphDomain {mu : Measure C} (G : Set (H mu × H mu)) : Set (H mu) :=
  {u | ∃ v, (u,v) ∈ G}

theorem actual_graph_closure (mu : Measure C) (G : Set (H mu × H mu)) :
    closure (graphHomeomorph mu '' G) = graphHomeomorph mu '' closure G :=
  ((graphHomeomorph mu).image_closure G).symm

theorem actual_closed_graph_iff (mu : Measure C) (G : Set (H mu × H mu))
    (u v : H mu) :
    (U mu u,U mu v) ∈ closure (graphHomeomorph mu '' G) ↔ (u,v) ∈ closure G := by
  rw [actual_graph_closure]
  constructor
  · rintro ⟨p,hp,he⟩
    have he' : graphHomeomorph mu p = graphHomeomorph mu (u,v) := he
    have hp' := (graphHomeomorph mu).injective he'
    simpa only [hp'] using hp
  · intro h
    exact ⟨(u,v),h,rfl⟩

theorem actual_closed_domain_transport (mu : Measure C) (G : Set (H mu × H mu)) :
    graphDomain (closure (graphHomeomorph mu '' G)) =
      U mu '' graphDomain (closure G) := by
  ext u
  constructor
  · rintro ⟨v,hv⟩
    rw [actual_graph_closure] at hv
    obtain ⟨p,hp,he⟩ := hv
    exact ⟨p.1,⟨p.2,hp⟩,congrArg Prod.fst he⟩
  · rintro ⟨w,⟨v,hv⟩,rfl⟩
    exact ⟨U mu v,(actual_closed_graph_iff mu G w v).2 hv⟩

def axialExpression (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4*((1-x^2)*deriv (deriv f) x-2*x*deriv f x)

theorem axial_expression_chart (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t : ℝ) (ht : 0<t) (ht' : t<Real.pi/2) :
    deriv (deriv (f ∘ Manuscript14.HopfFeffermanChart.xi)) t+
      (deriv Manuscript14.HopfFeffermanChart.density t /
        Manuscript14.HopfFeffermanChart.density t)*
        deriv (f ∘ Manuscript14.HopfFeffermanChart.xi) t =
      axialExpression f (Manuscript14.HopfFeffermanChart.xi t) :=
  Manuscript14.HopfFeffermanChart.axial_laplacian f hf t ht ht'

def axialRepresentative (f : ℝ → ℝ) (p : C × Q) : ℂ :=
  (f (axial p.2):ℂ)

def axialGraph (mu : Measure C) : Set (H mu × H mu) :=
  {p | ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      ∃ hf : MemLp (axialRepresentative f) 2 (mu.prod quaternionHaar),
      ∃ hg : MemLp (axialRepresentative (axialExpression f)) 2 (mu.prod quaternionHaar),
        p = (hf.toLp _,hg.toLp _)}

theorem axial_graph_fixed (mu : Measure C) (p : H mu × H mu)
    (hp : p ∈ axialGraph mu) : graphHomeomorph mu p = p := by
  obtain ⟨f,hf,hu,hv,rfl⟩ := hp
  apply Prod.ext
  · exact axial_fixed mu (fun x => (f x:ℂ)) hu
  · exact axial_fixed mu (fun x => (axialExpression f x:ℂ)) hv

theorem closed_axial_graph_fixed (mu : Measure C) (p : H mu × H mu)
    (hp : p ∈ closure (axialGraph mu)) : graphHomeomorph mu p=p := by
  exact closure_minimal (fun w hw => axial_graph_fixed mu w hw)
    (isClosed_eq (graphHomeomorph mu).continuous continuous_id) hp

theorem axial_closed_domain_fixed (mu : Measure C) (u : H mu)
    (hu : u ∈ graphDomain (closure (axialGraph mu))) : U mu u=u := by
  obtain ⟨v,hv⟩ := hu
  exact congrArg Prod.fst (closed_axial_graph_fixed mu (u,v) hv)

#print axioms Manuscript14.FeffermanClosedGraph.actual_graph_closure
#print axioms Manuscript14.FeffermanClosedGraph.actual_closed_graph_iff
#print axioms Manuscript14.FeffermanClosedGraph.actual_closed_domain_transport
#print axioms Manuscript14.FeffermanClosedGraph.axial_expression_chart
#print axioms Manuscript14.FeffermanClosedGraph.axial_graph_fixed
#print axioms Manuscript14.FeffermanClosedGraph.closed_axial_graph_fixed
#print axioms Manuscript14.FeffermanClosedGraph.axial_closed_domain_fixed
end Manuscript14.FeffermanClosedGraph
