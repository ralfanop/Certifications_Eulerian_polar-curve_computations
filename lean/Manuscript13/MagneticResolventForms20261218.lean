import Mathlib

/-! M13 Corollary 4.7 and Proposition 4.9: actual adjoints and weak
resolvent limits on complex L² of Euclidean three-space. Use Mathlib's
existing unitary star-algebra conjugation instead of reproving it.
The free limiting absorption principle is an explicit input; this file
transports its matrix elements. The outgoing resolvent need not have a
bounded L² limit. -/
open MeasureTheory Filter
open scoped Topology
namespace Manuscript13.MagneticResolventForms20261218
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure Space)
abbrev Op := H →L[ℂ] H

def opImag (R : Op) : Op := (2 * Complex.I)⁻¹ • (R - star R)

theorem opImag_conjugation (U : H ≃ₗᵢ[ℂ] H) (R : Op) :
    opImag (U.conjStarAlgEquiv R) = U.conjStarAlgEquiv (opImag R) := by
  unfold opImag
  simp only [map_smul, map_sub, map_star]

/-- A matrix element of the magnetic resolvent, in the actual L² inner
product, is the free matrix element on inverse-gauged test fields. -/
theorem matrix_element (U : H ≃ₗᵢ[ℂ] H) (R : Op) (f g : H) :
    inner ℂ f (U.conjStarAlgEquiv R g) =
      inner ℂ (U.symm f) (R (U.symm g)) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  conv_lhs => rw [← U.apply_symm_apply f, U.inner_map_map]

theorem imaginary_matrix_element (U : H ≃ₗᵢ[ℂ] H) (R : Op) (f g : H) :
    inner ℂ f (opImag (U.conjStarAlgEquiv R) g) =
      inner ℂ (U.symm f) (opImag R (U.symm g)) := by
  rw [opImag_conjugation, matrix_element]

/-- Weak limiting absorption is only required on the inverse-gauged
test fields, rather than as an unjustified bounded L² resolvent limit. -/
theorem outgoing_form_limit {ι : Type*} (l : Filter ι) (U : H ≃ₗᵢ[ℂ] H)
    (R : ι → Op) (L : H → H → ℂ) (f g : H)
    (h : Tendsto (fun e => inner ℂ (U.symm f) (R e (U.symm g))) l
      (𝓝 (L (U.symm f) (U.symm g)))) :
    Tendsto (fun e => inner ℂ f (U.conjStarAlgEquiv (R e) g)) l
      (𝓝 (L (U.symm f) (U.symm g))) := by
  simpa only [matrix_element] using h

theorem outgoing_imag_form_limit {ι : Type*} (l : Filter ι)
    (U : H ≃ₗᵢ[ℂ] H) (R : ι → Op) (L : H → H → ℂ) (f g : H)
    (h : Tendsto (fun e => inner ℂ (U.symm f) (opImag (R e) (U.symm g))) l
      (𝓝 (L (U.symm f) (U.symm g)))) :
    Tendsto (fun e => inner ℂ f (opImag (U.conjStarAlgEquiv (R e)) g)) l
      (𝓝 (L (U.symm f) (U.symm g))) := by
  simpa only [imaginary_matrix_element] using h

/-- A graph of an unbounded operator with actual Hilbert space domain;
transport the graph, not an arbitrarily extended total map. -/
def magneticGraph (U : H ≃ₗᵢ[ℂ] H) (G : H → H → Prop) (x y : H) : Prop :=
  G (U.symm x) (U.symm y)

def graphDomain (G : H → H → Prop) : Set H := {x | ∃ y, G x y}

theorem magnetic_graph_domain (U : H ≃ₗᵢ[ℂ] H) (G : H → H → Prop) (x : H) :
    x ∈ graphDomain (magneticGraph U G) ↔ U.symm x ∈ graphDomain G := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨U.symm y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨U y, by simpa [magneticGraph] using hy⟩

/-- Transport both directions of the resolvent characterization.
In particular this preserves its actual range as the operator domain. -/
theorem magnetic_resolvent_graph (U : H ≃ₗᵢ[ℂ] H) (G : H → H → Prop)
    (R : Op) (hR : ∀ x y, G x y ↔ x = R y) (x y : H) :
    magneticGraph U G x y ↔ x = U.conjStarAlgEquiv R y := by
  unfold magneticGraph
  rw [hR, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  constructor
  · intro h
    simpa using congrArg U h
  · intro h
    simpa using congrArg U.symm h

theorem magnetic_resolvent_range (U : H ≃ₗᵢ[ℂ] H) (G : H → H → Prop)
    (R : Op) (hR : ∀ x y, G x y ↔ x = R y) :
    graphDomain (magneticGraph U G) = Set.range (U.conjStarAlgEquiv R) := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, ((magnetic_resolvent_graph U G R hR x y).1 hy).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (magnetic_resolvent_graph U G R hR x y).2 hy.symm⟩

end
end Manuscript13.MagneticResolventForms20261218

#print axioms Manuscript13.MagneticResolventForms20261218.opImag
#print axioms Manuscript13.MagneticResolventForms20261218.opImag_conjugation
#print axioms Manuscript13.MagneticResolventForms20261218.matrix_element
#print axioms Manuscript13.MagneticResolventForms20261218.imaginary_matrix_element
#print axioms Manuscript13.MagneticResolventForms20261218.outgoing_form_limit
#print axioms Manuscript13.MagneticResolventForms20261218.outgoing_imag_form_limit
#print axioms Manuscript13.MagneticResolventForms20261218.magneticGraph
#print axioms Manuscript13.MagneticResolventForms20261218.graphDomain
#print axioms Manuscript13.MagneticResolventForms20261218.magnetic_graph_domain
#print axioms Manuscript13.MagneticResolventForms20261218.magnetic_resolvent_graph
#print axioms Manuscript13.MagneticResolventForms20261218.magnetic_resolvent_range
