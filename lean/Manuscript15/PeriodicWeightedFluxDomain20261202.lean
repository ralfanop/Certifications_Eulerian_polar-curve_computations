import Manuscript15.PeriodicWeightedFluxGraph20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedFluxDomain20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedFluxGraph20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
variable {T : ℝ} [Fact (0 < T)]

theorem graph_flux_lift (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b, ∃ g : ↥PeriodicFourierMultiplier20261201.Seq,
      inclusion T (toSeq b u) = toL2 b x ∧
      inclusion T g = flux b u ∧
      physicalDerivative T g = potential b u-source b f := by
  rw [flux_graph_modes]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨g,hg,hd⟩ := (physicalModes_graph T _ _).1 h
    exact ⟨u,g,hu,hg,hd⟩
  · rintro ⟨u,g,hu,hg,hd⟩
    exact ⟨u,hu,(physicalModes_graph T _ _).2 ⟨g,hg,hd⟩⟩

theorem graph_flux_balance (b : Background T) (x f : PivotSpace b)
    (h : weightedGraph b x f) :
    ∃ u : EnergySpace b, ∃ g : ↥PeriodicFourierMultiplier20261201.Seq,
      inclusion T (toSeq b u) = toL2 b x ∧ inclusion T g = flux b u ∧
      physicalDerivative T g + source b f = potential b u := by
  obtain ⟨u,g,hu,hg,hd⟩ := (graph_flux_lift b x f).1 h
  refine ⟨u,g,hu,hg,?_⟩
  rw [hd,sub_add_cancel]

theorem graph_flux_zero_coefficient (b : Background T) (x f : PivotSpace b)
    (h : weightedGraph b x f) :
    ∃ u : EnergySpace b, inclusion T (toSeq b u) = toL2 b x ∧
      fourierEquiv T (potential b u) 0 = fourierEquiv T (source b f) 0 := by
  obtain ⟨u,hu,hh⟩ := (flux_graph_modes b x f).1 h
  have hz := hh 0
  rw [map_sub] at hz
  change fourierEquiv T (potential b u) 0 - fourierEquiv T (source b f) 0 =
    c T * (Complex.I * ((0:ℤ):ℂ) * fourierEquiv T (flux b u) 0) at hz
  simp only [Int.cast_zero,mul_zero,zero_mul] at hz
  exact ⟨u,hu,sub_eq_zero.mp hz⟩

theorem graph_flux_derivative_unique (b : Background T) (u : EnergySpace b)
    (g h : ↥PeriodicFourierMultiplier20261201.Seq)
    (hg : inclusion T g = flux b u) (hh : inclusion T h = flux b u) :
    physicalDerivative T g = physicalDerivative T h := by
  apply physicalModes_unique T (flux b u)
  · exact (physicalModes_graph T _ _).2 ⟨g,hg,rfl⟩
  · exact (physicalModes_graph T _ _).2 ⟨h,hh,rfl⟩

end Manuscript15.PeriodicWeightedFluxDomain20261202
#print axioms Manuscript15.PeriodicWeightedFluxDomain20261202.graph_flux_lift
#print axioms Manuscript15.PeriodicWeightedFluxDomain20261202.graph_flux_balance
#print axioms Manuscript15.PeriodicWeightedFluxDomain20261202.graph_flux_zero_coefficient
#print axioms Manuscript15.PeriodicWeightedFluxDomain20261202.graph_flux_derivative_unique
