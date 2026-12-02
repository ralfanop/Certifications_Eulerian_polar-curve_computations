import Manuscript15.PeriodicWeightedFluxDomain20261202
import Manuscript15.PeriodicWeightedReciprocal20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicDifferentialDomain20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicWeightedReciprocal20261202
open Manuscript15.PeriodicWeightedFluxGraph20261202
open Manuscript15.PeriodicWeightedFluxDomain20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
variable {T : ℝ} [Fact (0 < T)]
def differentialDomain (b : Background T) (x : PivotSpace b) : Prop :=
  ∃ u : EnergySpace b, inclusion T (toSeq b u) = toL2 b x ∧ spectralH1 T (flux b u)

theorem differential_domain_iff (b : Background T) (x : PivotSpace b) :
    differentialDomain b x ↔ ∃ f : PivotSpace b, weightedGraph b x f := by
  constructor
  · rintro ⟨u,hu,hflux⟩
    obtain ⟨g,hg⟩ := (inclusion_range T (flux b u)).2 hflux
    let f : PivotSpace b := (toL2 b).symm (reciprocalField b (potential b u-physicalDerivative T g))
    have hs : source b f = potential b u-physicalDerivative T g := by
      change Kfield b (toL2 b ((toL2 b).symm (reciprocalField b (potential b u-physicalDerivative T g)))) = _
      rw [LinearEquiv.apply_symm_apply,reciprocal_right]
    refine ⟨f,(graph_flux_lift b x f).2 ⟨u,g,hu,hg,?_⟩⟩
    rw [hs]
    abel
  · rintro ⟨f,hf⟩
    exact flux_domain b x f hf

theorem domain_field_H1 (b : Background T) (x : PivotSpace b) (hx : differentialDomain b x) :
    spectralH1 T (toL2 b x) := by
  obtain ⟨u,hu,_⟩ := hx
  exact (inclusion_range T _).1 ⟨toSeq b u,hu⟩

theorem domain_lift_unique (b : Background T) (x : PivotSpace b) (u v : EnergySpace b)
    (hu : inclusion T (toSeq b u) = toL2 b x)
    (hv : inclusion T (toSeq b v) = toL2 b x) : u=v :=
  (toSeq b).injective (inclusion_injective T (hu.trans hv.symm))
end Manuscript15.PeriodicDifferentialDomain20261202
#print axioms Manuscript15.PeriodicDifferentialDomain20261202.differential_domain_iff
#print axioms Manuscript15.PeriodicDifferentialDomain20261202.domain_field_H1
#print axioms Manuscript15.PeriodicDifferentialDomain20261202.domain_lift_unique
