import Manuscript15.PeriodicDifferentialDomain20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicDifferentialAction20261202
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
open Manuscript15.PeriodicDifferentialDomain20261202
variable {T : ℝ} [Fact (0 < T)]
def differentialAction (b : Background T) (u : EnergySpace b) (g : ↥PeriodicFourierMultiplier20261201.Seq) : PivotSpace b :=
  (toL2 b).symm (reciprocalField b (potential b u-physicalDerivative T g))

theorem differential_action_graph (b : Background T) (x : PivotSpace b) (u : EnergySpace b)
    (g : ↥PeriodicFourierMultiplier20261201.Seq)
    (hu : inclusion T (toSeq b u) = toL2 b x)
    (hg : inclusion T g = flux b u) :
    weightedGraph b x (differentialAction b u g) := by
  apply (graph_flux_lift b x _).2
  refine ⟨u,g,hu,hg,?_⟩
  have hs : source b (differentialAction b u g) = potential b u-physicalDerivative T g := by
    unfold source differentialAction
    rw [LinearEquiv.apply_symm_apply,reciprocal_right]
  rw [hs]
  abel

theorem differential_action_exact (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b, ∃ g : ↥PeriodicFourierMultiplier20261201.Seq,
      inclusion T (toSeq b u) = toL2 b x ∧ inclusion T g = flux b u ∧
      f = differentialAction b u g := by
  constructor
  · intro h
    obtain ⟨u,g,hu,hg,_⟩ := (graph_flux_lift b x f).1 h
    exact ⟨u,g,hu,hg,weighted_graph_single b h (differential_action_graph b x u g hu hg)⟩
  · rintro ⟨u,g,hu,hg,rfl⟩
    exact differential_action_graph b x u g hu hg

theorem differential_action_independent (b : Background T) (x : PivotSpace b)
    (u v : EnergySpace b) (g h : ↥PeriodicFourierMultiplier20261201.Seq)
    (hu : inclusion T (toSeq b u) = toL2 b x)
    (hv : inclusion T (toSeq b v) = toL2 b x)
    (hg : inclusion T g = flux b u) (hh : inclusion T h = flux b v) :
    differentialAction b u g = differentialAction b v h :=
  weighted_graph_single b (differential_action_graph b x u g hu hg)
    (differential_action_graph b x v h hv hh)
end Manuscript15.PeriodicDifferentialAction20261202
#print axioms Manuscript15.PeriodicDifferentialAction20261202.differential_action_graph
#print axioms Manuscript15.PeriodicDifferentialAction20261202.differential_action_exact
#print axioms Manuscript15.PeriodicDifferentialAction20261202.differential_action_independent
