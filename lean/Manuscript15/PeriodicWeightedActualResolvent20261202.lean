import Manuscript15.PeriodicWeightedShiftInverse20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedActualResolvent20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedNeumannUnit20261202
open Manuscript15.PeriodicWeightedShiftSurjectivity20261202
open Manuscript15.PeriodicWeightedShiftInverse20261202
variable {T : ℝ} [Fact (0 < T)]
def resolvent (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    PivotSpace b →L[ℂ] PivotSpace b :=
  (weightedInverse b).comp (shiftInverse b z hz)

theorem resolvent_graph (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) :
    weightedGraph b (resolvent b z hz f) (f + z • resolvent b z hz f) := by
  have h := shift_inverse_right b z hz f
  change shiftInverse b z hz f - z • weightedInverse b (shiftInverse b z hz f) = f at h
  change weightedInverse b (shiftInverse b z hz f) =
    weightedInverse b (f + z • weightedInverse b (shiftInverse b z hz f))
  exact congrArg (weightedInverse b) (sub_eq_iff_eq_add.mp h)

theorem resolvent_recovers (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u g : PivotSpace b) (hg : weightedGraph b u g) :
    resolvent b z hz (g - z • u) = u := by
  change u = weightedInverse b g at hg
  have h : shifted b z g = g-z • u := by
    change g-z • weightedInverse b g = g-z • u
    rw [← hg]
  change weightedInverse b (shiftInverse b z hz (g-z • u)) = u
  rw [← h,shift_inverse_left,← hg]

theorem resolvent_graph_iff (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u f : PivotSpace b) :
    weightedGraph b u (f+z • u) ↔ u = resolvent b z hz f := by
  constructor
  · intro h
    have hh := resolvent_recovers b z hz u (f+z • u) h
    rw [add_sub_cancel_right] at hh
    exact hh.symm
  · rintro rfl
    exact resolvent_graph b z hz f

theorem resolvent_unique (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) : ∃! u : PivotSpace b, weightedGraph b u (f+z • u) := by
  refine ⟨resolvent b z hz f,resolvent_graph b z hz f,?_⟩
  intro u hu
  exact (resolvent_graph_iff b z hz u f).mp hu
end Manuscript15.PeriodicWeightedActualResolvent20261202
#print axioms Manuscript15.PeriodicWeightedActualResolvent20261202.resolvent_graph
#print axioms Manuscript15.PeriodicWeightedActualResolvent20261202.resolvent_recovers
#print axioms Manuscript15.PeriodicWeightedActualResolvent20261202.resolvent_graph_iff
#print axioms Manuscript15.PeriodicWeightedActualResolvent20261202.resolvent_unique
