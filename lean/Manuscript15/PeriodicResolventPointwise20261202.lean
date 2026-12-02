import Manuscript15.PeriodicWeightedResolventBound20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicResolventPointwise20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedShiftInverse20261202
open Manuscript15.PeriodicWeightedActualResolvent20261202
open Manuscript15.PeriodicWeightedResolventBound20261202
variable {T : ℝ} [Fact (0 < T)]
theorem resolvent_transport (b : Background T) (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) (f : PivotSpace b) :
    resolvent b z hz (f + (w-z) • resolvent b w hw f) = resolvent b w hw f := by
  have h := resolvent_recovers b z hz (resolvent b w hw f)
    (f+w • resolvent b w hw f) (resolvent_graph b w hw f)
  simpa only [sub_smul,add_sub_assoc] using h

theorem resolvent_difference (b : Background T) (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) (f : PivotSpace b) :
    resolvent b z hz f-resolvent b w hw f =
      (z-w) • resolvent b z hz (resolvent b w hw f) := by
  have h := resolvent_transport b z w hz hw f
  rw [map_add,map_smul,sub_smul] at h
  calc
    resolvent b z hz f-resolvent b w hw f =
        resolvent b z hz f-(resolvent b z hz f+
          (w • resolvent b z hz (resolvent b w hw f)-
            z • resolvent b z hz (resolvent b w hw f))) :=
      congrArg (fun u => resolvent b z hz f-u) h.symm
    _ = _ := by rw [sub_smul]; abel
end Manuscript15.PeriodicResolventPointwise20261202
#print axioms Manuscript15.PeriodicResolventPointwise20261202.resolvent_transport
#print axioms Manuscript15.PeriodicResolventPointwise20261202.resolvent_difference
