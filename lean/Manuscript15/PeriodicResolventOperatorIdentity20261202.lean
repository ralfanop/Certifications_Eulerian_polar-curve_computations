import Manuscript15.PeriodicResolventPointwise20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicResolventOperatorIdentity20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedShiftInverse20261202
open Manuscript15.PeriodicWeightedActualResolvent20261202
open Manuscript15.PeriodicWeightedResolventBound20261202
open Manuscript15.PeriodicResolventPointwise20261202
variable {T : ℝ} [Fact (0 < T)]
theorem resolvent_identity (b : Background T) (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) :
    resolvent b z hz-resolvent b w hw =
      (z-w) • (resolvent b z hz).comp (resolvent b w hw) := by
  ext f
  exact resolvent_difference b z w hz hw f

theorem resolvent_commute (b : Background T) (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) :
    (resolvent b z hz).comp (resolvent b w hw) =
    (resolvent b w hw).comp (resolvent b z hz) := by
  by_cases h : z=w
  · subst w
    rfl
  · ext f
    have h1 := resolvent_difference b z w hz hw f
    have h2 := resolvent_difference b w z hw hz f
    change resolvent b z hz (resolvent b w hw f) = resolvent b w hw (resolvent b z hz f)
    apply (smul_left_cancel₀ (sub_ne_zero.mpr h : z-w ≠ 0))
    rw [← h1,show z-w = -(w-z) by ring,neg_smul,← h2]
    abel
end Manuscript15.PeriodicResolventOperatorIdentity20261202
#print axioms Manuscript15.PeriodicResolventOperatorIdentity20261202.resolvent_identity
#print axioms Manuscript15.PeriodicResolventOperatorIdentity20261202.resolvent_commute
