import Manuscript15.PeriodicResolventUniformBound20261202
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Banach
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory AddCircle Filter
open scoped Topology
namespace Manuscript15.PeriodicResolventLipschitz20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedShiftInverse20261202
open Manuscript15.PeriodicWeightedActualResolvent20261202
open Manuscript15.PeriodicWeightedResolventBound20261202
open Manuscript15.PeriodicResolventPointwise20261202
open Manuscript15.PeriodicResolventOperatorIdentity20261202
open Manuscript15.PeriodicResolventCompactness20261202
open Manuscript15.PeriodicResolventRange20261202
open Manuscript15.PeriodicResolventUniformBound20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
local instance (b : Background T) : NormedSpace ℂ (PivotSpace b) := (inferInstance : InnerProductSpace ℂ (PivotSpace b)).toNormedSpace
theorem resolvent_difference_norm (b : Background T) (z w : ℂ)
    (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) :
    ‖resolvent b z hz-resolvent b w hw‖ ≤
      ‖z-w‖*(‖resolvent b z hz‖*‖resolvent b w hw‖) := by
  rw [resolvent_identity b z w hz hw]
  calc
    _ ≤ ‖z-w‖ * ‖(resolvent b z hz).comp (resolvent b w hw)‖ :=
      ContinuousLinearMap.opNorm_smul_le (z-w) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg (z-w))

theorem resolvent_disk_lipschitz (b : Background T) (r : ℝ) (hr : r < 8/7)
    (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7)
    (hzr : ‖z‖ ≤ r) (hwr : ‖w‖ ≤ r) :
    ‖resolvent b z hz-resolvent b w hw‖ ≤ ‖z-w‖*diskBound r^2 := by
  apply (resolvent_difference_norm b z w hz hw).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [pow_two]
  exact mul_le_mul (resolvent_uniform b r hr z hz hzr)
    (resolvent_uniform b r hr w hw hwr)
    (ContinuousLinearMap.opNorm_nonneg (resolvent b w hw)) (diskBound_pos r hr).le
end Manuscript15.PeriodicResolventLipschitz20261202
#print axioms Manuscript15.PeriodicResolventLipschitz20261202.resolvent_difference_norm
#print axioms Manuscript15.PeriodicResolventLipschitz20261202.resolvent_disk_lipschitz
