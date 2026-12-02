import Manuscript15.PeriodicResolventLipschitz20261202
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Banach
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory AddCircle Filter
open scoped Topology
namespace Manuscript15.PeriodicResolventQuadratic20261202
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
open Manuscript15.PeriodicResolventLipschitz20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
local instance (b : Background T) : NormedSpace ℂ (PivotSpace b) := (inferInstance : InnerProductSpace ℂ (PivotSpace b)).toNormedSpace
theorem resolvent_remainder_identity (b : Background T) (z w : ℂ)
    (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7) :
    resolvent b w hw-resolvent b z hz-
      (w-z) • (resolvent b z hz).comp (resolvent b z hz) =
    (w-z) • (resolvent b w hw-resolvent b z hz).comp (resolvent b z hz) := by
  have h := resolvent_identity b w z hw hz
  calc
    _ = (w-z) • (resolvent b w hw).comp (resolvent b z hz) -
        (w-z) • (resolvent b z hz).comp (resolvent b z hz) :=
      congrArg (fun L : PivotSpace b →L[ℂ] PivotSpace b =>
        L-(w-z) • (resolvent b z hz).comp (resolvent b z hz)) h
    _ = _ := by
      ext f
      change (w-z) • resolvent b w hw (resolvent b z hz f) -
        (w-z) • resolvent b z hz (resolvent b z hz f) =
        (w-z) • (resolvent b w hw (resolvent b z hz f) -
          resolvent b z hz (resolvent b z hz f))
      rw [smul_sub]

theorem resolvent_remainder_bound (b : Background T) (r : ℝ) (hr : r < 8/7)
    (z w : ℂ) (hz : ‖z‖ < 8/7) (hw : ‖w‖ < 8/7)
    (hzr : ‖z‖ ≤ r) (hwr : ‖w‖ ≤ r) :
    ‖resolvent b w hw-resolvent b z hz-
      (w-z) • (resolvent b z hz).comp (resolvent b z hz)‖ ≤
        ‖w-z‖^2*diskBound r^3 := by
  rw [resolvent_remainder_identity b z w hz hw]
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (resolvent b w hw-resolvent b z hz) (resolvent b z hz)
  have h2 := mul_le_mul (resolvent_disk_lipschitz b r hr w z hw hz hwr hzr)
    (resolvent_uniform b r hr z hz hzr)
    (ContinuousLinearMap.opNorm_nonneg (resolvent b z hz))
    (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ‖w-z‖ * ‖(resolvent b w hw-resolvent b z hz).comp (resolvent b z hz)‖ :=
      ContinuousLinearMap.opNorm_smul_le (w-z) _
    _ ≤ ‖w-z‖*(‖resolvent b w hw-resolvent b z hz‖*‖resolvent b z hz‖) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖w-z‖*((‖w-z‖*diskBound r^2)*diskBound r) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring
end Manuscript15.PeriodicResolventQuadratic20261202
#print axioms Manuscript15.PeriodicResolventQuadratic20261202.resolvent_remainder_identity
#print axioms Manuscript15.PeriodicResolventQuadratic20261202.resolvent_remainder_bound
