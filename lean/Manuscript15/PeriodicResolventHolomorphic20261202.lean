import Manuscript15.PeriodicResolventQuadratic20261202
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Banach
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory AddCircle Filter
open scoped Topology
namespace Manuscript15.PeriodicResolventHolomorphic20261202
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
open Manuscript15.PeriodicResolventQuadratic20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
local instance (b : Background T) : NormedSpace ℂ (PivotSpace b) := (inferInstance : InnerProductSpace ℂ (PivotSpace b)).toNormedSpace
def resolventOnDisk (b : Background T) (z : ℂ) : PivotSpace b →L[ℂ] PivotSpace b :=
  if h : ‖z‖ < 8/7 then resolvent b z h else 0

theorem resolventOnDisk_eq (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    resolventOnDisk b z = resolvent b z hz := by simp [resolventOnDisk,hz]

theorem resolvent_hasDerivAt (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    HasDerivAt (resolventOnDisk b) ((resolvent b z hz).comp (resolvent b z hz)) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let r : ℝ := (‖z‖+8/7)/2
  have hr : r < 8/7 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  let C : ℝ := diskBound r^3
  have hC : 0 < C := pow_pos (diskBound_pos r hr) _
  let δ : ℝ := min (r-‖z‖) (ε/(C+1))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hzr) (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  have hd : ‖w-z‖ < δ := by simpa [Metric.mem_ball,dist_eq_norm] using hw
  have hd₁ : ‖w-z‖ < r-‖z‖ := hd.trans_le (min_le_left _ _)
  have hd₂ : ‖w-z‖ < ε/(C+1) := hd.trans_le (min_le_right _ _)
  have hwr : ‖w‖ < r := by
    have hh : ‖w‖ ≤ ‖w-z‖+‖z‖ := by
      calc
        ‖w‖ = ‖w-z+z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hw' := hwr.trans hr
  rw [resolventOnDisk_eq b w hw',resolventOnDisk_eq b z hz]
  apply (resolvent_remainder_bound b r hr z w hz hw' hzr.le hwr.le).trans
  have hsmall : ‖w-z‖*C ≤ ε := by
    have hh := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp hd₂
    nlinarith [norm_nonneg (w-z)]
  change ‖w-z‖^2*C ≤ ε*‖w-z‖
  calc
    _ = (‖w-z‖*C)*‖w-z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

theorem resolvent_holomorphic (b : Background T) :
    DifferentiableOn ℂ (resolventOnDisk b) {z : ℂ | ‖z‖ < 8/7} := by
  intro z hz
  exact (resolvent_hasDerivAt b z hz).differentiableAt.differentiableWithinAt
end Manuscript15.PeriodicResolventHolomorphic20261202
#print axioms Manuscript15.PeriodicResolventHolomorphic20261202.resolventOnDisk_eq
#print axioms Manuscript15.PeriodicResolventHolomorphic20261202.resolvent_hasDerivAt
#print axioms Manuscript15.PeriodicResolventHolomorphic20261202.resolvent_holomorphic
