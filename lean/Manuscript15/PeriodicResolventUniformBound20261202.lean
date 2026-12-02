import Manuscript15.PeriodicResolventRange20261202
import Mathlib.Analysis.Calculus.Deriv.Basic
noncomputable section
open MeasureTheory AddCircle Filter
open scoped Topology
namespace Manuscript15.PeriodicResolventUniformBound20261202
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
variable {T : ℝ} [Fact (0 < T)]
def diskBound (r : ℝ) : ℝ := (7/8:ℝ)*(1-r*(7/8:ℝ))⁻¹

theorem diskBound_pos (r : ℝ) (hr : r < 8/7) : 0 < diskBound r := by
  unfold diskBound
  exact mul_pos (by norm_num) (inv_pos.mpr (by linarith))

theorem resolvent_uniform (b : Background T) (r : ℝ) (hr : r < 8/7) (z : ℂ)
    (hz : ‖z‖ < 8/7) (hzr : ‖z‖ ≤ r) : ‖resolvent b z hz‖ ≤ diskBound r := by
  apply (resolvent_opNorm b z hz).trans
  unfold diskBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply inv_anti₀ (show 0 < 1-r*(7/8:ℝ) by linarith)
  linarith
end Manuscript15.PeriodicResolventUniformBound20261202
#print axioms Manuscript15.PeriodicResolventUniformBound20261202.diskBound_pos
#print axioms Manuscript15.PeriodicResolventUniformBound20261202.resolvent_uniform
