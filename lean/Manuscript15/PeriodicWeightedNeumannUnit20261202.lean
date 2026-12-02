import Manuscript15.PeriodicWeightedShiftInjectivity20261202
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedNeumannUnit20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
local instance (b : Background T) : NormedSpace ℂ (PivotSpace b) := (inferInstance : InnerProductSpace ℂ (PivotSpace b)).toNormedSpace
theorem contraction (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    ‖z • weightedInverse b‖ < 1 := by
  have h : ‖z • weightedInverse b‖ ≤ ‖z‖ * ‖weightedInverse b‖ :=
    ContinuousLinearMap.opNorm_smul_le z (weightedInverse b)
  have hb := mul_le_mul_of_nonneg_left (inverse_opNorm b) (norm_nonneg z)
  linarith
theorem shifted_unit (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    IsUnit (shifted b z) := by
  change IsUnit (1 - z • weightedInverse b)
  exact IsUnit.one_sub_of_norm_lt_one (R := PivotSpace b →L[ℂ] PivotSpace b) (contraction b z hz)
theorem neumann_summable (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Summable (fun n : ℕ => (z • weightedInverse b)^n) :=
  summable_geometric_of_norm_lt_one (R := PivotSpace b →L[ℂ] PivotSpace b) (contraction b z hz)
end Manuscript15.PeriodicWeightedNeumannUnit20261202
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.contraction
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.shifted_unit
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.neumann_summable
