import Manuscript15.PeriodicWeightedShiftInjectivity20261202
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedNeumannUnit20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
variable {T : ℝ} [Fact (0 < T)]
theorem contraction (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    ‖z • weightedInverse b‖ < 1 := by
  rw [norm_smul]
  have h := mul_le_mul_of_nonneg_left (inverse_opNorm b) (norm_nonneg z)
  linarith
theorem shifted_unit (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    IsUnit (shifted b z) := by
  change IsUnit (1 - z • weightedInverse b)
  exact IsUnit.one_sub_of_norm_lt_one (contraction b z hz)
theorem neumann_summable (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Summable (fun n : ℕ => (z • weightedInverse b)^n) :=
  summable_geometric_of_norm_lt_one (contraction b z hz)
end Manuscript15.PeriodicWeightedNeumannUnit20261202
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.contraction
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.shifted_unit
#print axioms Manuscript15.PeriodicWeightedNeumannUnit20261202.neumann_summable
