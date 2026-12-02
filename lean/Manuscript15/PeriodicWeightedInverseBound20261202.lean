import Manuscript15.PeriodicWeightedOperatorGap20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedOperatorGap20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

theorem embedding_bound (b : Background T) (u : EnergySpace b) :
    ‖pivotEmbedding b u‖ ≤ Real.sqrt (7/8)*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/8)]
  linarith [operator_gap b u]

theorem embedding_opNorm (b : Background T) :
    ‖pivotEmbedding b‖ ≤ Real.sqrt (7/8) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (embedding_bound b)

theorem inverse_opNorm (b : Background T) :
    ‖weightedInverse b‖ ≤ (7/8:ℝ) := by
  change ‖(pivotEmbedding b).comp (pivotEmbedding b).adjoint‖ ≤ _
  calc
    _ ≤ ‖pivotEmbedding b‖*‖(pivotEmbedding b).adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖pivotEmbedding b‖*‖pivotEmbedding b‖ := by
      rw [LinearIsometryEquiv.norm_map]
    _ ≤ Real.sqrt (7/8)*Real.sqrt (7/8) :=
      mul_le_mul (embedding_opNorm b) (embedding_opNorm b) (norm_nonneg (pivotEmbedding b)) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by norm_num)

theorem inverse_stability (b : Background T) (f g : PivotSpace b) :
    ‖weightedInverse b f-weightedInverse b g‖ ≤ (7/8:ℝ)*‖f-g‖ := by
  rw [← map_sub]
  exact ((weightedInverse b).le_opNorm (f-g)).trans
    (mul_le_mul_of_nonneg_right (inverse_opNorm b) (norm_nonneg _))

end Manuscript15.PeriodicWeightedInverseBound20261202
#print axioms Manuscript15.PeriodicWeightedInverseBound20261202.embedding_bound
#print axioms Manuscript15.PeriodicWeightedInverseBound20261202.embedding_opNorm
#print axioms Manuscript15.PeriodicWeightedInverseBound20261202.inverse_opNorm
#print axioms Manuscript15.PeriodicWeightedInverseBound20261202.inverse_stability
