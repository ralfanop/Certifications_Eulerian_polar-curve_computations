import Manuscript15.PeriodicWeightedActualResolvent20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedResolventBound20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedNeumannUnit20261202
open Manuscript15.PeriodicWeightedShiftSurjectivity20261202
open Manuscript15.PeriodicWeightedShiftInverse20261202
open Manuscript15.PeriodicWeightedActualResolvent20261202
variable {T : ℝ} [Fact (0 < T)]
theorem shift_inverse_norm (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) :
    ‖shiftInverse b z hz f‖ ≤ (1-‖z‖*(7/8:ℝ))⁻¹ * ‖f‖ := by
  have h := shifted_stability b z hz (shiftInverse b z hz f) 0
  rw [shift_inverse_right,map_zero,sub_zero,sub_zero] at h
  exact h

theorem resolvent_norm (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) :
    ‖resolvent b z hz f‖ ≤ ((7/8:ℝ)*(1-‖z‖*(7/8:ℝ))⁻¹)*‖f‖ := by
  change ‖weightedInverse b (shiftInverse b z hz f)‖ ≤ _
  calc
    _ ≤ ‖weightedInverse b‖ * ‖shiftInverse b z hz f‖ := (weightedInverse b).le_opNorm _
    _ ≤ (7/8:ℝ) * ‖shiftInverse b z hz f‖ :=
      mul_le_mul_of_nonneg_right (inverse_opNorm b) (norm_nonneg _)
    _ ≤ (7/8:ℝ) * ((1-‖z‖*(7/8:ℝ))⁻¹ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (shift_inverse_norm b z hz f) (by norm_num)
    _ = _ := by ring

theorem resolvent_opNorm (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    ‖resolvent b z hz‖ ≤ (7/8:ℝ)*(1-‖z‖*(7/8:ℝ))⁻¹ := by
  have hp : 0 < 1-‖z‖*(7/8:ℝ) := by linarith
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (inv_nonneg.mpr hp.le))
    (resolvent_norm b z hz)

theorem resolvent_stability (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f g : PivotSpace b) :
    ‖resolvent b z hz f-resolvent b z hz g‖ ≤
      ((7/8:ℝ)*(1-‖z‖*(7/8:ℝ))⁻¹)*‖f-g‖ := by
  rw [← map_sub]
  exact resolvent_norm b z hz (f-g)
end Manuscript15.PeriodicWeightedResolventBound20261202
#print axioms Manuscript15.PeriodicWeightedResolventBound20261202.shift_inverse_norm
#print axioms Manuscript15.PeriodicWeightedResolventBound20261202.resolvent_norm
#print axioms Manuscript15.PeriodicWeightedResolventBound20261202.resolvent_opNorm
#print axioms Manuscript15.PeriodicWeightedResolventBound20261202.resolvent_stability
