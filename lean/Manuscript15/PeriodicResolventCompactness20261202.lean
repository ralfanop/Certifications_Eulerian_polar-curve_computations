import Manuscript15.PeriodicResolventOperatorIdentity20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicResolventCompactness20261202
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
variable {T : ℝ} [Fact (0 < T)]
theorem resolvent_compact (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    IsCompactOperator (resolvent b z hz) := by
  change IsCompactOperator (weightedInverse b ∘ shiftInverse b z hz)
  exact (weighted_inverse_compact b).comp_clm (shiftInverse b z hz)

theorem resolvent_injective (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Function.Injective (resolvent b z hz) := by
  intro f g h
  change weightedInverse b (shiftInverse b z hz f) = weightedInverse b (shiftInverse b z hz g) at h
  have h' := weighted_inverse_injective b h
  have hh := congrArg (shifted b z) h'
  simpa only [shift_inverse_right] using hh
end Manuscript15.PeriodicResolventCompactness20261202
#print axioms Manuscript15.PeriodicResolventCompactness20261202.resolvent_compact
#print axioms Manuscript15.PeriodicResolventCompactness20261202.resolvent_injective
