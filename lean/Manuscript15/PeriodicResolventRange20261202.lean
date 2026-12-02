import Manuscript15.PeriodicResolventCompactness20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicResolventRange20261202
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
variable {T : ℝ} [Fact (0 < T)]
theorem resolvent_range_inverse (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    (resolvent b z hz).range = (weightedInverse b).range := by
  ext u
  change (∃ f, resolvent b z hz f = u) ↔ (∃ g, weightedInverse b g = u)
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨shiftInverse b z hz f,hf⟩
  · rintro ⟨g,hg⟩
    refine ⟨shifted b z g,?_⟩
    change weightedInverse b (shiftInverse b z hz (shifted b z g)) = u
    rw [shift_inverse_left,hg]

theorem resolvent_range_graph (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) (u : PivotSpace b) :
    u ∈ (resolvent b z hz).range ↔ ∃ g, weightedGraph b u g := by
  rw [resolvent_range_inverse]
  change (∃ g, weightedInverse b g = u) ↔ ∃ g, u = weightedInverse b g
  constructor <;> rintro ⟨g,h⟩ <;> exact ⟨g,h.symm⟩

theorem resolvent_dense_range (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    (resolvent b z hz).range.topologicalClosure = ⊤ := by
  rw [resolvent_range_inverse]
  exact weighted_domain_dense b
end Manuscript15.PeriodicResolventRange20261202
#print axioms Manuscript15.PeriodicResolventRange20261202.resolvent_range_inverse
#print axioms Manuscript15.PeriodicResolventRange20261202.resolvent_range_graph
#print axioms Manuscript15.PeriodicResolventRange20261202.resolvent_dense_range
