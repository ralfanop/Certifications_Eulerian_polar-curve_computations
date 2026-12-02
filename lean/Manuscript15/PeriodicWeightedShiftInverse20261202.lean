import Manuscript15.PeriodicWeightedShiftSurjectivity20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedShiftInverse20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedNeumannUnit20261202
open Manuscript15.PeriodicWeightedShiftSurjectivity20261202
variable {T : ℝ} [Fact (0 < T)]
def shiftInverse (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    PivotSpace b →L[ℂ] PivotSpace b :=
  ↑((Classical.choose (shifted_unit b z hz))⁻¹)

theorem shift_inverse_right (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) : shifted b z (shiftInverse b z hz f) = f := by
  let v := Classical.choose (shifted_unit b z hz)
  have hv : (↑v : PivotSpace b →L[ℂ] PivotSpace b) = shifted b z :=
    Classical.choose_spec (shifted_unit b z hz)
  change shifted b z ((↑v⁻¹ : PivotSpace b →L[ℂ] PivotSpace b) f) = f
  rw [← hv]
  have h : (↑v : PivotSpace b →L[ℂ] PivotSpace b) * ↑v⁻¹ = 1 := by simp
  exact congrArg (fun L : PivotSpace b →L[ℂ] PivotSpace b => L f) h

theorem shift_inverse_left (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u : PivotSpace b) : shiftInverse b z hz (shifted b z u) = u := by
  apply shifted_injective b z hz
  exact shift_inverse_right b z hz (shifted b z u)

theorem shift_inverse_unique (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u f : PivotSpace b) (h : shifted b z u = f) : u = shiftInverse b z hz f := by
  apply shifted_injective b z hz
  rw [h,shift_inverse_right]
end Manuscript15.PeriodicWeightedShiftInverse20261202
#print axioms Manuscript15.PeriodicWeightedShiftInverse20261202.shift_inverse_right
#print axioms Manuscript15.PeriodicWeightedShiftInverse20261202.shift_inverse_left
#print axioms Manuscript15.PeriodicWeightedShiftInverse20261202.shift_inverse_unique
