import Manuscript15.PeriodicWeightedNeumannUnit20261202
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedShiftSurjectivity20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
open Manuscript15.PeriodicWeightedShiftInjectivity20261202
variable {T : ℝ} [Fact (0 < T)]
open Manuscript15.PeriodicWeightedNeumannUnit20261202
theorem shifted_surjective (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Function.Surjective (shifted b z) := by
  obtain ⟨v,hv⟩ := shifted_unit b z hz
  intro f
  refine ⟨(↑v⁻¹ : PivotSpace b →L[ℂ] PivotSpace b) f, ?_⟩
  have h := congrArg (fun L : PivotSpace b →L[ℂ] PivotSpace b => L f) v.mul_inv
  rw [← hv]
  exact h
theorem shifted_bijective (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Function.Bijective (shifted b z) :=
  ⟨shifted_injective b z hz, shifted_surjective b z hz⟩
theorem unique_shift_solution (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) : ∃! u : PivotSpace b, shifted b z u = f := by
  obtain ⟨u,hu⟩ := shifted_surjective b z hz f
  exact ⟨u,hu,fun v hv => shifted_injective b z hz (hv.trans hu.symm)⟩
end Manuscript15.PeriodicWeightedShiftSurjectivity20261202
#print axioms Manuscript15.PeriodicWeightedShiftSurjectivity20261202.shifted_surjective
#print axioms Manuscript15.PeriodicWeightedShiftSurjectivity20261202.shifted_bijective
#print axioms Manuscript15.PeriodicWeightedShiftSurjectivity20261202.unique_shift_solution
