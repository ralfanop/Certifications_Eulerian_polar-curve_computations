import Manuscript15.PeriodicConstantEigenCoordinates20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace BigOperators
namespace Manuscript15.PeriodicStaticSingleProjection20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantEigenmodes20261202
open Manuscript15.PeriodicConstantEigenspaceSpan20261202
open Manuscript15.PeriodicConstantEigenCoordinates20261202
variable (T : ℝ) [Fact (0 < T)]
def singleProjection (k : ℤ) (u : CircleL2 T) : CircleL2 T :=
  fourierEquiv T u k • mode T k
theorem single_projection_coeff (k : ℤ) (u : CircleL2 T) :
    fourierEquiv T (singleProjection T k u) k = fourierEquiv T u k :=
  single_coordinate T k _
theorem single_projection_idempotent (k : ℤ) (u : CircleL2 T) :
    singleProjection T k (singleProjection T k u) = singleProjection T k u := by
  unfold singleProjection at *
  rw [single_coordinate]
theorem single_projection_range (k : ℤ) (u : CircleL2 T) :
    (∃ a : ℂ, u = a • mode T k) ↔ singleProjection T k u = u := by
  constructor
  · rintro ⟨a,rfl⟩
    unfold singleProjection
    rw [single_coordinate]
  · intro h
    exact ⟨fourierEquiv T u k,h.symm⟩
end Manuscript15.PeriodicStaticSingleProjection20261202
#print axioms Manuscript15.PeriodicStaticSingleProjection20261202.single_projection_coeff
#print axioms Manuscript15.PeriodicStaticSingleProjection20261202.single_projection_idempotent
#print axioms Manuscript15.PeriodicStaticSingleProjection20261202.single_projection_range
