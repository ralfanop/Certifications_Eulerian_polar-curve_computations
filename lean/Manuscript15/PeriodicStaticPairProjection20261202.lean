import Manuscript15.PeriodicStaticSingleProjection20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace BigOperators
namespace Manuscript15.PeriodicStaticPairProjection20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantEigenmodes20261202
open Manuscript15.PeriodicConstantEigenspaceSpan20261202
open Manuscript15.PeriodicConstantEigenCoordinates20261202
open Manuscript15.PeriodicStaticSingleProjection20261202
variable (T : ℝ) [Fact (0 < T)]
def pairProjection (k : ℤ) (u : CircleL2 T) : CircleL2 T :=
  fourierEquiv T u k • mode T k + fourierEquiv T u (-k) • mode T (-k)
theorem pair_projection_coords (k : ℤ) (hk : k ≠ 0) (u : CircleL2 T) :
    fourierEquiv T (pairProjection T k u) k = fourierEquiv T u k ∧
    fourierEquiv T (pairProjection T k u) (-k) = fourierEquiv T u (-k) :=
  ⟨pair_first T k hk _ _,pair_second T k hk _ _⟩
theorem pair_projection_idempotent (k : ℤ) (hk : k ≠ 0) (u : CircleL2 T) :
    pairProjection T k (pairProjection T k u) = pairProjection T k u := by
  have h := pair_projection_coords T k hk u
  change fourierEquiv T (pairProjection T k u) k • mode T k +
    fourierEquiv T (pairProjection T k u) (-k) • mode T (-k) = pairProjection T k u
  rw [h.1,h.2]
  rfl
theorem pair_projection_range (k : ℤ) (hk : k ≠ 0) (u : CircleL2 T) :
    (∃ a b : ℂ, u = a • mode T k + b • mode T (-k)) ↔ pairProjection T k u = u := by
  constructor
  · rintro ⟨a,b,rfl⟩
    unfold pairProjection
    rw [pair_first T k hk,pair_second T k hk]
  · intro h
    exact ⟨fourierEquiv T u k,fourierEquiv T u (-k),h.symm⟩
theorem pair_projection_residual (k : ℤ) (hk : k ≠ 0) (u : CircleL2 T) :
    fourierEquiv T (u-pairProjection T k u) k = 0 ∧
    fourierEquiv T (u-pairProjection T k u) (-k) = 0 := by
  have h := pair_projection_coords T k hk u
  rw [map_sub]
  constructor
  · change fourierEquiv T u k - fourierEquiv T (pairProjection T k u) k = 0
    rw [h.1,sub_self]
  · change fourierEquiv T u (-k) - fourierEquiv T (pairProjection T k u) (-k) = 0
    rw [h.2,sub_self]
end Manuscript15.PeriodicStaticPairProjection20261202
#print axioms Manuscript15.PeriodicStaticPairProjection20261202.pair_projection_coords
#print axioms Manuscript15.PeriodicStaticPairProjection20261202.pair_projection_idempotent
#print axioms Manuscript15.PeriodicStaticPairProjection20261202.pair_projection_range
#print axioms Manuscript15.PeriodicStaticPairProjection20261202.pair_projection_residual
