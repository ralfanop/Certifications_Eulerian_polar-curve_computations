import Manuscript15.PeriodicReciprocalLinear20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicReciprocalEquiv20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
open Manuscript15.PeriodicWeightedReciprocal20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201
open Manuscript15.PeriodicReciprocalLinear20261202
variable {T : ℝ} [Fact (0 < T)]
theorem reciprocal_injective (b : Background T) : Function.Injective (reciprocalField b) := by
  intro u v h
  have h' := congrArg (Kfield b) h
  simpa only [reciprocal_right] using h'
theorem reciprocal_surjective (b : Background T) : Function.Surjective (reciprocalField b) :=
  fun u => ⟨Kfield b u, reciprocal_left b u⟩
def reciprocalEquiv (b : Background T) : CircleL2 T ≃ₗ[ℂ] CircleL2 T where
  toFun := reciprocalField b
  invFun := Kfield b
  left_inv := reciprocal_right b
  right_inv := reciprocal_left b
  map_add' := reciprocal_add b
  map_smul' := reciprocal_smul b
theorem reciprocal_equiv_apply (b : Background T) (u : CircleL2 T) :
    (reciprocalEquiv b).symm (reciprocalEquiv b u) = u :=
  (reciprocalEquiv b).symm_apply_apply u
end Manuscript15.PeriodicReciprocalEquiv20261202
#print axioms Manuscript15.PeriodicReciprocalEquiv20261202.reciprocal_injective
#print axioms Manuscript15.PeriodicReciprocalEquiv20261202.reciprocal_surjective
#print axioms Manuscript15.PeriodicReciprocalEquiv20261202.reciprocal_equiv_apply
