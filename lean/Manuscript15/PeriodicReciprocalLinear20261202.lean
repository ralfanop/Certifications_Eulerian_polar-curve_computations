import Manuscript15.PeriodicWeightedReciprocal20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicReciprocalLinear20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
open Manuscript15.PeriodicWeightedReciprocal20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201
variable {T : ℝ} [Fact (0 < T)]
theorem reciprocal_add (b : Background T) (u v : CircleL2 T) :
    reciprocalField b (u+v) = reciprocalField b u + reciprocalField b v := by
  apply Kfield_injective b
  rw [reciprocal_right, Kfield_add, reciprocal_right, reciprocal_right]
theorem reciprocal_smul (b : Background T) (c : ℂ) (u : CircleL2 T) :
    reciprocalField b (c • u) = c • reciprocalField b u := by
  apply Kfield_injective b
  rw [reciprocal_right]
  have h : Kfield b (c • reciprocalField b u) = c • Kfield b (reciprocalField b u) :=
    multiply_smul (k b) (reciprocalField b u) c _ b.hK (k_bound b)
  rw [h, reciprocal_right]
theorem reciprocal_zero (b : Background T) : reciprocalField b 0 = 0 := by
  have h := reciprocal_smul b 0 (0 : CircleL2 T)
  simpa using h
end Manuscript15.PeriodicReciprocalLinear20261202
#print axioms Manuscript15.PeriodicReciprocalLinear20261202.reciprocal_add
#print axioms Manuscript15.PeriodicReciprocalLinear20261202.reciprocal_smul
#print axioms Manuscript15.PeriodicReciprocalLinear20261202.reciprocal_zero
