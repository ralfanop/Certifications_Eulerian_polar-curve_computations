import Manuscript15.PeriodicClassicalFourierCoefficients20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalL2Bridge20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicClassicalTestLifts20261202
open Manuscript15.PeriodicClassicalFourierIBP20261202
open Manuscript15.PeriodicClassicalFourierCoefficients20261202
variable (T : ℝ) [Fact (0 < T)]
def classicalL2 (f : C(AddCircle T, ℂ)) : CircleL2 T :=
  ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle T inferInstance) ℂ f

theorem classical_repr (f : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierEquiv T (classicalL2 T f) n = fourierCoeff f n := by
  change (@fourierBasis T inferInstance).repr (classicalL2 T f) n = _
  rw [fourierBasis_repr]
  exact fourierCoeff_toLp f n

theorem classical_physicalModes (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) :
    physicalModes T (classicalL2 T f) (classicalL2 T g) := by
  intro n
  rw [classical_repr,classical_repr,classical_coeff T f g h]
  unfold frequency
  ring

theorem classical_in_H1 (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) :
    spectralH1 T (classicalL2 T f) :=
  (physicalModes_exists T _).1 ⟨classicalL2 T g,classical_physicalModes T f g h⟩
end Manuscript15.PeriodicClassicalL2Bridge20261202
#print axioms Manuscript15.PeriodicClassicalL2Bridge20261202.classical_repr
#print axioms Manuscript15.PeriodicClassicalL2Bridge20261202.classical_physicalModes
#print axioms Manuscript15.PeriodicClassicalL2Bridge20261202.classical_in_H1
