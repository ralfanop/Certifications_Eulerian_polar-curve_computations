import Manuscript15.PeriodicClassicalL2Bridge20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalWeakTests20261202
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
open Manuscript15.PeriodicClassicalL2Bridge20261202
variable (T : ℝ) [Fact (0 < T)]
theorem classical_test_green (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) :
    ∃ p : ↥PeriodicFourierMultiplier20261201.Seq,
      inclusion T p = classicalL2 T f ∧ physicalDerivative T p = classicalL2 T g :=
  (physicalModes_graph T _ _).1 (classical_physicalModes T f g h)

theorem classical_weak_implies_test (u v : CircleL2 T) (h : physicalModes T u v)
    (f g : C(AddCircle T, ℂ)) (hfg : classicalPair T f g) :
    ⟪classicalL2 T f,v⟫_ℂ = -⟪classicalL2 T g,u⟫_ℂ := by
  obtain ⟨p,hp,hq⟩ := classical_test_green T f g hfg
  rw [← hp,← hq]
  exact ((allTests_iff T u v).2 h) p

def classicalModeDerivative (n : ℤ) : C(AddCircle T, ℂ) :=
  frequency T n • fourier n

theorem classical_mode_pair (n : ℤ) :
    classicalPair T (fourier n) (classicalModeDerivative T n) := by
  intro x
  exact lift_hasDerivAt T n x
end Manuscript15.PeriodicClassicalWeakTests20261202
#print axioms Manuscript15.PeriodicClassicalWeakTests20261202.classical_test_green
#print axioms Manuscript15.PeriodicClassicalWeakTests20261202.classical_weak_implies_test
#print axioms Manuscript15.PeriodicClassicalWeakTests20261202.classical_mode_pair
