import Manuscript15.PeriodicClassicalWeakTests20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalWeakEquivalence20261202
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
open Manuscript15.PeriodicClassicalWeakTests20261202
variable (T : ℝ) [Fact (0 < T)]
theorem classical_mode_L2 (n : ℤ) : classicalL2 T (fourier n) = mode T n := by
  apply (fourierEquiv T).injective
  ext j
  rw [classical_repr]
  change fourierCoeff (fourier n) j = (@fourierBasis T inferInstance).repr (mode T n) j
  rw [fourierBasis_repr]
  exact congrFun (fourierCoeff_congr_ae (mode_ae T n)).symm j

theorem classical_mode_derivative_L2 (n : ℤ) :
    classicalL2 T (classicalModeDerivative T n) = modeDerivative T n := by
  unfold classicalModeDerivative classicalL2
  rw [map_smul]
  change frequency T n • classicalL2 T (fourier n) = modeDerivative T n
  rw [classical_mode_L2]
  rfl

def classicalTests (u v : CircleL2 T) : Prop :=
  ∀ f g : C(AddCircle T, ℂ), classicalPair T f g →
    ⟪classicalL2 T f,v⟫_ℂ = -⟪classicalL2 T g,u⟫_ℂ

theorem classicalTests_iff (u v : CircleL2 T) : classicalTests T u v ↔ physicalModes T u v := by
  constructor
  · intro h
    apply (modeTest_iff T u v).1
    intro n
    have hh := h (fourier n) (classicalModeDerivative T n) (classical_mode_pair T n)
    rw [classical_mode_L2,classical_mode_derivative_L2] at hh
    exact hh
  · intro h f g hfg
    exact classical_weak_implies_test T u v h f g hfg

theorem classicalTests_domain (u : CircleL2 T) :
    (∃ v : CircleL2 T, classicalTests T u v) ↔ spectralH1 T u := by
  simp_rw [classicalTests_iff]
  exact physicalModes_exists T u

theorem classicalTests_unique (u v w : CircleL2 T)
    (hv : classicalTests T u v) (hw : classicalTests T u w) : v=w :=
  physicalModes_unique T u v w ((classicalTests_iff T u v).1 hv) ((classicalTests_iff T u w).1 hw)
end Manuscript15.PeriodicClassicalWeakEquivalence20261202
#print axioms Manuscript15.PeriodicClassicalWeakEquivalence20261202.classical_mode_L2
#print axioms Manuscript15.PeriodicClassicalWeakEquivalence20261202.classical_mode_derivative_L2
#print axioms Manuscript15.PeriodicClassicalWeakEquivalence20261202.classicalTests_iff
#print axioms Manuscript15.PeriodicClassicalWeakEquivalence20261202.classicalTests_domain
#print axioms Manuscript15.PeriodicClassicalWeakEquivalence20261202.classicalTests_unique
