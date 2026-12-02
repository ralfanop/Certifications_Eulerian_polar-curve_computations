import Manuscript15.PeriodicTrigDerivativeRepresentative20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace BigOperators
namespace Manuscript15.PeriodicTrigSecondDerivative20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicTrigPolynomialTests20261202
open Manuscript15.PeriodicTrigDerivativeRepresentative20261202
variable (T : ℝ) [Fact (0 < T)]
theorem trig_derivative_field (s : Finset ℤ) (a : ℤ → ℂ) :
    trigDerivative T s a = trigField T s (fun n => a n * frequency T n) := by
  unfold trigDerivative trigField
  apply Finset.sum_congr rfl
  intro n hn
  unfold modeDerivative frequency
  rw [smul_smul]
theorem trig_second_weak (s : Finset ℤ) (a : ℤ → ℂ) :
    physicalModes T (trigDerivative T s a)
      (trigDerivative T s (fun n => a n * frequency T n)) := by
  rw [trig_derivative_field]
  exact trig_weak T s _
theorem trig_second_unique (s : Finset ℤ) (a : ℤ → ℂ) (v : CircleL2 T)
    (hv : physicalModes T (trigDerivative T s a) v) :
    v = trigDerivative T s (fun n => a n * frequency T n) :=
  physicalModes_unique T _ _ _ hv (trig_second_weak T s a)
theorem trig_second_lift_hasDerivAt (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ s, (a n * frequency T n) * fourier n (t : AddCircle T))
      (∑ n ∈ s, (a n * frequency T n) * (frequency T n * fourier n (x : AddCircle T))) x :=
  trig_lift_hasDerivAt T s (fun n => a n * frequency T n) x
end Manuscript15.PeriodicTrigSecondDerivative20261202
#print axioms Manuscript15.PeriodicTrigSecondDerivative20261202.trig_derivative_field
#print axioms Manuscript15.PeriodicTrigSecondDerivative20261202.trig_second_weak
#print axioms Manuscript15.PeriodicTrigSecondDerivative20261202.trig_second_unique
#print axioms Manuscript15.PeriodicTrigSecondDerivative20261202.trig_second_lift_hasDerivAt
