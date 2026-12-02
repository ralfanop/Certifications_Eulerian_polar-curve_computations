import Manuscript15.PeriodicClassicalFourierIBP20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalFourierCoefficients20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicClassicalTestLifts20261202
open Manuscript15.PeriodicClassicalFourierIBP20261202
variable (T : ℝ) [Fact (0 < T)]
theorem classical_coeff (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) (n : ℤ) :
    fourierCoeff g n = frequency T n * fourierCoeff f n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add,smul_eq_mul]
  change (1/T:ℝ) • (∫ x in (0:ℝ)..T, fourier (-n) (x : AddCircle T)*lift T g x) =
    frequency T n * ((1/T:ℝ) • (∫ x in (0:ℝ)..T, fourier (-n) (x : AddCircle T)*lift T f x))
  rw [classical_fourier_ibp T f g h n]
  simp only [Complex.real_smul]
  ring

theorem classical_zero_coeff (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) :
    fourierCoeff g 0 = 0 := by
  rw [classical_coeff T f g h]
  simp [frequency]
end Manuscript15.PeriodicClassicalFourierCoefficients20261202
#print axioms Manuscript15.PeriodicClassicalFourierCoefficients20261202.classical_coeff
#print axioms Manuscript15.PeriodicClassicalFourierCoefficients20261202.classical_zero_coeff
