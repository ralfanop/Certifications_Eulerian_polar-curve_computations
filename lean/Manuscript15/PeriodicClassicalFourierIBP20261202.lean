import Manuscript15.PeriodicClassicalTestLifts20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalFourierIBP20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicClassicalTestLifts20261202
variable (T : ℝ) [Fact (0 < T)]
theorem frequency_neg (n : ℤ) : frequency T (-n) = -frequency T n := by
  unfold frequency
  push_cast
  ring

theorem classical_fourier_ibp (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) (n : ℤ) :
    (∫ x in (0:ℝ)..T, fourier (-n) (x : AddCircle T) * lift T g x) =
    frequency T n * (∫ x in (0:ℝ)..T, fourier (-n) (x : AddCircle T) * lift T f x) := by
  let m : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle T)
  have hm : Continuous m := by
    exact continuous_iff_continuousAt.mpr (fun x => (lift_hasDerivAt T (-n) x).continuousAt)
  have hp : m T = m 0 := by
    change fourier (-n) (T : AddCircle T) = fourier (-n) ((0:ℝ) : AddCircle T)
    have hh := coe_add_period T (0:ℝ)
    simpa only [zero_add] using congrArg (fun y : AddCircle T => fourier (-n) y) hh
  have hf := lift_periodic T f 0
  rw [zero_add] at hf
  have hmd : Continuous (fun x => frequency T (-n) * m x) := continuous_const.mul hm
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := m) (v := lift T f)
    (u' := fun x => frequency T (-n)*m x) (v' := lift T g)
    (fun x _ => lift_hasDerivAt T (-n) x) (fun x _ => h x)
    (hmd.intervalIntegrable 0 T) (lift_intervalIntegrable T g 0 T)
  change (∫ x in (0:ℝ)..T, m x * lift T g x) =
    frequency T n * (∫ x in (0:ℝ)..T, m x * lift T f x)
  rw [hi,hp,hf,sub_self,zero_sub,frequency_neg]
  simp_rw [neg_mul, mul_assoc]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,neg_neg]
end Manuscript15.PeriodicClassicalFourierIBP20261202
#print axioms Manuscript15.PeriodicClassicalFourierIBP20261202.frequency_neg
#print axioms Manuscript15.PeriodicClassicalFourierIBP20261202.classical_fourier_ibp
