import Manuscript15.PeriodicAllWeakTests20261202
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicWeakModeTesting20261202
variable (T : ℝ) [Fact (0 < T)]

def frequency (n : ℤ) : ℂ := c T*(Complex.I*(n:ℂ))

theorem lift_exponential (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle T) = Complex.exp (frequency T n * (x:ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  unfold frequency c
  push_cast
  ring

theorem lift_hasDerivAt (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => fourier n (t : AddCircle T))
      (frequency T n * fourier n (x : AddCircle T)) x := by
  have h := (((hasDerivAt_id (x:ℂ)).const_mul (frequency T n)).cexp).comp_ofReal
  rw [show (fun t : ℝ => fourier n (t : AddCircle T)) =
      (fun t : ℝ => Complex.exp (frequency T n*(t:ℂ))) from funext (lift_exponential T n),
    lift_exponential T n]
  simpa [mul_comm] using h

theorem mode_ae (n : ℤ) :
    (mode T n : AddCircle T → ℂ) =ᵐ[@haarAddCircle T inferInstance] fourier n := by
  unfold mode
  rw [coe_fourierBasis]
  exact coeFn_fourierLp 2 n

theorem mode_derivative_ae (n : ℤ) :
    (modeDerivative T n : AddCircle T → ℂ) =ᵐ[@haarAddCircle T inferInstance]
      fun t => frequency T n*fourier n t := by
  unfold modeDerivative
  filter_upwards [Lp.coeFn_smul (c T*(Complex.I*(n:ℂ))) (mode T n),mode_ae T n] with t h hm
  change ((c T*(Complex.I*(n:ℂ))) • mode T n) t =
    (c T*(Complex.I*(n:ℂ)))*mode T n t at h
  rw [h,hm]
  rfl

end Manuscript15.PeriodicClassicalFourierModes20261202
#print axioms Manuscript15.PeriodicClassicalFourierModes20261202.lift_exponential
#print axioms Manuscript15.PeriodicClassicalFourierModes20261202.lift_hasDerivAt
#print axioms Manuscript15.PeriodicClassicalFourierModes20261202.mode_ae
#print axioms Manuscript15.PeriodicClassicalFourierModes20261202.mode_derivative_ae
