import UniformLanczos.M12NormalizedSimplePole
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12ExponentialPoleDerivative

/-- Differentiate the exponential divided by a nonzero pole
using the existing quotient rule; this is the actual integrand
of the higher-order scalar metric coefficients. -/
theorem exponential_pole_derivative (c w z : ℂ) (p : ℕ) (hz : z ≠ w) :
    HasDerivAt (fun x : ℂ => Complex.exp (c*x)/(x-w)^(p+1))
      (c*(Complex.exp (c*z)/(z-w)^(p+1)) -
        ((p+1:ℕ):ℂ)*(Complex.exp (c*z)/(z-w)^(p+2))) z := by
  have hn : z-w ≠ 0 := sub_ne_zero.mpr hz
  have he : HasDerivAt (fun x : ℂ => Complex.exp (c*x)) (c*Complex.exp (c*z)) z := by
    convert (Complex.hasDerivAt_exp (c*z)).comp z ((hasDerivAt_id z).const_mul c) using 1 <;>
      simp [Function.comp_def] <;> ring
  have hp : HasDerivAt (fun x : ℂ => (x-w)^(p+1))
      (((p+1:ℕ):ℂ)*(z-w)^p) z := by
    simpa only [id_eq,Nat.add_sub_cancel,mul_one] using
      ((hasDerivAt_id z).sub_const w).fun_pow (p+1)
  have hd := he.fun_div hp (pow_ne_zero (p+1) hn)
  convert hd using 1
  let d : ℂ := z-w
  have hd0 : d ≠ 0 := hn
  change c*(Complex.exp (c*z)/d^(p+1)) -
      ((p+1:ℕ):ℂ)*(Complex.exp (c*z)/d^(p+2)) =
    (c*Complex.exp (c*z)*d^(p+1) -
      Complex.exp (c*z)*(((p+1:ℕ):ℂ)*d^p))/(d^(p+1))^2
  have hpow : d^p ≠ 0 := pow_ne_zero _ hd0
  rw [show p+2=p+1+1 by omega]
  simp only [pow_succ]
  field_simp [hd0,hpow] <;> ring

end UniformLanczos.M12ExponentialPoleDerivative
#print axioms UniformLanczos.M12ExponentialPoleDerivative.exponential_pole_derivative
