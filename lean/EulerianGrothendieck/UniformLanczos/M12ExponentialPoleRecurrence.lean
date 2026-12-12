import UniformLanczos.M12ExponentialPoleDerivative
import UniformLanczos.M12ExponentialPoleIntegrability
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12ExponentialPoleRecurrence

open UniformLanczos.M12NormalizedSimplePole UniformLanczos.M12ExponentialPoleDerivative
open UniformLanczos.M12ExponentialPoleIntegrability
/-- Transport the derivative identity around the actual closed
trace. This supplies the higher-pole recurrence without a new
Cauchy formula hypothesis. -/
theorem exponential_pole_recurrence (c w : ℂ) (γ : ℝ → ℂ) (p : ℕ)
    (hγ : ContDiff ℝ 1 γ) (hclose : γ 0 = γ 1)
    (havoid : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ w) :
    c*poleIntegral (fun z => Complex.exp (c*z)) γ w (p+1) =
      ((p+1:ℕ):ℂ)*poleIntegral (fun z => Complex.exp (c*z)) γ w (p+2) := by
  let F : ℕ → ℝ → ℂ := fun k v => (Complex.exp (c*γ v)/(γ v-w)^k)*deriv γ v
  have hi (k : ℕ) : IntervalIntegrable (F k) volume 0 1 :=
    exponential_pole_integrable c w γ k hγ havoid
  have hd : ∀ v ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t => Complex.exp (c*γ t)/(γ t-w)^(p+1))
        (c*F (p+1) v-((p+1:ℕ):ℂ)*F (p+2) v) v := by
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hv
    have h := (exponential_pole_derivative c w (γ v) p (havoid v hv')).scomp v
      ((hγ.differentiable (by norm_num)) v).hasDerivAt
    convert h using 1 <;> simp only [Function.comp_def,smul_eq_mul,F] <;> ring
  have hint := ((hi (p+1)).const_mul c).sub ((hi (p+2)).const_mul (((p+1:ℕ):ℂ)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_sub ((hi (p+1)).const_mul c)
    ((hi (p+2)).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hclose,sub_self] at h
  change c*(contourNorm*(∫ v in (0:ℝ)..1, F (p+1) v)) =
    ((p+1:ℕ):ℂ)*(contourNorm*(∫ v in (0:ℝ)..1, F (p+2) v))
  linear_combination contourNorm*h

end UniformLanczos.M12ExponentialPoleRecurrence
#print axioms UniformLanczos.M12ExponentialPoleRecurrence.exponential_pole_recurrence
