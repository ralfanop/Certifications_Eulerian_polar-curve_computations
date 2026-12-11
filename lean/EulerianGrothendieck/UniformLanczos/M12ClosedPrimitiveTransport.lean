import Mathlib.Analysis.Complex.HasPrimitives
import UniformLanczos.ActualFourierCauchy20261205

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12ClosedPrimitiveTransport

/-- Apply the existing fundamental theorem of calculus to the
literal parametrization of a closed contour. -/
theorem closed_primitive_transport (g γ : ℂ → ℂ) (path : ℝ → ℂ)
    (U : Set ℂ) (hγ : ContDiff ℝ 1 path)
    (hclose : path 0 = path 1) (hmem : MapsTo path (Icc (0:ℝ) 1) U)
    (hg : ContinuousOn g U) (hp : ∀ z ∈ U, HasDerivAt γ (g z) z) :
    (∫ v in (0:ℝ)..1, g (path v)*deriv path v) = 0 := by
  have hdiff : Differentiable ℝ path := hγ.differentiable (by norm_num)
  have hder : ∀ v ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t => γ (path t)) (g (path v)*deriv path v) v := by
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hv
    have h := (hp _ (hmem hv')).scomp v (hdiff v).hasDerivAt
    simpa only [Function.comp_def,smul_eq_mul,mul_comm] using h
  have hi : IntervalIntegrable (fun v => g (path v)*deriv path v) volume 0 1 :=
    ((hg.comp hγ.continuous.continuousOn hmem).mul
      hγ.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi, hclose, sub_self]

end UniformLanczos.M12ClosedPrimitiveTransport
#print axioms UniformLanczos.M12ClosedPrimitiveTransport.closed_primitive_transport
