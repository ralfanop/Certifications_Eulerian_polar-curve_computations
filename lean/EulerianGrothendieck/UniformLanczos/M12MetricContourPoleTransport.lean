import UniformLanczos.M12MetricAllPoleFourier
import UniformLanczos.M12MetricFrozenDiagonal
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricContourPoleTransport

open UniformLanczos.M12MetricAllPoleFourier UniformLanczos.M12MetricFrozenDiagonal
/-- The leading metric contour now has its angular representation
without a scalar Cauchy premise. -/
theorem metric_leading_angular_unconditional (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a t : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    contourCoefficient b γ a t 0 =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((2*t:ℝ):ℂ)*symbol (b 0 a) θ) := by
  rw [metric_leading_multiplier]
  simpa using metric_all_pole_fourier b f γ N 0 a t hb hγ (fun _ => 1) continuousOn_const

/-- Independence of the literal multiplier contour functional from
two arbitrary admissible contours, for each positive pole order. -/
theorem metric_multiplier_contour_independent (b : Profiles)
    (f g : ℕ → ℂ → ℂ) (γ η : ℝ → ℝ → ℂ) (N p : ℕ) (a t : ℝ)
    (hb : 0 ≤ b 0 a) (hγ : AdmissibleAt f γ b N a)
    (hη : AdmissibleAt g η b N a) (w : ℝ → ℂ)
    (hw : ContinuousOn w (Icc (-Real.pi) Real.pi)) :
    contourApply (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a)
      (multiplierEntry (b 0 a) (p+1) w) =
    contourApply (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (η a)
      (multiplierEntry (b 0 a) (p+1) w) := by
  rw [metric_all_pole_fourier b f γ N p a t hb hγ w hw,
    metric_all_pole_fourier b g η N p a t hb hη w hw]

end UniformLanczos.M12MetricContourPoleTransport
#print axioms UniformLanczos.M12MetricContourPoleTransport.metric_leading_angular_unconditional
#print axioms UniformLanczos.M12MetricContourPoleTransport.metric_multiplier_contour_independent
