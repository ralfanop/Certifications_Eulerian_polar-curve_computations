import UniformLanczos.M12MetricAllPoleScalar
import UniformLanczos.M12MetricFourierIntegrable
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricAllPoleFourier

open UniformLanczos.M12MetricAllPoleScalar UniformLanczos.M12MetricFourierIntegrable
/-- Combine the already certified Fubini theorem with the
scalar all-pole evaluation for the actual metric exponential. -/
theorem metric_all_pole_fourier (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N p : ℕ) (a t : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (w : ℝ → ℂ)
    (hw : ContinuousOn w (Icc (-Real.pi) Real.pi)) :
    contourApply (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a)
      (multiplierEntry (b 0 a) (p+1) w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        w θ*(((2*t:ℝ):ℂ)^p*Complex.exp (((2*t:ℝ):ℂ)*symbol (b 0 a) θ)/(p.factorial:ℂ)) := by
  apply literal_cauchy_evaluation
  · exact metric_fourier_integrable b f γ N (p+1) a t hb hγ w hw
  · intro θ hθ
    exact metric_scalar_all_poles b f γ N p a θ ((2*t:ℝ):ℂ) hb hγ

end UniformLanczos.M12MetricAllPoleFourier
#print axioms UniformLanczos.M12MetricAllPoleFourier.metric_all_pole_fourier
