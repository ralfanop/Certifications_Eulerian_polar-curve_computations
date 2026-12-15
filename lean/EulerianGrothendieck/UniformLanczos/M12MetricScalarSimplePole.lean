import UniformLanczos.M12AdmissibleSpectralWinding
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricScalarSimplePole

open UniformLanczos.M12NormalizedSimplePole UniformLanczos.M12AdmissibleSpectralWinding
/-- The scalar exponential Cauchy formula at every spectral
parameter, on any contour admissible in Theorem 5.16. -/
theorem metric_scalar_simple_pole (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a θ : ℝ) (c : ℂ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    scalarCauchy (fun z => Complex.exp (c*z)) (γ a) (b 0 a) θ 1 =
      Complex.exp (c*symbol (b 0 a) θ) := by
  obtain ⟨hs,hclose,havoid,hi,hw⟩ := admissible_spectral_winding b f γ N a θ hb hγ
  change poleIntegral (fun z => Complex.exp (c*z)) (γ a) (symbol (b 0 a) θ) 1 = _
  exact normalized_simple_pole _ _ _ (by fun_prop) hs hclose havoid hi hw

end UniformLanczos.M12MetricScalarSimplePole
#print axioms UniformLanczos.M12MetricScalarSimplePole.metric_scalar_simple_pole
