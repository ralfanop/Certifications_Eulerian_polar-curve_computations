import UniformLanczos.M12MetricContourPoleTransport
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricContourPoleTransport
namespace UniformLanczos.M12MetricLeadingPathTransport

theorem metric_leading_path_transport (b c : Profiles)
    (f g : ℕ → ℂ → ℂ) (γ η : ℝ → ℝ → ℂ) (N K : ℕ)
    (a t : ℝ) (hb : 0 ≤ b 0 a) (h0 : b 0 a = c 0 a)
    (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η c K a) :
    contourCoefficient b γ a t 0 = contourCoefficient c η a t 0 := by
  rw [metric_leading_angular_unconditional b f γ N a t hb hγ,
    metric_leading_angular_unconditional c g η K a t (h0 ▸ hb) hη,h0]

end UniformLanczos.M12MetricLeadingPathTransport
#print axioms UniformLanczos.M12MetricLeadingPathTransport.metric_leading_path_transport
