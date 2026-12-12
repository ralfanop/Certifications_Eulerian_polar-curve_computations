import UniformLanczos.M12MetricPowerTranslation
import UniformLanczos.M12MetricFiniteWindow

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricRealExponentialTerm

open M12BilateralJacobi UniformLanczos.M12MetricRealPowerRecursion UniformLanczos.M12MetricPowerTranslation UniformLanczos.M12MetricFiniteWindow
/-- Exact real finite-length contribution of the actual metric
exponential, before a comparison with the jet walks. -/
theorem actual_real_exp_term (u : Bonds) (t : ℝ) (j : ℤ) (n : ℕ) :
    expTerm u ((2*t:ℝ):ℂ) j n =
      (((2*t)^n/(n.factorial:ℝ))*realPowerEntry (fun m => u.1 (j+m)) n 0 0:ℝ) := by
  unfold expTerm
  rw [smul_pow]
  change (n.factorial:ℂ)⁻¹*((((2*t:ℝ):ℂ)^n)*entry ((J u)^n) j j) = _
  rw [actual_diagonal_relative_power]
  push_cast
  ring

end UniformLanczos.M12MetricRealExponentialTerm
#print axioms UniformLanczos.M12MetricRealExponentialTerm.actual_real_exp_term
