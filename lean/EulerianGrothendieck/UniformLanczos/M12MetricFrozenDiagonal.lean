import UniformLanczos.KreinMetric521Contract
import UniformLanczos.ActualFourierCauchy20261205

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12MetricFrozenDiagonal

/-- The zeroth diagonal jet uses Fourier mode zero, rather than the
off-diagonal mode of the recurrence. -/
theorem frozen_diagonal_multiplier (a : ℝ) (z : ℂ) :
    frozenKernel a z 0 0 = multiplierEntry a 1 (fun _ => 1) z := by
  unfold frozenKernel multiplierEntry fourierNorm symbol
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  simp

theorem metric_leading_multiplier (b : Profiles) (γ : ℝ → ℝ → ℂ) (a t : ℝ) :
    contourCoefficient b γ a t 0 =
      contourApply (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a)
        (multiplierEntry (b 0 a) 1 (fun _ => 1)) := by
  unfold contourCoefficient contourApply contourNorm
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [resolvent_zero,frozen_diagonal_multiplier]

end UniformLanczos.M12MetricFrozenDiagonal
#print axioms UniformLanczos.M12MetricFrozenDiagonal.frozen_diagonal_multiplier
#print axioms UniformLanczos.M12MetricFrozenDiagonal.metric_leading_multiplier
