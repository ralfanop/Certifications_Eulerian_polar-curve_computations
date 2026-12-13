import UniformLanczos.M12MetricRealPowerRecursion

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricPowerTranslation

open M12BilateralJacobi UniformLanczos.M12MetricRealPowerRecursion
/-- Shift the absolute lattice index before comparing with the
relative bond indices in the formal jets. -/
theorem real_power_translation (u : ℤ → ℝ) (n : ℕ) (c i j : ℤ) :
    realPowerEntry u n (c+i) (c+j) =
      realPowerEntry (fun m => u (c+m)) n i j := by
  induction n generalizing i with
  | zero => simp [realPowerEntry]
  | succ n ih =>
    simp only [realPowerEntry]
    rw [show c+i-1=c+(i-1) by ring, show c+i+1=c+(i+1) by ring,ih,ih]

theorem actual_diagonal_relative_power (u : Bonds) (n : ℕ) (j : ℤ) :
    entry ((J u)^n) j j =
      (realPowerEntry (fun m => u.1 (j+m)) n 0 0:ℂ) := by
  rw [actual_power_real_recursion]
  exact congrArg (fun x : ℝ => (x:ℂ)) (by simpa only [add_zero] using real_power_translation u.1 n j 0 0)

end UniformLanczos.M12MetricPowerTranslation
#print axioms UniformLanczos.M12MetricPowerTranslation.real_power_translation
#print axioms UniformLanczos.M12MetricPowerTranslation.actual_diagonal_relative_power
