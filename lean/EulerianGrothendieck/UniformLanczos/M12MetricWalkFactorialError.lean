import UniformLanczos.M12MetricClosedWalkErrorSum

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricWalkFactorialError

/-- After weighting by the actual exponential coefficient, the
central-binomial multiplicity reduces to the squared factorial. -/
theorem closed_walk_factorial_error (t X Y E : ℝ) (l : ℕ)
    (he : |X-Y| ≤ (((2*l).choose l:ℕ):ℝ)*E) :
    |(2*t)^(2*l)/((2*l).factorial:ℝ)*X -
      (2*t)^(2*l)/((2*l).factorial:ℝ)*Y| ≤
      (2*t)^(2*l)/((l.factorial:ℝ)^2)*E := by
  have hp : 0 ≤ (2*t)^(2*l) := by rw [pow_mul]; positivity
  rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hp (by positivity))]
  calc
    _ ≤ ((2*t)^(2*l)/((2*l).factorial:ℝ))*((((2*l).choose l:ℕ):ℝ)*E) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      calc
        _ = (2*t)^(2*l)*((((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ))*E := by ring
        _ = _ := by rw [metric_central_factorial]; ring

end UniformLanczos.M12MetricWalkFactorialError
#print axioms UniformLanczos.M12MetricWalkFactorialError.closed_walk_factorial_error
