import UniformLanczos.M12WeightedExpIntertwining
import UniformLanczos.M12WeightedExponentialAction
import UniformLanczos.M12WeightedConstantBasis
import UniformLanczos.M12WeightedIntegralTransport
import UniformLanczos.M12AllOrderExpTransfer

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderLiteralJacobi
open UniformLanczos.M12WeightedExpIntertwining UniformLanczos.M12WeightedExponentialAction UniformLanczos.M12WeightedConstantBasis UniformLanczos.M12WeightedIntegralTransport UniformLanczos.M12AllOrderExpTransfer
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (complexCoordinate)
namespace UniformLanczos.M12ExactLaplaceMetric

/-- Literal E2 clause for every positive convolution order.
The zeroth Hilbert basis vector is the normalized constant one. -/
theorem exact_laplace_metric (M : ℕ) (hM : 0<M) [Fact (0<M)] (t : ℝ) :
    entry (metric (allOrderBonds M hM) t) 0 0=(eulerianMetric M t:ℂ) := by
  rw [actual_metric_half_entry M hM,← zeroth_basis_unitary M,
    weighted_exp_intertwining M,complex_unitary_integral]
  calc
    _ = ∫ x : supportInterval, Complex.exp (((2*t:ℝ):ℂ)*((x:ℝ):ℂ)) ∂weightedMeasure M := by
      apply integral_congr_ae
      filter_upwards [weighted_exp_action M ((2*t:ℝ):ℂ) (complexBasis M 0),
        zeroth_complex_basis_ae M] with x hx hy
      rw [hx,hy]
      simp
    _ = _ := weighted_laplace_metric M hM t

end UniformLanczos.M12ExactLaplaceMetric
#print axioms UniformLanczos.M12ExactLaplaceMetric.exact_laplace_metric
