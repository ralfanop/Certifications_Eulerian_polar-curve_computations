import UniformLanczos.M12AllOrderLiteralJacobi
import UniformLanczos.M12WeightedPowerMoments

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure WeightedH coordinate_bound)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_ae complex_coordinate_norm)
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderLiteralJacobi
open UniformLanczos.M12WeightedPowerMoments (coordinate_power_ae)
namespace UniformLanczos.M12AllOrderWeightedPowers

/-- All weighted Jacobi powers intertwine the actual coordinate
operator; this is independent of the bilateral extension proof. -/
theorem weighted_power_intertwining (M : ℕ) [Fact (0 < M)]
    (n : ℕ) (v : ComplexH M) :
    ((complexJacobi M)^n) (complexUnitary M v) =
      complexUnitary M (((complexCoordinate M)^n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change complexJacobi M (((complexJacobi M)^n) (complexUnitary M v)) =
      complexUnitary M (complexCoordinate M (((complexCoordinate M)^n) v))
    rw [ih,complex_intertwining]

/-- Exact integral of every power coefficient on the original
weighted Hilbert space, prior to the Laplace-transform summation. -/
theorem weighted_power_integral (M : ℕ) [Fact (0 < M)]
    (n i : ℕ) (v : ComplexH M) :
    ((complexJacobi M)^n) (complexUnitary M v) i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, (((x:ℝ):ℂ)^n)*v x⟫_ℂ
        ∂weightedMeasure M := by
  rw [weighted_power_intertwining,complex_unitary_integral]
  apply integral_congr_ae
  filter_upwards [coordinate_power_ae M n v] with x hx
  change (((complexCoordinate M)^n) v) x = _ at hx
  rw [hx]

end UniformLanczos.M12AllOrderWeightedPowers
#print axioms UniformLanczos.M12AllOrderWeightedPowers.weighted_power_intertwining
#print axioms UniformLanczos.M12AllOrderWeightedPowers.weighted_power_integral
