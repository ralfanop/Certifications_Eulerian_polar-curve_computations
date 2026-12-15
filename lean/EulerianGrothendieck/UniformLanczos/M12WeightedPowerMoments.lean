import UniformLanczos.ActualComplexWeightedHilbert20261201

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.ActualComplexWeightedHilbert20261201 UniformLanczos.ActualWeightedHilbert20261130
namespace UniformLanczos.M12WeightedPowerMoments

/-- The literal coordinate operator has the expected multiplication
action at every finite power, as an equality of Lp representatives. -/
theorem coordinate_power_ae (M : ℕ) (n : ℕ) (v : ComplexH M) :
    ((complexCoordinate M)^n) v =ᵐ[weightedMeasure M]
      (fun x : supportInterval => (((x:ℝ):ℂ)^n)*v x) := by
  induction n with
  | zero =>
    filter_upwards with x
    simp
  | succ n ih =>
    rw [pow_succ']
    change complexCoordinate M (((complexCoordinate M)^n) v) =ᵐ[weightedMeasure M] _
    filter_upwards [complex_coordinate_ae M (((complexCoordinate M)^n) v),ih] with x hx hy
    change complexCoordinate M (((complexCoordinate M)^n) v) x =
      (((x:ℝ):ℂ)^(n+1))*v x
    change complexCoordinate M (((complexCoordinate M)^n) v) x =
      ((x:ℝ):ℂ)*(((complexCoordinate M)^n) v) x at hx
    rw [hx,hy,pow_succ',mul_assoc]

/-- All weighted Jacobi powers intertwine the actual coordinate
operator; this is independent of the bilateral extension proof. -/
theorem weighted_power_intertwining (M : ℕ) [Fact (4 ≤ M)]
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
theorem weighted_power_integral (M : ℕ) [Fact (4 ≤ M)]
    (n i : ℕ) (v : ComplexH M) :
    ((complexJacobi M)^n) (complexUnitary M v) i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, (((x:ℝ):ℂ)^n)*v x⟫_ℂ
        ∂weightedMeasure M := by
  rw [weighted_power_intertwining,complex_unitary_integral]
  apply integral_congr_ae
  filter_upwards [coordinate_power_ae M n v] with x hx
  change (((complexCoordinate M)^n) v) x = _ at hx
  rw [hx]

end UniformLanczos.M12WeightedPowerMoments
#print axioms UniformLanczos.M12WeightedPowerMoments.coordinate_power_ae
#print axioms UniformLanczos.M12WeightedPowerMoments.weighted_power_intertwining
#print axioms UniformLanczos.M12WeightedPowerMoments.weighted_power_integral
