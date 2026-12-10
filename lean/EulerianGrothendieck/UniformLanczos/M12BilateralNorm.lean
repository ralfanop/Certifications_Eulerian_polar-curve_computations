import UniformLanczos.M12ActualIntertwining

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12ActualIntertwining
namespace UniformLanczos.M12BilateralNorm

theorem actual_norm_transfer (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) :
    ‖J u‖ = ‖complexJacobi M‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [actual_action_factor M u hu,lift_norm]
    exact ((complexJacobi M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (restrict_norm x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← lift_norm (complexJacobi M x),← actual_lift_intertwines M u hu]
    exact ((J u).le_opNorm _).trans_eq (by rw [lift_norm])

theorem coordinate_half_bound (M : ℕ) [Fact (4 ≤ M)] :
    ‖complexJacobi M‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let v := (complexUnitary M).symm x
  have hv : complexUnitary M v=x := (complexUnitary M).apply_symm_apply x
  rw [← hv,complex_intertwining]
  simpa only [LinearIsometryEquiv.norm_map] using complex_coordinate_norm M v

theorem actual_bilateral_half_bound (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) : ‖J u‖ ≤ 1/2 := by
  rw [actual_norm_transfer M u hu]
  exact coordinate_half_bound M

end UniformLanczos.M12BilateralNorm
#print axioms UniformLanczos.M12BilateralNorm.actual_norm_transfer
#print axioms UniformLanczos.M12BilateralNorm.coordinate_half_bound
#print axioms UniformLanczos.M12BilateralNorm.actual_bilateral_half_bound
