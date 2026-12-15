import UniformLanczos.M12BilateralSplit

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit UniformLanczos.M12FollowupE1
namespace UniformLanczos.M12ActualIntertwining

/-- The actual bilateral operator is the zero extension of the weighted
half-line operator, not merely a matrix with matching positive entries. -/
theorem actual_action_factor (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (x : H) :
    J u x = halfLift (complexJacobi M (halfRestrict x)) := by
  apply lp.ext; funext k
  by_cases hk : 0 ≤ k
  · rw [← Int.toNat_of_nonneg hk,lift_apply_nat]
    exact bilateral_restriction M u hu x (halfRestrict x) (fun _ => rfl) k.toNat
  · have hn := lt_of_not_ge hk
    rw [contract_actual_negative_row M u hu x k hn,lift_apply_negative _ _ hn]

theorem actual_operator_factor (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) :
    J u = halfLift.comp ((complexJacobi M).comp halfRestrict) := by
  apply ContinuousLinearMap.ext
  intro x
  exact actual_action_factor M u hu x

theorem actual_restrict_intertwines (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (x : H) :
    halfRestrict (J u x) = complexJacobi M (halfRestrict x) := by
  rw [actual_action_factor M u hu,restrict_lift]

theorem actual_lift_intertwines (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (x : Half) :
    J u (halfLift x) = halfLift (complexJacobi M x) := by
  rw [actual_action_factor M u hu,restrict_lift]

end UniformLanczos.M12ActualIntertwining
#print axioms UniformLanczos.M12ActualIntertwining.actual_action_factor
#print axioms UniformLanczos.M12ActualIntertwining.actual_operator_factor
#print axioms UniformLanczos.M12ActualIntertwining.actual_restrict_intertwines
#print axioms UniformLanczos.M12ActualIntertwining.actual_lift_intertwines
