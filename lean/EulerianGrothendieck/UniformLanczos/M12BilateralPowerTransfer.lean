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
namespace UniformLanczos.M12BilateralPowerTransfer

/-- Every scaled power, including the identity power, intertwines
the actual operators on the original Hilbert spaces. -/
theorem restrict_scaled_power (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (c : ℂ) (n : ℕ) (x : H) :
    halfRestrict (((c • J u)^n) x) =
      ((c • complexJacobi M)^n) (halfRestrict x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ',pow_succ']
      change halfRestrict (c • J u (((c • J u)^n) x)) =
        c • complexJacobi M (((c • complexJacobi M)^n) (halfRestrict x))
      rw [map_smul,actual_restrict_intertwines M u hu,ih]

theorem lift_scaled_power (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (c : ℂ) (n : ℕ) (x : Half) :
    ((c • J u)^n) (halfLift x) =
      halfLift (((c • complexJacobi M)^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ',pow_succ']
      change c • J u (((c • J u)^n) (halfLift x)) =
        halfLift (c • complexJacobi M (((c • complexJacobi M)^n) x))
      rw [ih,actual_lift_intertwines M u hu,map_smul]

end UniformLanczos.M12BilateralPowerTransfer
#print axioms UniformLanczos.M12BilateralPowerTransfer.restrict_scaled_power
#print axioms UniformLanczos.M12BilateralPowerTransfer.lift_scaled_power
