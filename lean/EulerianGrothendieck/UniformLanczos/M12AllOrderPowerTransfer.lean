import UniformLanczos.M12AllOrderResolventDescend

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit
open UniformLanczos.M12AllOrderResolventDescend
namespace UniformLanczos.M12AllOrderPowerTransfer

/-- Every scaled power, including the identity power, intertwines
the actual operators on the original Hilbert spaces. -/
theorem restrict_scaled_power (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (c : ℂ) (n : ℕ) (x : H) :
    halfRestrict (((c • J (allOrderBonds M hM))^n) x) =
      ((c • complexJacobi M)^n) (halfRestrict x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ',pow_succ']
      change halfRestrict (c • J (allOrderBonds M hM) (((c • J (allOrderBonds M hM))^n) x)) =
        c • complexJacobi M (((c • complexJacobi M)^n) (halfRestrict x))
      rw [map_smul,all_order_bilateral_intertwining M hM,ih]

theorem lift_scaled_power (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (c : ℂ) (n : ℕ) (x : Half) :
    ((c • J (allOrderBonds M hM))^n) (halfLift x) =
      halfLift (((c • complexJacobi M)^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ',pow_succ']
      change c • J (allOrderBonds M hM) (((c • J (allOrderBonds M hM))^n) (halfLift x)) =
        halfLift (c • complexJacobi M (((c • complexJacobi M)^n) x))
      rw [ih,all_order_lift_intertwining M hM,map_smul]

end UniformLanczos.M12AllOrderPowerTransfer
#print axioms UniformLanczos.M12AllOrderPowerTransfer.restrict_scaled_power
#print axioms UniformLanczos.M12AllOrderPowerTransfer.lift_scaled_power
