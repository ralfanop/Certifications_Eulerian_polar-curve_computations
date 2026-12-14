import UniformLanczos.M12AllOrderBilateral

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit
namespace UniformLanczos.M12AllOrderResolventLift

/-- Lift an actual half-line resolvent to the full bilateral space,
including the scalar inverse on the negative-index zero summand. -/
theorem lift_resolvent (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (z : ℂ) (hz : z ≠ 0)
    (h : IsUnit (z • (1:HalfOp) - complexJacobi M)) :
    IsUnit (z • (1:Op) - J (allOrderBonds M hM)) := by
  let A := complexJacobi M
  obtain ⟨U,hU⟩ := h
  let B : HalfOp := ↑(U⁻¹)
  have hBA (y : Half) : B (z • y - A y) = y := by
    have hi : B * (z • (1:HalfOp)-A) = 1 := by
      rw [← hU]
      exact U.inv_val
    exact congrArg (fun T : HalfOp => T y) hi
  have hAB (y : Half) : z • B y - A (B y) = y := by
    have hi : (z • (1:HalfOp)-A) * B = 1 := by
      rw [← hU]
      exact U.val_inv
    exact congrArg (fun T : HalfOp => T y) hi
  let L : Op := z • 1 - J (allOrderBonds M hM)
  let W : Op := halfLift.comp (B.comp halfRestrict) + z⁻¹ • minusProjection
  have hL (x : H) : L x = z • x-halfLift (A (halfRestrict x)) := by
    change z • x-J (allOrderBonds M hM) x = _
    rw [all_order_bilateral_factor M hM]
  have hW (x : H) : W x = halfLift (B (halfRestrict x))+
      z⁻¹ • (x-halfLift (halfRestrict x)) := rfl
  have hRL (x : H) : halfRestrict (L x) = z • halfRestrict x-A (halfRestrict x) := by
    rw [hL,map_sub,map_smul,restrict_lift]
  have hRW (x : H) : halfRestrict (W x) = B (halfRestrict x) := by
    rw [hW,map_add,map_smul,map_sub,restrict_lift,restrict_lift,sub_self,smul_zero,add_zero]
  have hcomp (x : H) : L x-halfLift (halfRestrict (L x)) =
      z • (x-halfLift (halfRestrict x)) := by
    rw [hRL,hL,map_sub,map_smul,smul_sub]
    abel
  refine ⟨⟨L,W,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    change L (W x)=x
    rw [hL,hRW,hW,smul_add,smul_smul,mul_inv_cancel₀ hz,one_smul,← map_smul]
    have hh := congrArg (fun y : Half => halfLift y) (hAB (halfRestrict x))
    change halfLift (z • B (halfRestrict x)-A (B (halfRestrict x))) = halfLift (halfRestrict x) at hh
    rw [map_sub] at hh
    calc
      _ = (halfLift (z • B (halfRestrict x))-halfLift (A (B (halfRestrict x))))+
          (x-halfLift (halfRestrict x)) := by abel
      _ = x := by rw [hh]; abel
  · apply ContinuousLinearMap.ext
    intro x
    change W (L x)=x
    rw [hW,hcomp,hRL,hBA,smul_smul,inv_mul_cancel₀ hz,one_smul]
    abel

end UniformLanczos.M12AllOrderResolventLift
#print axioms UniformLanczos.M12AllOrderResolventLift.lift_resolvent
