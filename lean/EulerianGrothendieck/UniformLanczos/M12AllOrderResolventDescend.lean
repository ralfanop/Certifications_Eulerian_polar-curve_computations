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
namespace UniformLanczos.M12AllOrderResolventDescend

theorem all_order_lift_intertwining (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (x : Half) :
    J (allOrderBonds M hM) (halfLift x) = halfLift (complexJacobi M x) := by
  rw [all_order_bilateral_factor M hM,restrict_lift]

/-- A bilateral inverse descends to an inverse on the actual invariant
nonnegative sector. No injectivity assumption on the negative sector. -/
theorem descend_resolvent (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (z : ℂ)
    (h : IsUnit (z • (1:Op) - J (allOrderBonds M hM))) :
    IsUnit (z • (1:HalfOp) - complexJacobi M) := by
  let L : Op := z • 1 - J (allOrderBonds M hM)
  let A : HalfOp := z • 1 - complexJacobi M
  obtain ⟨U,hU⟩ := h
  let W : Op := ↑(U⁻¹)
  let B : HalfOp := halfRestrict.comp (W.comp halfLift)
  have hWL (x : H) : W (L x)=x := by
    have h' : W*L=1 := by
      change W*(z • (1:Op)-J (allOrderBonds M hM))=1
      rw [← hU]
      exact U.inv_val
    exact congrArg (fun T : Op => T x) h'
  have hLW (x : H) : L (W x)=x := by
    have h' : L*W=1 := by
      change (z • (1:Op)-J (allOrderBonds M hM))*W=1
      rw [← hU]
      exact U.val_inv
    exact congrArg (fun T : Op => T x) h'
  have hRE (x : H) : halfRestrict (L x)=A (halfRestrict x) := by
    change halfRestrict (z • x-J (allOrderBonds M hM) x)=z • halfRestrict x-complexJacobi M (halfRestrict x)
    rw [map_sub,map_smul,all_order_bilateral_intertwining M hM]
  have hEL (y : Half) : halfLift (A y)=L (halfLift y) := by
    change halfLift (z • y-complexJacobi M y)=z • halfLift y-J (allOrderBonds M hM) (halfLift y)
    rw [map_sub,map_smul,all_order_lift_intertwining M hM]
  refine ⟨⟨A,B,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro y
    change A (halfRestrict (W (halfLift y)))=y
    rw [← hRE,hLW,restrict_lift]
  · apply ContinuousLinearMap.ext
    intro y
    change halfRestrict (W (halfLift (A y)))=y
    rw [hEL,hWL,restrict_lift]

end UniformLanczos.M12AllOrderResolventDescend
#print axioms UniformLanczos.M12AllOrderResolventDescend.all_order_lift_intertwining
#print axioms UniformLanczos.M12AllOrderResolventDescend.descend_resolvent
