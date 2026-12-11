import UniformLanczos.M12AllOrderBondBound
import UniformLanczos.M12AllOrderLiteralJacobi
import UniformLanczos.M12BilateralSplit

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderLiteralJacobi UniformLanczos.M12AllOrderBondBound
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit
namespace UniformLanczos.M12AllOrderBilateral

/-- Literal bilateral factorization for all positive orders, with the
negative lattice sector acting as zero. -/
theorem all_order_bilateral_factor (M : ℕ) (hM : 0<M) [Fact (0<M)] (x : H) :
    J (allOrderBonds M hM) x =
      halfLift (complexJacobi M (halfRestrict x)) := by
  apply lp.ext
  funext k
  by_cases hk : 0≤k
  · let i := k.toNat
    have hi : (i:ℤ)=k := Int.toNat_of_nonneg hk
    rw [← hi,lift_apply_nat,complex_jacobi_apply,J_apply]
    simp only [all_order_bonds_literal, M12HalfRestriction.restrict_apply]
    by_cases h0 : i=0
    · change k.toNat = 0 at h0
      rw [h0]
      simp [contract_actual_bond_nonpositive M 0 (by omega)]
    · have he : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
      rw [he]
      push_cast
      rfl
  · have hn := lt_of_not_ge hk
    rw [contract_actual_negative_row M (allOrderBonds M hM)
      (all_order_bonds_literal M hM) x k hn,lift_apply_negative _ _ hn]

theorem all_order_bilateral_intertwining (M : ℕ) (hM : 0<M) [Fact (0<M)] (x : H) :
    halfRestrict (J (allOrderBonds M hM) x) = complexJacobi M (halfRestrict x) := by
  rw [all_order_bilateral_factor M hM,restrict_lift]

theorem all_order_bilateral_norm (M : ℕ) (hM : 0<M) [Fact (0<M)] :
    ‖J (allOrderBonds M hM)‖=‖complexJacobi M‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [all_order_bilateral_factor M hM,lift_norm]
    exact ((complexJacobi M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (restrict_norm x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := all_order_bilateral_factor M hM (halfLift x)
    rw [restrict_lift] at h
    rw [← lift_norm (complexJacobi M x),← h]
    exact ((J (allOrderBonds M hM)).le_opNorm _).trans_eq (by rw [lift_norm])

end UniformLanczos.M12AllOrderBilateral
#print axioms UniformLanczos.M12AllOrderBilateral.all_order_bilateral_factor
#print axioms UniformLanczos.M12AllOrderBilateral.all_order_bilateral_intertwining
#print axioms UniformLanczos.M12AllOrderBilateral.all_order_bilateral_norm
