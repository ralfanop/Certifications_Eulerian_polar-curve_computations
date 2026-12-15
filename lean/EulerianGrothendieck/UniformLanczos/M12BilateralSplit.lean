import UniformLanczos.M12HalfExtension

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension
namespace UniformLanczos.M12BilateralSplit

theorem restrict_lift (x : Half) : halfRestrict (halfLift x) = x := by
  apply lp.ext; funext n
  rw [M12HalfRestriction.restrict_apply,lift_apply_nat]

def plusProjection : Op := halfLift.comp halfRestrict
def minusProjection : Op := 1 - plusProjection

theorem plus_projection_apply (x : H) (k : ℤ) :
    plusProjection x k = if 0 ≤ k then x k else 0 := by
  change halfLift (halfRestrict x) k = _
  by_cases hk : 0 ≤ k
  · rw [if_pos hk,← Int.toNat_of_nonneg hk,lift_apply_nat,M12HalfRestriction.restrict_apply]
  · rw [if_neg hk,lift_apply_negative _ _ (lt_of_not_ge hk)]

theorem minus_projection_apply (x : H) (k : ℤ) :
    minusProjection x k = if k < 0 then x k else 0 := by
  change x k - plusProjection x k = _
  rw [plus_projection_apply]
  by_cases hk : 0 ≤ k
  · simp [hk,not_lt.mpr hk]
  · simp [hk,lt_of_not_ge hk]

theorem split_projection_algebra :
    plusProjection*plusProjection=plusProjection ∧
    minusProjection*minusProjection=minusProjection ∧
    plusProjection*minusProjection=0 ∧
    minusProjection*plusProjection=0 ∧
    plusProjection+minusProjection=1 := by
  have hp : plusProjection*plusProjection=plusProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change halfLift (halfRestrict (halfLift (halfRestrict x))) =
      halfLift (halfRestrict x)
    rw [restrict_lift]
  refine ⟨hp,?_,?_,?_,?_⟩
  · unfold minusProjection; simp only [sub_mul,mul_sub,one_mul,mul_one,hp]; abel
  · unfold minusProjection; rw [mul_sub,mul_one,hp,sub_self]
  · unfold minusProjection; rw [sub_mul,one_mul,hp,sub_self]
  · unfold minusProjection; abel

end UniformLanczos.M12BilateralSplit
#print axioms UniformLanczos.M12BilateralSplit.restrict_lift
#print axioms UniformLanczos.M12BilateralSplit.plus_projection_apply
#print axioms UniformLanczos.M12BilateralSplit.minus_projection_apply
#print axioms UniformLanczos.M12BilateralSplit.split_projection_algebra
