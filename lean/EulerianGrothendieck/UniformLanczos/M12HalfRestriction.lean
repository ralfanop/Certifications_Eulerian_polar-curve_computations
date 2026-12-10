import UniformLanczos.M12FollowupE1

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.M12HalfRestriction

abbrev Half := lp (fun _ : ℕ => ℂ) 2
abbrev HalfOp := Half →L[ℂ] Half

theorem cast_injective : Function.Injective (fun n : ℕ => (n:ℤ)) := by
  intro m n h
  change (m:ℤ) = (n:ℤ) at h
  omega

def restrictVector (x : H) : Half :=
  ⟨fun n => x (n:ℤ), by
    apply memℓp_gen
    exact ((lp.memℓp x).summable
      (by norm_num : 0 < (2:ℝ≥0∞).toReal)).comp_injective cast_injective⟩

theorem restrict_vector_norm (x : H) : ‖restrictVector x‖ ≤ ‖x‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg x)
  rw [lp.norm_rpow_eq_tsum hp x]
  exact Summable.tsum_le_tsum_of_inj (fun n : ℕ => (n:ℤ)) cast_injective
    (fun k _ => by positivity) (fun n => le_rfl)
    ((lp.memℓp (restrictVector x)).summable hp) ((lp.memℓp x).summable hp)

def halfRestrict : H →L[ℂ] Half :=
  (show H →ₗ[ℂ] Half from
    { toFun := restrictVector
      map_add' x y := by apply lp.ext; funext k; rfl
      map_smul' c x := by apply lp.ext; funext k; rfl }).mkContinuous 1
    (fun x => by simpa only [one_mul] using restrict_vector_norm x)

@[simp] theorem restrict_apply (x : H) (n : ℕ) :
    halfRestrict x n = x (n:ℤ) := rfl

theorem restrict_norm (x : H) : ‖halfRestrict x‖ ≤ ‖x‖ :=
  restrict_vector_norm x

end UniformLanczos.M12HalfRestriction
#print axioms UniformLanczos.M12HalfRestriction.cast_injective
#print axioms UniformLanczos.M12HalfRestriction.restrict_vector_norm
#print axioms UniformLanczos.M12HalfRestriction.restrict_apply
#print axioms UniformLanczos.M12HalfRestriction.restrict_norm
