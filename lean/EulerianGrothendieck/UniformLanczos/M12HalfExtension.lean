import UniformLanczos.M12HalfRestriction

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction
namespace UniformLanczos.M12HalfExtension

def liftFunction (x : Half) : ℤ → ℂ :=
  Function.extend (fun n : ℕ => (n:ℤ)) (fun n => x n) 0

@[simp] theorem lift_function_nat (x : Half) (n : ℕ) :
    liftFunction x (n:ℤ) = x n := by
  unfold liftFunction
  rw [cast_injective.extend_apply]

theorem lift_function_negative (x : Half) (k : ℤ) (hk : k < 0) :
    liftFunction x k = 0 := by
  have h : k ∉ Set.range (fun n : ℕ => (n:ℤ)) := by
    rintro ⟨n, hn⟩
    change (n : ℤ) = k at hn
    omega
  unfold liftFunction
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem lift_rpow_extension (x : Half) :
    (fun k => ‖liftFunction x k‖ ^ (2:ℝ≥0∞).toReal) =
      Function.extend (fun n : ℕ => (n:ℤ))
        (fun n => ‖x n‖ ^ (2:ℝ≥0∞).toReal) 0 := by
  funext k
  by_cases hk : k ∈ Set.range (fun n : ℕ => (n:ℤ))
  · obtain ⟨n,rfl⟩ := hk
    rw [lift_function_nat,cast_injective.extend_apply]
  · have hneg : k < 0 := by
      by_contra! hn
      exact hk ⟨k.toNat,Int.toNat_of_nonneg hn⟩
    rw [lift_function_negative x k hneg,Function.extend_apply' _ _ _ hk]
    norm_num

def liftVector (x : Half) : H :=
  ⟨liftFunction x, by
    apply memℓp_gen
    rw [lift_rpow_extension]
    exact (summable_extend_zero cast_injective).2
      ((lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal))⟩

theorem lift_vector_norm (x : Half) : ‖liftVector x‖ = ‖x‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp]
  change (∑' k, ‖liftFunction x k‖ ^ (2:ℝ≥0∞).toReal) ^ _ = _
  rw [lift_rpow_extension,tsum_extend_zero cast_injective]

def halfLift : Half →L[ℂ] H :=
  (show Half →ₗ[ℂ] H from
    { toFun := liftVector
      map_add' x y := by
        apply lp.ext; funext k
        change liftFunction (x+y) k = liftFunction x k+liftFunction y k
        by_cases hk : 0 ≤ k
        · rw [← Int.toNat_of_nonneg hk]
          simp only [lift_function_nat]; rfl
        · simp only [lift_function_negative _ _ (lt_of_not_ge hk),add_zero]
      map_smul' c x := by
        apply lp.ext; funext k
        change liftFunction (c • x) k = c * liftFunction x k
        by_cases hk : 0 ≤ k
        · rw [← Int.toNat_of_nonneg hk]
          simp only [lift_function_nat]; rfl
        · simp only [lift_function_negative _ _ (lt_of_not_ge hk),mul_zero] }).mkContinuous 1
    (fun x => by
      change ‖liftVector x‖ ≤ 1 * ‖x‖
      rw [lift_vector_norm,one_mul])

@[simp] theorem lift_apply_nat (x : Half) (n : ℕ) :
    halfLift x (n:ℤ) = x n := lift_function_nat x n

theorem lift_apply_negative (x : Half) (k : ℤ) (hk : k < 0) :
    halfLift x k = 0 := lift_function_negative x k hk

theorem lift_norm (x : Half) : ‖halfLift x‖ = ‖x‖ :=
  lift_vector_norm x

end UniformLanczos.M12HalfExtension
#print axioms UniformLanczos.M12HalfExtension.lift_function_nat
#print axioms UniformLanczos.M12HalfExtension.lift_function_negative
#print axioms UniformLanczos.M12HalfExtension.lift_rpow_extension
#print axioms UniformLanczos.M12HalfExtension.lift_vector_norm
#print axioms UniformLanczos.M12HalfExtension.lift_apply_nat
#print axioms UniformLanczos.M12HalfExtension.lift_apply_negative
#print axioms UniformLanczos.M12HalfExtension.lift_norm
