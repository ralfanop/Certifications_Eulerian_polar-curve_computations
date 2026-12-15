import UniformLanczos.KreinExactContract

noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open scoped InnerProductSpace
namespace UniformLanczos.M12FollowupA1

/-- The positive modulus acts on the initial even space and is zero
on its odd complement. The proof uses the actual kernel equality. -/
theorem polar_modulus_support (u : Bonds) :
    polarModulus u * oddProjection = 0 ∧
    polarModulus u * evenProjection = polarModulus u ∧
    evenProjection * polarModulus u = polarModulus u := by
  have hz : polarModulus u * oddProjection = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change polarModulus u (oddProjection x)=0
    apply (contract_polar_kernel u _).2
    have h := congrArg (fun A : Op => A x) (contract_block_support u).2.2.2
    exact h
  have he : polarModulus u * evenProjection = polarModulus u := by
    calc
      _ = polarModulus u * (evenProjection+oddProjection) := by rw [mul_add,hz,add_zero]
      _ = _ := by rw [(contract_projection_algebra).2.2.2.2.1,mul_one]
  refine ⟨hz,he,?_⟩
  simpa only [star_mul,contract_even_selfAdjoint.star_eq,
    (contract_polar_modulus u).1.star_eq] using congrArg star he

/-- The norm of the positive modulus equals the norm of the actual
off-diagonal block, without assuming that the block is invertible. -/
theorem polar_modulus_operator_norm (u : Bonds) :
    ‖polarModulus u‖ = ‖block u‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [contract_polar_modulus_norm]
    exact (block u).le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← contract_polar_modulus_norm]
    exact (polarModulus u).le_opNorm x

/-- The range prescription already has its range in the odd sector. -/
theorem polar_range_odd (u : Bonds) (x : H) :
    oddProjection (polarRangeMap u ⟨polarModulus u x,⟨x,rfl⟩⟩) =
      polarRangeMap u ⟨polarModulus u x,⟨x,rfl⟩⟩ := by
  rw [contract_polar_range_map_apply]
  exact congrArg (fun A : Op => A x) (contract_block_support u).1

end UniformLanczos.M12FollowupA1
#print axioms UniformLanczos.M12FollowupA1.polar_modulus_support
#print axioms UniformLanczos.M12FollowupA1.polar_modulus_operator_norm
#print axioms UniformLanczos.M12FollowupA1.polar_range_odd
