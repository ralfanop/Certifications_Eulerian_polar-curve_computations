import UniformLanczos.M12FollowupA1

noncomputable section
open scoped InnerProductSpace
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12FollowupA1
namespace UniformLanczos.M12SuccessorBlockNorm

/-- Orthogonality of the two actual parity projections. -/
theorem parity_inner_zero (x y : H) :
    ⟪evenProjection x, oddProjection y⟫_ℂ = 0 := by
  have h := ContinuousLinearMap.adjoint_inner_left evenProjection (oddProjection y) x
  rw [show evenProjection.adjoint = evenProjection from contract_even_selfAdjoint.star_eq] at h
  have hz := congrArg (fun A : Op => A y) (contract_projection_algebra).2.2.1
  change evenProjection (oddProjection y) = 0 at hz
  rw [hz,inner_zero_right] at h
  exact h

theorem parity_pythagoras (x : H) :
    ‖x‖^2 = ‖evenProjection x‖^2 + ‖oddProjection x‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (evenProjection x) (oddProjection x) (parity_inner_zero x x)
  have hs := congrArg (fun A : Op => A x) (contract_projection_algebra).2.2.2.2.1
  change evenProjection x + oddProjection x = x at hs
  rw [hs] at h
  simpa only [pow_two] using h

/-- The norm of the parity block is exactly the norm of the full Jacobi
generator. No assertion of global unitarity of the polar factor is needed. -/
theorem block_norm_eq_generator (u : Bonds) : ‖block u‖ = ‖J u‖ := by
  have hE (x : H) : ‖evenProjection x‖ ≤ ‖x‖ := by
    have h := parity_pythagoras x
    nlinarith [norm_nonneg (evenProjection x),norm_nonneg x,
      sq_nonneg ‖oddProjection x‖]
  have hBE (x : H) : block u (evenProjection x) = block u x :=
    congrArg (fun A : Op => A x) (contract_block_support u).2.1
  have hBO (x : H) : star (block u) (oddProjection x) = star (block u) x := by
    have h : star (block u)*oddProjection = star (block u) := by
      simpa only [star_mul,contract_odd_selfAdjoint.star_eq] using
        congrArg star (contract_block_support u).1
    exact congrArg (fun A : Op => A x) h
  have hBodd (x : H) : oddProjection (block u x) = block u x :=
    congrArg (fun A : Op => A x) (contract_block_support u).1
  have hBeven (x : H) : evenProjection (star (block u) x) = star (block u) x := by
    have h : evenProjection*star (block u) = star (block u) := by
      simpa only [star_mul,contract_even_selfAdjoint.star_eq] using
        congrArg star (contract_block_support u).2.1
    exact congrArg (fun A : Op => A x) h
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hx := congrArg (fun A : Op => A x) (contract_J_even u)
    change J u (evenProjection x) = block u x at hx
    rw [← hx]
    exact ((J u).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hE x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hi := parity_inner_zero (star (block u) x) (block u x)
    rw [hBeven,hBodd] at hi
    have hj := congrArg (fun A : Op => A x) (contract_block_reconstruction u)
    change J u x = block u x + star (block u) x at hj
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (star (block u) x) (block u x) hi
    rw [add_comm,← hj] at hp
    have hb : ‖block u x‖ ≤ ‖block u‖*‖evenProjection x‖ := by
      rw [← hBE x]
      exact (block u).le_opNorm _
    have hs : ‖star (block u) x‖ ≤ ‖block u‖*‖oddProjection x‖ := by
      rw [← hBO x,← norm_star (block u)]
      exact (star (block u)).le_opNorm _
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hsq : ‖J u x‖^2 ≤ (‖block u‖*‖x‖)^2 := calc
      _ = ‖star (block u) x‖^2+‖block u x‖^2 := by simpa only [pow_two] using hp
      _ ≤ (‖block u‖*‖oddProjection x‖)^2+
          (‖block u‖*‖evenProjection x‖)^2 := add_le_add hs2 hb2
      _ = _ := by rw [mul_pow,mul_pow,mul_pow,parity_pythagoras x]; ring
    nlinarith [norm_nonneg (J u x), mul_nonneg (norm_nonneg (block u)) (norm_nonneg x)]

theorem modulus_norm_eq_generator (u : Bonds) : ‖polarModulus u‖ = ‖J u‖ :=
  (polar_modulus_operator_norm u).trans (block_norm_eq_generator u)

end UniformLanczos.M12SuccessorBlockNorm
#print axioms UniformLanczos.M12SuccessorBlockNorm.parity_inner_zero
#print axioms UniformLanczos.M12SuccessorBlockNorm.parity_pythagoras
#print axioms UniformLanczos.M12SuccessorBlockNorm.block_norm_eq_generator
#print axioms UniformLanczos.M12SuccessorBlockNorm.modulus_norm_eq_generator
