import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.M12OddDiagonalPowers

/-- The zero diagonal of odd powers holds for every actual bilateral
bond sequence, without a contour or asymptotic argument. -/
theorem odd_power_diagonal (u : Bonds) (n : ℕ) (j : ℤ) :
    entry ((J u)^(2*n+1)) j j=0 := by
  have hsem : SemiconjBy S0 (J u) (-J u) := by
    change S0*J u=(-J u)*S0
    rw [neg_mul,parity_anticomm]
  have hn : Odd (2*n+1) := ⟨n,by omega⟩
  have hp : S0*(J u)^(2*n+1) = -((J u)^(2*n+1)*S0) := by
    simpa only [hn.neg_pow,neg_mul] using (hsem.pow_right (2*n+1)).eq
  let x : H := lp.single 2 j (1:ℂ)
  have hx : S0 x=paritySign j • x := by
    apply lp.ext; funext k
    change paritySign k*x k=paritySign j*x k
    by_cases hk : k=j
    · subst k; rfl
    · have hz : x k=0 := by simp [x,lp.single_apply,Pi.single_apply,hk,Ne.symm hk]
      rw [hz,mul_zero,mul_zero]
  have he := congrArg (fun A : Op => A x j) hp
  change S0 (((J u)^(2*n+1)) x) j =
    -(((J u)^(2*n+1)) (S0 x) j) at he
  rw [S0_apply,hx,map_smul] at he
  change paritySign j*((J u)^(2*n+1)) x j =
    -(paritySign j*((J u)^(2*n+1)) x j) at he
  change ((J u)^(2*n+1)) x j=0
  by_cases hpar : j%2=0
  · simp [paritySign,hpar] at he
    linear_combination (1/2:ℂ)*he
  · simp [paritySign,hpar] at he
    linear_combination (-1/2:ℂ)*he

end UniformLanczos.M12OddDiagonalPowers
#print axioms UniformLanczos.M12OddDiagonalPowers.odd_power_diagonal
