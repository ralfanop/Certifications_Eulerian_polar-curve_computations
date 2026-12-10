import UniformLanczos.KreinExactContract
import UniformLanczos.ActualStabilityInputs20261205

noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.M12FollowupE1

/-- The nonnegative restriction intertwines the actual bilateral
operator and the weighted half-line Jacobi operator, including i=0. -/
theorem bilateral_restriction (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k)
    (x : H) (y : lp (fun _ : ℕ => ℂ) 2)
    (hxy : ∀ i : ℕ, x (i:ℤ) = y i) (i : ℕ) :
    J u x (i:ℤ) = complexJacobi M y i := by
  rw [J_apply,hu,hu,complex_jacobi_apply]
  by_cases hi : i=0
  · subst i
    simp only [Nat.cast_zero,contract_actual_bond_nonpositive M 0 le_rfl,
      Complex.ofReal_zero,zero_mul,zero_add,zero_add]
    simpa only [Nat.cast_one] using congrArg
      (fun z : ℂ => (actualBond M 1:ℂ)*z) (hxy 1)
  · have he : ((i-1:ℕ):ℤ) = (i:ℤ)-1 := by omega
    rw [← he,hxy (i-1)]
    have hp : ((i+1:ℕ):ℤ) = (i:ℤ)+1 := by push_cast; rfl
    rw [← hp,hxy (i+1)]

/-- Every positive-integer-order realization in the existing weighted
model has an actual bilateral operator with the same restriction. -/
theorem actual_bilateral_restriction (M : ℕ) (hM : 4 ≤ M)
    (x : H) (y : lp (fun _ : ℕ => ℂ) 2)
    (hxy : ∀ i : ℕ, x (i:ℤ) = y i) :
    ∃ u : Bonds, (∀ k : ℤ, u.1 k = actualBond M k) ∧
      (∀ i : ℕ, J u x (i:ℤ) = @complexJacobi M ⟨hM⟩ y i) ∧
      (∀ k : ℤ, k<0 → J u x k=0) := by
  letI : Fact (4 ≤ M) := ⟨hM⟩
  let u : Bonds := ⟨actualBond M,UniformLanczos.ActualStabilityInputs20261205.actual_bond_global M hM⟩
  refine ⟨u,fun _ => rfl,?_,?_⟩
  · intro i
    exact bilateral_restriction M u (fun _ => rfl) x y hxy i
  · intro k hk
    exact contract_actual_negative_row M u (fun _ => rfl) x k hk

end UniformLanczos.M12FollowupE1
#print axioms UniformLanczos.M12FollowupE1.bilateral_restriction
#print axioms UniformLanczos.M12FollowupE1.actual_bilateral_restriction
