import UniformLanczos.M12PolarPowerCoefficients
import UniformLanczos.M12FollowupA2

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.M12PolarPowerCoefficients UniformLanczos.M12FollowupA2
namespace UniformLanczos.M12PolarExponentialBlock

/-- Coefficientwise equality in the actual operator algebra. Both
parities include the scalar exponential parameter and the factorial. -/
theorem polar_exp_coefficient (u : Bonds) (V : Op)
    (hV : PolarBlock u (polarModulus u) V) (t : ℝ) (n : ℕ) :
    (2:ℂ) • (((n.factorial:ℂ)⁻¹ • (((t:ℂ) • J u)^n))*evenProjection) =
      (((n.factorial:ℂ)⁻¹ • (((t:ℂ) • polarModulus u)^n) +
        (n.factorial:ℂ)⁻¹ • ((((-t:ℝ):ℂ) • polarModulus u)^n))*evenProjection) +
      V*(((n.factorial:ℂ)⁻¹ • (((t:ℂ) • polarModulus u)^n) -
        (n.factorial:ℂ)⁻¹ • ((((-t:ℝ):ℂ) • polarModulus u)^n))*evenProjection) := by
  have hn : (∃ k : ℕ, n=2*k) ∨ (∃ k : ℕ, n=2*k+1) := by
    by_cases h : n%2=0
    · exact Or.inl ⟨n/2,by omega⟩
    · exact Or.inr ⟨n/2,by omega⟩
  rcases hn with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have hs : (- (t:ℂ))^(2*k)=(t:ℂ)^(2*k) :=
      (show Even (2*k) from ⟨k,by omega⟩).neg_pow _
    simp only [smul_pow,Complex.ofReal_neg,hs,add_mul,sub_self,zero_mul,mul_zero,add_zero,
      smul_mul_assoc,mul_smul_comm,smul_smul,even_polar_power u V hV]
    module
  · have hs : (- (t:ℂ))^(2*k+1) = -((t:ℂ)^(2*k+1)) :=
      (show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow _
    have hminus : (( (2*k+1).factorial:ℂ)⁻¹ • ((((-t:ℝ):ℂ) • polarModulus u)^(2*k+1))) =
        -(((2*k+1).factorial:ℂ)⁻¹ • (((t:ℂ) • polarModulus u)^(2*k+1))) := by
      simp only [smul_pow]
      rw [Complex.ofReal_neg,hs,neg_smul,smul_neg]
    rw [hminus,add_neg_cancel,zero_mul,zero_add,sub_neg_eq_add,add_mul,mul_add]
    simp only [smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,odd_polar_power u V hV,mul_assoc]
    module

theorem exp_operator_hasSum (A : Op) (t : ℝ) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ • (((t:ℂ) • A)^n)) (exponential A t) := by
  unfold exponential
  rw [NormedSpace.exp_eq_tsum]
  exact (NormedSpace.expSeries_summable' (𝕂:=ℂ) ((t:ℂ) • A)).hasSum

/-- Exact doubled exponential on the even sector. This passes from
the power identities to the convergent operator-valued exponential. -/
theorem polar_exponential_even (u : Bonds) (V : Op)
    (hV : PolarBlock u (polarModulus u) V) (t : ℝ) :
    (2:ℂ) • (exponential (J u) t*evenProjection) =
      (exponential (polarModulus u) t+exponential (polarModulus u) (-t))*evenProjection +
      V*((exponential (polarModulus u) t-exponential (polarModulus u) (-t))*evenProjection) := by
  let D := polarModulus u
  have hJ := exp_operator_hasSum (J u) t
  have hp := exp_operator_hasSum D t
  have hm := exp_operator_hasSum D (-t)
  have hL := (hJ.mul_right evenProjection).const_smul (2:ℂ)
  have hR := ((hp.add hm).mul_right evenProjection).add
    (((hp.sub hm).mul_right evenProjection).mul_left V)
  have he : (fun n : ℕ => (2:ℂ) • (((n.factorial:ℂ)⁻¹ • (((t:ℂ) • J u)^n))*evenProjection)) =
      (fun n : ℕ =>
        (((n.factorial:ℂ)⁻¹ • (((t:ℂ) • D)^n) +
          (n.factorial:ℂ)⁻¹ • ((((-t:ℝ):ℂ) • D)^n))*evenProjection) +
        V*(((n.factorial:ℂ)⁻¹ • (((t:ℂ) • D)^n) -
          (n.factorial:ℂ)⁻¹ • ((((-t:ℝ):ℂ) • D)^n))*evenProjection)) := by
    funext n
    exact polar_exp_coefficient u V hV t n
  rw [he] at hL
  exact hL.unique hR

end UniformLanczos.M12PolarExponentialBlock
#print axioms UniformLanczos.M12PolarExponentialBlock.polar_exp_coefficient
#print axioms UniformLanczos.M12PolarExponentialBlock.exp_operator_hasSum
#print axioms UniformLanczos.M12PolarExponentialBlock.polar_exponential_even
