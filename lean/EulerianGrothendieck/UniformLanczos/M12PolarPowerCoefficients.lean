import UniformLanczos.M12FollowupA1

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12FollowupA1
namespace UniformLanczos.M12PolarPowerCoefficients

/-- The even exponential coefficients use the literal positive
modulus, including the zeroth coefficient on the even sector. -/
theorem even_polar_power (u : Bonds) (V : Op)
    (h : PolarBlock u (polarModulus u) V) (n : ℕ) :
    (J u)^(2*n)*evenProjection = (polarModulus u)^(2*n)*evenProjection := by
  rw [contract_even_power,← h.2.2.1,← pow_two,← pow_mul]

/-- The odd exponential coefficients use the actual partial isometry
and the same modulus, without dividing by a possibly singular modulus. -/
theorem odd_polar_power (u : Bonds) (V : Op)
    (h : PolarBlock u (polarModulus u) V) (n : ℕ) :
    (J u)^(2*n+1)*evenProjection =
      V*(polarModulus u)^(2*n+1)*evenProjection := by
  let D := polarModulus u
  have he : Commute evenProjection D := by
    change evenProjection*D=D*evenProjection
    rw [(polar_modulus_support u).2.1,(polar_modulus_support u).2.2]
  rw [contract_odd_power,← h.2.2.1,← pow_two,← pow_mul]
  change J u*(D^(2*n)*evenProjection) = V*D^(2*n+1)*evenProjection
  calc
    _ = J u*(evenProjection*D^(2*n)) := by rw [(he.pow_right (2*n)).eq]
    _ = block u*D^(2*n) := by rw [← mul_assoc,contract_J_even]
    _ = V*D^(2*n+1) := by rw [h.2.2.2.1,mul_assoc,← pow_succ']
    _ = _ := by rw [mul_assoc,pow_succ,mul_assoc,(polar_modulus_support u).2.1]

end UniformLanczos.M12PolarPowerCoefficients
#print axioms UniformLanczos.M12PolarPowerCoefficients.even_polar_power
#print axioms UniformLanczos.M12PolarPowerCoefficients.odd_polar_power
