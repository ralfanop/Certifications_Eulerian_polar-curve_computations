import UniformLanczos.M12SuccessorAngular

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open scoped ContinuousFunctionalCalculus
open UniformLanczos.M12FollowupA2 UniformLanczos.M12SuccessorAngular
namespace UniformLanczos.M12AngularCFCQuotient

def angularScalar (t x : ℝ) : ℝ :=
  (Real.exp (t*x)-Real.exp ((-t)*x))/(Real.exp (t*x)+Real.exp ((-t)*x))

theorem angular_scalar_continuous (t : ℝ) : Continuous (angularScalar t) := by
  have hp : Continuous (fun x : ℝ => Real.exp (t*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hm : Continuous (fun x : ℝ => Real.exp ((-t)*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (hp.sub hm).div (hp.add hm) (fun x => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')

theorem angular_scalar_zero (t : ℝ) : angularScalar t 0=0 := by simp [angularScalar]

/-- Identify the unique solution of the literal angular product
equation by continuous functional calculus on the positive modulus. -/
theorem angular_cfc_product (u : Bonds) (V : Op) (t : ℝ) :
    (V*cfc (angularScalar t) (polarModulus u))*
      (exponential (polarModulus u) t+exponential (polarModulus u) (-t)) =
      V*(exponential (polarModulus u) t-exponential (polarModulus u) (-t)) := by
  let D := polarModulus u
  have hD : IsSelfAdjoint D := (contract_polar_modulus u).1
  have hp : Continuous (fun x : ℝ => Real.exp (t*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hm : Continuous (fun x : ℝ => Real.exp ((-t)*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [modulus_exp_cfc,modulus_exp_cfc,mul_assoc,← cfc_add D _ _ hp.continuousOn hm.continuousOn,
    ← cfc_mul _ _ D (angular_scalar_continuous t).continuousOn (hp.add hm).continuousOn,
    ← cfc_sub (fun x : ℝ => Real.exp (t*x)) (fun x : ℝ => Real.exp ((-t)*x)) D hp.continuousOn hm.continuousOn]
  congr 1
  apply cfc_congr
  intro x hx
  change angularScalar t x*(Real.exp (t*x)+Real.exp ((-t)*x)) =
    Real.exp (t*x)-Real.exp ((-t)*x)
  unfold angularScalar
  exact div_mul_cancel₀ _ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem angular_cfc_unique (u : Bonds) (V P : Op) (t : ℝ)
    (h : P*(exponential (polarModulus u) t+exponential (polarModulus u) (-t)) =
      V*(exponential (polarModulus u) t-exponential (polarModulus u) (-t))) :
    P=V*cfc (angularScalar t) (polarModulus u) := by
  obtain ⟨Q,hQ,hu⟩ := angular_quotient_unique u V t
  exact (hu P h).trans (hu _ (angular_cfc_product u V t)).symm

end UniformLanczos.M12AngularCFCQuotient
#print axioms UniformLanczos.M12AngularCFCQuotient.angular_scalar_continuous
#print axioms UniformLanczos.M12AngularCFCQuotient.angular_scalar_zero
#print axioms UniformLanczos.M12AngularCFCQuotient.angular_cfc_product
#print axioms UniformLanczos.M12AngularCFCQuotient.angular_cfc_unique
