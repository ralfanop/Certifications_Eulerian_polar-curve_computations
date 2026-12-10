import UniformLanczos.M12AngularCFCQuotient
import UniformLanczos.M12PolarRangeIsometry

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open Set
open scoped ContinuousFunctionalCalculus
open UniformLanczos.M12AngularCFCQuotient UniformLanczos.M12PolarRangeIsometry
namespace UniformLanczos.M12AngularRangeFactor

/-- Exact range factorization for any scalar factorization on the
literal modulus spectrum. It reduces angular norm transport to the
removable scalar quotient at zero, including a nontrivial kernel. -/
theorem angular_range_from_factor (u : Bonds) (t : ℝ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (spectrum ℝ (polarModulus u)))
    (hfactor : ∀ x∈spectrum ℝ (polarModulus u), angularScalar t x=x*g x) :
    ∀ x : H, cfc (angularScalar t) (polarModulus u) x∈Set.range (polarModulus u) := by
  let D := polarModulus u
  have hD : IsSelfAdjoint D := (contract_polar_modulus u).1
  have he : cfc (angularScalar t) D=D*cfc g D := by
    calc
      _ = cfc (fun x : ℝ => id x*g x) D := by
        apply cfc_congr
        exact hfactor
      _ = cfc (id : ℝ → ℝ) D*cfc g D := cfc_mul id g D continuous_id.continuousOn hg
      _ = _ := by rw [cfc_id ℝ D hD]
  intro x
  refine ⟨cfc g D x,?_⟩
  rw [he]
  rfl

theorem angular_factor_norm_transport (u : Bonds) (V : Op) (t : ℝ)
    (hV : PolarBlock u (polarModulus u) V) (g : ℝ → ℝ)
    (hg : ContinuousOn g (spectrum ℝ (polarModulus u)))
    (hfactor : ∀ x∈spectrum ℝ (polarModulus u), angularScalar t x=x*g x) :
    ‖V*cfc (angularScalar t) (polarModulus u)‖ =
      ‖cfc (angularScalar t) (polarModulus u)‖ := by
  apply polar_composition_norm u (polarModulus u) V _ hV
  intro x
  exact subset_closure (angular_range_from_factor u t g hg hfactor x)

end UniformLanczos.M12AngularRangeFactor
#print axioms UniformLanczos.M12AngularRangeFactor.angular_range_from_factor
#print axioms UniformLanczos.M12AngularRangeFactor.angular_factor_norm_transport
