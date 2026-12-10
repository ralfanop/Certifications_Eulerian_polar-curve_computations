import UniformLanczos.M12AngularRangeFactor
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter
open scoped Topology ContinuousFunctionalCalculus
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12AngularCFCQuotient UniformLanczos.M12AngularRangeFactor
namespace UniformLanczos.M12AngularScalarFactor

/-- The actual angular scalar has the required removable quotient at zero. -/
theorem angular_derivative_zero (t : ℝ) : HasDerivAt (angularScalar t) t 0 := by
  have hp := ((hasDerivAt_id (0:ℝ)).const_mul t).exp
  have hm := ((hasDerivAt_id (0:ℝ)).const_mul (-t)).exp
  have h := (hp.sub hm).div (hp.add hm) (by norm_num)
  convert h using 1 <;> norm_num [angularScalar] <;> ring

def angularFactor (t : ℝ) : ℝ → ℝ :=
  Function.update (fun x => (angularScalar t x-angularScalar t 0)/(x-0)) 0 t

theorem angular_factor_continuous (t : ℝ) : Continuous (angularFactor t) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x=0
  · subst x
    exact (angular_derivative_zero t).continuousAt_div
  · have h : ContinuousAt (fun y : ℝ => (angularScalar t y-angularScalar t 0)/(y-0)) x :=
      ((angular_scalar_continuous t).continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (by simpa using hx)
    apply h.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x∈({0}:Set ℝ)ᶜ from hx)] with y hy
    have hy' : y ≠ 0 := hy
    simp [angularFactor,Function.update_of_ne hy']

theorem angular_factor_identity (t x : ℝ) : angularScalar t x=x*angularFactor t x := by
  by_cases hx : x=0
  · subst x
    simp [angular_scalar_zero]
  · simp only [angularFactor,Function.update_of_ne hx,angular_scalar_zero,sub_zero]
    field_simp [hx]

theorem angular_actual_norm_transport (u : Bonds) (V : Op) (t : ℝ)
    (hV : PolarBlock u (polarModulus u) V) :
    ‖V*cfc (angularScalar t) (polarModulus u)‖ =
      ‖cfc (angularScalar t) (polarModulus u)‖ :=
  angular_factor_norm_transport u V t hV (angularFactor t)
    (angular_factor_continuous t).continuousOn (fun x _ => angular_factor_identity t x)

end UniformLanczos.M12AngularScalarFactor
#print axioms UniformLanczos.M12AngularScalarFactor.angular_derivative_zero
#print axioms UniformLanczos.M12AngularScalarFactor.angular_factor_continuous
#print axioms UniformLanczos.M12AngularScalarFactor.angular_factor_identity
#print axioms UniformLanczos.M12AngularScalarFactor.angular_actual_norm_transport
