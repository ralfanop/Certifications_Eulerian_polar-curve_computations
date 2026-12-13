import UniformLanczos.M12AllOrderDensitySupport
import UniformLanczos.ActualOrthogonalFamily20261129

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.M12AllOrderDensitySupport
namespace UniformLanczos.M12AllOrderMoments

/-- The actual density is measurable at every order, including the
discontinuous endpoint values of the order-one density. -/
theorem density_measurable (M : ℕ) : Measurable (gM M) := by
  unfold gM
  exact measurable_const.mul ((w_measurable M).comp (measurable_const.mul measurable_id))

theorem eval_weight_integrable (M : ℕ) (hM : 0<M) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x*gM M x) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-(1/2:ℝ))) (b:=(1/2:ℝ))).exists_bound_of_continuousOn p.continuous.continuousOn
  have hint : Integrable ((Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ : ℝ => C*(M:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  apply hint.mono' (p.continuous.measurable.mul (density_measurable M)).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x∈Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem hx,norm_mul,Real.norm_eq_abs (gM M x),
      abs_of_nonneg (density_bounded M x).1]
    exact mul_le_mul (hC x hx) (density_bounded M x).2 (density_bounded M x).1
      ((norm_nonneg _).trans (hC x hx))
  · have hx' : (1/2:ℝ) < |x| := by
      by_contra! hh
      exact hx (abs_le.mp hh)
    rw [indicator_of_notMem hx,density_outside M hM hx']
    simp

def momentFunctional (M : ℕ) (hM : 0 < M) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : ℝ, p.eval x * gM M x
  map_add' p q := by
    simp only [Polynomial.eval_add,add_mul]
    exact integral_add (eval_weight_integrable M hM p) (eval_weight_integrable M hM q)
  map_smul' c p := by
    simp only [Polynomial.eval_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc]
    exact integral_const_mul _ _

end UniformLanczos.M12AllOrderMoments
#print axioms UniformLanczos.M12AllOrderMoments.density_measurable
#print axioms UniformLanczos.M12AllOrderMoments.eval_weight_integrable
#print axioms UniformLanczos.M12AllOrderMoments.momentFunctional
