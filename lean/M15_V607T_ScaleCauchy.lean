import M15_V607T_ScaledResummation

/-! Exact rescaling of the absolute spatial Taylor coefficients. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fixedTaylor_scale_real {F : ℂ→E} (hF : Differentiable ℂ F)
    {t : ℝ} (ht : 0<t) (m : ℕ) :
    fixedTaylor (fun w => F (w*(t:ℂ))) m=(t:ℂ)^m • fixedTaylor F m := by
  have hG : Differentiable ℂ (fun w => F (w*(t:ℂ))) :=
    hF.comp (differentiable_id.mul (differentiable_const _))
  unfold fixedTaylor
  rw [fixedTaylor_radius_independent hG (show 0<1/t by positivity)]
  simp only [cauchyPowerSeries_apply,sub_zero,one_div,circleIntegral,deriv_circleMap]
  rw [smul_comm ((t:ℂ)^m) ((2*Real.pi*I:ℂ)⁻¹)]
  congr 1
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  let z := circleMap 0 1 θ
  have hz : z≠0 := by
    dsimp [z]
    simp [circleMap,Complex.exp_ne_zero]
  have htc : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have he : circleMap 0 t⁻¹ θ=z/(t:ℂ) := by
    dsimp [z]
    simp only [circleMap,Complex.ofReal_inv,Complex.ofReal_one,zero_add,one_mul]
    field_simp [htc]
  dsimp only
  rw [he]
  have hes : z/(t:ℂ)*(t:ℂ)=z := div_mul_cancel₀ z htc
  rw [hes]
  simp only [← mul_smul]
  congr 1
  change z/(t:ℂ)*I*((z/(t:ℂ))⁻¹^m*(z/(t:ℂ))⁻¹)=(t:ℂ)^m*(z*I*(z⁻¹^m*z⁻¹))
  rw [inv_div,div_pow]
  field_simp [hz,htc] <;> ring

end M15.Threshold
