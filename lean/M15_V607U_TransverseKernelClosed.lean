import M15_V607U_SubleadingVelocity

/-! The universal transverse coefficients are factorial coefficients,
not merely contour integrals. -/
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
open M15.CentralODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fixedTaylor_mul_linear (f : ℂ→E) (m : ℕ) :
    fixedTaylor (fun w => w • f w) (m+1)=fixedTaylor f m := by
  unfold fixedTaylor
  simp only [cauchyPowerSeries_apply,sub_zero,one_div]
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro w hw
  have hn : w≠0 := by
    have h := mem_sphere_zero_iff_norm.mp hw
    intro he
    simpa [he] using h
  simp only [← mul_smul,pow_succ]
  congr 1
  field_simp [hn]

theorem iteratedDeriv_sinh_even (j : ℕ) : iteratedDeriv (2*j) Complex.sinh=Complex.sinh := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ,ih]
    rw [Complex.deriv_sinh,Complex.deriv_cosh]

theorem iteratedDeriv_sinh_odd (j : ℕ) : iteratedDeriv (2*j+1) Complex.sinh=Complex.cosh := by
  rw [iteratedDeriv_succ,iteratedDeriv_sinh_even,Complex.deriv_sinh]

theorem fixedTaylor_sinh_odd (j : ℕ) :
    fixedTaylor Complex.sinh (2*j+1)=1/((2*j+1).factorial:ℂ) := by
  rw [fixedTaylor_derivative Complex.differentiable_sinh,iteratedDeriv_sinh_odd,Complex.cosh_zero]

theorem transverseKernel_sinh (w : ℂ) :
    w • transverseSpatialKernel w=(1/2:ℂ) • Complex.sinh (w*2) := by
  rw [mul_comm w 2,Complex.sinh_two_mul]
  by_cases hw : w=0
  · simp [hw]
  · simp [transverseSpatialKernel, regularC,regularS,hw,smul_eq_mul]
    field_simp [hw] <;> ring

theorem transverseSpatialCoefficient_even (j : ℕ) :
    transverseSpatialCoefficient (2*j)=(2:ℂ)^(2*j)/((2*j+1).factorial:ℂ) := by
  unfold transverseSpatialCoefficient
  rw [← fixedTaylor_mul_linear transverseSpatialKernel (2*j)]
  simp only [transverseKernel_sinh]
  let L : ℂ→L[ℂ] ℂ := (1/2:ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hS : Differentiable ℂ (fun w => Complex.sinh (w*2)) :=
    Complex.differentiable_sinh.comp (differentiable_id.mul (differentiable_const _))
  have H := fixedTaylor_clm L hS (2*j+1)
  have hL (z : ℂ) : L z=(1/2:ℂ) • z := rfl
  simp only [hL] at H
  rw [H]
  have hs := fixedTaylor_scale_real Complex.differentiable_sinh (t:=2) (by norm_num) (2*j+1)
  simp only [Complex.ofReal_ofNat] at hs
  rw [hs,fixedTaylor_sinh_odd,pow_succ]
  simp only [smul_eq_mul]
  ring

end M15.Threshold
