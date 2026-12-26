import M15_V590S_ExactTail
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Exact contour integral for the cubic tail obstruction, with
orientation and arbitrary integer winding number. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Threshold

def cubicPrimitive (a z : ℂ) := Complex.exp (a*z)*(-1/3*z⁻¹^3-a/6*z⁻¹^2-a^2/6*z⁻¹)

theorem cubicPrimitive_deriv (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (cubicPrimitive a)
      (Complex.exp (a*z)/z^4-(a^3/6)*(Complex.exp (a*z)/z)) z := by
  have he := ((hasDerivAt_id z).const_mul a).cexp
  have hi := hasDerivAt_inv hz
  have h := he.mul ((((hi.pow 3).const_mul (-1/3:ℂ)).sub
    ((hi.pow 2).const_mul (a/6))).sub (hi.const_mul (a^2/6)))
  apply h.congr_deriv
  simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,mul_one,div_eq_mul_inv,← inv_pow]
  field_simp [hz] <;> ring <;> field_simp [hz] <;> ring

theorem exp_div_circle_integrable (a : ℂ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (fun z : ℂ => Complex.exp (a*z)/z^m) 0 R := by
  apply ContinuousOn.circleIntegrable hR.le
  apply (continuous_const.mul continuous_id).cexp.continuousOn.div
    (continuous_id.pow m).continuousOn
  intro z hz
  have h : z ≠ 0 := by
    intro he
    subst z
    exact hR.ne' ((by simpa [Metric.mem_sphere] using hz : (0:ℝ)=R).symm)
  exact pow_ne_zero m h

theorem exp_div_circle (a : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0,R), Complex.exp (a*z)/z) = 2*Real.pi*I := by
  have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f:=fun z : ℂ => Complex.exp (a*z)) (s:=∅) (c:=0) (w:=0) countable_empty
      (Metric.mem_ball_self hR) ((continuous_const.mul continuous_id).cexp.continuousOn)
      (fun z _ => ((hasDerivAt_id z).const_mul a).cexp.differentiableAt)
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using h

/-- The residue is a cubic polynomial in the Laplace exponent; no
approximate integration or numerical inference is used. -/
theorem exp_div_fourth_circle (a : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0,R), Complex.exp (a*z)/z^4) = (a^3/6)*(2*Real.pi*I) := by
  have h := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=cubicPrimitive a)
    (f':=fun z => Complex.exp (a*z)/z^4-(a^3/6)*(Complex.exp (a*z)/z)) (c:=0) hR.le
    (fun z hz => (cubicPrimitive_deriv a (by
      intro he; subst z; exact hR.ne' ((by simpa [Metric.mem_sphere] using hz : (0:ℝ)=R).symm))).hasDerivWithinAt)
  have h₁ := exp_div_circle_integrable a 4 hR
  have h₂ := exp_div_circle_integrable a 1 hR
  simp only [pow_one] at h₂
  have h₂' : CircleIntegrable (fun z => (a^3/6)*(Complex.exp (a*z)/z)) 0 R := by
    unfold CircleIntegrable at *
    exact h₂.const_mul _
  have he := circleIntegral.integral_sub h₁ h₂'
  change (∮ z in C(0,R), Complex.exp (a*z)/z^4-(a^3/6)*(Complex.exp (a*z)/z)) = _ at he
  rw [h,circleIntegral.integral_const_mul,exp_div_circle a hR] at he
  exact sub_eq_zero.mp he.symm

theorem cubic_residue (β : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0,R), β*(Complex.exp (-2*z)/z^4)) = -(4/3:ℂ)*β*(2*Real.pi*I) := by
  rw [circleIntegral.integral_const_mul,exp_div_fourth_circle (-2) hR]
  ring

def loopIntegrand (β : ℂ) (θ : ℝ) : ℂ :=
    (I*Complex.exp ((θ:ℂ)*I))*(β*(Complex.exp (-2*Complex.exp ((θ:ℂ)*I))/
      Complex.exp ((θ:ℂ)*I)^4))

theorem loopIntegrand_periodic (β : ℂ) : Function.Periodic (loopIntegrand β) (2*Real.pi) := by
  intro θ
  have he : Complex.exp (((θ+2*Real.pi:ℝ):ℂ)*I)=Complex.exp ((θ:ℂ)*I) := by
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  simp only [loopIntegrand,he]

theorem loopIntegrand_continuous (β : ℂ) : Continuous (loopIntegrand β) := by
  unfold loopIntegrand
  apply Continuous.mul (by fun_prop)
  apply Continuous.mul continuous_const
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro θ
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

theorem single_turn_cubic_residue (β : ℂ) :
    (∫ θ in (0:ℝ)..2*Real.pi, loopIntegrand β θ) = -(4/3:ℂ)*β*(2*Real.pi*I) := by
  have h := cubic_residue β (R:=1) zero_lt_one
  rw [circleIntegral] at h
  convert h using 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp [loopIntegrand,circleMap,deriv_circleMap,smul_eq_mul,mul_comm]


theorem arbitrary_winding_cubic_residue (β : ℂ) (j : ℤ) :
    (∫ θ in (0:ℝ)..(j:ℝ)*(2*Real.pi), loopIntegrand β θ) =
      -(4/3:ℂ)*β*(j:ℂ)*(2*Real.pi*I) := by
  let T := 2*Real.pi
  let f := loopIntegrand β
  have hcont : Continuous f := loopIntegrand_continuous β
  have hperiod : Function.Periodic f T := loopIntegrand_periodic β
  have hbase : (∫ θ in (0:ℝ)..T, f θ) = -(4/3:ℂ)*β*(2*Real.pi*I) :=
    single_turn_cubic_residue β
  have hstep (m : ℤ) :
      (∫ θ in (m:ℝ)*T..((m:ℝ)*T+T), f θ) = ∫ θ in (0:ℝ)..T, f θ := by
    have hper := hperiod.zsmul m
    have he : ∀ x : ℝ, f (x+(m:ℝ)*T)=f x := by
      intro x
      simpa [zsmul_eq_mul] using hper x
    rw [← show 0+(m:ℝ)*T=(m:ℝ)*T by ring,add_assoc,add_comm ((m:ℝ)*T) T,← add_assoc,
      ← intervalIntegral.integral_comp_add_right]
    simp only [zero_add,he]
  have hall (m : ℤ) : (∫ θ in (0:ℝ)..(m:ℝ)*T, f θ) =
      (m:ℂ)*(∫ θ in (0:ℝ)..T, f θ) := by
    induction m using Int.induction_on with
    | hz => simp
    | hp m ih =>
      push_cast
      rw [add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (m*T)) (hcont.intervalIntegrable (m*T) (m*T+T)),
        show (∫ x in (m:ℝ)*T..(m:ℝ)*T+T, f x) = ∫ x in (0:ℝ)..T, f x by exact_mod_cast hstep (m:ℤ)]
      push_cast at ih
      rw [ih]
      ring
    | hn m ih =>
      push_cast at ih ⊢
      have he : (-(m:ℝ)-1)*T+T=-(m:ℝ)*T := by ring
      have hh := hstep (-(m:ℤ)-1)
      push_cast at hh
      rw [he] at hh
      have e := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (hcont.intervalIntegrable 0 ((-(m:ℝ)-1)*T))
        (hcont.intervalIntegrable ((-(m:ℝ)-1)*T) (-(m:ℝ)*T))
      rw [hh,ih] at e
      linear_combination e
  change (∫ θ in (0:ℝ)..(j:ℝ)*T, f θ) = _
  rw [hall,hbase]
  ring

theorem clockwise_cubic_residue_ne (β : ℂ) (hβ : β ≠ 0) {j : ℤ} (hj : j ≠ 0) :
    (∫ θ in (0:ℝ)..-(j:ℝ)*(2*Real.pi), loopIntegrand β θ) ≠ 0 := by
  rw [show -(j:ℝ)*(2*Real.pi)=((-j:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    arbitrary_winding_cubic_residue]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (by exact_mod_cast neg_ne_zero.mpr hj))
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)

end M15.Threshold
