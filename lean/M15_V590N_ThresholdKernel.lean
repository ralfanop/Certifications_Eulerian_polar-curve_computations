import M15_V590M_WeightedConclusion
import M15_V590J_ContourBoundary

noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Threshold

/-- The Volterra gap with its removable point at zero filled by integration. -/
def gap (q : ℂ) (d : ℝ) : ℂ :=
  (d:ℂ) * ∫ t in (0:ℝ)..1, Complex.exp (2*I*q*(d:ℂ)*(t:ℂ))

theorem gap_zero (d : ℝ) : gap 0 d = (d:ℂ) := by
  simp [gap]

theorem gap_zero_distance (q : ℂ) : gap q 0 = 0 := by simp [gap]

theorem gap_exact {q : ℂ} (hq : q ≠ 0) (d : ℝ) :
    gap q d = I/(2*q)*(1-Complex.exp (2*I*q*(d:ℂ))) := by
  by_cases hd : d = 0
  · simp [hd,gap]
  let C := 2*I*q*(d:ℂ)
  have hC : C ≠ 0 := by dsimp [C]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hq) (by exact_mod_cast hd)
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (C*(t:ℂ))/C) (Complex.exp (C*(t:ℂ))) t := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul C).cexp).div_const C
    convert h using 1; field_simp [hC]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)
  unfold gap
  change (d:ℂ)*(∫ t in (0:ℝ)..1, Complex.exp (C*(t:ℂ))) = _
  rw [he]
  simp only [Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  change (d:ℂ)*(Complex.exp C/C-1/C)=I/(2*q)*(1-Complex.exp C)
  field_simp [hC,hq]
  unfold C
  ring_nf
  simp [I_sq]

theorem exp_norm_le_one {q : ℂ} (hq : 0 ≤ q.im) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
  ‖Complex.exp (2*I*q*(d:ℂ)*(t:ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp]
  have he : (2*I*q*(d:ℂ)*(t:ℂ)).re = -2*q.im*d*t := by simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd) ht

theorem gap_norm {q : ℂ} (hq : 0 ≤ q.im) {d : ℝ} (hd : 0 ≤ d) : ‖gap q d‖ ≤ d := by
  rw [gap,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd]
  have h : ‖∫ t in (0:ℝ)..1, Complex.exp (2*I*q*(d:ℂ)*(t:ℂ))‖ ≤ 1 := by
    have h : ‖∫ t in (0:ℝ)..1, Complex.exp (2*I*q*(d:ℂ)*(t:ℂ))‖ ≤ 1*|1-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      exact exp_norm_le_one hq hd (by have h := ht; rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h; exact h.1.le)
    simpa using h
  simpa using mul_le_mul_of_nonneg_left h hd

theorem gap_cont : Continuous (fun p : ℂ × ℝ => gap p.1 p.2) := by
  unfold gap
  apply Complex.continuous_ofReal.comp continuous_snd |>.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

end M15.Threshold
