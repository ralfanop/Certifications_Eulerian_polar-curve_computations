import M15_V590O_ModelLog

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology MeasureTheory intervalIntegral Complex
open scoped Interval
namespace M15.Threshold

def imaginaryWave (s : ℝ) : ℂ := (s:ℂ)*I/2

theorem imaginaryWave_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (imaginaryWave s).im := by
  unfold imaginaryWave
  simp [Complex.div_ofReal_im,Complex.mul_im,hs]; positivity

def laplaceGap (s d : ℝ) := ∫ u in (0:ℝ)..d, Real.exp (-s*u)

theorem gap_imaginary (s d : ℝ) : gap (imaginaryWave s) d = (laplaceGap s d:ℂ) := by
  unfold gap imaginaryWave laplaceGap
  have h (t : ℝ) : 2*I*((s:ℂ)*I/2)*(d:ℂ)*(t:ℂ) = ((-s*(d*t):ℝ):ℂ) := by
    push_cast
    calc
      _ = (I*I)*((s:ℂ)*(d:ℂ)*(t:ℂ)) := by ring
      _ = _ := by rw [I_mul_I]; ring
  simp_rw [h,← Complex.ofReal_exp]
  rw [intervalIntegral.integral_ofReal,← Complex.ofReal_mul]
  congr 1
  exact intervalIntegral.mul_integral_comp_mul_left (f:=fun u : ℝ => Real.exp (-s*u)) (a:=0) (b:=1) d |>.trans (by simp)

theorem laplaceGap_remainder (s d : ℝ) :
    laplaceRemainder s d = laplaceGap s d-d+s*d^2/2 := by
  unfold laplaceRemainder laplaceGap
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u)-1)).intervalIntegrable 0 d)
    ((by fun_prop : Continuous (fun u : ℝ => s*u)).intervalIntegrable 0 d),
    intervalIntegral.integral_sub ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u))).intervalIntegrable 0 d)
      intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  simp; ring

theorem laplaceGap_nonneg (s : ℝ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ laplaceGap s d :=
  intervalIntegral.integral_nonneg hd (fun _ _ => (Real.exp_pos _).le)

theorem laplaceGap_antitone {s t d : ℝ} (hst : s ≤ t) (hd : 0 ≤ d) :
    laplaceGap t d ≤ laplaceGap s d := by
  apply intervalIntegral.integral_mono_on hd
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-t*u))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u))).intervalIntegrable _ _
  intro u hu
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) hu.1

theorem laplaceGap_convex_difference (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ laplaceGap 0 d-2*laplaceGap s d+laplaceGap (2*s) d := by
  have h : (∫ u in (0:ℝ)..d, (1-Real.exp (-s*u))^2) =
      laplaceGap 0 d-2*laplaceGap s d+laplaceGap (2*s) d := by
    have he (u : ℝ) : (1-Real.exp (-s*u))^2 = Real.exp (-(0:ℝ)*u)-2*Real.exp (-s*u)+Real.exp (-(2*s)*u) := by
      rw [show -(2*s)*u=(-s*u)+(-s*u) by ring,Real.exp_add]; simp; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(0:ℝ)*u)-2*Real.exp (-s*u))).intervalIntegrable 0 d)
      ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(2*s)*u))).intervalIntegrable 0 d),
      intervalIntegral.integral_sub ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(0:ℝ)*u))).intervalIntegrable 0 d)
      ((by fun_prop : Continuous (fun u : ℝ => 2*Real.exp (-s*u))).intervalIntegrable 0 d),
      intervalIntegral.integral_const_mul]
    rfl
  rw [← h]
  exact intervalIntegral.integral_nonneg hd (fun _ _ => sq_nonneg _)

theorem laplaceGap_second_lower {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (h : s*d ≤ 1/2) :
    s^2*d^3/6 ≤ laplaceGap 0 d-2*laplaceGap s d+laplaceGap (2*s) d := by
  have h0 : laplaceGap 0 d=d := by simp [laplaceGap]
  have h1 := laplaceRemainder_quadratic_upper hs hd
  have h2 := laplaceRemainder_cubic_lower (show 0 ≤ 2*s by positivity) hd
  rw [laplaceGap_remainder] at h1 h2
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ s^2*d^3 by positivity)
  nlinarith [h0,hh]

end M15.Threshold
