import Manuscript13.EllisKernelApplications20261216
/-! Quantitative near-origin and far-field bounds for the actual averaged Ellis profile. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisProfileDeficit20261217
noncomputable section
open Manuscript13.EllisKernelApplications20261216
open Manuscript13.EllisFourierClosure20261129 (averagedKernel)

def deficit (x : ℝ) : ℝ := 1-averageProfile x

theorem deficit_zero : deficit 0 = 0 := by simp [deficit,averageProfile_zero]

theorem deficit_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ deficit x :=
  sub_nonneg.mpr (averageProfile_upper x hx)

theorem deficit_lt_one (x : ℝ) (hx : 0 ≤ x) : deficit x < 1 := by
  unfold deficit
  linarith [averageProfile_pos x hx]

theorem deficit_mono : MonotoneOn deficit (Ici 0) := by
  intro x hx y hy hxy
  unfold deficit
  linarith [averageProfile_antitone hx hy hxy]

theorem profile_deficit_bound (x : ℝ) (hx : 0 ≤ x) :
    1-profile x ≤ x^2 := by
  unfold profile
  have h := Real.add_one_le_exp (-x)
  have hh := mul_le_mul_of_nonneg_left (show 1-x ≤ Real.exp (-x) by linarith) (show 0 ≤ 1+x by linarith)
  nlinarith

theorem deficit_quadratic (x : ℝ) (hx : 0 ≤ x) : deficit x ≤ x^2 := by
  unfold deficit
  linarith [averageProfile_lower x hx,profile_deficit_bound x hx]

theorem profile_deficit_integral (x : ℝ) (hx : 0 ≤ x) :
    deficit x = ∫ t in (0:ℝ)..1, (1-profile (x*t)) := by
  rw [deficit,averageProfile,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((by unfold profile; fun_prop : Continuous (fun t : ℝ => profile (x*t))).intervalIntegrable _ _)]
  simp

theorem deficit_sharper_quadratic (x : ℝ) (hx : 0 ≤ x) :
    deficit x ≤ x^2/3 := by
  rw [profile_deficit_integral x hx]
  have h : (∫ t in (0:ℝ)..1, (1-profile (x*t))) ≤ ∫ t in (0:ℝ)..1, x^2*t^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by unfold profile; fun_prop : Continuous (fun t : ℝ => 1-profile (x*t))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => x^2*t^2)).intervalIntegrable _ _)
    intro t ht
    have hh := profile_deficit_bound (x*t) (mul_nonneg hx ht.1)
    nlinarith only [hh,show (x*t)^2=x^2*t^2 by ring]
  rw [intervalIntegral.integral_const_mul,integral_pow] at h
  norm_num at h
  linarith

theorem averageProfile_far_upper (x : ℝ) (hx : 0 < x) :
    averageProfile x ≤ 2/x := by
  rw [averageProfile_closed x hx.ne']
  have h : 0 ≤ (1+2/x)*Real.exp (-x) := by positivity
  linarith

theorem averageProfile_far_error (x : ℝ) (hx : 0 < x) :
    2/x-averageProfile x = (1+2/x)*Real.exp (-x) := by
  rw [averageProfile_closed x hx.ne']
  ring

theorem averageProfile_far_relative (x : ℝ) (hx : 0 < x) :
    2-x*averageProfile x = (x+2)*Real.exp (-x) := by
  rw [averageProfile_closed x hx.ne']
  field_simp [hx.ne'] <;> ring

theorem averageProfile_far_relative_pos (x : ℝ) (hx : 0 < x) :
    0 < 2-x*averageProfile x := by
  rw [averageProfile_far_relative x hx]
  positivity

theorem kernel_deficit_identity (a q : ℝ) (ha : 0 < a) :
    averagedKernel a 0-averagedKernel a q = Real.pi/(2*a)*deficit (a*|q|) := by
  rw [kernel_origin a ha,kernel_profile a q ha]
  unfold deficit
  ring

theorem kernel_deficit_bound (a q : ℝ) (ha : 0 < a) :
    averagedKernel a 0-averagedKernel a q ≤ Real.pi*a*q^2/6 := by
  rw [kernel_deficit_identity a q ha]
  calc
    _ ≤ Real.pi/(2*a)*((a*|q|)^2/3) :=
      mul_le_mul_of_nonneg_left (deficit_sharper_quadratic _ (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow,sq_abs]; field_simp [ha.ne'] <;> ring

theorem kernel_local_lower (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q ≥ Real.pi/(2*a)-Real.pi*a*q^2/6 := by
  have h := kernel_deficit_bound a q ha
  rw [kernel_origin a ha] at h
  linarith

theorem kernel_far_upper (a q : ℝ) (ha : 0 < a) (hq : q ≠ 0) :
    averagedKernel a q ≤ Real.pi/(a^2*|q|) := by
  rw [kernel_profile a q ha]
  calc
    _ ≤ Real.pi/(2*a)*(2/(a*|q|)) := mul_le_mul_of_nonneg_left
      (averageProfile_far_upper _ (mul_pos ha (abs_pos.mpr hq))) (by positivity)
    _ = _ := by field_simp [ha.ne',abs_ne_zero.mpr hq] <;> ring

theorem kernel_near_relative (a q : ℝ) (ha : 0 < a) :
    1-(a*q)^2/3 ≤ averagedKernel a q/(averagedKernel a 0) := by
  rw [kernel_origin a ha,kernel_profile a q ha]
  have h : Real.pi/(2*a) ≠ 0 := (show 0 < Real.pi/(2*a) by positivity).ne'
  rw [mul_comm (Real.pi/(2*a)),mul_div_cancel_right₀ _ h]
  have hh := deficit_sharper_quadratic (a*|q|) (by positivity)
  unfold deficit at hh
  rw [mul_pow,sq_abs] at hh
  nlinarith only [hh,show (a*q)^2=a^2*q^2 by ring]

theorem kernel_far_relative (a q : ℝ) (ha : 0 < a) (hq : q ≠ 0) :
    2-(a*|q|)*(averagedKernel a q/averagedKernel a 0) =
      (a*|q|+2)*Real.exp (-(a*|q|)) := by
  rw [kernel_origin a ha,kernel_profile a q ha]
  rw [mul_comm (Real.pi/(2*a)),mul_div_cancel_right₀ _ (show Real.pi/(2*a) ≠ 0 by positivity)]
  exact averageProfile_far_relative _ (mul_pos ha (abs_pos.mpr hq))

theorem kernel_half_lower (a q : ℝ) (ha : 0 < a) (h : |a*q| ≤ 1) :
    (2/3)*averagedKernel a 0 ≤ averagedKernel a q := by
  have hh := kernel_near_relative a q ha
  have hsq : (a*q)^2 ≤ 1 := by nlinarith [sq_abs (a*q),mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+|a*q| by positivity)]
  have h0 : 0 < averagedKernel a 0 := kernel_strict_positive a 0 ha
  apply (le_div_iff₀ h0).mp
  linarith

theorem deficit_even_frequency (a q : ℝ) : deficit (a*|-q|) = deficit (a*|q|) := by rw [abs_neg]

theorem deficit_scale_frequency (a q c : ℝ) (hc : 0 < c) :
    deficit (a*c*|q/c|) = deficit (a*|q|) := by
  rw [abs_div,abs_of_pos hc]
  congr 1
  field_simp [hc.ne'] <;> ring

theorem profile_origin_lower (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ averageProfile x := by
  apply le_trans _ (averageProfile_lower x hx)
  unfold profile
  nlinarith [mul_nonneg hx (Real.exp_pos (-x)).le]

theorem kernel_exponential_lower (a q : ℝ) (ha : 0 < a) :
    Real.pi/(2*a)*Real.exp (-(a*|q|)) ≤ averagedKernel a q := by
  rw [kernel_profile a q ha]
  exact mul_le_mul_of_nonneg_left (profile_origin_lower _ (by positivity)) (by positivity)

theorem kernel_local_bracket (a q : ℝ) (ha : 0 < a) :
    0 ≤ averagedKernel a 0-averagedKernel a q ∧
      averagedKernel a 0-averagedKernel a q ≤ Real.pi*a*q^2/6 :=
  ⟨sub_nonneg.mpr (kernel_upper a q ha),kernel_deficit_bound a q ha⟩
end
end Manuscript13.EllisProfileDeficit20261217
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_zero
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_nonneg
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_lt_one
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_mono
#print axioms Manuscript13.EllisProfileDeficit20261217.profile_deficit_bound
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_quadratic
#print axioms Manuscript13.EllisProfileDeficit20261217.profile_deficit_integral
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_sharper_quadratic
#print axioms Manuscript13.EllisProfileDeficit20261217.averageProfile_far_upper
#print axioms Manuscript13.EllisProfileDeficit20261217.averageProfile_far_error
#print axioms Manuscript13.EllisProfileDeficit20261217.averageProfile_far_relative
#print axioms Manuscript13.EllisProfileDeficit20261217.averageProfile_far_relative_pos
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_deficit_identity
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_deficit_bound
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_local_lower
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_far_upper
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_near_relative
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_far_relative
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_half_lower
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_even_frequency
#print axioms Manuscript13.EllisProfileDeficit20261217.deficit_scale_frequency
#print axioms Manuscript13.EllisProfileDeficit20261217.profile_origin_lower
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_exponential_lower
#print axioms Manuscript13.EllisProfileDeficit20261217.kernel_local_bracket
