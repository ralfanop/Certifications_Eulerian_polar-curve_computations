import Manuscript13.EllisFourierClosure20261129
import Manuscript13.EllisBirman20261124

/-! Concrete closed evaluation and quantitative properties of the actual
Ellis averaged Fourier kernel. Reuses the certified Fourier identity. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisKernelApplications20261216
noncomputable section
open Manuscript13.EllisFourierClosure20261129
open Manuscript13.EllisFourier20261124 (potential)
open Manuscript13.EllisBirman20261124 (bsKernel diagonal)

def profile (x : ℝ) : ℝ := (1+x)*Real.exp (-x)

def averageProfile (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, profile (x*t)

theorem profile_derivative (x : ℝ) :
    HasDerivAt profile (-x*Real.exp (-x)) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
  have hh : HasDerivAt (fun t : ℝ => (1+t)*Real.exp (-t))
      (-(x)*Real.exp (-x)) x := by
    convert h using 1 <;> first | (funext t; change (1+t)*Real.exp (-t) = (1+t)*Real.exp (-t); rfl) | (simp [id_eq]; ring)
  exact hh

theorem profile_antitone : AntitoneOn profile (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
  · exact (by unfold profile; fun_prop : Continuous profile).continuousOn
  · intro x hx
    exact (profile_derivative x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(profile_derivative x).deriv]
    have hx' : 0 ≤ x := by
      have hm := interior_subset hx
      exact hm
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx') (Real.exp_pos _).le

theorem profile_pos (x : ℝ) (hx : 0 ≤ x) : 0 < profile x := by
  unfold profile
  positivity

theorem profile_le_one (x : ℝ) (hx : 0 ≤ x) : profile x ≤ 1 := by
  have h := profile_antitone (show (0:ℝ) ∈ Ici 0 by simp)
    (show x ∈ Ici 0 from hx) hx
  simpa [profile] using h

theorem profile_primitive (x t : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun v : ℝ => -(v+2/x)*Real.exp (-x*v)) (profile (x*t)) t := by
  have h := (((hasDerivAt_id t).add_const (2/x)).neg).mul
    (((hasDerivAt_id t).const_mul (-x)).exp)
  convert h using 1
  · rfl
  · simp [profile,id_eq]
    field_simp [hx] <;> ring

theorem averageProfile_closed (x : ℝ) (hx : x ≠ 0) :
    averageProfile x = 2/x-(1+2/x)*Real.exp (-x) := by
  unfold averageProfile
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => profile_primitive x t hx)
    ((by unfold profile; fun_prop : Continuous (fun t : ℝ => profile (x*t))).intervalIntegrable 0 1)]
  simp <;> ring

theorem averageProfile_zero : averageProfile 0 = 1 := by
  simp [averageProfile,profile]

theorem averageProfile_antitone : AntitoneOn averageProfile (Ici 0) := by
  intro x hx y hy hxy
  unfold averageProfile
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by unfold profile; fun_prop : Continuous (fun t : ℝ => profile (y*t))).intervalIntegrable _ _)
    ((by unfold profile; fun_prop : Continuous (fun t : ℝ => profile (x*t))).intervalIntegrable _ _)
  intro t ht
  exact profile_antitone (show x*t ∈ Ici 0 from mul_nonneg hx ht.1)
    (show y*t ∈ Ici 0 from mul_nonneg hy ht.1)
    (mul_le_mul_of_nonneg_right hxy ht.1)

theorem averageProfile_lower (x : ℝ) (hx : 0 ≤ x) :
    profile x ≤ averageProfile x := by
  have h : (∫ t in (0:ℝ)..1, profile x) ≤ averageProfile x := by
    unfold averageProfile
    apply intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _)
      ((by unfold profile; fun_prop : Continuous (fun t : ℝ => profile (x*t))).intervalIntegrable _ _)
    intro t ht
    exact profile_antitone (show x*t ∈ Ici 0 from mul_nonneg hx ht.1)
      (show x ∈ Ici 0 from hx) (by nlinarith [mul_nonneg hx (sub_nonneg.mpr ht.2)])
  simpa using h

theorem averageProfile_pos (x : ℝ) (hx : 0 ≤ x) : 0 < averageProfile x :=
  (profile_pos x hx).trans_le (averageProfile_lower x hx)

theorem averageProfile_upper (x : ℝ) (hx : 0 ≤ x) : averageProfile x ≤ 1 := by
  rw [← averageProfile_zero]
  exact averageProfile_antitone (show (0:ℝ) ∈ Ici 0 by simp) hx hx

theorem kernel_profile (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q = Real.pi/(2*a)*averageProfile (a*|q|) := by
  rw [averagedKernel_eq_closed a q ha]
  unfold averageProfile
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t := by
    have hh : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    exact hh.1
  change Real.pi/(2*a)*(1+a*|t*q|)*Real.exp (-a*|t*q|) = Real.pi/(2*a)*profile (a*|q| *t)
  rw [abs_mul,abs_of_nonneg ht']
  unfold profile
  ring_nf

theorem kernel_origin (a : ℝ) (ha : 0 < a) : averagedKernel a 0 = Real.pi/(2*a) := by
  rw [kernel_profile a 0 ha,abs_zero,mul_zero,averageProfile_zero,mul_one]

theorem kernel_strict_positive (a q : ℝ) (ha : 0 < a) :
    0 < averagedKernel a q := by
  rw [kernel_profile a q ha]
  exact mul_pos (by positivity) (averageProfile_pos _ (by positivity))

theorem kernel_upper (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q ≤ averagedKernel a 0 := by
  rw [kernel_profile a q ha,kernel_origin a ha]
  simpa using mul_le_mul_of_nonneg_left (averageProfile_upper (a*|q|) (by positivity))
    (show 0 ≤ Real.pi/(2*a) by positivity)

theorem kernel_radial_antitone (a p q : ℝ) (ha : 0 < a) (hpq : |p| ≤ |q|) :
    averagedKernel a q ≤ averagedKernel a p := by
  rw [kernel_profile a q ha,kernel_profile a p ha]
  exact mul_le_mul_of_nonneg_left
    (averageProfile_antitone (show a*|p| ∈ Ici 0 by exact mul_nonneg ha.le (abs_nonneg _))
      (show a*|q| ∈ Ici 0 by exact mul_nonneg ha.le (abs_nonneg _)) (mul_le_mul_of_nonneg_left hpq ha.le)) (by positivity)

theorem kernel_scale (a c q : ℝ) (ha : 0 < a) (hc : 0 < c) :
    c * averagedKernel (a*c) (q/c) = averagedKernel a q := by
  rw [kernel_profile _ _ (mul_pos ha hc),kernel_profile a q ha,abs_div,abs_of_pos hc]
  have h : a*c*(|q|/c) = a*|q| := by field_simp [hc.ne'] <;> ring
  rw [h]
  field_simp [ha.ne',hc.ne'] <;> ring

theorem kernel_closed_nonzero (a q : ℝ) (ha : 0 < a) (hq : q ≠ 0) :
    averagedKernel a q = Real.pi/(2*a)*
      (2/(a*|q|)-(1+2/(a*|q|))*Real.exp (-(a*|q|))) := by
  rw [kernel_profile a q ha,averageProfile_closed _ (mul_ne_zero ha.ne' (abs_ne_zero.mpr hq))]

end
end Manuscript13.EllisKernelApplications20261216
#print axioms Manuscript13.EllisKernelApplications20261216.profile
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile
#print axioms Manuscript13.EllisKernelApplications20261216.profile_derivative
#print axioms Manuscript13.EllisKernelApplications20261216.profile_antitone
#print axioms Manuscript13.EllisKernelApplications20261216.profile_pos
#print axioms Manuscript13.EllisKernelApplications20261216.profile_le_one
#print axioms Manuscript13.EllisKernelApplications20261216.profile_primitive
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_closed
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_zero
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_antitone
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_lower
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_pos
#print axioms Manuscript13.EllisKernelApplications20261216.averageProfile_upper
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_profile
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_origin
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_strict_positive
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_upper
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_radial_antitone
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_scale
#print axioms Manuscript13.EllisKernelApplications20261216.kernel_closed_nonzero
