import Manuscript13.EllisGreenConvolution20261127
import Manuscript13.EllisBirman20261124

/-! Scale and shift dependence of the concrete Ellis Green and
Birman--Schwinger integral kernels. Reuse the certified Gram identity. -/
open MeasureTheory Set Filter
namespace Manuscript13.EllisKernelScale20261216
noncomputable section
open Manuscript13.EllisFourier20261124 (potential)
open Manuscript13.EllisBirman20261124 (bsKernel causal diagonal diagonal_mass potential_nonneg)
open Manuscript13.EllisGreenKernel20261127 (green)

theorem potential_dilate (a u c : ℝ) (hc : 0 < c) :
    potential (c*a) (c*u) = potential a u / c^2 := by
  unfold potential
  rw [show (c*u)^2+(c*a)^2=c^2*(u^2+a^2) by ring,mul_pow,mul_pow]
  by_cases h : u^2+a^2=0
  · simp [h]
  · field_simp [hc.ne',h] <;> ring

theorem sqrtPotential_dilate (a u c : ℝ) (hc : 0 < c) :
    Real.sqrt (potential (c*a) (c*u)) = Real.sqrt (potential a u)/c := by
  rw [potential_dilate a u c hc,Real.sqrt_div (potential_nonneg a u),Real.sqrt_sq_eq_abs,abs_of_pos hc]

theorem sqrtPotential_exact (a u : ℝ) (ha : 0 < a) :
    Real.sqrt (potential a u) = a/(u^2+a^2) := by
  unfold potential
  rw [← div_pow,Real.sqrt_sq_eq_abs,abs_of_pos (div_pos ha (by positivity))]

theorem green_origin (k : ℝ) : green k 0 = ((1/(2*k) : ℝ) : ℂ) := by
  simp [green]

theorem green_real (k t : ℝ) : (green k t).im = 0 := by exact Complex.ofReal_im _

theorem green_positive (k t : ℝ) (hk : 0 < k) : 0 < (green k t).re := by
  simp only [green,Complex.ofReal_re]
  positivity

theorem green_norm_exact (k t : ℝ) (hk : 0 < k) :
    ‖green k t‖ = Real.exp (-k*|t|)/(2*k) := by
  rw [green,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem green_radial_decay (k t v : ℝ) (hk : 0 < k) (h : |t| ≤ |v|) :
    ‖green k v‖ ≤ ‖green k t‖ := by
  rw [green_norm_exact k v hk,green_norm_exact k t hk]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr h)])

theorem green_shift_decay (k l t : ℝ) (hk : 0 < k) (h : k ≤ l) :
    ‖green l t‖ ≤ ‖green k t‖ := by
  rw [green_norm_exact l t (hk.trans_le h),green_norm_exact k t hk]
  apply div_le_div₀ (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg t)])
  · positivity
  · linarith

theorem green_dilate (k t c : ℝ) (hc : 0 < c) :
    green (k/c) (c*t) = (c : ℂ)*green k t := by
  unfold green
  rw [← Complex.ofReal_mul,abs_mul,abs_of_pos hc]
  congr 1
  have h : -(k/c)*(c*|t|) = -k*|t| := by field_simp [hc.ne'] <;> ring
  rw [h]
  by_cases hk : k=0
  · simp [hk]
  · field_simp [hc.ne',hk] <;> ring

theorem green_semigroup_radial (k t v : ℝ) (hk : 0 < k) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    green k (t+v) = ((2*k : ℝ) : ℂ)*green k t*green k v := by
  unfold green
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,abs_of_nonneg (add_nonneg ht hv),
    abs_of_nonneg ht,abs_of_nonneg hv]
  congr 1
  rw [show -k*(t+v) = -k*t + -k*v by ring,Real.exp_add]
  field_simp [hk.ne'] <;> ring

theorem green_triangle_lower (k t v : ℝ) (hk : 0 < k) :
    (2*k)*‖green k t‖*‖green k v‖ ≤ ‖green k (t+v)‖ := by
  simp_rw [green_norm_exact k _ hk]
  have h := Real.exp_le_exp.mpr (show -k*|t| + -k*|v| ≤ -k*|t+v| by
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr (abs_add_le t v))])
  rw [Real.exp_add] at h
  apply (le_div_iff₀ (show 0<2*k by positivity)).2
  calc
    _ = Real.exp (-k*|t|)*Real.exp (-k*|v|) := by field_simp [hk.ne'] <;> ring
    _ ≤ _ := h

theorem bsKernel_factor (a k u v : ℝ) (ha : 0 < a) :
    bsKernel a k u v = (a/(u^2+a^2))*(a/(v^2+a^2))*(green k (u-v)).re := by
  unfold bsKernel
  rw [sqrtPotential_exact a u ha,sqrtPotential_exact a v ha]
  rfl

theorem bsKernel_symmetric (a k u v : ℝ) :
    bsKernel a k u v = bsKernel a k v u := by
  unfold bsKernel
  rw [abs_sub_comm u v]
  ring

theorem bsKernel_reflection (a k u v : ℝ) :
    bsKernel a k (-u) (-v) = bsKernel a k u v := by
  unfold bsKernel potential
  rw [show -u - -v = -(u-v) by ring,abs_neg]
  simp

theorem bsKernel_positive (a k u v : ℝ) (ha : 0 < a) (hk : 0 < k) :
    0 < bsKernel a k u v := by
  rw [bsKernel_factor a k u v ha]
  exact mul_pos (mul_pos (by positivity) (by positivity)) (green_positive k _ hk)

theorem bsKernel_dilate (a k u v c : ℝ) (hc : 0 < c) (hk : 0 < k) :
    bsKernel (c*a) (k/c) (c*u) (c*v) = bsKernel a k u v/c := by
  unfold bsKernel
  rw [sqrtPotential_dilate a u c hc,sqrtPotential_dilate a v c hc,
    show c*u-c*v=c*(u-v) by ring,abs_mul,abs_of_pos hc]
  have he : -(k/c)*(c*|u-v|) = -k*|u-v| := by field_simp [hc.ne'] <;> ring
  rw [he]
  field_simp [hc.ne',hk.ne'] <;> ring

theorem causal_dilate (a k u t c : ℝ) (hc : 0 < c) :
    causal (c*a) (k/c) (c*u) (c*t) = causal a k u t/c := by
  unfold causal
  rw [sqrtPotential_dilate a u c hc]
  by_cases h : u<t
  · have hh : c*u<c*t := (mul_lt_mul_iff_right₀ hc).2 h
    rw [if_pos h,if_pos hh]
    have he : -(k/c)*(c*t-c*u) = -k*(t-u) := by field_simp [hc.ne'] <;> ring
    rw [he]
    ring
  · have hh : ¬c*u<c*t := fun hh => h ((mul_lt_mul_iff_right₀ hc).1 hh)
    rw [if_neg hh,if_neg h,zero_div]

theorem bsKernel_diagonal_product (a k u v : ℝ) (hk : 0 < k) :
    bsKernel a k u v^2 = bsKernel a k u u*bsKernel a k v v *
      Real.exp (-2*k*|u-v|) := by
  rw [Manuscript13.EllisBirman20261124.diagonal a k u,Manuscript13.EllisBirman20261124.diagonal a k v]
  unfold bsKernel
  rw [mul_pow,mul_pow,Real.sq_sqrt (potential_nonneg a u),Real.sq_sqrt (potential_nonneg a v),div_pow,pow_two (Real.exp _),← Real.exp_add]
  rw [show -k*|u-v| + -k*|u-v| = -2*k*|u-v| by ring]
  field_simp [hk.ne'] <;> ring

theorem bsKernel_diagonal_bound (a k u v : ℝ) (hk : 0 < k) :
    bsKernel a k u v^2 ≤ bsKernel a k u u*bsKernel a k v v := by
  rw [bsKernel_diagonal_product a k u v hk]
  have h : Real.exp (-2*k*|u-v|) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le (abs_nonneg (u-v))])
  have hp : 0 ≤ bsKernel a k u u*bsKernel a k v v := by
    rw [Manuscript13.EllisBirman20261124.diagonal a k u,Manuscript13.EllisBirman20261124.diagonal a k v]
    exact mul_nonneg (div_nonneg (potential_nonneg a u) (by positivity)) (div_nonneg (potential_nonneg a v) (by positivity))
  simpa using mul_le_mul_of_nonneg_left h hp

theorem bsKernel_origin (a k : ℝ) (ha : 0 < a) :
    bsKernel a k 0 0 = 1/(2*k*a^2) := by
  rw [Manuscript13.EllisBirman20261124.diagonal]
  unfold potential
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add]
  by_cases hk : k=0
  · simp [hk]
  · field_simp [ha.ne',hk] <;> ring

theorem bsKernel_uniform_bound (a k u v : ℝ) (ha : 0 < a) (hk : 0 < k) :
    bsKernel a k u v ≤ 1/(2*k*a^2) := by
  rw [bsKernel_factor a k u v ha]
  have hb (x : ℝ) : a/(x^2+a^2) ≤ 1/a := by
    apply (div_le_div_iff₀ (by positivity : 0<x^2+a^2) ha).2
    nlinarith [sq_nonneg x]
  have hg : (green k (u-v)).re ≤ 1/(2*k) := by
    simp only [green,Complex.ofReal_re]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le (abs_nonneg (u-v))])
  calc
    _ ≤ (1/a)*(1/a)*(1/(2*k)) :=
      mul_le_mul (mul_le_mul (hb u) (hb v) (by positivity) (by positivity)) hg (green_positive k _ hk).le (by positivity)
    _ = _ := by ring

theorem trace_dilation_invariant (a k c : ℝ) (ha : 0 < a) (hk : 0 < k) (hc : 0 < c) :
    (∫ u : ℝ, bsKernel (c*a) (k/c) u u) = ∫ u : ℝ, bsKernel a k u u := by
  rw [diagonal_mass _ _ (mul_pos hc ha) (div_pos hk hc),diagonal_mass a k ha hk]
  field_simp [ha.ne',hk.ne',hc.ne'] <;> ring

theorem trace_shift_ratio (a k l : ℝ) (ha : 0 < a) (hk : 0 < k) (hl : 0 < l) :
    (∫ u : ℝ, bsKernel a l u u) = (k/l)*(∫ u : ℝ, bsKernel a k u u) := by
  rw [diagonal_mass a l ha hl,diagonal_mass a k ha hk]
  field_simp [ha.ne',hk.ne',hl.ne'] <;> ring

theorem trace_scale_ratio (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (∫ u : ℝ, bsKernel b k u u) = (a/b)*(∫ u : ℝ, bsKernel a k u u) := by
  rw [diagonal_mass b k hb hk,diagonal_mass a k ha hk]
  field_simp [ha.ne',hb.ne',hk.ne'] <;> ring

end
end Manuscript13.EllisKernelScale20261216
#print axioms Manuscript13.EllisKernelScale20261216.potential_dilate
#print axioms Manuscript13.EllisKernelScale20261216.sqrtPotential_dilate
#print axioms Manuscript13.EllisKernelScale20261216.sqrtPotential_exact
#print axioms Manuscript13.EllisKernelScale20261216.green_origin
#print axioms Manuscript13.EllisKernelScale20261216.green_real
#print axioms Manuscript13.EllisKernelScale20261216.green_positive
#print axioms Manuscript13.EllisKernelScale20261216.green_norm_exact
#print axioms Manuscript13.EllisKernelScale20261216.green_radial_decay
#print axioms Manuscript13.EllisKernelScale20261216.green_shift_decay
#print axioms Manuscript13.EllisKernelScale20261216.green_dilate
#print axioms Manuscript13.EllisKernelScale20261216.green_semigroup_radial
#print axioms Manuscript13.EllisKernelScale20261216.green_triangle_lower
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_factor
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_symmetric
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_reflection
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_positive
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_dilate
#print axioms Manuscript13.EllisKernelScale20261216.causal_dilate
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_diagonal_product
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_diagonal_bound
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_origin
#print axioms Manuscript13.EllisKernelScale20261216.bsKernel_uniform_bound
#print axioms Manuscript13.EllisKernelScale20261216.trace_dilation_invariant
#print axioms Manuscript13.EllisKernelScale20261216.trace_shift_ratio
#print axioms Manuscript13.EllisKernelScale20261216.trace_scale_ratio
