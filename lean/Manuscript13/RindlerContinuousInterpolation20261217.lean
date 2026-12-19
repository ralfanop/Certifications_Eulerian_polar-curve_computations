import Manuscript13.RindlerBandOperators20261216
/-! Real-parameter interpolation of the concrete integer Rindler monodromy
on the actual angular band, with local operator-norm stability. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Manuscript13.RindlerContinuousInterpolation20261217
noncomputable section
open Manuscript13.MellinRindler20261124 (band multiplier)
open Manuscript13.MellinL2LogJacobian20261124 (bandMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.RindlerBandOperators20261216

def realMultiplier (t x : ℝ) : ℝ := Real.exp (-(2*Real.pi*t*x))

theorem realMultiplier_cast (n : ℤ) (x : ℝ) : realMultiplier n x=multiplier n x := rfl

theorem realMultiplier_add (t u x : ℝ) :
    realMultiplier (t+u) x=realMultiplier t x*realMultiplier u x := by
  unfold realMultiplier
  rw [← Real.exp_add]
  congr 1
  ring

theorem realMultiplier_zero (x : ℝ) : realMultiplier 0 x=1 := by simp [realMultiplier]

theorem realMultiplier_positive (t x : ℝ) : 0<realMultiplier t x := Real.exp_pos _

theorem realMultiplier_bound (t x : ℝ) (hx : x∈band) :
    realMultiplier t x≤Real.exp (Real.pi*|t|) := by
  change -(1/2:ℝ)≤x ∧ x≤1/2 at hx
  unfold realMultiplier
  apply Real.exp_le_exp.mpr
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le ht) (show 0≤x+1/2 by linarith [hx.1])]
  · rw [abs_of_nonpos (le_of_not_ge ht)]
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr (le_of_not_ge ht))) (show 0≤1/2-x by linarith [hx.2])]

theorem realMultiplier_lower (t x : ℝ) (hx : x∈band) :
    Real.exp (-(Real.pi*|t|))≤realMultiplier t x := by
  have h := realMultiplier_bound (-t) x hx
  unfold realMultiplier at *
  rw [abs_neg] at h
  apply Real.exp_le_exp.mpr
  have he := Real.exp_le_exp.mp h
  linarith only [he]

theorem realMultiplier_ae_bound (t : ℝ) :
    ∀ᵐ x ∂bandMeasure, ‖(realMultiplier t x:ℂ)‖≤Real.exp (Real.pi*|t|) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (realMultiplier_positive t x)]
  exact realMultiplier_bound t x hx

def realRindler (t : ℝ) : BandH →L[ℂ] BandH :=
  mulOperator (fun x => (realMultiplier t x:ℂ)) (by unfold realMultiplier; fun_prop)
    (Real.exp (Real.pi*|t|)) (Real.exp_pos _).le (realMultiplier_ae_bound t)

theorem realRindler_ae (t : ℝ) (f : BandH) :
    (fun x=>realRindler t f x)=ᵐ[bandMeasure](fun x=>(realMultiplier t x:ℂ)*f x) :=
  mulOperator_ae _ _ _ _ _ f

theorem realRindler_integer (n : ℤ) : realRindler n=rindlerOperator n := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [realRindler_ae n f,rindlerOperator_ae n f] with x h1 h2
  rw [h1,h2,realMultiplier_cast]

theorem realRindler_zero (f : BandH) : realRindler 0 f=f := by
  apply Lp.ext
  filter_upwards [realRindler_ae 0 f] with x hx
  rw [hx,realMultiplier_zero]
  simp

theorem realRindler_add (t u : ℝ) (f : BandH) :
    realRindler (t+u) f=realRindler t (realRindler u f) := by
  apply Lp.ext
  filter_upwards [realRindler_ae (t+u) f,realRindler_ae t (realRindler u f),realRindler_ae u f] with x h1 h2 h3
  rw [h1,h2,h3,realMultiplier_add,Complex.ofReal_mul,mul_assoc]

theorem realRindler_inverse (t : ℝ) (f : BandH) : realRindler (-t) (realRindler t f)=f := by
  rw [← realRindler_add,neg_add_cancel,realRindler_zero]

def realRindlerEquiv (t : ℝ) : BandH ≃L[ℂ] BandH where
  toLinearEquiv :=
    { toLinearMap := (realRindler t).toLinearMap
      invFun := realRindler (-t)
      left_inv := realRindler_inverse t
      right_inv := by intro f; simpa using realRindler_inverse (-t) f }
  continuous_toFun := (realRindler t).continuous
  continuous_invFun := (realRindler (-t)).continuous

theorem realRindler_norm_bound (t : ℝ) : ‖realRindler t‖≤Real.exp (Real.pi*|t|) :=
  mulOperator_norm_le _ _ _ _ _

theorem realRindler_vector_upper (t : ℝ) (f : BandH) :
    ‖realRindler t f‖≤Real.exp (Real.pi*|t|)*‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (realRindler_norm_bound t) (norm_nonneg _))

theorem realRindler_vector_lower (t : ℝ) (f : BandH) :
    Real.exp (-(Real.pi*|t|))*‖f‖≤‖realRindler t f‖ := by
  have h := realRindler_vector_upper (-t) (realRindler t f)
  rw [realRindler_inverse,abs_neg] at h
  rw [Real.exp_neg,inv_mul_eq_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)

theorem realRindler_integer_power (n : ℤ) (k : ℕ) (f : BandH) :
    ((realRindler (n:ℝ))^k) f=realRindler ((k:ℝ)*(n:ℝ)) f := by
  rw [realRindler_integer,rindler_power]
  rw [← realRindler_integer]
  push_cast
  rfl

theorem realMultiplier_log (t x : ℝ) : Real.log (realMultiplier t x)=-(2*Real.pi*t*x) := by
  rw [realMultiplier,Real.log_exp]

theorem realMultiplier_derivative (t x : ℝ) :
    HasDerivAt (fun u:ℝ=>realMultiplier u x) ((-2*Real.pi*x)*realMultiplier t x) t := by
  have h := (((hasDerivAt_id t).const_mul (-2*Real.pi)).mul_const x).exp
  have he : (fun u : ℝ => Real.exp (-2 * Real.pi * id u * x)) = (fun u : ℝ => realMultiplier u x) := by
    funext u
    simp only [id_eq,realMultiplier]
    congr 1
    ring
  rw [he] at h
  convert h using 1 <;> simp only [id_eq,realMultiplier] <;> ring

theorem realMultiplier_local_deriv_bound (t x R : ℝ) (hR : 0≤R) (ht : |t|≤R) (hx : x∈band) :
    |deriv (fun u:ℝ=>realMultiplier u x) t|≤Real.pi*Real.exp (Real.pi*R) := by
  rw [(realMultiplier_derivative t x).deriv,abs_mul,abs_of_pos (realMultiplier_positive t x)]
  have hx' : |x|≤1/2 := abs_le.mpr hx
  have h1 : |-2*Real.pi*x|≤Real.pi := by
    rw [abs_mul,show |-2*Real.pi|=2*Real.pi by rw [abs_of_nonpos (by linarith [Real.pi_pos] : -2*Real.pi≤0)]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left hx' (show 0≤2*Real.pi by positivity)]
  have h2 := (realMultiplier_bound t x hx).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht Real.pi_pos.le))
  exact mul_le_mul h1 h2 (realMultiplier_positive t x).le Real.pi_pos.le

theorem realMultiplier_local_lipschitz (t u x R : ℝ) (hR : 0≤R) (ht : |t|≤R) (hu : |u|≤R) (hx : x∈band) :
    |realMultiplier t x-realMultiplier u x|≤Real.pi*Real.exp (Real.pi*R)*|t-u| := by
  have h : ∀ v∈Icc (-R) R, ‖deriv (fun w:ℝ=>realMultiplier w x) v‖≤Real.pi*Real.exp (Real.pi*R) := by
    intro v hv
    simpa only [Real.norm_eq_abs] using realMultiplier_local_deriv_bound v x R hR (abs_le.mpr hv) hx
  have hc : Differentiable ℝ (fun w:ℝ=>realMultiplier w x) := fun v=>(realMultiplier_derivative v x).differentiableAt
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (fun v _ => (hc v)) h (convex_Icc (-R) R) (abs_le.mp hu) (abs_le.mp ht)
  simpa only [Real.norm_eq_abs] using he

theorem realRindler_local_difference (t u R : ℝ) (hR : 0≤R) (ht : |t|≤R) (hu : |u|≤R) :
    ‖realRindler t-realRindler u‖≤Real.pi*Real.exp (Real.pi*R)*|t-u| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖realRindler t f-realRindler u f‖≤_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,realRindler_ae t f,realRindler_ae u f,
    Lp.coeFn_sub (realRindler t f) (realRindler u f)] with x hx h1 h2 h3
  rw [h3]
  change ‖realRindler t f x-realRindler u f x‖≤_
  rw [h1,h2,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (realMultiplier_local_lipschitz t u x R hR ht hu hx) (norm_nonneg _)

theorem realRindler_local_vector_difference (t u R : ℝ) (hR : 0≤R) (ht : |t|≤R) (hu : |u|≤R) (f : BandH) :
    ‖realRindler t f-realRindler u f‖≤(Real.pi*Real.exp (Real.pi*R)*|t-u|)*‖f‖ :=
  (ContinuousLinearMap.le_opNorm (realRindler t-realRindler u) f).trans
    (mul_le_mul_of_nonneg_right (realRindler_local_difference t u R hR ht hu) (norm_nonneg _))
end
end Manuscript13.RindlerContinuousInterpolation20261217
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_cast
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_add
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_zero
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_positive
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_bound
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_lower
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_ae_bound
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_ae
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_integer
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_zero
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_add
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_inverse
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindlerEquiv
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_norm_bound
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_vector_upper
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_vector_lower
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_integer_power
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_log
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_derivative
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_local_deriv_bound
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realMultiplier_local_lipschitz
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_local_difference
#print axioms Manuscript13.RindlerContinuousInterpolation20261217.realRindler_local_vector_difference
