import Manuscript13.EllisFourierClosure20261129
import Manuscript13.EllisBronnikov20261124

/-! Normalized finite covariance of the actual averaged Ellis kernel;
applications to shifted sampling, weighted observations and two-point
principal minors. Positive definiteness is imported from the certified
integral calculation. -/
open MeasureTheory Set
open scoped BigOperators Matrix
namespace Manuscript13.EllisFiniteCovariance20261216
noncomputable section
open Manuscript13.EllisFourierClosure20261129
open Manuscript13.EllisFourier20261124 (potentialTransform)

def correlation (a q : ℝ) : ℝ := (2*a/Real.pi)*averagedKernel a q

theorem correlation_origin (a : ℝ) (ha : 0 < a) : correlation a 0 = 1 := by
  unfold correlation
  rw [averagedKernel_eq_closed a 0 ha]
  simp
  field_simp [ha.ne',Real.pi_ne_zero] <;> ring

theorem correlation_even (a q : ℝ) : correlation a (-q) = correlation a q := by
  simp only [correlation,averagedKernel_even]

theorem correlation_integral (a q : ℝ) (ha : 0 < a) :
    correlation a q = ∫ t in (0:ℝ)..1, (1+a*|q| *t)*Real.exp (-(a*|q| *t)) := by
  unfold correlation
  rw [averagedKernel_eq_closed a q ha,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t := (show t ∈ Icc (0:ℝ) 1 by simpa using ht).1
  change (2*a/Real.pi)*(Real.pi/(2*a)*(1+a*|t*q|)*Real.exp (-a*|t*q|)) = _
  rw [abs_mul,abs_of_nonneg ht']
  have he : -a*(t*|q|) = -(a*|q| *t) := by ring
  rw [he]
  field_simp [ha.ne',Real.pi_ne_zero] <;> ring

theorem correlation_closed (a q : ℝ) (ha : 0 < a) (hq : q ≠ 0) :
    correlation a q = (2-(2+a*|q|)*Real.exp (-(a*|q|)))/(a*|q|) := by
  rw [correlation_integral a q ha]
  simpa only [neg_mul] using Manuscript13.EllisBronnikov20261124.actual_average_integral (a*|q|) (mul_ne_zero ha.ne' (abs_ne_zero.mpr hq))

theorem correlation_scale (a q k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    correlation (a*k) (q/k) = correlation a q := by
  rw [correlation_integral _ _ (mul_pos ha hk),correlation_integral a q ha,abs_div,abs_of_pos hk]
  rw [show a*k*(|q|/k)=a*|q| by field_simp [hk.ne'] <;> ring]

theorem correlation_nonneg (a q : ℝ) (ha : 0 < a) : 0 ≤ correlation a q := by
  rw [correlation_integral a q ha]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_nonneg (by nlinarith [mul_nonneg (mul_nonneg ha.le (abs_nonneg q)) ht.1]) (Real.exp_pos _).le

theorem correlation_le_one (a q : ℝ) (ha : 0 < a) : correlation a q ≤ 1 := by
  rw [correlation_integral a q ha]
  have h : (∫ t in (0:ℝ)..1, (1+a*|q| *t)*Real.exp (-(a*|q| *t))) ≤ ∫ t in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous (fun t : ℝ => (1+a*|q| *t)*Real.exp (-(a*|q| *t)))).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t ht
    have he := Real.add_one_le_exp (a*|q| *t)
    have hp := Real.exp_pos (-(a*|q| *t))
    calc
      _ ≤ Real.exp (a*|q| *t)*Real.exp (-(a*|q| *t)) := mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa using h

def covariance {ι : Type*} (a : ℝ) (p : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => (correlation a (p i-p j) : ℂ)

theorem covariance_diag {ι : Type*} (a : ℝ) (ha : 0 < a) (p : ι → ℝ) (i : ι) :
    covariance a p i i = 1 := by simp [covariance,correlation_origin a ha]

theorem covariance_hermitian {ι : Type*} (a : ℝ) (p : ι → ℝ) :
    (covariance a p)ᴴ = covariance a p := by
  ext i j
  change star (↑(correlation a (p j-p i)) : ℂ) = (correlation a (p i-p j) : ℂ)
  rw [show star (↑(correlation a (p j-p i)) : ℂ) = (↑(correlation a (p j-p i)) : ℂ) from Complex.conj_ofReal _,show p j-p i=-(p i-p j) by ring,correlation_even]

theorem covariance_translation {ι : Type*} (a : ℝ) (p : ι → ℝ) (h : ℝ) :
    covariance a (fun i => p i+h) = covariance a p := by
  ext i j
  unfold covariance
  rw [show p i+h-(p j+h)=p i-p j by ring]

theorem covariance_reflection {ι : Type*} (a : ℝ) (p : ι → ℝ) :
    covariance a (fun i => -p i) = covariance a p := by
  ext i j
  unfold covariance
  rw [show -p i- -p j=-(p i-p j) by ring,correlation_even]

theorem covariance_scale {ι : Type*} (a k : ℝ) (ha : 0 < a) (hk : 0 < k) (p : ι → ℝ) :
    covariance (a*k) (fun i => p i/k) = covariance a p := by
  ext i j
  unfold covariance
  rw [← sub_div,correlation_scale a _ k ha hk]

theorem covariance_entry_bound {ι : Type*} (a : ℝ) (ha : 0 < a) (p : ι → ℝ) (i j : ι) :
    ‖covariance a p i j‖ ≤ 1 := by
  unfold covariance
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (correlation_nonneg a _ ha)]
  exact correlation_le_one a _ ha

def covarianceEnergy {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) : ℂ :=
  ∑ i ∈ F, ∑ j ∈ F, star (v i)*v j*covariance a p i j

theorem energy_scale_identity {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    covarianceEnergy F a p v = ((2*a/Real.pi : ℝ) : ℂ) *
      (∑ i ∈ F, ∑ j ∈ F, star (v i)*v j*(averagedKernel a (p i-p j) : ℂ)) := by
  unfold covarianceEnergy covariance correlation
  simp only [Finset.mul_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem energy_real {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    (covarianceEnergy F a p v).im = 0 := by
  rw [energy_scale_identity]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,complex_averaged_gram_real F v p a]
  ring

theorem energy_nonnegative {ι : Type*} (F : Finset ι) (a : ℝ) (ha : 0 < a) (p : ι → ℝ) (v : ι → ℂ) :
    0 ≤ (covarianceEnergy F a p v).re := by
  rw [energy_scale_identity]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) (complex_averaged_gram_re F v p a ha)

theorem energy_translation {ι : Type*} (F : Finset ι) (a h : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    covarianceEnergy F a (fun i => p i+h) v = covarianceEnergy F a p v := by
  unfold covarianceEnergy
  rw [covariance_translation a p h]

theorem energy_reflection {ι : Type*} (F : Finset ι) (a : ℝ) (p : ι → ℝ) (v : ι → ℂ) :
    covarianceEnergy F a (fun i => -p i) v = covarianceEnergy F a p v := by
  unfold covarianceEnergy
  rw [covariance_reflection a p]

theorem energy_scaling {ι : Type*} (F : Finset ι) (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (p : ι → ℝ) (v : ι → ℂ) :
    covarianceEnergy F (a*k) (fun i => p i/k) v = covarianceEnergy F a p v := by
  unfold covarianceEnergy
  rw [covariance_scale a k ha hk p]

theorem covariance_trace {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a) (p : ι → ℝ) :
    Matrix.trace (covariance a p) = (Fintype.card ι : ℂ) := by
  unfold Matrix.trace
  simp [covariance_diag a ha p]

theorem two_point_minor (a q : ℝ) (ha : 0 < a) :
    0 ≤ 1-correlation a q^2 := by
  nlinarith [correlation_nonneg a q ha,correlation_le_one a q ha,
    mul_nonneg (sub_nonneg.mpr (correlation_le_one a q ha)) (show 0 ≤ 1+correlation a q by linarith [correlation_nonneg a q ha])]

theorem energy_weighted {ι : Type*} (F : Finset ι) (a : ℝ) (ha : 0 < a)
    (p : ι → ℝ) (w : ι → ℝ) (v : ι → ℂ) :
    0 ≤ (covarianceEnergy F a p (fun i => (w i : ℂ)*v i)).re :=
  energy_nonnegative F a ha p _

end
end Manuscript13.EllisFiniteCovariance20261216
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_origin
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_even
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_integral
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_closed
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_scale
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_nonneg
#print axioms Manuscript13.EllisFiniteCovariance20261216.correlation_le_one
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_diag
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_hermitian
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_translation
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_reflection
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_scale
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_entry_bound
#print axioms Manuscript13.EllisFiniteCovariance20261216.covarianceEnergy
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_scale_identity
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_real
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_nonnegative
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_translation
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_reflection
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_scaling
#print axioms Manuscript13.EllisFiniteCovariance20261216.covariance_trace
#print axioms Manuscript13.EllisFiniteCovariance20261216.two_point_minor
#print axioms Manuscript13.EllisFiniteCovariance20261216.energy_weighted
