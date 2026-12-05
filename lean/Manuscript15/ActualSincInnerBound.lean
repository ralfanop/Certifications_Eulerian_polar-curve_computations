import Mathlib
import Manuscript15.LogSincSeries
import Manuscript15.LogCoeffMajorant
import Manuscript15.InnerGaussianRemainder

noncomputable section
open Finset Set MeasureTheory
open Manuscript15.LogCoeffMajorant
open Manuscript15.InnerGaussianRemainder

namespace Manuscript15.ActualSincInnerBound

theorem beta_zero : beta 0 = 0 := by norm_num [beta]
theorem beta_one : beta 1 = 0 := by norm_num [beta]

theorem zeta_shift (l : ℕ) (hl : 1 ≤ l) :
    (∑' n : ℕ, 1/((n:ℝ)+1)^(2*l)) = zetaEven l := by
  have hs := (hasSum_zeta_nat (k := l) (by omega)).summable
  have h := hs.sum_add_tsum_nat_add 1
  simpa [zetaEven, show 2*l ≠ 0 by omega, Nat.cast_add, Nat.cast_one] using h

def logTerm (u : ℝ) (k : ℕ) : ℝ :=
  ((u/Real.pi)^(2*(k+1))/((k:ℝ)+1)) *
    ∑' n : ℕ, 1/((n:ℝ)+1)^(2*(k+1))

theorem logTerm_zero (u : ℝ) : logTerm u 0 = u^2/6 := by
  unfold logTerm
  rw [show 2*(0+1:ℕ)=2 by norm_num, zeta_shift 1 (by norm_num)]
  unfold zetaEven
  rw [show 2*1=2 by norm_num, hasSum_zeta_two.tsum_eq]
  norm_num
  field_simp [Real.pi_ne_zero] <;> ring

theorem logTerm_succ (u : ℝ) (k : ℕ) :
    logTerm u (k+1) = beta (k+2)*(u^2)^(k+2) := by
  unfold logTerm beta
  rw [show k+1+1=k+2 by omega, if_pos (by omega : 2≤k+2)]
  rw [zeta_shift (k+2) (by omega), div_pow, pow_mul, pow_mul]
  push_cast
  have hk : (k:ℝ)+2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hk] <;> ring

/-- Remove the Gaussian quadratic term from the actual convergent log-sinc series. -/
theorem log_sinc_split (u : ℝ) (hu : 0<u) (hu1 : u≤1) :
    -Real.log (Real.sinc u) = u^2/6 + f beta (u^2) := by
  have hp : u<Real.pi := by linarith [Real.pi_gt_three]
  have ht : 0≤u^2 := sq_nonneg _
  have ht1 : u^2≤1 := by nlinarith
  have hs := Manuscript15.PositivePowerTruncation.weighted_summable beta
    beta_nonneg beta_summable (u^2) ht ht1
  have htail := (summable_nat_add_iff 2).2 hs
  have htailEq : (fun k : ℕ => logTerm u (k+1)) =
      (fun k : ℕ => beta (k+2)*(u^2)^(k+2)) := funext (logTerm_succ u)
  have hlog : Summable (logTerm u) := by
    apply (summable_nat_add_iff 1).1
    rw [htailEq]
    exact htail
  have h := hlog.sum_add_tsum_nat_add 1
  have h2 := hs.sum_add_tsum_nat_add 2
  have h2' : (∑' k : ℕ, beta (k+2)*(u^2)^(k+2)) = f beta (u^2) := by
    simpa [f, Finset.sum_range_succ, beta_zero, beta_one] using h2
  have he : -Real.log (Real.sinc u) = ∑' k, logTerm u k :=
    Manuscript15.LogSinc.log_sinc_series u hu hp
  rw [he, ← h]
  simp only [Finset.sum_range_one, logTerm_zero, htailEq]
  rw [h2']

/-- The exact original sinc power equals the Gaussian times the residual exponential. -/
theorem sinc_factorization (u : ℝ) (M : ℕ) (hu : 0<u) (hu1 : u≤1) :
    (Real.sinc u)^M =
      Real.exp (-(M:ℝ)*u^2/6)*Real.exp (-(M:ℝ)*f beta (u^2)) := by
  have hs : 0<Real.sinc u := Real.sinc_pos (by rw [abs_of_pos hu]; linarith [Real.pi_gt_three])
  have he := log_sinc_split u hu hu1
  rw [← Real.exp_add]
  have harg : (M:ℝ)*Real.log (Real.sinc u) =
      -(M:ℝ)*u^2/6 + -(M:ℝ)*f beta (u^2) := by
    nlinarith [congrArg (fun x : ℝ => (M:ℝ)*x) he]
  rw [← harg, Real.exp_nat_mul, Real.exp_log hs]

def actualKernel (M : ℕ) (u : ℝ) : ℝ := u^2*(Real.sinc u)^M
def approxKernel (M : ℝ) (u : ℝ) : ℝ :=
  u^2*Real.exp (-M*u^2/6)*truncExp beta M (u^2)

theorem actual_error_eq (M : ℕ) (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
    |actualKernel M u-approxKernel (M:ℝ) u| = err beta (M:ℝ) u := by
  unfold actualKernel approxKernel err
  rw [sinc_factorization u M hu.1 hu.2.le, ← mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0≤u^2*Real.exp (-(M:ℝ)*u^2/6))]

theorem trunc_continuous (M : ℝ) : Continuous (approxKernel M) := by
  unfold approxKernel truncExp truncPower
  fun_prop

theorem actual_continuous (M : ℕ) : Continuous (actualKernel M) := by
  unfold actualKernel
  exact (continuous_id.pow 2).mul (Real.continuous_sinc.pow M)

/-- Unconditional bound for the actual inner sinc integral, not just its formal surrogate. -/
theorem actual_inner_bound (M : ℕ) (hM : 0<M) :
    |(∫ u : ℝ in Ioo 0 1, actualKernel M u) -
      ∫ u : ℝ in Ioo 0 1, approxKernel (M:ℝ) u| ≤
      Manuscript15.NormalizedGaussianMoments.moment ((M:ℝ)/6) 0 /
        (M:ℝ)^30 * A beta U := by
  have hsub : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have hI : IntegrableOn (actualKernel M) (Ioo 0 1) :=
    ((actual_continuous M).continuousOn.integrableOn_Icc).mono_set hsub
  have hJ : IntegrableOn (approxKernel (M:ℝ)) (Ioo 0 1) :=
    ((trunc_continuous (M:ℝ)).continuousOn.integrableOn_Icc).mono_set hsub
  rw [← integral_sub hI hJ]
  have hnorm : |(∫ u : ℝ in Ioo 0 1, actualKernel M u-approxKernel (M:ℝ) u)| ≤
      ∫ u : ℝ in Ioo 0 1, |actualKernel M u-approxKernel (M:ℝ) u| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict (Ioo (0:ℝ) 1))
        (fun u => actualKernel M u-approxKernel (M:ℝ) u))
  refine hnorm.trans ?_
  rw [setIntegral_congr_fun measurableSet_Ioo (actual_error_eq M)]
  exact inner_integral_bound beta beta_nonneg beta_summable beta_zero beta_one U
    (M:ℝ) beta_sum_bound (by exact_mod_cast hM)

end Manuscript15.ActualSincInnerBound

#print axioms Manuscript15.ActualSincInnerBound.beta_zero
#print axioms Manuscript15.ActualSincInnerBound.beta_one
#print axioms Manuscript15.ActualSincInnerBound.zeta_shift
#print axioms Manuscript15.ActualSincInnerBound.logTerm_zero
#print axioms Manuscript15.ActualSincInnerBound.logTerm_succ
#print axioms Manuscript15.ActualSincInnerBound.log_sinc_split
#print axioms Manuscript15.ActualSincInnerBound.sinc_factorization
#print axioms Manuscript15.ActualSincInnerBound.actual_error_eq
#print axioms Manuscript15.ActualSincInnerBound.trunc_continuous
#print axioms Manuscript15.ActualSincInnerBound.actual_continuous
#print axioms Manuscript15.ActualSincInnerBound.actual_inner_bound
