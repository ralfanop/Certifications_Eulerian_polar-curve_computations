import Mathlib
import Manuscript16.QuarticPartitionSusceptibility20261125

/-! Higher moment recurrence for the actual quartic measure of M16 §15.
The existing integrability, derivative and variance theorems are reused. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped BigOperators
open Manuscript16.QuarticPartition20261125
namespace M16QuarticMomentRecurrence

def normalizedMoment (k : ℕ) (p : ℝ) : ℝ := mom k p/mom 0 p

def evenMoment (n : ℕ) (p : ℝ) : ℝ := normalizedMoment (2*n) p

theorem flux_derivative (k : ℕ) (p x : ℝ) :
    HasDerivAt (fun u : ℝ => u^(k+1)*Real.exp (-V p u))
      (((k:ℝ)+1)*(x^k*Real.exp (-V p x)) -
        (1/10)*(x^(k+4)*Real.exp (-V p x)) -
        12*p*(x^(k+2)*Real.exp (-V p x))) x := by
  have hV : HasDerivAt (fun u : ℝ => -V p u) (-(x^3/10+12*p*x)) x := by
    unfold V
    have h4 := (hasDerivAt_pow 4 x).div_const 40
    have h2 := (hasDerivAt_pow 2 x).const_mul (6*p)
    refine (h4.add h2).neg.congr_deriv ?_
    norm_num
    ring
  refine ((hasDerivAt_pow (k+1) x).mul hV.exp).congr_deriv ?_
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_add,pow_one]
  ring

theorem moment_ibp_all (k : ℕ) (p : ℝ) :
    ((k:ℝ)+1)*mom k p = mom (k+4) p/10 + 12*p*mom (k+2) p := by
  have h0 : Integrable (fun x : ℝ => ((k:ℝ)+1)*(x^k*Real.exp (-V p x))) :=
    (integrable_mom k p).const_mul _
  have h4 : Integrable (fun x : ℝ => (1/10)*(x^(k+4)*Real.exp (-V p x))) :=
    (integrable_mom (k+4) p).const_mul _
  have h2 : Integrable (fun x : ℝ => 12*p*(x^(k+2)*Real.exp (-V p x))) :=
    (integrable_mom (k+2) p).const_mul _
  have h04 : Integrable (fun x : ℝ => ((k:ℝ)+1)*(x^k*Real.exp (-V p x)) -
      (1/10)*(x^(k+4)*Real.exp (-V p x))) := h0.sub h4
  have hd : Integrable (fun x : ℝ => ((k:ℝ)+1)*(x^k*Real.exp (-V p x)) -
      (1/10)*(x^(k+4)*Real.exp (-V p x)) -
      12*p*(x^(k+2)*Real.exp (-V p x))) := h04.sub h2
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (flux_derivative k p) hd (integrable_mom (k+1) p)
  rw [integral_sub h04 h2,integral_sub h0 h4,integral_const_mul,integral_const_mul,integral_const_mul] at h
  change ((k:ℝ)+1)*mom k p - (1/10)*mom (k+4) p - 12*p*mom (k+2) p = 0 at h
  linarith

theorem moment_four_step (k : ℕ) (p : ℝ) :
    mom (k+4) p = 10*((k:ℝ)+1)*mom k p-120*p*mom (k+2) p := by
  linarith [moment_ibp_all k p]

theorem normalized_moment_zero (p : ℝ) : normalizedMoment 0 p = 1 := by
  unfold normalizedMoment
  exact div_self (mom_pos p).ne'

theorem normalized_four_step (k : ℕ) (p : ℝ) :
    normalizedMoment (k+4) p = 10*((k:ℝ)+1)*normalizedMoment k p-120*p*normalizedMoment (k+2) p := by
  unfold normalizedMoment
  rw [moment_four_step k p]
  ring

theorem normalized_even_recurrence (n : ℕ) (p : ℝ) :
    evenMoment (n+2) p = 10*(2*(n:ℝ)+1)*evenMoment n p-120*p*evenMoment (n+1) p := by
  unfold evenMoment
  rw [show 2*(n+2) = 2*n+4 by omega,normalized_four_step (2*n) p,show 2*n+2 = 2*(n+1) by omega]
  push_cast
  ring

theorem even_moment_zero (p : ℝ) : evenMoment 0 p = 1 := by
  exact normalized_moment_zero p

theorem even_moment_two (p : ℝ) : evenMoment 2 p = 10-120*p*evenMoment 1 p := by
  have h := normalized_even_recurrence 0 p
  rw [even_moment_zero] at h
  norm_num at h
  linarith

theorem even_moment_three (p : ℝ) : evenMoment 3 p = 30*evenMoment 1 p-120*p*evenMoment 2 p := by
  have h := normalized_even_recurrence 1 p
  norm_num at h
  exact h

theorem even_moment_four (p : ℝ) : evenMoment 4 p = 50*evenMoment 2 p-120*p*evenMoment 3 p := by
  have h := normalized_even_recurrence 2 p
  norm_num at h
  exact h

theorem normalized_derivative (k : ℕ) (p : ℝ) :
    HasDerivAt (normalizedMoment k)
      (-6*(normalizedMoment (k+2) p-normalizedMoment k p*normalizedMoment 2 p)) p := by
  unfold normalizedMoment
  refine ((hasDerivAt_mom k p).div (hasDerivAt_mom 0 p) (mom_pos p).ne').congr_deriv ?_
  field_simp [(mom_pos p).ne']
  <;> ring

theorem even_derivative (n : ℕ) (p : ℝ) :
    HasDerivAt (evenMoment n) (-6*(evenMoment (n+1) p-evenMoment n p*evenMoment 1 p)) p := by
  unfold evenMoment
  rw [show 2*(n+1) = 2*n+2 by omega]
  exact normalized_derivative (2*n) p

theorem variance_even (p : ℝ) : varEta p = evenMoment 2 p-(evenMoment 1 p)^2 := by
  exact varEta_eq p

theorem mean_derivative (p : ℝ) : HasDerivAt (evenMoment 1) (-6*varEta p) p := by
  rw [variance_even]
  convert even_derivative 1 p using 1
  ring

theorem variance_recurrence (p : ℝ) : varEta p = 10-120*p*evenMoment 1 p-(evenMoment 1 p)^2 := by
  rw [variance_even,even_moment_two]

theorem mean_square_bound (p : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ evenMoment 1 p) : (evenMoment 1 p)^2 < 10 := by
  have h := varEta_pos p
  rw [variance_recurrence] at h
  have hn : 0 ≤ 120*p*evenMoment 1 p := by positivity
  linarith

theorem mean_parameter_bound (p : ℝ) : p*evenMoment 1 p < 1/12 := by
  have h := varEta_pos p
  rw [variance_recurrence] at h
  nlinarith only [h,sq_nonneg (evenMoment 1 p)]

theorem normalized_even_nonnegative (n : ℕ) (p : ℝ) : 0 ≤ evenMoment n p := by
  unfold evenMoment normalizedMoment
  apply div_nonneg _ (mom_pos p).le
  unfold mom
  apply integral_nonneg
  intro x
  change 0 ≤ x^(2*n)*Real.exp (-V p x)
  rw [pow_mul]
  positivity

theorem mean_positive (p : ℝ) : 0 < evenMoment 1 p := by
  change 0 < mom 2 p/mom 0 p
  apply div_pos _ (mom_pos p)
  unfold mom
  rw [integral_pos_iff_support_of_nonneg (fun x => by positivity) (integrable_mom 2 p)]
  have hs : Ioi (1:ℝ) ⊆ Function.support (fun x : ℝ => x^2*Real.exp (-V p x)) := by
    intro x hx
    rw [Function.mem_support]
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [show 1<x from hx]))) (Real.exp_pos _).ne'
  calc (0:ENNReal) < volume (Ioi (1:ℝ)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    _ ≤ _ := measure_mono hs

theorem mean_positive_parameter_square_bound (p : ℝ) (hp : 0 ≤ p) : (evenMoment 1 p)^2 < 10 := by
  exact mean_square_bound p hp (mean_positive p).le

theorem mean_upper_sqrt (p : ℝ) (hp : 0 ≤ p) : evenMoment 1 p < Real.sqrt 10 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have h := mean_positive_parameter_square_bound p hp
  have hm := mean_positive p
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ evenMoment 1 p+Real.sqrt 10 by positivity)]

theorem variance_derivative (p : ℝ) :
    HasDerivAt varEta
      (-6*(evenMoment 3 p-3*evenMoment 1 p*evenMoment 2 p+2*(evenMoment 1 p)^3)) p := by
  have he : varEta = fun l => evenMoment 2 l-(evenMoment 1 l)^2 := funext variance_even
  rw [he]
  refine ((even_derivative 2 p).sub ((even_derivative 1 p).pow 2)).congr_deriv ?_
  norm_num
  ring

theorem even_zero_step (n : ℕ) : evenMoment (n+2) 0 = 10*(2*(n:ℝ)+1)*evenMoment n 0 := by
  rw [normalized_even_recurrence]
  ring

theorem zero_even_step (n : ℕ) : evenMoment (2*(n+1)) 0 = (40*(n:ℝ)+10)*evenMoment (2*n) 0 := by
  rw [show 2*(n+1)=2*n+2 by omega,even_zero_step]
  push_cast
  ring

theorem zero_odd_step (n : ℕ) : evenMoment (2*(n+1)+1) 0 = (40*(n:ℝ)+30)*evenMoment (2*n+1) 0 := by
  rw [show 2*(n+1)+1=(2*n+1)+2 by omega,even_zero_step]
  push_cast
  ring

theorem zero_even_product (n : ℕ) : evenMoment (2*n) 0 = ∏ j ∈ Finset.range n, (40*(j:ℝ)+10) := by
  induction n with
  | zero => simp [even_moment_zero]
  | succ n ih =>
    rw [zero_even_step,ih,Finset.prod_range_succ]
    ring

theorem zero_odd_product (n : ℕ) : evenMoment (2*n+1) 0 = (∏ j ∈ Finset.range n, (40*(j:ℝ)+30))*evenMoment 1 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zero_odd_step,ih,Finset.prod_range_succ]
    ring

theorem density_tilt (p t x : ℝ) :
    density (p+t) x = density p x * (mom 0 p/mom 0 (p+t)) * Real.exp (-6*t*x^2) := by
  rw [density_eq,density_eq]
  have he : -V (p+t) x = -V p x + -6*t*x^2 := by unfold V; ring
  rw [he,Real.exp_add]
  field_simp [(mom_pos p).ne',(mom_pos (p+t)).ne']
  <;> ring

theorem log_curvature_mean (p : ℝ) :
    deriv (deriv fun l => Real.log (Fcrit l)) p =
      360-4320*p*evenMoment 1 p-36*(evenMoment 1 p)^2 := by
  rw [(cross_loghess16 p).1,variance_recurrence]
  ring

theorem normalized_even_jet_recurrence (n : ℕ) (p : ℝ) :
    (-6:ℝ)^(n+2)*evenMoment (n+2) p =
      360*(2*(n:ℝ)+1)*((-6:ℝ)^n*evenMoment n p)+
        720*p*((-6:ℝ)^(n+1)*evenMoment (n+1) p) := by
  rw [normalized_even_recurrence]
  simp only [pow_succ]
  ring

#print axioms flux_derivative
#print axioms moment_ibp_all
#print axioms moment_four_step
#print axioms normalized_moment_zero
#print axioms normalized_four_step
#print axioms normalized_even_recurrence
#print axioms even_moment_zero
#print axioms even_moment_two
#print axioms even_moment_three
#print axioms even_moment_four
#print axioms normalized_derivative
#print axioms even_derivative
#print axioms variance_even
#print axioms mean_derivative
#print axioms variance_recurrence
#print axioms mean_square_bound
#print axioms mean_parameter_bound
#print axioms normalized_even_nonnegative
#print axioms mean_positive
#print axioms mean_positive_parameter_square_bound
#print axioms mean_upper_sqrt
#print axioms variance_derivative
#print axioms even_zero_step
#print axioms zero_even_step
#print axioms zero_odd_step
#print axioms zero_even_product
#print axioms zero_odd_product
#print axioms density_tilt
#print axioms log_curvature_mean
#print axioms normalized_even_jet_recurrence
end M16QuarticMomentRecurrence
