import SpecialImaginaryPoint.M14PascalAnalyticDifferential

/-! The actual differential equation, rather than the formal coefficient
recurrence alone. Uses the derivative identification in the companion module.
The Green substitution is the one already certified in M14. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.PascalPicardFuchs
open Manuscript14PascalComplexPeriod Manuscript14.PascalAnalyticDifferential
open scoped Topology BigOperators

def eulerOne (z : ℂ) := ∑' n : ℕ,(n:ℂ)*coeff n*z^n
def eulerTwo (z : ℂ) := ∑' n : ℕ,(n:ℂ)^2*coeff n*z^n

theorem eulerOne_summable (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n : ℕ=>(n:ℂ)*coeff n*z^n) := by
  have hr : ‖(‖z‖:ℝ)‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast,pow_one]
  simpa using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coeff_norm_le_one n) (Nat.cast_nonneg n : (0:ℝ)≤n))
    (pow_nonneg (norm_nonneg z) n)

theorem eulerOne_identity (z : ℂ) (hz : ‖z‖<1) :
    eulerOne z=z*firstSeries z := by
  unfold eulerOne firstSeries
  rw [← (eulerOne_summable z hz).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold firstCoeff
  push_cast
  rw [pow_succ]
  ring

theorem eulerTwo_identity (z : ℂ) (hz : ‖z‖<1) :
    eulerTwo z=eulerOne z+z^2*secondSeries z := by
  have hs := (euler_second_moment_summable z hz).sub (eulerOne_summable z hz)
  have he : eulerTwo z-eulerOne z=z^2*secondSeries z := by
    unfold eulerTwo eulerOne secondSeries
    rw [← (euler_second_moment_summable z hz).tsum_sub (eulerOne_summable z hz)]
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,
      zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,one_pow,one_mul,sub_self,add_zero,zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold secondCoeff
    push_cast
    rw [pow_add]
    ring
  linear_combination he

theorem recurrence_weighted (z : ℂ) (hz : ‖z‖<1) :
    eulerTwo z=z*(eulerTwo z+eulerOne z+period z/4) := by
  have hsum := euler_second_moment_summable z hz
  have hshift : eulerTwo z = ∑' n : ℕ, ((n+1:ℕ):ℂ)^2*coeff (n+1)*z^(n+1) := by
    unfold eulerTwo
    calc
      _ = _ := by simpa using (hsum.sum_add_tsum_nat_add 1).symm
  calc
    eulerTwo z = (∑' n : ℕ, ((n+1:ℕ):ℂ)^2*coeff (n+1)*z^(n+1)) := hshift
    _ = z*(eulerTwo z+eulerOne z+period z/4) := by
      unfold eulerTwo eulerOne period
      simp only [div_eq_mul_inv]
      rw [← tsum_mul_right]
      rw [← (euler_second_moment_summable z hz).tsum_add (eulerOne_summable z hz)]
      rw [← ((euler_second_moment_summable z hz).add (eulerOne_summable z hz)).tsum_add
        ((period_summable z hz).mul_right (4:ℂ)⁻¹)]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      push_cast
      rw [pow_succ,show ((n:ℂ)+1)^2*coeff (n+1)=((n:ℂ)+1/2)^2*coeff n from picard_fuchs_coeff n]
      ring

theorem picard_fuchs_nonzero (z : ℂ) (hz : ‖z‖<1) (hn : z≠0) :
    z*(1-z)*secondSeries z+(1-2*z)*firstSeries z-period z/4=0 := by
  have h := recurrence_weighted z hz
  rw [eulerTwo_identity z hz,eulerOne_identity z hz] at h
  have he : z*(z*(1-z)*secondSeries z+(1-2*z)*firstSeries z-period z/4)=0 := by
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left hn

theorem picard_fuchs_series (z : ℂ) (hz : ‖z‖<1) :
    z*(1-z)*secondSeries z+(1-2*z)*firstSeries z-period z/4=0 := by
  by_cases h : z=0
  · subst z
    rw [first_zero,period_zero]
    ring
  · exact picard_fuchs_nonzero z hz h

theorem actual_picard_fuchs (z : ℂ) (hz : ‖z‖<1) :
    z*(1-z)*deriv (deriv period) z+(1-2*z)*deriv period z-period z/4=0 := by
  rw [period_second z hz,period_derivative z hz]
  exact picard_fuchs_series z hz

theorem initial_jet :
    period 0=1 ∧ deriv period 0=1/4 ∧ deriv (deriv period) 0=9/32 := by
  rw [period_derivative 0 (by norm_num),period_second 0 (by norm_num)]
  exact ⟨period_zero,first_zero,second_zero⟩

theorem substitution_inside (q : ℂ) (hq : ‖q‖<1/4) : ‖16*q^2‖<1 := by
  rw [norm_mul,norm_pow]
  have h16 : ‖(16:ℂ)‖=16 := by norm_num
  rw [h16]
  nlinarith [norm_nonneg q,mul_pos (sub_pos.mpr hq) (show 0 < 1/4+‖q‖ by positivity)]

theorem green_hasDerivAt (q : ℂ) (hq : ‖q‖<1/4) :
    HasDerivAt green (32*q*firstSeries (16*q^2)) q := by
  have hp := (period_hasDerivAt (16*q^2) (substitution_inside q hq)).comp q
    (((hasDerivAt_id q).pow 2).const_mul (16:ℂ))
  convert hp using 1
  · funext w
    exact (green_substitution w).symm
  · simp [id]
    ring

theorem green_derivative (q : ℂ) (hq : ‖q‖<1/4) :
    deriv green q=32*q*firstSeries (16*q^2) := (green_hasDerivAt q hq).deriv

theorem green_second_derivative (q : ℂ) (hq : ‖q‖<1/4) :
    deriv (deriv green) q=32*firstSeries (16*q^2)+1024*q^2*secondSeries (16*q^2) := by
  have he : deriv green =ᶠ[𝓝 q] (fun w=>32*w*firstSeries (16*w^2)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq] with w hw
    exact green_derivative w hw
  have hh := ((hasDerivAt_id q).const_mul (32:ℂ)).mul
    ((first_hasDerivAt _ (substitution_inside q hq)).comp q (((hasDerivAt_id q).pow 2).const_mul (16:ℂ)))
  have hd := (hh.congr_of_eventuallyEq he).deriv
  rw [hd]
  simp [id]
  ring

theorem green_picard_fuchs (q : ℂ) (hq : ‖q‖<1/4) :
    q*(1-16*q^2)*deriv (deriv green) q+
      (1-48*q^2)*deriv green q-16*q*green q=0 := by
  rw [green_second_derivative q hq,green_derivative q hq,← green_substitution q]
  have he := picard_fuchs_series (16*q^2) (substitution_inside q hq)
  linear_combination 64*q*he

theorem green_initial_jet : green 0=1 ∧ deriv green 0=0 ∧ deriv (deriv green) 0=8 := by
  rw [← green_substitution 0,green_derivative 0 (by norm_num),green_second_derivative 0 (by norm_num)]
  norm_num [period_zero,first_zero,second_zero]

end Manuscript14.PascalPicardFuchs

#print axioms Manuscript14.PascalPicardFuchs.eulerOne
#print axioms Manuscript14.PascalPicardFuchs.eulerTwo
#print axioms Manuscript14.PascalPicardFuchs.eulerOne_summable
#print axioms Manuscript14.PascalPicardFuchs.eulerOne_identity
#print axioms Manuscript14.PascalPicardFuchs.eulerTwo_identity
#print axioms Manuscript14.PascalPicardFuchs.recurrence_weighted
#print axioms Manuscript14.PascalPicardFuchs.picard_fuchs_nonzero
#print axioms Manuscript14.PascalPicardFuchs.picard_fuchs_series
#print axioms Manuscript14.PascalPicardFuchs.actual_picard_fuchs
#print axioms Manuscript14.PascalPicardFuchs.initial_jet
#print axioms Manuscript14.PascalPicardFuchs.substitution_inside
#print axioms Manuscript14.PascalPicardFuchs.green_hasDerivAt
#print axioms Manuscript14.PascalPicardFuchs.green_derivative
#print axioms Manuscript14.PascalPicardFuchs.green_second_derivative
#print axioms Manuscript14.PascalPicardFuchs.green_picard_fuchs
#print axioms Manuscript14.PascalPicardFuchs.green_initial_jet
