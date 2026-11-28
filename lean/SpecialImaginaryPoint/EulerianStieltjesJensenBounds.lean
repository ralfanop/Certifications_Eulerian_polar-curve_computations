import SpecialImaginaryPoint.EulerianStieltjesPade
import Mathlib.Tactic

/-! Integrated tangent/chord bounds using the actual angular density and
the Catalan moment recurrence. Valid for every nonnegative s and order n. -/
namespace M14.EulerianSpin
noncomputable section
open MeasureTheory Set
open scoped BigOperators

def momentWeight (n : ℕ) (t : ℝ) := Real.sin t^(2*n)*Real.cos t^2
def momentMean (n : ℕ) : ℝ := ((n:ℝ)+1/2)/((n:ℝ)+2)

theorem momentWeight_cont (n : ℕ) : Continuous (momentWeight n) := by
  unfold momentWeight
  fun_prop

theorem momentWeight_nonneg (n : ℕ) (t : ℝ) : 0 ≤ momentWeight n t := by
  unfold momentWeight
  rw [pow_mul (Real.sin t) 2 n]
  positivity

theorem momentWeight_succ (n : ℕ) (t : ℝ) :
    momentWeight (n+1) t = momentWeight n t*Real.sin t^2 := by
  unfold momentWeight
  rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  ring

theorem momentMean_nonneg (n : ℕ) : 0 ≤ momentMean n := by
  unfold momentMean
  positivity

theorem momentMean_le_one (n : ℕ) : momentMean n ≤ 1 := by
  unfold momentMean
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem momentMean_ratio (n : ℕ) :
    catMoment (n+1) = momentMean n*catMoment n := by
  unfold momentMean
  have h := catMoment_recurrence n
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn]
  linarith

theorem linear_angular_moment (n : ℕ) (a b : ℝ) :
    (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi,
      a*momentWeight n t+b*momentWeight (n+1) t) =
      a*catMoment n+b*catMoment (n+1) := by
  have h1 : IntervalIntegrable (fun t => a*momentWeight n t) volume 0 Real.pi :=
    ((momentWeight_cont n).const_mul a).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => b*momentWeight (n+1) t) volume 0 Real.pi :=
    ((momentWeight_cont (n+1)).const_mul b).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,← angularMoment_eq n,← angularMoment_eq (n+1)]
  unfold angularMoment momentWeight
  ring

theorem weighted_linear_lower (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    catMoment n/(1+s*momentMean n) ≤ weightedResolvent s n := by
  let m := momentMean n
  let a := (1+2*s*m)/(1+s*m)^2
  let b := -s/(1+s*m)^2
  have hm : 0 ≤ m := momentMean_nonneg n
  have hd : 0 < 1+s*m := by positivity
  have hlin : IntervalIntegrable (fun t => a*momentWeight n t+b*momentWeight (n+1) t)
      volume 0 Real.pi :=
    (((momentWeight_cont n).const_mul a).add ((momentWeight_cont (n+1)).const_mul b)).intervalIntegrable _ _
  have hw : IntervalIntegrable (weightedIntegrand s n) volume 0 Real.pi :=
    (weightedIntegrand_cont s hs n).intervalIntegrable _ _
  have hmono : (∫ t in (0:ℝ)..Real.pi, a*momentWeight n t+b*momentWeight (n+1) t) ≤
      ∫ t in (0:ℝ)..Real.pi, weightedIntegrand s n t := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le hlin hw
    intro t _
    rw [momentWeight_succ]
    have ht := resolvent_tangent s (Real.sin t^2) m hs (sq_nonneg _) hm
    have h := mul_le_mul_of_nonneg_left ht (momentWeight_nonneg n t)
    calc
      _ = momentWeight n t*((1+2*s*m-s*Real.sin t^2)/(1+s*m)^2) := by
        dsimp [a,b]
        ring
      _ ≤ _ := by
        convert h using 1
        unfold weightedIntegrand momentWeight stieltjesDen
        ring
  have h := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2/Real.pi by positivity)
  rw [linear_angular_moment] at h
  have he : a*catMoment n+b*catMoment (n+1) = catMoment n/(1+s*m) := by
    rw [momentMean_ratio]
    change a*catMoment n+b*(m*catMoment n) = _
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  rw [he] at h
  exact h

theorem weighted_linear_upper (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    weightedResolvent s n ≤ catMoment n*(1-s*momentMean n/(1+s)) := by
  let b := -s/(1+s)
  have hlin : IntervalIntegrable (fun t => (1:ℝ)*momentWeight n t+b*momentWeight (n+1) t)
      volume 0 Real.pi :=
    (((momentWeight_cont n).const_mul 1).add ((momentWeight_cont (n+1)).const_mul b)).intervalIntegrable _ _
  have hw : IntervalIntegrable (weightedIntegrand s n) volume 0 Real.pi :=
    (weightedIntegrand_cont s hs n).intervalIntegrable _ _
  have hmono : (∫ t in (0:ℝ)..Real.pi, weightedIntegrand s n t) ≤
      ∫ t in (0:ℝ)..Real.pi, (1:ℝ)*momentWeight n t+b*momentWeight (n+1) t := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le hw hlin
    intro t _
    rw [momentWeight_succ]
    have hx1 : Real.sin t^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
    have ht := resolvent_chord s (Real.sin t^2) hs (sq_nonneg _) hx1
    have h := mul_le_mul_of_nonneg_left ht (momentWeight_nonneg n t)
    calc
      _ = momentWeight n t*(1/(1+s*Real.sin t^2)) := by
        unfold weightedIntegrand momentWeight stieltjesDen
        ring
      _ ≤ _ := h
      _ = _ := by dsimp [b]; ring
  have h := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2/Real.pi by positivity)
  rw [linear_angular_moment,momentMean_ratio] at h
  unfold weightedResolvent
  calc
    _ ≤ 1*catMoment n+b*(momentMean n*catMoment n) := h
    _ = _ := by dsimp [b]; ring

theorem weighted_signed_remainder (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    weightedResolvent s 0 - (∑ k ∈ Finset.range (N+1), (-s)^k*catMoment k) =
      (-s)^(N+1)*weightedResolvent s (N+1) := by
  linarith [weightedResolvent_split s hs N]

theorem weighted_abs_remainder (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    |weightedResolvent s 0 - (∑ k ∈ Finset.range (N+1), (-s)^k*catMoment k)| =
      s^(N+1)*weightedResolvent s (N+1) := by
  rw [weighted_signed_remainder s hs N,abs_mul,abs_pow,abs_neg,abs_of_nonneg hs,
    abs_of_nonneg (weightedResolvent_nonneg s hs (N+1))]

theorem weighted_remainder_two_sided (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    s^(N+1)*catMoment (N+1)/(1+s*momentMean (N+1)) ≤
      |weightedResolvent s 0-(∑ k ∈ Finset.range (N+1), (-s)^k*catMoment k)| ∧
    |weightedResolvent s 0-(∑ k ∈ Finset.range (N+1), (-s)^k*catMoment k)| ≤
      s^(N+1)*catMoment (N+1)*(1-s*momentMean (N+1)/(1+s)) := by
  rw [weighted_abs_remainder s hs N]
  constructor
  · have h := mul_le_mul_of_nonneg_left (weighted_linear_lower s hs (N+1))
      (pow_nonneg hs (N+1))
    simpa [mul_div_assoc] using h
  · have h := mul_le_mul_of_nonneg_left (weighted_linear_upper s hs (N+1))
      (pow_nonneg hs (N+1))
    simpa [mul_assoc] using h

#print axioms momentWeight_cont
#print axioms momentWeight_nonneg
#print axioms momentWeight_succ
#print axioms momentMean_nonneg
#print axioms momentMean_le_one
#print axioms momentMean_ratio
#print axioms linear_angular_moment
#print axioms weighted_linear_lower
#print axioms weighted_linear_upper
#print axioms weighted_signed_remainder
#print axioms weighted_abs_remainder
#print axioms weighted_remainder_two_sided
end
end M14.EulerianSpin
