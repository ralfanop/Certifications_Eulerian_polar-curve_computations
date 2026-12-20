import Manuscript15.EllisSection20Transform

/-! M15 §19, (1804)–(1806). Evaluate the dilation average of the given Fourier profile. -/
noncomputable section
namespace Manuscript15.EllisEulerianAverage
open Manuscript15.EllisSection20Transform

def primitive (x t : ℝ) : ℝ := -(2 + x * t) * Real.exp (-x * t)

theorem primitive_deriv (x t : ℝ) :
    HasDerivAt (primitive x) (x * ((1 + x * t) * Real.exp (-x * t))) t := by
  unfold primitive
  have h := (((hasDerivAt_id' t).const_mul x).const_add 2).neg.mul
    ((hasDerivAt_id' t).const_mul (-x)).exp
  convert h using 1 <;> simp only [Pi.neg_apply] <;> ring

theorem scaled_average (a p : ℝ) :
    (a * |p|) * (∫ t in (0 : ℝ)..1, avgIntegrand a p t) =
      closedNumerator (a * |p|) := by
  rw [← intervalIntegral.integral_const_mul]
  have h : (∫ t in (0 : ℝ)..1, a * |p| * avgIntegrand a p t) =
      primitive (a * |p|) 1 - primitive (a * |p|) 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      simpa only [avgIntegrand, neg_mul] using primitive_deriv (a * |p|) t
    · apply Continuous.intervalIntegrable
      unfold avgIntegrand
      fun_prop
  rw [h]
  simp only [primitive, closedNumerator, mul_one, mul_zero, Real.exp_zero]
  ring

theorem dilation_factor (a p t : ℝ) (ht : 0 ≤ t) :
    fourierV a (t * p) = Real.pi / (2 * a) * avgIntegrand a p t := by
  unfold fourierV avgIntegrand
  rw [abs_mul, abs_of_nonneg ht]
  ring_nf

theorem average_eq (a p : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, fourierV a (t * p)) = eulerClosed a p := by
  calc
    _ = ∫ t in (0 : ℝ)..1, Real.pi / (2 * a) * avgIntegrand a p t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact dilation_factor a p t ht.1
    _ = eulerClosed a p := by
      rw [intervalIntegral.integral_const_mul]
      by_cases hp : p = 0
      · subst p
        simp [avgIntegrand_zero_p, eulerClosed_zero, intervalIntegral.integral_const]
      · rw [eulerClosed_nonzero_formula a p hp, ← scaled_average a p]
        have habs := abs_pos.mpr hp
        field_simp

theorem numerator_pos (x : ℝ) (hx : 0 < x) : 0 < closedNumerator x := by
  unfold closedNumerator
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply sub_pos.mpr
  apply (div_lt_iff₀ (Real.exp_pos x)).mpr
  linarith [Real.add_one_le_exp x]

theorem closed_pos (a p : ℝ) (ha : 0 < a) : 0 < eulerClosed a p := by
  by_cases hp : p = 0
  · subst p
    exact eulerClosed_zero_positive a ha
  rw [eulerClosed_nonzero_formula a p hp]
  have h := mul_pos ha (abs_pos.mpr hp)
  exact mul_pos (by positivity) (numerator_pos _ h)

end Manuscript15.EllisEulerianAverage

#print axioms Manuscript15.EllisEulerianAverage.primitive_deriv
#print axioms Manuscript15.EllisEulerianAverage.scaled_average
#print axioms Manuscript15.EllisEulerianAverage.dilation_factor
#print axioms Manuscript15.EllisEulerianAverage.average_eq
#print axioms Manuscript15.EllisEulerianAverage.numerator_pos
#print axioms Manuscript15.EllisEulerianAverage.closed_pos
