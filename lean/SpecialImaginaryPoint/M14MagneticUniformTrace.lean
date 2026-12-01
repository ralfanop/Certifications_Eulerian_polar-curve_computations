import SpecialImaginaryPoint.Section74MagneticHeat

/-! M14.125 Eq. (197): actual product oscillator spectral sum and
the uniform second scalar inequality. The magnetic operator trace
comparison is not established by these statements. -/
noncomputable section
namespace Manuscript14.MagneticUniformTrace
open Manuscript14.MagneticHeat

theorem oscillator_double_sum (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, ∑' m : ℕ, weight x n * weight x m) =
      1/(4*(Real.sinh x)^2) := by
  simp_rw [tsum_mul_left, odd_heat_tsum x hx]
  rw [tsum_mul_right, odd_heat_tsum x hx]
  unfold heat
  have hs := (Real.sinh_pos_iff.mpr hx).ne'
  field_simp [hs] <;> ring

theorem oscillator_uniform_scalar (t k h b : ℝ)
    (ht : 0 < t) (hk : 0 < k) (hh : h ≤ 1/2) :
    Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt ((1-h)*k)))^2) ≤
      Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt (k/2)))^2) := by
  have hrad : k/2 ≤ (1-h)*k := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hk.le]
  have hx : 0 < t*Real.sqrt (k/2) := by positivity
  have hle : t*Real.sqrt (k/2) ≤ t*Real.sqrt ((1-h)*k) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) ht.le
  have hs : 0 < Real.sinh (t*Real.sqrt (k/2)) := Real.sinh_pos_iff.mpr hx
  have hsle : Real.sinh (t*Real.sqrt (k/2)) ≤
      Real.sinh (t*Real.sqrt ((1-h)*k)) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hplus := Real.exp_le_exp.mpr hle
    have hminus := Real.exp_le_exp.mpr (neg_le_neg hle)
    linarith
  have hd : 4*(Real.sinh (t*Real.sqrt (k/2)))^2 ≤
      4*(Real.sinh (t*Real.sqrt ((1-h)*k)))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsle)
      (show 0 ≤ Real.sinh (t*Real.sqrt ((1-h)*k)) + Real.sinh (t*Real.sqrt (k/2)) by linarith)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hd

theorem oscillator_shifted_uniform (t k h b : ℝ)
    (ht : 0 < t) (hk : 0 < k) (hh : h ≤ 1/2) :
    Real.exp (t*b) *
      (∑' n : ℕ, ∑' m : ℕ,
        weight (t*Real.sqrt ((1-h)*k)) n *
          weight (t*Real.sqrt ((1-h)*k)) m) ≤
      Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt (k/2)))^2) := by
  have hpos : 0 < (1-h)*k := mul_pos (by linarith) hk
  rw [oscillator_double_sum _ (mul_pos ht (Real.sqrt_pos.2 hpos))]
  rw [mul_one_div]
  exact oscillator_uniform_scalar t k h b ht hk hh

#print axioms Manuscript14.MagneticUniformTrace.oscillator_double_sum
#print axioms Manuscript14.MagneticUniformTrace.oscillator_uniform_scalar
#print axioms Manuscript14.MagneticUniformTrace.oscillator_shifted_uniform
end Manuscript14.MagneticUniformTrace
