import Bridge.Saddle.AllOrder20261127

noncomputable section
open MeasureTheory Set Filter
open EulerianBridge.Saddle.AllOrder20261127
namespace EulerianBridge.Saddle.GaussianOuterTail20261129

theorem even_moment_integrable (c : ℝ) (hc : 0 < c) (d n : ℕ) :
    Integrable (fun z : ℝ => z^(2*n)*gaussianMajorant c d z) := by
  have h (k : ℕ) : Integrable (fun z : ℝ => z^(2*k)*Real.exp (-c*z^2)) := by
    have h' := integrable_rpow_mul_exp_neg_mul_sq hc
      (show (-1:ℝ) < ((2*k:ℕ):ℝ) by have h0 : (0:ℝ) ≤ ((2*k:ℕ):ℝ) := Nat.cast_nonneg _; linarith)
    simpa only [Real.rpow_natCast] using h'
  have he : (fun z : ℝ => z^(2*n)*gaussianMajorant c d z) =
      fun z : ℝ => z^(2*n)*Real.exp (-c*z^2)+z^(2*(n+d))*Real.exp (-c*z^2) := by
    funext z
    unfold gaussianMajorant
    rw [show 2*(n+d)=2*n+2*d by omega,pow_add]
    ring
  rw [he]
  exact (h n).add (h (n+d))

theorem outer_tail (c : ℝ) (hc : 0 < c) (d n : ℕ) (R : ℝ) (hR : 0 < R) :
    (∫ z in {z : ℝ | R ≤ |z|}, gaussianMajorant c d z) ≤
      (∫ z : ℝ, z^(2*n)*gaussianMajorant c d z)/R^(2*n) := by
  let S : Set ℝ := {z | R ≤ |z|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hG := gaussianMajorant_integrable c hc d
  have hP := even_moment_integrable c hc d n
  have hRn : 0 < R^(2*n) := by positivity
  calc
    _ ≤ ∫ z in S, (z^(2*n)*gaussianMajorant c d z)/R^(2*n) := by
      apply setIntegral_mono_on hG.integrableOn (hP.div_const _).integrableOn hS
      intro z hz
      apply (le_div_iff₀ hRn).2
      have hpow : R^(2*n) ≤ |z|^(2*n) := pow_le_pow_left₀ hR.le hz _
      have hEq : |z|^(2*n) = z^(2*n) := by rw [pow_mul,pow_mul,sq_abs]
      rw [hEq] at hpow
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpow (gaussianMajorant_nonneg c d z)
    _ ≤ ∫ z : ℝ, (z^(2*n)*gaussianMajorant c d z)/R^(2*n) := by
      apply setIntegral_le_integral (hP.div_const _)
      exact Eventually.of_forall fun z => div_nonneg
        (mul_nonneg (by rw [pow_mul]; positivity) (gaussianMajorant_nonneg c d z)) hRn.le
    _ = _ := integral_div _ _

/-- Rescaled window: the outer Gaussian-majorant contribution is bounded
by an explicit constant times epsilon^(2n). -/
theorem rescaled_outer_tail (c : ℝ) (hc : 0 < c) (d n : ℕ)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    (∫ z in {z : ℝ | δ/ε ≤ |z|}, gaussianMajorant c d z) ≤
      ((∫ z : ℝ, z^(2*n)*gaussianMajorant c d z)/δ^(2*n))*ε^(2*n) := by
  have h := outer_tail c hc d n (δ/ε) (div_pos hδ hε)
  calc
    _ ≤ (∫ z : ℝ, z^(2*n)*gaussianMajorant c d z)/(δ/ε)^(2*n) := h
    _ = _ := by rw [div_pow,div_div_eq_mul_div]; ring

end EulerianBridge.Saddle.GaussianOuterTail20261129
#print axioms EulerianBridge.Saddle.GaussianOuterTail20261129.even_moment_integrable
#print axioms EulerianBridge.Saddle.GaussianOuterTail20261129.outer_tail
#print axioms EulerianBridge.Saddle.GaussianOuterTail20261129.rescaled_outer_tail
