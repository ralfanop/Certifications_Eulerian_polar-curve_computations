import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Peters et al. (2024), §5.6: dominated convergence of spectral L²-error

This module isolates the analytic core needed to pass from pointwise
convergence of free-particle spectral multipliers to convergence in the
L² norm, without assuming that the real-time oscillatory kernel is
Lebesgue-integrable.

The theorem below treats an arbitrary sequence of complex spectral errors
with uniform norm ≤ 2 and pointwise convergence to 0, weighted by an
arbitrary integrable nonnegative real spectral density. The conclusion is
convergence to zero of the integrated squared weighted error.

For the free propagator, take the spectral density to be
  |Fourier(f)(ξ)|²
and the error to be the difference of Abel-damped and undamped Fourier
multipliers. Proving the relevant Fourier/Lp identifications and multiplier
bounds for this concrete specialization is a separate obligation.
-/

namespace Peters2024
noncomputable section

open MeasureTheory Filter Topology

/-- The purely numerical domination required for an L² spectral error:
if the multiplier difference is at most 2, its squared norm times a
nonnegative density is bounded by four times the density. -/
theorem spectralError_weighted_bound
    (z : ℂ) (w : ℝ) (hz : ‖z‖ ≤ 2) (hw : 0 ≤ w) :
    ‖‖z‖ ^ 2 * w‖ ≤ 4 * w := by
  have hsq : ‖z‖ ^ 2 ≤ (4 : ℝ) := by
    have h : 0 ≤ (2 - ‖z‖) * (2 + ‖z‖) :=
      mul_nonneg (sub_nonneg.mpr hz)
        (add_nonneg (by norm_num) (norm_nonneg z))
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
  exact mul_le_mul_of_nonneg_right hsq hw

/-- Dominated convergence for the squared spectral L² error on ℝ.
This theorem does *not* use a finite-measure assumption: the integrable
spectral density itself provides the dominating function. -/
theorem spectralError_dominated_L2_integral
    (err : ℕ → ℝ → ℂ) (density : ℝ → ℝ)
    (hdens : Integrable density (volume : Measure ℝ))
    (hdens_nn : ∀ ξ, 0 ≤ density ξ)
    (h_err_meas : ∀ n, AEStronglyMeasurable
       (fun ξ : ℝ => ‖err n ξ‖ ^ 2 * density ξ) (volume : Measure ℝ))
    (h_err_bound : ∀ n ξ, ‖err n ξ‖ ≤ 2)
    (h_err_limit : ∀ ξ, Tendsto (fun n => err n ξ) atTop (𝓝 (0 : ℂ))) :
    Tendsto (fun n => ∫ ξ : ℝ, ‖err n ξ‖ ^ 2 * density ξ)
      atTop (𝓝 (0 : ℝ)) := by
  have hdens4 : Integrable (fun ξ : ℝ => 4 * density ξ)
      (volume : Measure ℝ) := hdens.const_mul 4
  have h_bound : ∀ n, ∀ᵐ ξ ∂(volume : Measure ℝ),
       ‖‖err n ξ‖ ^ 2 * density ξ‖ ≤ 4 * density ξ := by
    intro n
    exact Filter.Eventually.of_forall
      (fun ξ => spectralError_weighted_bound (err n ξ) (density ξ)
        (h_err_bound n ξ) (hdens_nn ξ))
  have h_pointwise : ∀ᵐ ξ ∂(volume : Measure ℝ),
      Tendsto (fun n => ‖err n ξ‖ ^ 2 * density ξ)
        atTop (𝓝 (0 : ℝ)) := by
    exact Filter.Eventually.of_forall (fun ξ => by
      have hc : Continuous (fun z : ℂ => ‖z‖ ^ 2 * density ξ) :=
        (continuous_norm.pow 2).mul continuous_const
      have h := (hc.tendsto (0 : ℂ)).comp (h_err_limit ξ)
      simpa using h)
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (bound := fun ξ : ℝ => 4 * density ξ)
    h_err_meas hdens4 h_bound h_pointwise
  simpa using hdct

/-- Specialization to the Fourier-space density |g(ξ)|² of an L² vector.
The hypothesis is exactly its squared-norm integrability. -/
theorem spectralError_L2_fourier_density
    (err : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hg : Integrable (fun ξ : ℝ => ‖g ξ‖ ^ 2) (volume : Measure ℝ))
    (h_meas : ∀ n, AEStronglyMeasurable
      (fun ξ : ℝ => ‖err n ξ‖ ^ 2 * ‖g ξ‖ ^ 2) (volume : Measure ℝ))
    (h_bound : ∀ n ξ, ‖err n ξ‖ ≤ 2)
    (h_limit : ∀ ξ, Tendsto (fun n => err n ξ) atTop (𝓝 (0 : ℂ))) :
    Tendsto (fun n => ∫ ξ : ℝ, ‖err n ξ‖ ^ 2 * ‖g ξ‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
  exact spectralError_dominated_L2_integral err
    (fun ξ => ‖g ξ‖ ^ 2) hg
    (fun ξ => sq_nonneg _) h_meas h_bound h_limit

end
end Peters2024

#print axioms Peters2024.spectralError_weighted_bound
#print axioms Peters2024.spectralError_dominated_L2_integral
#print axioms Peters2024.spectralError_L2_fourier_density
