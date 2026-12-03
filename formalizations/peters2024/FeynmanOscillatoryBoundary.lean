import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Peters et al. (2024), §5.6 — Abel regularization of the real-time free propagator

For t ≠ 0, define z_ε = ε + i t, and the *normalized* free Gaussian
K_{ε,t}(x) = (4π z_ε)^(-1/2) exp(-x²/(4 z_ε)).
The complex power is the principal branch. We prove continuity at ε = 0
and consequently the boundary limit from ε > 0, at each fixed spatial
point. The real-time limit is the usual free Schrödinger kernel in the
normalization ℏ = 1, m = 1/2.

This does NOT assert convergence in L¹ of kernels (the real-time
kernel is not integrable in absolute value), strong L² operator
convergence, or an infinite-dimensional Feynman path measure. Those
are genuinely separate mathematical tasks. Compare Johnson–Lapidus,
The Feynman Integral and Feynman's Operational Calculus, Chapters 11–13.
-/

namespace Peters2024
noncomputable section

open Filter Topology
open scoped Topology

/-- Complex-time Abel regularization z = ε + i t. -/
def freeComplexTime (ε t : ℝ) : ℂ :=
  (ε : ℂ) + Complex.I * (t : ℂ)

theorem freeComplexTime_im (ε t : ℝ) :
    (freeComplexTime ε t).im = t := by
  simp [freeComplexTime, Complex.mul_im]

theorem freeComplexTime_ne_zero (ε t : ℝ) (ht : t ≠ 0) :
    freeComplexTime ε t ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  rw [freeComplexTime_im] at hi
  simp at hi
  exact ht hi

theorem freeComplexTime_scaled_im (ε t : ℝ) :
    (((4 * (Real.pi : ℂ)) * freeComplexTime ε t).im) =
      4 * Real.pi * t := by
  simp [freeComplexTime, Complex.mul_im]
  ring

/-- The limiting complex-time scale avoids the branch cut of the principal
complex power whenever the physical time is nonzero. -/
theorem freeComplexTime_scaled_slit (t : ℝ) (ht : t ≠ 0) :
    (4 * (Real.pi : ℂ)) * freeComplexTime 0 t ∈ Complex.slitPlane := by
  apply (Complex.mem_slitPlane_iff).2
  right
  rw [freeComplexTime_scaled_im]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht

/-- The normalized heat/Schrödinger free kernel for complex time ε + it. -/
def freeDampedKernel (ε t x : ℝ) : ℂ :=
  (((4 * (Real.pi : ℂ)) * freeComplexTime ε t) ^ (-(1 / 2 : ℂ))) *
    Complex.exp (-(x : ℂ) ^ 2 / (4 * freeComplexTime ε t))

/-- Its boundary value at real time t, in the principal square-root branch. -/
def freeRealTimeKernel (t x : ℝ) : ℂ :=
  freeDampedKernel 0 t x

/-- Full normalized free kernel is continuous at zero damping, for t ≠ 0.
The branch-cut and nonzero-denominator conditions are proved, not assumed. -/
theorem freeDampedKernel_continuousAt_zero (t x : ℝ) (ht : t ≠ 0) :
    ContinuousAt (fun ε : ℝ => freeDampedKernel ε t x) 0 := by
  have hc : Continuous (fun ε : ℝ => freeComplexTime ε t) := by
    unfold freeComplexTime
    fun_prop
  have hc0 : ContinuousAt (fun ε : ℝ => freeComplexTime ε t) 0 :=
    hc.continuousAt
  have hp : ContinuousAt
      (fun ε : ℝ =>
        ((4 * (Real.pi : ℂ)) * freeComplexTime ε t) ^ (-(1 / 2 : ℂ))) 0 :=
    (continuousAt_const.mul hc0).cpow continuousAt_const
      (freeComplexTime_scaled_slit t ht)
  have hd : (4 : ℂ) * freeComplexTime 0 t ≠ 0 :=
    mul_ne_zero (by norm_num) (freeComplexTime_ne_zero 0 t ht)
  have hq : ContinuousAt
      (fun ε : ℝ =>
        -(x : ℂ) ^ 2 / (4 * freeComplexTime ε t)) 0 :=
    continuousAt_const.div (continuousAt_const.mul hc0) hd
  have he : ContinuousAt
      (fun ε : ℝ =>
        Complex.exp (-(x : ℂ) ^ 2 / (4 * freeComplexTime ε t))) 0 :=
    Complex.continuous_exp.continuousAt.comp hq
  exact hp.mul he

/-- Pointwise convergence of the *normalized* Abel-regularized free
propagator to the oscillatory real-time boundary value as ε → 0+. -/
theorem freeDampedKernel_tendsto_realTime (t x : ℝ) (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ => freeDampedKernel ε t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (freeRealTimeKernel t x)) := by
  change Tendsto (fun ε : ℝ => freeDampedKernel ε t x)
    (𝓝[>] (0 : ℝ)) (𝓝 (freeDampedKernel 0 t x))
  exact (freeDampedKernel_continuousAt_zero t x ht).tendsto.mono_left
    nhdsWithin_le_nhds

/-- The same convergence for *any* specified positive-damping sequence
that tends to zero. This avoids claiming an unproved existence of
time-sliced path-integral limits. -/
theorem freeDampedKernel_tendsto_of_damping {ι : Type*} (l : Filter ι)
    (ε : ι → ℝ) (hε : Tendsto ε l (𝓝 (0 : ℝ)))
    (t x : ℝ) (ht : t ≠ 0) :
    Tendsto (fun i => freeDampedKernel (ε i) t x) l
      (𝓝 (freeRealTimeKernel t x)) := by
  change Tendsto (fun i => freeDampedKernel (ε i) t x) l
    (𝓝 (freeDampedKernel 0 t x))
  exact (freeDampedKernel_continuousAt_zero t x ht).tendsto.comp hε

/-- Fourier multiplier for Abel-regularized free evolution. -/
def freeSpectralMultiplier (ε t ξ : ℝ) : ℂ :=
  Complex.exp (-freeComplexTime ε t * (ξ : ℂ) ^ 2)

/-- The multiplier converges pointwise to the unitary real-time multiplier.
Strong operator convergence in L² is not yet asserted. -/
theorem freeSpectralMultiplier_continuousAt_zero (t ξ : ℝ) :
    ContinuousAt (fun ε : ℝ => freeSpectralMultiplier ε t ξ) 0 := by
  unfold freeSpectralMultiplier freeComplexTime
  fun_prop

theorem freeSpectralMultiplier_tendsto_realTime (t ξ : ℝ) :
    Tendsto (fun ε : ℝ => freeSpectralMultiplier ε t ξ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (freeSpectralMultiplier 0 t ξ)) := by
  exact (freeSpectralMultiplier_continuousAt_zero t ξ).tendsto.mono_left
    nhdsWithin_le_nhds

end
end Peters2024

#print axioms Peters2024.freeComplexTime_im
#print axioms Peters2024.freeComplexTime_ne_zero
#print axioms Peters2024.freeComplexTime_scaled_im
#print axioms Peters2024.freeComplexTime_scaled_slit
#print axioms Peters2024.freeDampedKernel_continuousAt_zero
#print axioms Peters2024.freeDampedKernel_tendsto_realTime
#print axioms Peters2024.freeDampedKernel_tendsto_of_damping
#print axioms Peters2024.freeSpectralMultiplier_continuousAt_zero
#print axioms Peters2024.freeSpectralMultiplier_tendsto_realTime
