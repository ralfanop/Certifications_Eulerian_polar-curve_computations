import FeynmanOscillatoryBoundary
import FeynmanStrongL2Dominated
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Free Euclidean evolution on actual Mathlib L², with the 2π Fourier convention.
The zero-damping limit is strong, not operator-norm convergence.
No curved-surface path-integral identification is claimed. -/
namespace Peters2024
noncomputable section
open MeasureTheory Filter Topology
open scoped Topology ComplexInnerProductSpace

abbrev FreeL2 := Lp ℂ 2 (volume : Measure ℝ)

def freeFourier : FreeL2 ≃ₗᵢ[ℂ] FreeL2 :=
  Lp.fourierTransformₗᵢ ℝ ℂ

/-- Mathlib uses cyclic frequency, whereas the original multiplier uses angular
frequency. Clamp damping to zero on the negative half-line to define a total map. -/
def freeFourierMultiplier (ε t ξ : ℝ) : ℂ :=
  freeSpectralMultiplier (max ε 0) t (2 * Real.pi * ξ)

theorem freeSpectralMultiplier_norm (ε t k : ℝ) :
    ‖freeSpectralMultiplier ε t k‖ = Real.exp (-ε * k ^ 2) := by
  rw [freeSpectralMultiplier, Complex.norm_exp]
  congr 1
  simp [freeComplexTime, Complex.mul_re, Complex.mul_im, pow_two]
  <;> ring

theorem freeFourierMultiplier_bound (ε t ξ : ℝ) :
    ‖freeFourierMultiplier ε t ξ‖ ≤ 1 := by
  rw [freeFourierMultiplier, freeSpectralMultiplier_norm, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (sq_nonneg _)))

theorem freeFourierMultiplier_measurable (ε t : ℝ) :
    Continuous (freeFourierMultiplier ε t) := by
  unfold freeFourierMultiplier freeSpectralMultiplier freeComplexTime
  fun_prop

theorem freeFourierMultiplier_limit (t ξ : ℝ) :
    ContinuousAt (fun ε : ℝ => freeFourierMultiplier ε t ξ) 0 := by
  have h : ContinuousAt (fun ε : ℝ => max ε 0) 0 :=
    (continuous_id.max continuous_const).continuousAt
  have h' := (freeSpectralMultiplier_continuousAt_zero t (2 * Real.pi * ξ))
  have hc : ContinuousAt (fun x : ℝ => freeSpectralMultiplier x t (2 * Real.pi * ξ)) (max (0 : ℝ) 0) := by simpa using h'
  simpa [freeFourierMultiplier, Function.comp_def] using hc.comp h

theorem freeMultiplier_memLp (ε t : ℝ) (g : FreeL2) :
    MemLp (fun ξ => freeFourierMultiplier ε t ξ * g ξ) 2 volume := by
  apply g.memLp.mono
  · exact (freeFourierMultiplier_measurable ε t).aestronglyMeasurable.mul g.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (freeFourierMultiplier_bound ε t ξ))

def freeMultiply (ε t : ℝ) (g : FreeL2) : FreeL2 :=
  (freeMultiplier_memLp ε t g).toLp _

theorem freeMultiply_ae (ε t : ℝ) (g : FreeL2) :
    (fun ξ => freeMultiply ε t g ξ) =ᵐ[volume]
      (fun ξ => freeFourierMultiplier ε t ξ * g ξ) :=
  (freeMultiplier_memLp ε t g).coeFn_toLp

theorem freeMultiply_contraction (ε t : ℝ) (g : FreeL2) :
    ‖freeMultiply ε t g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [freeMultiply_ae ε t g] with ξ hξ
  rw [hξ, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (freeFourierMultiplier_bound ε t ξ)

def freePropagator (ε t : ℝ) (f : FreeL2) : FreeL2 :=
  freeFourier.symm (freeMultiply ε t (freeFourier f))

theorem freePropagator_contraction (ε t : ℝ) (f : FreeL2) :
    ‖freePropagator ε t f‖ ≤ ‖f‖ := by
  unfold freePropagator
  rw [freeFourier.symm.norm_map, ← freeFourier.norm_map f]
  exact freeMultiply_contraction ε t (freeFourier f)

theorem freeLp_norm_sq_integral (g : FreeL2) :
    ‖g‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
  have h : inner ℂ g g = ∫ ξ : ℝ, inner ℂ (g ξ) (g ξ) :=
    L2.inner_def g g
  simp_rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem freePropagator_plancherel_error (ε t : ℝ) (f : FreeL2) :
    ‖freePropagator ε t f - freePropagator 0 t f‖ ^ 2 =
      ∫ ξ : ℝ, ‖freeFourierMultiplier ε t ξ - freeFourierMultiplier 0 t ξ‖ ^ 2 *
        ‖freeFourier f ξ‖ ^ 2 := by
  let g := freeFourier f
  change ‖freeFourier.symm (freeMultiply ε t g) -
    freeFourier.symm (freeMultiply 0 t g)‖ ^ 2 = _
  rw [← map_sub, freeFourier.symm.norm_map, freeLp_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (freeMultiply ε t g) (freeMultiply 0 t g),
    freeMultiply_ae ε t g, freeMultiply_ae 0 t g] with ξ hs hε h0
  change ‖(freeMultiply ε t g - freeMultiply 0 t g) ξ‖ ^ 2 =
    ‖freeFourierMultiplier ε t ξ - freeFourierMultiplier 0 t ξ‖ ^ 2 * ‖g ξ‖ ^ 2
  rw [hs, Pi.sub_apply, hε, h0, ← sub_mul, norm_mul, mul_pow]

theorem freePropagator_strong_seq (t : ℝ) (f : FreeL2)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => freePropagator (ε n) t f) atTop (𝓝 (freePropagator 0 t f)) := by
  let g := freeFourier f
  let err := fun n ξ => freeFourierMultiplier (ε n) t ξ - freeFourierMultiplier 0 t ξ
  have hg : Integrable (fun ξ : ℝ => ‖g ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm g.aestronglyMeasurable).mp g.memLp
  have hm : ∀ n, AEStronglyMeasurable (fun ξ : ℝ => ‖err n ξ‖ ^ 2 * ‖g ξ‖ ^ 2) volume := by
    intro n
    have hc : Continuous (err n) :=
      (freeFourierMultiplier_measurable (ε n) t).sub (freeFourierMultiplier_measurable 0 t)
    exact (hc.aestronglyMeasurable.norm.pow 2).mul (g.aestronglyMeasurable.norm.pow 2)
  have hb : ∀ n ξ, ‖err n ξ‖ ≤ 2 := by
    intro n ξ
    exact (norm_sub_le _ _).trans (by
      linarith [freeFourierMultiplier_bound (ε n) t ξ, freeFourierMultiplier_bound 0 t ξ])
  have hl : ∀ ξ, Tendsto (fun n => err n ξ) atTop (𝓝 0) := by
    intro ξ
    have h := (freeFourierMultiplier_limit t ξ).tendsto.comp hε
    simpa [err, Function.comp_def] using h.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => freeFourierMultiplier 0 t ξ) atTop
        (𝓝 (freeFourierMultiplier 0 t ξ)))
  have hi := spectralError_L2_fourier_density err (fun ξ => g ξ) hg hm hb hl
  have hs : Tendsto (fun n => ‖freePropagator (ε n) t f - freePropagator 0 t f‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [freePropagator_plancherel_error] using hi
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hr

theorem freePropagator_strong_limit (t : ℝ) (f : FreeL2) :
    Tendsto (fun ε : ℝ => freePropagator ε t f) (𝓝[>] 0) (𝓝 (freePropagator 0 t f)) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro ε hε
  exact freePropagator_strong_seq t f ε hε

end
end Peters2024

#print axioms Peters2024.freeSpectralMultiplier_norm
#print axioms Peters2024.freeFourierMultiplier_bound
#print axioms Peters2024.freeFourierMultiplier_measurable
#print axioms Peters2024.freeFourierMultiplier_limit
#print axioms Peters2024.freeMultiplier_memLp
#print axioms Peters2024.freeMultiply_ae
#print axioms Peters2024.freeMultiply_contraction
#print axioms Peters2024.freePropagator_contraction
#print axioms Peters2024.freeLp_norm_sq_integral
#print axioms Peters2024.freePropagator_plancherel_error
#print axioms Peters2024.freePropagator_strong_seq
#print axioms Peters2024.freePropagator_strong_limit
