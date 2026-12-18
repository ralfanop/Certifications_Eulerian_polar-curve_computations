import Manuscript15.CreaseUniformPhaseRemainder20261201
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory
namespace Manuscript15.CreaseIntegratedPhase20261201
open Manuscript15.CreaseAnalyticKernel20261127
open Manuscript15.CreaseUniformPhaseRemainder20261201

def kernel (k t : ℝ) : ℝ :=
  k / Real.sqrt (1+(1+k^2)*(Real.sinh t)^2)

def phase (k u : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..u, kernel k t

def coeff (K R : ℝ) : ℝ :=
  (3*K/8)*(1+K^2)^2*(Real.exp R)^4+
    (K*(1+K^2)/2)*Real.exp R*(Real.exp R+1)

theorem kernel_continuous (k : ℝ) : Continuous (kernel k) := by
  unfold kernel
  apply continuous_const.div
  · fun_prop
  · intro t
    exact (Real.sqrt_pos.2 (by positivity : 0 < 1+(1+k^2)*(Real.sinh t)^2)).ne'

theorem phase_original_integral (k u : ℝ) :
    (∫ t in (0:ℝ)..u, (k/Real.sqrt (1+k^2)) /
      Real.sqrt ((Real.cosh t)^2-(k/Real.sqrt (1+k^2))^2)) = phase k u := by
  unfold phase kernel
  simp_rw [actual_phase_kernel_reparametrization]

theorem polynomial_integral (k u : ℝ) :
    (∫ t in (0:ℝ)..u, k-(k*(1+k^2)/2)*t^2) =
      k*u-k*(1+k^2)*u^3/6 := by
  have h : Continuous (fun t : ℝ => (k*(1+k^2)/2)*t^2) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  simp
  ring

theorem abs_le_on_interval (u t : ℝ) (ht : t ∈ uIoc 0 u) :
    |t| ≤ |u| := by
  have h : t ∈ uIcc (0:ℝ) u := uIoc_subset_uIcc ht
  rcases le_total (0:ℝ) u with hu | hu
  · rw [uIcc_of_le hu] at h
    rw [abs_of_nonneg h.1, abs_of_nonneg hu]
    exact h.2
  · rw [uIcc_of_ge hu] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos hu]
    linarith [h.1]

theorem integrated_uniform_fifth (K R k u : ℝ)
    (hk : 0 ≤ k) (hkK : k ≤ K) (hu : |u| ≤ R) :
    |phase k u - (k*u-k*(1+k^2)*u^3/6)| ≤ coeff K R * |u|^5 := by
  have hK : 0 ≤ K := hk.trans hkK
  have hC : 0 ≤ coeff K R := by unfold coeff; positivity
  have hp : Continuous (fun t : ℝ => k-(k*(1+k^2)/2)*t^2) := by fun_prop
  have hpoint : ∀ t ∈ uIoc (0:ℝ) u,
      ‖kernel k t - (k-(k*(1+k^2)/2)*t^2)‖ ≤ coeff K R * |u|^4 := by
    intro t ht
    have ht' := abs_le_on_interval u t ht
    rw [Real.norm_eq_abs]
    have he : kernel k t - (k-(k*(1+k^2)/2)*t^2) =
        k/Real.sqrt (1+(1+k^2)*(Real.sinh t)^2)-k+k*(1+k^2)*t^2/2 := by
      unfold kernel
      ring
    rw [he]
    calc
      _ ≤ coeff K R * |t|^4 := uniform_actual_kernel K R k t hk hkK (ht'.trans hu)
      _ ≤ _ := by gcongr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub
    ((kernel_continuous k).intervalIntegrable _ _) (hp.intervalIntegrable _ _),
    polynomial_integral] at hb
  unfold phase
  simpa only [sub_zero, pow_succ, mul_assoc] using hb

end Manuscript15.CreaseIntegratedPhase20261201

#print axioms Manuscript15.CreaseIntegratedPhase20261201.kernel_continuous
#print axioms Manuscript15.CreaseIntegratedPhase20261201.phase_original_integral
#print axioms Manuscript15.CreaseIntegratedPhase20261201.polynomial_integral
#print axioms Manuscript15.CreaseIntegratedPhase20261201.abs_le_on_interval
#print axioms Manuscript15.CreaseIntegratedPhase20261201.integrated_uniform_fifth
