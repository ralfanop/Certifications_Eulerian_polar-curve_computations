import M15_V607N_AbsoluteRadialAudit
import M15_V607K_CauchyCoefficients

/-! Global resummation in the *logarithmic* spectral coordinate, rather
than extrapolating the local threshold series to arbitrarily large deck
indices. One Taylor coefficient array works on the entire log plane. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Threshold

def entirePartialSum (F : ℂ→ℂ) (z : ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.range N, z^m*fixedTaylor F m

def entireCauchyRadius (z : ℂ) : ℝ := 2*(‖z‖+1)

def entireCauchyEnvelope (F : ℂ→ℂ) (z : ℂ) : ℝ :=
  max 1 (sSup ((fun w : ℂ => ‖F w‖) '' sphere 0 (entireCauchyRadius z)))

def entireCauchyError (F : ℂ→ℂ) (z : ℂ) (N : ℕ) : ℝ :=
  2*entireCauchyEnvelope F z*(1/2:ℝ)^N

theorem entireCauchyRadius_pos (z : ℂ) : 0<entireCauchyRadius z := by
  unfold entireCauchyRadius; positivity

theorem entireCauchyRadius_half (z : ℂ) : ‖z‖/entireCauchyRadius z≤1/2 := by
  apply (div_le_iff₀ (entireCauchyRadius_pos z)).mpr
  unfold entireCauchyRadius; linarith

theorem entireCauchyEnvelope_pos (F : ℂ→ℂ) (z : ℂ) : 0<entireCauchyEnvelope F z :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem entireCauchyEnvelope_bound {F : ℂ→ℂ} (hF : Differentiable ℂ F)
    (z w : ℂ) (hw : ‖w‖=entireCauchyRadius z) : ‖F w‖≤entireCauchyEnvelope F z := by
  have hc : IsCompact ((fun w : ℂ => ‖F w‖) '' sphere 0 (entireCauchyRadius z)) :=
    (isCompact_sphere _ _).image hF.continuous.norm
  have hm : ‖F w‖ ∈ (fun w : ℂ => ‖F w‖) '' sphere 0 (entireCauchyRadius z) :=
    ⟨w,by simpa only [mem_sphere,dist_zero_right] using hw,rfl⟩
  exact (le_csSup hc.bddAbove hm).trans (le_max_right _ _)

theorem entireCauchyError_pos (F : ℂ→ℂ) (z : ℂ) (N : ℕ) :
    0<entireCauchyError F z N := by
  unfold entireCauchyError
  have h := entireCauchyEnvelope_pos F z
  positivity

theorem entireCauchyError_tendsto (F : ℂ→ℂ) (z : ℂ) :
    Tendsto (entireCauchyError F z) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : (1/2:ℝ)<1)).const_mul (2*entireCauchyEnvelope F z)
  simpa only [mul_zero,entireCauchyError] using h

theorem entirePartialSum_hasSum {F : ℂ→ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    HasSum (fun m => z^m*fixedTaylor F m) (F z) := by
  simpa only [smul_eq_mul] using fixedTaylor_hasSum hF z

theorem entirePartialSum_tendsto {F : ℂ→ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    Tendsto (entirePartialSum F z) atTop (𝓝 (F z)) :=
  (entirePartialSum_hasSum hF z).tendsto_sum_nat

/-- Fixed coefficients, with an arbitrary-point geometric error bound
that allows the enclosing Cauchy circle to grow with the sheet. -/
theorem entirePartialSum_error {F : ℂ→ℂ} (hF : Differentiable ℂ F) (z : ℂ) (N : ℕ) :
    ‖F z-entirePartialSum F z N‖≤entireCauchyError F z N := by
  have h := fixedTaylor_remainder hF (entireCauchyRadius_pos z)
    (entireCauchyEnvelope_pos F z).le (entireCauchyEnvelope_bound hF z)
    (entireCauchyRadius_half z) N
  unfold entirePartialSum entireCauchyError
  simp only [smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (entireCauchyRadius_pos z).le) (entireCauchyRadius_half z) N)
    (by have := entireCauchyEnvelope_pos F z; positivity))

/-- A uniform absolute error after division by the actual Cauchy
envelope, for every point of the logarithmic cover. -/
theorem entirePartialSum_weighted_error {F : ℂ→ℂ} (hF : Differentiable ℂ F) (N : ℕ) :
    ∀ z : ℂ, ‖F z-entirePartialSum F z N‖/entireCauchyEnvelope F z≤2*(1/2:ℝ)^N := by
  intro z
  apply (div_le_iff₀ (entireCauchyEnvelope_pos F z)).mpr
  exact (entirePartialSum_error hF z N).trans_eq (by unfold entireCauchyError; ring)

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem centerA_entire_diff : Differentiable ℂ (g.centerA c) :=
  Complex.analyticOnNhd_univ_iff_differentiable.mp (g.centerA_analytic c)

theorem centerB_entire_diff : Differentiable ℂ (g.centerB c) :=
  Complex.analyticOnNhd_univ_iff_differentiable.mp (g.centerB_analytic c)

def absoluteLogCoverA (m : ℕ) : ℂ := fixedTaylor (g.centerA c) m
def absoluteLogCoverB (m : ℕ) : ℂ := fixedTaylor (g.centerB c) m

theorem absoluteLogCover_hasSum (ζ : ℂ) :
    HasSum (fun m => ζ^m*g.absoluteLogCoverA c m) (g.centerA c ζ) ∧
    HasSum (fun m => ζ^m*g.absoluteLogCoverB c m) (g.centerB c ζ) :=
  ⟨entirePartialSum_hasSum (g.centerA_entire_diff c) ζ,
   entirePartialSum_hasSum (g.centerB_entire_diff c) ζ⟩

theorem absoluteLogCover_all_sheets (ζ : ℂ) (N : ℕ) :
    ∀ j : ℤ,
      ‖g.centerA c (deck j ζ)-∑ m ∈ Finset.range N,(deck j ζ)^m*g.absoluteLogCoverA c m‖/
        entireCauchyEnvelope (g.centerA c) (deck j ζ)≤2*(1/2:ℝ)^N ∧
      ‖g.centerB c (deck j ζ)-∑ m ∈ Finset.range N,(deck j ζ)^m*g.absoluteLogCoverB c m‖/
        entireCauchyEnvelope (g.centerB c) (deck j ζ)≤2*(1/2:ℝ)^N := by
  intro j
  exact ⟨entirePartialSum_weighted_error (g.centerA_entire_diff c) N _,
    entirePartialSum_weighted_error (g.centerB_entire_diff c) N _⟩

end M15.Normalized.ComplexGeometry.LogGeometry
