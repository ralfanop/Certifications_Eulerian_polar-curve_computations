import M15_V607O_CoreResummation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Absolute translated Taylor coefficients, recovered from a single
global coefficient sequence by differentiating finite polynomials.
The error for every coefficient is controlled by a Cauchy circle. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Threshold

theorem fixedTaylor_derivative {F : ℂ→ℂ} (hF : Differentiable ℂ F) (m : ℕ) :
    fixedTaylor F m=iteratedDeriv m F 0/(m.factorial:ℂ) := by
  have ha := (hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasFPowerSeriesAt
  have h := ha.eq_formalMultilinearSeries ha.analyticAt.hasFPowerSeriesAt
  simp only [NNReal.coe_one] at h
  unfold fixedTaylor
  rw [h,FormalMultilinearSeries.apply_eq_prod_smul_coeff,FormalMultilinearSeries.coeff_ofScalars]
  simp

def translatedAbsoluteTaylor (F : ℂ→ℂ) (b : ℂ) (m : ℕ) : ℂ :=
  fixedTaylor (fun z => F (z+b)) m

def translatedPolynomialTaylor (F : ℂ→ℂ) (b : ℂ) (m N : ℕ) : ℂ :=
  iteratedDeriv m (fun z => entirePartialSum F (z+b) N) 0/(m.factorial:ℂ)

theorem translatedAbsoluteTaylor_hasSum {F : ℂ→ℂ} (hF : Differentiable ℂ F) (b z : ℂ) :
    HasSum (fun m => z^m*translatedAbsoluteTaylor F b m) (F (z+b)) :=
  entirePartialSum_hasSum (hF.comp (differentiable_id.add_const b)) z

theorem translatedPolynomialTaylor_error {F : ℂ→ℂ} (hF : Differentiable ℂ F)
    (b : ℂ) (m N : ℕ) :
    ‖translatedAbsoluteTaylor F b m-translatedPolynomialTaylor F b m N‖≤
      entireCauchyError F b N := by
  let P := fun z : ℂ => entirePartialSum F (z+b) N
  let H := fun z : ℂ => F (z+b)-P z
  have hP : Differentiable ℂ P := by
    unfold P entirePartialSum
    fun_prop
  have hFb : Differentiable ℂ (fun z => F (z+b)) := hF.comp (differentiable_id.add_const b)
  have hH : Differentiable ℂ H := hFb.sub hP
  have hCircle : ∀ z : ℂ, ‖z‖=1 → ‖H z‖≤entireCauchyError F b N := by
    intro z hz
    have hp : ‖z+b‖/entireCauchyRadius b≤1/2 := by
      apply (div_le_iff₀ (entireCauchyRadius_pos b)).mpr
      unfold entireCauchyRadius
      linarith [norm_add_le z b]
    have h := fixedTaylor_remainder hF (entireCauchyRadius_pos b) (entireCauchyEnvelope_pos F b).le
      (entireCauchyEnvelope_bound hF b) hp N
    unfold H P entirePartialSum entireCauchyError
    simp only [smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (entireCauchyRadius_pos b).le) hp N) (by have := entireCauchyEnvelope_pos F b; positivity))
  have h := fixedTaylor_bound hH (R:=1) (by norm_num) hCircle m
  rw [show fixedTaylor H m=translatedAbsoluteTaylor F b m-translatedPolynomialTaylor F b m N by
      unfold H translatedAbsoluteTaylor translatedPolynomialTaylor
      rw [fixedTaylor_sub hFb hP,fixedTaylor_derivative hP]] at h
  simpa using h

theorem translatedPolynomialTaylor_tendsto {F : ℂ→ℂ} (hF : Differentiable ℂ F)
    (b : ℂ) (m : ℕ) :
    Tendsto (translatedPolynomialTaylor F b m) atTop (𝓝 (translatedAbsoluteTaylor F b m)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (entireCauchyError_tendsto F b)
  filter_upwards with N
  rw [norm_sub_rev]
  exact translatedPolynomialTaylor_error hF b m N

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def deckAbsoluteA (j : ℤ) (m : ℕ) : ℂ := translatedAbsoluteTaylor (g.centerA c) (deck j 0) m
def deckAbsoluteB (j : ℤ) (m : ℕ) : ℂ := translatedAbsoluteTaylor (g.centerB c) (deck j 0) m

theorem deckAbsolute_hasSum (j : ℤ) (ζ : ℂ) :
    HasSum (fun m => ζ^m*g.deckAbsoluteA c j m) (g.centerA c (deck j ζ)) ∧
    HasSum (fun m => ζ^m*g.deckAbsoluteB c j m) (g.centerB c (deck j ζ)) := by
  have h : ζ+deck j 0=deck j ζ := by simp [deck]
  rw [← h]
  exact ⟨translatedAbsoluteTaylor_hasSum (g.centerA_entire_diff c) _ _,
    translatedAbsoluteTaylor_hasSum (g.centerB_entire_diff c) _ _⟩

theorem deckAbsolute_coefficient_error (j : ℤ) (m N : ℕ) :
    ‖g.deckAbsoluteA c j m-translatedPolynomialTaylor (g.centerA c) (deck j 0) m N‖ /
      entireCauchyEnvelope (g.centerA c) (deck j 0)≤2*(1/2:ℝ)^N ∧
    ‖g.deckAbsoluteB c j m-translatedPolynomialTaylor (g.centerB c) (deck j 0) m N‖ /
      entireCauchyEnvelope (g.centerB c) (deck j 0)≤2*(1/2:ℝ)^N := by
  constructor
  · apply (div_le_iff₀ (entireCauchyEnvelope_pos _ _)).mpr
    exact (translatedPolynomialTaylor_error (g.centerA_entire_diff c) _ _ _).trans_eq
      (by unfold entireCauchyError; ring)
  · apply (div_le_iff₀ (entireCauchyEnvelope_pos _ _)).mpr
    exact (translatedPolynomialTaylor_error (g.centerB_entire_diff c) _ _ _).trans_eq
      (by unfold entireCauchyError; ring)

end M15.Normalized.ComplexGeometry.LogGeometry
