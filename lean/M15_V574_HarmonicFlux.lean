import M15_V574_CurvatureMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact Ellis radial normalizing integrals and cumulative harmonic flux.
The electromagnetic or gravitational field-space interpretation is not assumed. -/
set_option linter.unnecessarySeqFocus false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace M15.HarmonicFlux
open M15.CurvatureMeasure

def primitive (a x : ℝ) : ℝ := Real.arctan (x/a)/a
def Fplus (x : ℝ) : ℝ := 1/2+Real.arctan x/Real.pi
def Fminus (x : ℝ) : ℝ := 1-Fplus x

theorem ellis_weight_formula (a x : ℝ) :
    harmonicWeight (ellisRadius a) x = 1/(a^2+x^2) := by
  rw [harmonicWeight,ellis_radius_sq]
theorem ellis_weight_scaled {a : ℝ} (ha : 0 < a) (x : ℝ) :
    harmonicWeight (ellisRadius a) x = (1/a^2)*(1+(x/a)^2)⁻¹ := by
  rw [ellis_weight_formula]
  field_simp [ha.ne',show a^2+x^2 ≠ 0 by positivity]
theorem ellis_weight_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (harmonicWeight (ellisRadius a)) := by
  have h := (integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹) (inv_ne_zero ha.ne')).2
    integrable_inv_one_add_sq
  have h' := h.const_mul (1/a^2)
  refine h'.congr (Eventually.of_forall fun x => ?_)
  rw [ellis_weight_scaled ha]
  simp [div_eq_mul_inv,mul_comm]
theorem primitive_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (primitive a) (harmonicWeight (ellisRadius a) x) x := by
  have h := (((hasDerivAt_id x).div_const a).arctan).div_const a
  convert h using 1
  rw [ellis_weight_formula]
  simp only [id_eq]
  field_simp [ha.ne',show a^2+x^2 ≠ 0 by positivity]
  <;> ring
theorem primitive_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (primitive a) atBot (𝓝 (-(Real.pi/2)/a)) := by
  have h : Tendsto (fun x : ℝ => x/a) atBot atBot := by
    simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atBot (inv_pos.mpr ha) : Tendsto (fun x : ℝ => a⁻¹*x) atBot atBot)
  exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h).div_const a
theorem primitive_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (primitive a) atTop (𝓝 ((Real.pi/2)/a)) := by
  have h : Tendsto (fun x : ℝ => x/a) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atTop (inv_pos.mpr ha) : Tendsto (fun x : ℝ => a⁻¹*x) atTop atTop)
  exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h).div_const a
theorem ellis_harmonic_total {a : ℝ} (ha : 0 < a) :
    total (harmonicWeight (ellisRadius a)) = Real.pi/a := by
  unfold total
  rw [integral_of_hasDerivAt_of_tendsto (primitive_deriv ha)
    (ellis_weight_integrable ha) (primitive_atBot ha) (primitive_atTop ha)]
  ring
theorem ellis_harmonic_cumulative {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cumulative (harmonicWeight (ellisRadius a)) b = (Real.arctan (b/a)+Real.pi/2)/a := by
  unfold cumulative
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => primitive_deriv ha x)
    (ellis_weight_integrable ha).integrableOn (primitive_atBot ha)]
  unfold primitive
  ring
theorem ellis_harmonic_fraction {a : ℝ} (ha : 0 < a) (x : ℝ) :
    fraction (harmonicWeight (ellisRadius a)) (a*x) = Fplus x := by
  unfold fraction Fplus
  rw [ellis_harmonic_cumulative ha,ellis_harmonic_total ha]
  field_simp [ha.ne',Real.pi_ne_zero]
  <;> ring
theorem ellis_curvature_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a)) := by
  have h := (ellis_weight_integrable ha).const_mul (2*a^2)
  exact h.congr (Eventually.of_forall fun x => (ellis_density ha x).symm)
theorem ellis_angular_curvature_total {a : ℝ} (ha : 0 < a) :
    (∫ x, 4*Real.pi*curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a) x) =
      8*Real.pi^2*a := by
  simp_rw [ellis_density ha,integral_const_mul]
  change 4*Real.pi*(2*a^2*total (harmonicWeight (ellisRadius a)))=_
  rw [ellis_harmonic_total ha]
  field_simp [ha.ne']
  <;> ring
theorem ellis_curvature_fraction {a : ℝ} (ha : 0 < a) (x : ℝ) :
    fraction (curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a)) (a*x) = Fplus x := by
  rw [ellis_fractions_equal ha,ellis_harmonic_fraction ha]
theorem Fplus_deriv (x : ℝ) : HasDerivAt Fplus (1/(Real.pi*(1+x^2))) x := by
  have h := ((Real.hasDerivAt_arctan x).div_const Real.pi).const_add (1/2)
  convert h using 1
  field_simp [Real.pi_ne_zero]
  ring
theorem Fminus_deriv (x : ℝ) : HasDerivAt Fminus (-1/(Real.pi*(1+x^2))) x := by
  convert (hasDerivAt_const x (1:ℝ)).sub (Fplus_deriv x) using 1
  ring
theorem Fminus_reciprocal {x : ℝ} (hx : 0 < x) :
    Fminus x = Real.arctan (1/x)/Real.pi := by
  rw [Fminus,Fplus,show (1:ℝ)/x=x⁻¹ by simp,Real.arctan_inv_of_pos hx]
  field_simp [Real.pi_ne_zero]
  <;> ring
theorem reciprocal_two : Fminus 2 = Fplus (1/2)-1/2 := by
  rw [Fminus_reciprocal (by norm_num : (0:ℝ)<2),Fplus]
  ring
theorem agnesi_profile (x : ℝ) :
    Real.pi * deriv Fplus x - 1/2 = (1-x^2)/(2*(1+x^2)) := by
  rw [(Fplus_deriv x).deriv]
  field_simp [Real.pi_ne_zero]
  <;> ring
theorem positive_flux (x : ℝ) : 0 < Fplus x := by
  unfold Fplus
  have h := Real.neg_pi_div_two_lt_arctan x
  have hh : -(1/2:ℝ) < Real.arctan x/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
  linarith
end M15.HarmonicFlux
