import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500

/- Historical source: FermionicCostReduction.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 DEDEKIND_COMPLETE, Proposition ph-F-cost, Theorem ph-F-saturation,
Proposition ph-F-response and Corollary ph-F-calibration.
The finite-dimensional spinor and scalar kernel identities are explicit.
The ordered evolution, Fourier inversion and long-time limit are separate
analytic obligations. -/
noncomputable section
set_option maxHeartbeats 0
namespace M15.Semantic504Batch8.FermionicCostReduction

def radicand (Δ w : ℝ) : ℝ := Δ^2-w^2/4
def cost (Δ w : ℝ) : ℝ := Δ-Real.sqrt (radicand Δ w)
def multiplier (Δ ξ : ℝ) : ℝ := 4*Δ/(4*Δ^2+ξ^2)
def norm2 (a b : ℂ) : ℝ := Complex.normSq a+Complex.normSq b
def H₁ (Δ w : ℝ) (a b : ℂ) : ℂ := Δ*b+Complex.I*w*a/2
def H₂ (Δ w : ℝ) (a b : ℂ) : ℂ := Δ*a-Complex.I*w*b/2

theorem mismatch_gauge_invariant (η β f : ℝ) :
    (η+2*f)-2*(β+f)=η-2*β := by ring

theorem radicand_positive (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    0 < radicand Δ w := by
  unfold radicand
  have h := abs_lt.mp hw
  have hp := mul_pos (show 0 < 2*Δ-w by linarith) (show 0 < 2*Δ+w by linarith)
  nlinarith

theorem root_at_most_gap (Δ w : ℝ) (hΔ : 0 ≤ Δ) :
    Real.sqrt (radicand Δ w) ≤ Δ := by
  have h : radicand Δ w ≤ Δ^2 := by unfold radicand; nlinarith [sq_nonneg w]
  calc
    _ ≤ Real.sqrt (Δ^2) := Real.sqrt_le_sqrt h
    _ = Δ := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hΔ]

theorem cost_nonnegative (Δ w : ℝ) (hΔ : 0 ≤ Δ) :
    0 ≤ cost Δ w := by
  unfold cost
  linarith [root_at_most_gap Δ w hΔ]

theorem cost_zero_iff (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w = 0 ↔ w=0 := by
  constructor
  · intro h
    have hr := Real.sq_sqrt (radicand_positive Δ w hΔ hw).le
    have he : Real.sqrt (radicand Δ w)=Δ := by unfold cost at h; linarith
    rw [he] at hr
    unfold radicand at hr
    nlinarith
  · rintro rfl
    simp [cost,radicand,Real.sqrt_sq_eq_abs,abs_of_pos hΔ]

theorem cost_even (Δ w : ℝ) :
    cost Δ (-w)=cost Δ w := by
  unfold cost radicand
  rw [show (-w)^2=w^2 by ring]

theorem cost_rationalised (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w=w^2/(4*(Δ+Real.sqrt (radicand Δ w))) := by
  have hp := Real.sqrt_nonneg (radicand Δ w)
  have hr := Real.sq_sqrt (radicand_positive Δ w hΔ hw).le
  change (Real.sqrt (radicand Δ w))^2 = Δ^2-w^2/4 at hr
  unfold cost
  apply (eq_div_iff (show 4*(Δ+Real.sqrt (radicand Δ w)) ≠ 0 by linarith)).2
  linear_combination -4 * hr

theorem cost_quadratic_lower (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    w^2/(8*Δ) ≤ cost Δ w := by
  rw [cost_rationalised Δ w hΔ hw]
  have hp := Real.sqrt_nonneg (radicand Δ w)
  have hq := root_at_most_gap Δ w hΔ.le
  apply (div_le_div_iff₀ (by positivity : 0 < 8*Δ)
    (by linarith : 0 < 4*(Δ+Real.sqrt (radicand Δ w)))).2
  nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hq)]

theorem cost_quadratic_upper (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w ≤ w^2/(4*Δ) := by
  rw [cost_rationalised Δ w hΔ hw]
  have hp := Real.sqrt_nonneg (radicand Δ w)
  apply (div_le_div_iff₀ (by linarith : 0 < 4*(Δ+Real.sqrt (radicand Δ w)))
    (by positivity : 0 < 4*Δ)).2
  nlinarith [mul_nonneg (sq_nonneg w) hp]

theorem cost_strict_in_abs (Δ u w : ℝ) (hΔ : 0 < Δ)
    (hu : |u| < |w|) (hw : |w| < 2*Δ) :
    cost Δ u < cost Δ w := by
  have hru := radicand_positive Δ u hΔ (lt_trans hu hw)
  have hrw := radicand_positive Δ w hΔ hw
  have hs : u^2<w^2 := by
    have hh := mul_pos (sub_pos.mpr hu)
      (show 0 < |w|+|u| by linarith [abs_nonneg u])
    nlinarith [sq_abs u,sq_abs w]
  have hrr : radicand Δ w < radicand Δ u := by unfold radicand; linarith
  have hroot := Real.sqrt_lt_sqrt hrw.le hrr
  unfold cost
  linarith

theorem induced_inertia_gap (Δ : ℝ) (hΔ : 0 < Δ) :
    (1/(4*Δ))*(2*Δ)=1/2 := by
  field_simp [ne_of_gt hΔ] <;> ring

theorem cost_polynomial_matching (u : ℝ) :
    let p := u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256
    (1-p)^2-(1-u) =
      u^6*(21/512+3*u/256+81*u^2/16384+35*u^3/16384+49*u^4/65536) := by
  dsimp
  ring

theorem cost_taylor_rescaling (Δ w : ℝ) (hΔ : 0 < Δ) :
    let u := w^2/(4*Δ^2)
    Δ*(u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256)=
      w^2/(8*Δ)+w^4/(128*Δ^3)+w^6/(1024*Δ^5)+
      5*w^8/(32768*Δ^7)+7*w^10/(262144*Δ^9) := by
  dsimp
  field_simp [ne_of_gt hΔ] <;> ring

theorem spinor_generator_square (Δ w : ℝ) (a b : ℂ) :
    H₁ Δ w (H₁ Δ w a b) (H₂ Δ w a b) = (radicand Δ w : ℂ)*a ∧
    H₂ Δ w (H₁ Δ w a b) (H₂ Δ w a b) = (radicand Δ w : ℂ)*b := by
  unfold H₁ H₂ radicand
  push_cast
  constructor
  · linear_combination ((w:ℂ)^2*a/4)*Complex.I_sq
  · linear_combination ((w:ℂ)^2*b/4)*Complex.I_sq

theorem spinor_positive_projection (Δ w : ℝ) (a : ℂ) :
    H₁ Δ w a (-a)+H₂ Δ w a (-a)=Complex.I*w*a := by
  unfold H₁ H₂
  ring

theorem saturation_forces_zero_mismatch (Δ w : ℝ) (a : ℂ) (ha : a ≠ 0)
    (h : H₁ Δ w a (-a)+H₂ Δ w a (-a)=0) :
    w=0 := by
  rw [spinor_positive_projection] at h
  have h' : Complex.I*(w:ℂ)=0 := (mul_eq_zero.mp h).resolve_right ha
  have hw : (w:ℂ)=0 := (mul_eq_zero.mp h').resolve_left Complex.I_ne_zero
  exact_mod_cast hw

theorem norm_balance_real_coordinates (Δ w ar ai br bi : ℝ) :
    2*(ar*(-Δ*br+w*ai/2)+ai*(-Δ*bi-w*ar/2)+
       br*(-Δ*ar-w*bi/2)+bi*(-Δ*ai+w*br/2)) =
      -4*Δ*(ar*br+ai*bi) := by ring

theorem saturation_defect_real_coordinates (Δ ar ai br bi : ℝ) :
    2*Δ*(ar^2+ai^2+br^2+bi^2)+4*Δ*(ar*br+ai*bi)=
    2*Δ*((ar+br)^2+(ai+bi)^2) := by ring

theorem response_multiplier_pos (Δ ξ : ℝ) (hΔ : 0 < Δ) :
    0 < multiplier Δ ξ := by
  unfold multiplier
  have hden : 0 < 4*Δ^2+ξ^2 := by positivity
  exact div_pos (by positivity) hden

theorem response_multiplier_bound (Δ ξ : ℝ) (hΔ : 0 < Δ) :
    multiplier Δ ξ ≤ 1/Δ := by
  unfold multiplier
  have hd : 0 < 4*Δ^2+ξ^2 := by positivity
  apply (div_le_div_iff₀ hd hΔ).2
  nlinarith [sq_nonneg ξ]

theorem response_local_coefficient (Δ : ℝ) (hΔ : 0 < Δ) :
    multiplier Δ 0/8=1/(8*Δ) := by
  unfold multiplier
  field_simp [ne_of_gt hΔ] <;> ring

theorem response_decay_bound (Δ ξ : ℝ) (hΔ : 0 < Δ) (hξ : ξ ≠ 0) :
    multiplier Δ ξ ≤ 4*Δ/ξ^2 := by
  unfold multiplier
  have hp : 0 < ξ^2 := by positivity
  have hd : 0 < 4*Δ^2+ξ^2 := by positivity
  apply (div_le_div_iff₀ hd hp).2
  nlinarith [mul_nonneg hΔ.le (sq_nonneg Δ)]

theorem golden_relative_increment :
    (Real.pi*Real.sqrt 5)*(1/(2*Real.sqrt 5))=Real.pi/2 := by
  have h : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h] <;> ring

end M15.Semantic504Batch8.FermionicCostReduction

#print axioms M15.Semantic504Batch8.FermionicCostReduction.mismatch_gauge_invariant
#print axioms M15.Semantic504Batch8.FermionicCostReduction.radicand_positive
#print axioms M15.Semantic504Batch8.FermionicCostReduction.root_at_most_gap
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_nonnegative
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_zero_iff
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_even
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_rationalised
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_quadratic_lower
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_quadratic_upper
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_strict_in_abs
#print axioms M15.Semantic504Batch8.FermionicCostReduction.induced_inertia_gap
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_polynomial_matching
#print axioms M15.Semantic504Batch8.FermionicCostReduction.cost_taylor_rescaling
#print axioms M15.Semantic504Batch8.FermionicCostReduction.spinor_generator_square
#print axioms M15.Semantic504Batch8.FermionicCostReduction.spinor_positive_projection
#print axioms M15.Semantic504Batch8.FermionicCostReduction.saturation_forces_zero_mismatch
#print axioms M15.Semantic504Batch8.FermionicCostReduction.norm_balance_real_coordinates
#print axioms M15.Semantic504Batch8.FermionicCostReduction.saturation_defect_real_coordinates
#print axioms M15.Semantic504Batch8.FermionicCostReduction.response_multiplier_pos
#print axioms M15.Semantic504Batch8.FermionicCostReduction.response_multiplier_bound
#print axioms M15.Semantic504Batch8.FermionicCostReduction.response_local_coefficient
#print axioms M15.Semantic504Batch8.FermionicCostReduction.response_decay_bound
#print axioms M15.Semantic504Batch8.FermionicCostReduction.golden_relative_increment
