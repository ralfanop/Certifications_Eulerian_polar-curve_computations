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

/- Historical source: EWAngularThreshold.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
namespace M15.Semantic504Batch8.EWAngularThreshold

-- Section 9, eqs. ew-angular-transition, ew-angular-critical.
def angularIndex (l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ)+1)
def criticalQuartic (L : ℝ) : ℝ := (4*L^2-246*L-412)/96

theorem scalar_quadratic (j L : ℝ) :
    (j-5)/2-L=(j-5-2*L)/2 := by ring

theorem critical_quartic (L j : ℝ) (hj : j=5+2*L) :
    (5*j^2-205*j+488)/96+L*(13-j)/12=criticalQuartic L := by
  rw [hj]
  unfold criticalQuartic
  ring

theorem critical_low (l : ℕ) (hl : l ≤ 7) :
    criticalQuartic (angularIndex l) < 0 := by
  have h : (l : ℝ) ≤ 7 := by exact_mod_cast hl
  have h0 : 0 ≤ (l : ℝ) := by positivity
  have hL : 0 ≤ angularIndex l := by unfold angularIndex; positivity
  have hL' : angularIndex l ≤ 56 := by
    unfold angularIndex
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  unfold criticalQuartic
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hL')]

theorem critical_high (l : ℕ) (hl : 8 ≤ l) :
    0 < criticalQuartic (angularIndex l) := by
  have h : (8:ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h0 : 0 ≤ (l : ℝ) := by positivity
  have hL : 72 ≤ angularIndex l := by
    unfold angularIndex
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  unfold criticalQuartic
  nlinarith [mul_nonneg (show 0 ≤ angularIndex l by unfold angularIndex; positivity)
    (sub_nonneg.mpr hL)]

theorem maxwell_strict_comparison (L R S : ℝ) (hL : 0 < L)
    (hR : 0 < R) (hRS : R < S) : L/S^2 < L/R^2 := by
  have hS : 0 < S := hR.trans hRS
  apply (div_lt_div_iff₀ (by positivity : 0 < S^2) (by positivity : 0 < R^2)).2
  have hsq : R^2 < S^2 := by nlinarith [mul_pos (sub_pos.mpr hRS) (show 0 < S+R by positivity)]
  exact mul_lt_mul_of_pos_left hsq hL

theorem null_orbit_frequency_squared (a E L : ℝ) (ha : 0 < a) (hE : 0 < E)
    (h : E^2=L^2/a^2) : (L/(a^2*E))^2=1/a^2 := by
  have hh := h
  field_simp [ha.ne'] at hh
  field_simp [ha.ne',hE.ne']
  nlinarith

end M15.Semantic504Batch8.EWAngularThreshold


#print axioms M15.Semantic504Batch8.EWAngularThreshold.scalar_quadratic
#print axioms M15.Semantic504Batch8.EWAngularThreshold.critical_quartic
#print axioms M15.Semantic504Batch8.EWAngularThreshold.critical_low
#print axioms M15.Semantic504Batch8.EWAngularThreshold.critical_high
#print axioms M15.Semantic504Batch8.EWAngularThreshold.maxwell_strict_comparison
#print axioms M15.Semantic504Batch8.EWAngularThreshold.null_orbit_frequency_squared
