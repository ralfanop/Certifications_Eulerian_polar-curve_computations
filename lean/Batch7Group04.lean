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
set_option maxHeartbeats 1000000


/- Replayed historical module EWRadialDifferential.lean; source-specific matching recorded separately. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace M15.Semantic502Batch7.EWRadialDifferential
def slope (p : ℝ) := p/Real.sqrt (1+p^2)
theorem slope_derivative (p : ℝ) :
    HasDerivAt slope (1/(Real.sqrt (1+p^2))^3) p := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs := ((hasDerivAt_const p (1:ℝ)).add ((hasDerivAt_id p).pow 2)).sqrt hpos.ne'
  unfold slope
  convert (hasDerivAt_id p).div hs (Real.sqrt_ne_zero'.mpr hpos) using 1
  simp
  have hs2 := Real.sq_sqrt hpos.le
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  linear_combination (-2*Real.sqrt (1+p^2)-2*(Real.sqrt (1+p^2))^3)*hs2
def distance (a : ℝ) (p : ℝ → ℝ) (u : ℝ) := a * (∫ x in (0 : ℝ)..u, Real.sqrt (1+p x^2))
theorem distance_derivative (a : ℝ) (p : ℝ → ℝ) (hp : Continuous p) (u : ℝ) :
    HasDerivAt (distance a p) (a*Real.sqrt (1+p u^2)) u := by
  have hc : Continuous (fun x => Real.sqrt (1+p x^2)) := by fun_prop
  unfold distance
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul a
theorem distance_lower (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ) (hp : Continuous p) (u : ℝ) :
    a ≤ deriv (distance a p) u := by
  rw [(distance_derivative a p hp u).deriv]
  have hs : 1 ≤ Real.sqrt (1+p u^2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1+p u^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p u)])
  nlinarith [mul_le_mul_of_nonneg_left hs ha.le]
theorem distance_strictMono (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ) (hp : Continuous p) :
    StrictMono (distance a p) := by
  apply strictMono_of_deriv_pos
  intro u
  exact ha.trans_le (distance_lower a ha p hp u)
theorem radial_chain (a : ℝ) (ha : 0 < a) (h p : ℝ → ℝ) (u : ℝ)
    (hh : HasDerivAt h (p u) u) (dp : ℝ)
    (hp : HasDerivAt p dp u) :
    HasDerivAt (fun x => slope (p x)) (dp/(Real.sqrt (1+p u^2))^3) u := by
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
    (slope_derivative (p u)).comp u hp
theorem curvature_quotient (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) :
    1/((a*h)^2*(1+p^2))-q/(a*(1+p^2)^2)/(a*h) =
      (1+p^2-h*q)/(a^2*h^2*(1+p^2)^2) := by
  have hp : 0 < 1+p^2 := by positivity
  field_simp [ha.ne',hh.ne',hp.ne']
  <;> ring
theorem radial_potential_pos (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) (hq : 0 < q) :
    0 < q/(a*(1+p^2)^2)/(a*h) := by positivity
end M15.Semantic502Batch7.EWRadialDifferential

#print axioms M15.Semantic502Batch7.EWRadialDifferential.slope_derivative
#print axioms M15.Semantic502Batch7.EWRadialDifferential.distance_derivative
#print axioms M15.Semantic502Batch7.EWRadialDifferential.distance_lower
#print axioms M15.Semantic502Batch7.EWRadialDifferential.distance_strictMono
#print axioms M15.Semantic502Batch7.EWRadialDifferential.radial_chain
#print axioms M15.Semantic502Batch7.EWRadialDifferential.curvature_quotient
#print axioms M15.Semantic502Batch7.EWRadialDifferential.radial_potential_pos

