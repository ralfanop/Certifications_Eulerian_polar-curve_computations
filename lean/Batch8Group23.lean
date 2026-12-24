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

/- Historical source: EllisSection20BirmanSchwinger.lean; manually checked semantic scope recorded in ledger. -/

/-!
M15 20261219, Corollary "Trace-class Birman--Schwinger operator of the throat".
This module certifies the exact scalar trace normalisation and finite-mode
Fredholm-product inequalities underlying the stated determinant bound.
Trace-class/self-adjoint operator construction is not claimed here.
-/
noncomputable section
namespace M15.Semantic504Batch8.EllisSection20BirmanSchwinger

def throatIntegral (a : ℝ) : ℝ := Real.pi/(2*a)

def bsTrace (a eta : ℝ) : ℝ := throatIntegral a/(2*eta)

def detUpper (a eta : ℝ) : ℝ := Real.exp (bsTrace a eta)

def twoModeDet (x y : ℝ) : ℝ := (1+x)*(1+y)

def threeModeDet (x y z : ℝ) : ℝ := (1+x)*(1+y)*(1+z)

theorem throatIntegral_positive (a : ℝ) (ha : 0 < a) :
    0 < throatIntegral a := by
  unfold throatIntegral
  positivity

theorem bsTrace_from_integral (a eta : ℝ) :
    bsTrace a eta = throatIntegral a/(2*eta) := by
  rfl

theorem bsTrace_positive (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    0 < bsTrace a eta := by
  unfold bsTrace
  exact div_pos (throatIntegral_positive a ha) (by positivity)

theorem bsTrace_at_unit :
    bsTrace 1 1 = Real.pi/4 := by
  unfold bsTrace throatIntegral
  ring

theorem detUpper_positive (a eta : ℝ) :
    0 < detUpper a eta := by
  exact Real.exp_pos _

theorem detUpper_gt_one (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    1 < detUpper a eta := by
  unfold detUpper
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (bsTrace_positive a eta ha heta)

theorem oneMode_exp_bound (x : ℝ) :
    1+x ≤ Real.exp x := by
  simpa [add_comm] using Real.add_one_le_exp x

theorem twoModeDet_nonnegative (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ twoModeDet x y := by
  unfold twoModeDet
  positivity

theorem twoModeDet_ge_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ twoModeDet x y := by
  unfold twoModeDet
  nlinarith [mul_nonneg hx hy]

theorem twoModeDet_exp_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    twoModeDet x y ≤ Real.exp (x+y) := by
  unfold twoModeDet
  have hxexp : 1+x ≤ Real.exp x := by
    simpa [add_comm] using Real.add_one_le_exp x
  have hyexp : 1+y ≤ Real.exp y := by
    simpa [add_comm] using Real.add_one_le_exp y
  calc
    (1+x)*(1+y) ≤ Real.exp x*(1+y) :=
      mul_le_mul_of_nonneg_right hxexp (by linarith)
    _ ≤ Real.exp x*Real.exp y :=
      mul_le_mul_of_nonneg_left hyexp (Real.exp_pos x).le
    _ = Real.exp (x+y) := by rw [Real.exp_add]

theorem threeModeDet_exp_bound (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    threeModeDet x y z ≤ Real.exp (x+y+z) := by
  unfold threeModeDet
  have hxy := twoModeDet_exp_bound x y hx hy
  unfold twoModeDet at hxy
  have hzexp : 1+z ≤ Real.exp z := by
    simpa [add_comm] using Real.add_one_le_exp z
  calc
    (1+x)*(1+y)*(1+z) ≤ Real.exp (x+y)*(1+z) :=
      mul_le_mul_of_nonneg_right hxy (by linarith)
    _ ≤ Real.exp (x+y)*Real.exp z :=
      mul_le_mul_of_nonneg_left hzexp (Real.exp_pos (x+y)).le
    _ = Real.exp (x+y+z) := by rw [← Real.exp_add]

theorem twoModeDet_bounded_by_trace (a eta x y : ℝ)
    (ha : 0 < a) (heta : 0 < eta)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ bsTrace a eta) :
    twoModeDet x y ≤ detUpper a eta := by
  have h1 := twoModeDet_exp_bound x y hx hy
  have h2 := Real.exp_le_exp.mpr hs
  exact le_trans h1 h2

end M15.Semantic504Batch8.EllisSection20BirmanSchwinger


#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.throatIntegral_positive
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.bsTrace_from_integral
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.bsTrace_positive
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.bsTrace_at_unit
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.detUpper_positive
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.detUpper_gt_one
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.oneMode_exp_bound
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.twoModeDet_nonnegative
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.twoModeDet_ge_one
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.twoModeDet_exp_bound
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.threeModeDet_exp_bound
#print axioms M15.Semantic504Batch8.EllisSection20BirmanSchwinger.twoModeDet_bounded_by_trace
