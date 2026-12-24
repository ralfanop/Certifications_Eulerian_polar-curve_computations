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

/- Historical source: ReducedScalarCoercivity20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 1 December 2026, labels grav-antipodal-K, V, R, gapplus,
gapminus, staticop. Regular coefficients and uniform parity-resolved
pointwise estimates. Operator realization remains separate. -/
noncomputable section
namespace M15.Semantic504Batch8.ReducedScalarCoercivity20261201

def K (m a z : ℝ) := (m-3)/(2*m*a^2*(m-3+9*z))
def V (m a z : ℝ) := (m-3)*(m-3-3*z)/(2*a^2*(m-3+9*z)^2)
def R (m z : ℝ) := m*(m-3-3*z)/(m-3+9*z)

theorem K_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a) (hz : 0 ≤ z) :
    0 < K m a z := by
  have h : 0 < m-3 := by linarith
  have hm' : 0 < m := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold K
  positivity

theorem V_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 < V m a z := by
  have h : 0 < m-3 := by linarith
  have h' : 0 < m-3-3*z := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold V
  positivity

theorem ratio (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) : V m a z = K m a z * R m z := by
  have h : m ≠ 0 := by linarith
  have hd : m-3+9*z ≠ 0 := by linarith
  unfold V K R
  field_simp [h, ha.ne', hd] <;> ring

theorem static_R (m : ℝ) (hm : 8 ≤ m) : R m (1/3) = m-4 := by
  have h : m-3+9*(1/3:ℝ) ≠ 0 := by linarith
  unfold R
  have hm0 : m ≠ 0 := by linarith
  rw [show m-3+9*(1/3:ℝ)=m by ring, show m-3-3*(1/3:ℝ)=m-4 by ring]
  field_simp [hm0]

end M15.Semantic504Batch8.ReducedScalarCoercivity20261201


#print axioms M15.Semantic504Batch8.ReducedScalarCoercivity20261201.K_pos
#print axioms M15.Semantic504Batch8.ReducedScalarCoercivity20261201.V_pos
#print axioms M15.Semantic504Batch8.ReducedScalarCoercivity20261201.ratio
#print axioms M15.Semantic504Batch8.ReducedScalarCoercivity20261201.static_R
