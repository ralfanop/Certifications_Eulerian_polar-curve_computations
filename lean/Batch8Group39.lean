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

/- Historical source: EWScalarTensorIntegral.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology
namespace M15.Semantic504Batch8.EWScalarTensorIntegral

-- Equation ew-st-F: the improper integral in proper distance, not a formal
-- antiderivative or an assumed solution of the reconstruction ODE.
def reconstructed (M : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  M^2 * Real.exp (-(∫ w in Ioi x, D w))

theorem coupling_unique (M : ℝ) (hM : M ≠ 0) (D F : ℝ → ℝ)
    (hi : ∀ x : ℝ, IntegrableOn D (Ioi x))
    (hF : ∀ x, 0 < F x)
    (hode : ∀ x, HasDerivAt F (D x*F x) x)
    (hlim : Tendsto F atTop (𝓝 (M^2))) :
    F = reconstructed M D := by
  have hM2 : 0 < M^2 := by positivity
  have hLog (x : ℝ) : HasDerivAt (fun y => Real.log (F y)) (D x) x := by
    have hd := (Real.hasDerivAt_log (hF x).ne').comp x (hode x)
    have he : (F x)⁻¹ * (D x * F x) = D x := by
      field_simp [(hF x).ne']
    simpa only [Function.comp_def, he] using hd
  have hLogLim : Tendsto (fun x => Real.log (F x)) atTop (𝓝 (Real.log (M^2))) :=
    (Real.continuousAt_log hM2.ne').tendsto.comp hlim
  funext x
  have htail : ∫ w in Ioi x, D w = Real.log (M^2)-Real.log (F x) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hLog y) (hi x) hLogLim
  have he : Real.log (F x) = Real.log (M^2)-(∫ w in Ioi x, D w) := by linarith
  calc
    F x = Real.exp (Real.log (F x)) := (Real.exp_log (hF x)).symm
    _ = Real.exp (Real.log (M^2)-(∫ w in Ioi x, D w)) := by rw [he]
    _ = reconstructed M D x := by
      unfold reconstructed
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hM2]

end M15.Semantic504Batch8.EWScalarTensorIntegral

#print axioms M15.Semantic504Batch8.EWScalarTensorIntegral.coupling_unique
