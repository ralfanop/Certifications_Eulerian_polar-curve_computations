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

/- Historical source: EWResolventConvergence.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology
namespace M15.Semantic504Batch8.EWResolventConvergence
section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
theorem inverse_difference (A B : H ≃L[ℂ] H) :
    A.symm.toContinuousLinearMap-B.symm.toContinuousLinearMap =
      A.symm.toContinuousLinearMap.comp
        ((B.toContinuousLinearMap-A.toContinuousLinearMap).comp B.symm.toContinuousLinearMap) := by
  ext x
  simp [map_sub]
theorem inverse_difference_bound (A B : H ≃L[ℂ] H) (C D : ℝ)
    (hC : ‖A.symm.toContinuousLinearMap‖ ≤ C)
    (hD : ‖B.symm.toContinuousLinearMap‖ ≤ D) :
    ‖A.symm.toContinuousLinearMap-B.symm.toContinuousLinearMap‖ ≤
      C*‖A.toContinuousLinearMap-B.toContinuousLinearMap‖*D := by
  rw [inverse_difference]
  have hC0 := (norm_nonneg _).trans hC
  have hD0 := (norm_nonneg _).trans hD
  have h1 := ContinuousLinearMap.opNorm_comp_le A.symm.toContinuousLinearMap
    ((B.toContinuousLinearMap-A.toContinuousLinearMap).comp B.symm.toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le (B.toContinuousLinearMap-A.toContinuousLinearMap) B.symm.toContinuousLinearMap
  calc
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖(B.toContinuousLinearMap-A.toContinuousLinearMap).comp B.symm.toContinuousLinearMap‖ := h1
    _ ≤ C*(‖B.toContinuousLinearMap-A.toContinuousLinearMap‖*D) :=
      mul_le_mul hC (h2.trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) (norm_nonneg _) hC0
    _ = _ := by rw [norm_sub_rev]; ring
theorem inverse_norm_limit (A : ℕ → H ≃L[ℂ] H) (B : H ≃L[ℂ] H) (C : ℝ)
    (hC : ∀ n, ‖(A n).symm.toContinuousLinearMap‖ ≤ C)
    (h : Tendsto (fun n => ‖(A n).toContinuousLinearMap-B.toContinuousLinearMap‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(A n).symm.toContinuousLinearMap-B.symm.toContinuousLinearMap‖) atTop (𝓝 0) := by
  have hbound : ∀ n, ‖(A n).symm.toContinuousLinearMap-B.symm.toContinuousLinearMap‖ ≤
      C*‖(A n).toContinuousLinearMap-B.toContinuousLinearMap‖*‖B.symm.toContinuousLinearMap‖ :=
    fun n => inverse_difference_bound (A n) B C _ (hC n) le_rfl
  have ht : Tendsto (fun n => C*‖(A n).toContinuousLinearMap-B.toContinuousLinearMap‖*‖B.symm.toContinuousLinearMap‖) atTop (𝓝 0) := by
    simpa using (h.const_mul C).mul_const ‖B.symm.toContinuousLinearMap‖
  exact squeeze_zero (fun _ => norm_nonneg _) hbound ht
end
theorem squared_modulus_error (x y : ℂ) (M e : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (he : ‖x-y‖ ≤ e) :
    |‖x‖^2-‖y‖^2| ≤ 2*M*e := by
  have hM := (norm_nonneg x).trans hx
  have h1 : |‖x‖-‖y‖| ≤ e := (abs_norm_sub_norm_le x y).trans he
  have h2 : 0 ≤ ‖x‖+‖y‖ := by positivity
  rw [show ‖x‖^2-‖y‖^2=(‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,abs_mul,abs_of_nonneg h2]
  have h3 := mul_le_mul h1 (show ‖x‖+‖y‖ ≤ 2*M by linarith) h2 ((abs_nonneg _).trans h1)
  linarith [mul_comm e (2*M)]
theorem weak_concentration_error (m M tail e B : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ tail)
    (he : 0 ≤ e) (hB : 0 ≤ B)
    (h : tail ≤ m) :
    e*(m-tail)+2*B*tail+B*|m-M| ≤ e*m+2*B*tail+B*|m-M| := by
  nlinarith [mul_nonneg he ht]
end M15.Semantic504Batch8.EWResolventConvergence

#print axioms M15.Semantic504Batch8.EWResolventConvergence.inverse_difference
#print axioms M15.Semantic504Batch8.EWResolventConvergence.inverse_difference_bound
#print axioms M15.Semantic504Batch8.EWResolventConvergence.inverse_norm_limit
#print axioms M15.Semantic504Batch8.EWResolventConvergence.squared_modulus_error
#print axioms M15.Semantic504Batch8.EWResolventConvergence.weak_concentration_error
