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

/- Historical source: EWInverseLaw.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Finset
namespace M15.Semantic504Batch8.EWInverseLaw
def profile (u F : ℝ) := 1+u^2/2*F^2
def convolutionCoeff (m : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), m i*m (n-i)
theorem triangular_square (m : ℕ → ℝ) (hm : m 0=1) (n : ℕ) (hn : 0 < n) :
    convolutionCoeff m n = 2*m n + ∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)) := by
  unfold convolutionCoeff
  rw [Finset.sum_range_succ]
  have h : n-1+1=n := by omega
  have hs : (∑ x ∈ range n, m x*m (n-x)) =
      (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1))) + m 0*m (n-0) := by
    calc
      (∑ x ∈ range n, m x*m (n-x)) = ∑ x ∈ range (n-1+1), m x*m (n-x) := by rw [h]
      _ = _ := by rw [Finset.sum_range_succ']
  rw [hs]
  simp [hm]
  ring
theorem moment_recovery_step (m m' P : ℝ) (n : ℕ)
    (h : ((2*n+2:ℕ):ℝ)*(2*n+1)*m+P=((2*n+2:ℕ):ℝ)*(2*n+1)*m'+P) : m=m' := by
  have hc : 0 < ((2*n+2:ℕ):ℝ)*(2*n+1) := by positivity
  nlinarith
theorem integrality_leading_coefficient (j : ℂ) (k : ℕ) (e f : ℂ)
    (he : e ≠ 0) (hf : f ≠ 0) (h : e*k*f=j*e*f) :
    j=(k:ℂ) := by
  have hh : (j-(k:ℂ))*(e*f)=0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero he hf))
theorem positive_integral_order (j : ℝ) (k : ℕ) (e f : ℂ)
    (hj : 0 < j) (he : e ≠ 0) (hf : f ≠ 0) (h : e*k*f=(j:ℂ)*e*f) :
    ∃ k : ℕ, 0 < k ∧ j=k := by
  have hh := integrality_leading_coefficient (j:ℂ) k e f he hf h
  have hr : j=(k:ℝ) := by exact_mod_cast hh
  exact ⟨k,by exact_mod_cast (hr ▸ hj),hr⟩
end M15.Semantic504Batch8.EWInverseLaw

#print axioms M15.Semantic504Batch8.EWInverseLaw.triangular_square
#print axioms M15.Semantic504Batch8.EWInverseLaw.moment_recovery_step
#print axioms M15.Semantic504Batch8.EWInverseLaw.integrality_leading_coefficient
#print axioms M15.Semantic504Batch8.EWInverseLaw.positive_integral_order
