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

/- Historical source: HausdorffDifferences.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open MeasureTheory Filter Set
namespace M15.Semantic504Batch8.HausdorffDifferences
def difference (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,l => f l
  | k+1,l => difference f k l-difference f k (l+1)
theorem difference_zero (f : ℕ → ℝ) (l : ℕ) : difference f 0 l=f l := rfl
theorem difference_succ (f : ℕ → ℝ) (k l : ℕ) :
    difference f (k+1) l=difference f k l-difference f k (l+1) := rfl
def moments (ν : Measure ℝ) (l : ℕ) := ∫ x, x^l ∂ν
theorem difference_integral (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν) (k l : ℕ) :
    difference (moments ν) k l=∫ x, x^l*(1-x)^k ∂ν := by
  induction k generalizing l with
  | zero => simp [difference,moments]
  | succ k ih =>
    rw [difference_succ,ih l,ih (l+1),← integral_sub (hi k l) (hi k (l+1))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [pow_succ]; ring
theorem difference_nonnegative (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (k l : ℕ) :
    0 ≤ difference (moments ν) k l := by
  rw [difference_integral ν hi]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
theorem difference_strict (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1) (hν : ν ≠ 0) (k l : ℕ) :
    0 < difference (moments ν) k l := by
  rw [difference_integral ν hi]
  have hpos : ∀ᵐ x ∂ν, 0 < x^l*(1-x)^k := by
    filter_upwards [hs] with x hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  exact (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) (hi k l)).2
    (by
      have he : Function.support (fun x : ℝ => x^l*(1-x)^k) =ᵐ[ν] univ := by
        filter_upwards [hpos] with x hx
        change (x^l*(1-x)^k ≠ 0) = True
        exact propext (iff_true_intro hx.ne')
      rw [measure_congr he]
      exact pos_iff_ne_zero.mpr (fun h => hν (by simpa using h))
      )
theorem atom_cancels (a : ℝ) (f : ℕ → ℝ) (k l : ℕ) :
    difference (fun n => a+f n) (k+1) l=difference f (k+1) l := by
  induction k generalizing l with
  | zero => simp [difference]
  | succ k ih => simp only [difference_succ (fun n => a+f n) (k+1),difference_succ f (k+1),ih]
end M15.Semantic504Batch8.HausdorffDifferences

#print axioms M15.Semantic504Batch8.HausdorffDifferences.difference_zero
#print axioms M15.Semantic504Batch8.HausdorffDifferences.difference_succ
#print axioms M15.Semantic504Batch8.HausdorffDifferences.difference_integral
#print axioms M15.Semantic504Batch8.HausdorffDifferences.difference_nonnegative
#print axioms M15.Semantic504Batch8.HausdorffDifferences.difference_strict
#print axioms M15.Semantic504Batch8.HausdorffDifferences.atom_cancels
