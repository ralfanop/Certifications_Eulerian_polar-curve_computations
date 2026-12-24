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

/- Historical source: EWFredholmProduct.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace M15.Semantic504Batch8.EWFredholmProduct
theorem log_term_bound (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ Real.log (1+t) ∧ Real.log (1+t) ≤ t := by
  constructor
  · exact Real.log_nonneg (by linarith)
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
theorem log_summable (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    Summable (fun n => Real.log (1+e n)) :=
  Summable.of_nonneg_of_le (fun n => (log_term_bound (e n) (he n)).1)
    (fun n => (log_term_bound (e n) (he n)).2) hs
theorem product_exponential (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    HasProd (fun n => 1+e n) (Real.exp (∑' n, Real.log (1+e n))) := by
  have h := (Real.continuous_exp.tendsto _).comp (log_summable e he hs).hasSum
  change Tendsto (fun s : Finset ℕ => Real.exp (∑ n ∈ s, Real.log (1+e n)))
    atTop (𝓝 (Real.exp (∑' n,Real.log (1+e n)))) at h
  change Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1+e n)) atTop _
  have heq : (fun s : Finset ℕ => Real.exp (∑ n ∈ s, Real.log (1+e n))) =
      (fun s : Finset ℕ => ∏ n ∈ s, (1+e n)) := by
    funext s
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro n hn
    rw [Real.exp_log (by linarith [he n])]
  rw [heq] at h
  exact h
theorem determinant_le_trace (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    (∏' n, (1+e n)) ≤ Real.exp (∑' n,e n) := by
  rw [(product_exponential e he hs).tprod_eq]
  apply Real.exp_le_exp.mpr
  exact (log_summable e he hs).tsum_le_tsum (fun n => (log_term_bound (e n) (he n)).2) hs
theorem determinant_gt_one (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (k : ℕ) (hk : 0 < e k) : 1 < ∏' n, (1+e n) := by
  rw [(product_exponential e he hs).tprod_eq]
  have hzero : 0 < ∑' n, Real.log (1+e n) := by
    have hlog : 0 < Real.log (1+e k) := Real.log_pos (by linarith)
    have hle := (log_summable e he hs).le_tsum k (fun n hn => (log_term_bound (e n) (he n)).1)
    exact hlog.trans_le hle
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hzero
theorem determinant_bound (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (a eta I : ℝ) (ha : 0 < a) (heta : 0 < eta) (hI : I < 2/a)
    (htrace : ∑' n,e n=I/(2*eta)) :
    (∏' n, (1+e n)) < Real.exp (1/(a*eta)) := by
  apply (determinant_le_trace e he hs).trans_lt
  rw [htrace]
  apply Real.exp_lt_exp.mpr
  have h := div_lt_div_of_pos_right hI (show 0 < 2*eta by positivity)
  convert h using 1 <;> field_simp [ha.ne',heta.ne'] <;> ring
end M15.Semantic504Batch8.EWFredholmProduct

#print axioms M15.Semantic504Batch8.EWFredholmProduct.log_term_bound
#print axioms M15.Semantic504Batch8.EWFredholmProduct.log_summable
#print axioms M15.Semantic504Batch8.EWFredholmProduct.product_exponential
#print axioms M15.Semantic504Batch8.EWFredholmProduct.determinant_le_trace
#print axioms M15.Semantic504Batch8.EWFredholmProduct.determinant_gt_one
#print axioms M15.Semantic504Batch8.EWFredholmProduct.determinant_bound
