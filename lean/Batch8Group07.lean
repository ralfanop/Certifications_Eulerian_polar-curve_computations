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

/- Historical source: EBTwoThreshold.lean; manually checked semantic scope recorded in ledger. -/

noncomputable section
open Filter Set
open scoped Topology

namespace M15.Semantic504Batch8.EBTwoThreshold

def logTerm (l : ℕ) (mu : ℝ) (j : ℕ) : ℝ :=
  Real.log (1+mu^2/((j:ℝ)+l+1)^2)

def logTail (l : ℕ) (mu : ℝ) : ℝ := ∑' j, logTerm l mu j

def spectralTail (l : ℕ) (mu : ℝ) : ℝ :=
  ∏' j : ℕ, (1+mu^2/((j:ℝ)+l+1)^2)⁻¹

theorem logTerm_nonneg (l : ℕ) (mu : ℝ) (j : ℕ) : 0 ≤ logTerm l mu j := by
  unfold logTerm
  apply Real.log_nonneg
  have h : 0 ≤ mu^2/((j:ℝ)+l+1)^2 := by positivity
  linarith

theorem logTerm_bound (l : ℕ) (mu : ℝ) (j : ℕ) :
    logTerm l mu j ≤ mu^2/((j:ℝ)+l+1)^2 := by
  unfold logTerm
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+mu^2/((j:ℝ)+l+1)^2 by positivity)
  linarith

theorem logTerm_summable (l : ℕ) (mu : ℝ) : Summable (logTerm l mu) := by
  have h := (Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)
  have hs := (summable_nat_add_iff (l+1)).2 h
  have hg : Summable (fun j : ℕ => mu^2/((j:ℝ)+l+1)^2) := by
    convert hs.mul_left (mu^2) using 1
    funext j
    push_cast
    ring
  exact Summable.of_nonneg_of_le (logTerm_nonneg l mu) (logTerm_bound l mu) hg

theorem logTerm_strict (l : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (j : ℕ) :
    logTerm l x j < logTerm l y j := by
  have hsq : x^2 < y^2 := by nlinarith
  unfold logTerm
  apply Real.log_lt_log (by positivity)
  have hden : 0 < ((j:ℝ)+l+1)^2 := by positivity
  have h := div_lt_div_of_pos_right hsq hden
  linarith

def normalizedThreshold (l : ℕ) (C mu : ℝ) : ℝ :=
  C*spectralTail l mu/(1+mu^2/((l:ℝ)+1)^2)^((l:ℝ)+1/2)

/-- Equation (eb-inverse-two): uniqueness of the actual normalized spectral tail. -/
theorem recover_scale_mass (l : ℕ) (a b m n : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hmu : m/a=n/b)
    (hI : a^2+m^2/((l:ℝ)+1)^2=b^2+n^2/((l:ℝ)+1)^2) :
    a=b ∧ m=n := by
  have hmn : m*b=n*a := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hmu
  have he : m=a*(n/b) := by
    field_simp [ne_of_gt hb]
    nlinarith
  have hfac : 0<1+(n/b)^2/((l:ℝ)+1)^2 := by positivity
  have hh : a^2*(1+(n/b)^2/((l:ℝ)+1)^2)=b^2*(1+(n/b)^2/((l:ℝ)+1)^2) := by
    calc
      _ = a^2+m^2/((l:ℝ)+1)^2 := by rw [he]; ring
      _ = b^2+n^2/((l:ℝ)+1)^2 := hI
      _ = _ := by field_simp [ne_of_gt hb] <;> ring
  have hsq := mul_right_cancel₀ (ne_of_gt hfac) hh
  have hab : a=b := by nlinarith
  exact ⟨hab,by rw [hab] at hmn; exact mul_right_cancel₀ (ne_of_gt hb) hmn⟩

end M15.Semantic504Batch8.EBTwoThreshold


#print axioms M15.Semantic504Batch8.EBTwoThreshold.logTerm_nonneg
#print axioms M15.Semantic504Batch8.EBTwoThreshold.logTerm_bound
#print axioms M15.Semantic504Batch8.EBTwoThreshold.logTerm_summable
#print axioms M15.Semantic504Batch8.EBTwoThreshold.logTerm_strict
#print axioms M15.Semantic504Batch8.EBTwoThreshold.recover_scale_mass
