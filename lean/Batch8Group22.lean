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

/- Historical source: EWThinShellLimit.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWThinShellLimit
theorem growth (u w : ℝ) (hu : u ≠ 0) (hw : 1 < w) :
    Tendsto (fun j : ℕ => 1+u^2/2*w^(2*j)) atTop atTop := by
  have hh : 1 < w^2 := by nlinarith
  have hg := tendsto_pow_atTop_atTop_of_one_lt hh
  have hpos : 0 < u^2/2 := by positivity
  have hg' : Tendsto (fun n : ℕ => u^2/2*(w^2)^n) atTop atTop := hg.const_mul_atTop hpos
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hg' b] with n hn
  rw [pow_mul]
  change b ≤ 1+u^2/2*(w^2)^n
  linarith
theorem inverse_distance_error (a H ℓ e : ℝ) (ha : 0 < a)
    (h : a*(H-1) ≤ ℓ) (h' : ℓ ≤ a*(H-1)+e) :
    |a*H-(a+ℓ)| ≤ e := by
  rw [abs_of_nonpos (by linarith)]
  linarith
theorem tail_bound (a ε deriv mass : ℝ) (ha : 0 < a)
    (hd : deriv ≤ 1) (hm : mass ≤ (2/a)*(1-deriv)) :
    mass ≤ 2/a-2/a*deriv := by linarith
theorem concentration_error (M m tail inner outer : ℝ) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (ht : 0 ≤ tail) (hi : 0 ≤ inner) (ho : 0 ≤ outer) (h : tail ≤ m) :
    inner*(m-tail)+outer*tail+M*|m-M| ≤ inner*m+outer*tail+M*|m-M| := by
  nlinarith [mul_nonneg hi ht]
theorem form_error_limit (m tail : ℕ → ℝ) (M C : ℝ)
    (hm : Tendsto m atTop (𝓝 M)) (ht : Tendsto tail atTop (𝓝 0)) :
    Tendsto (fun n => C*tail n+C*|m n-M|) atTop (𝓝 0) := by
  have h1 := ht.const_mul C
  have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have h2 := ((hm.sub hconst).abs).const_mul C
  simpa using h1.add h2
theorem resolvent_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : H →L[ℂ] H) (u v f : H) (c e : ℝ) (hc : 0 < c)
    (hA : A u=f) (hB : B v=f)
    (hco : ∀ x, c*‖x‖ ≤ ‖A x‖)
    (he : ‖A-B‖ ≤ e) :
    ‖u-v‖ ≤ e/c*‖v‖ := by
  have hh := hco (u-v)
  have hEq : A (u-v) = (B-A) v := by simp [hA,hB]
  rw [hEq] at hh
  have hnorm : ‖B-A‖ ≤ e := by rw [norm_sub_rev]; exact he
  have h1 := (B-A).le_opNorm v
  have h2 := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
  have h3 : c*‖u-v‖ ≤ e*‖v‖ := hh.trans (h1.trans h2)
  have h4 := (le_div_iff₀ hc).2 (show ‖u-v‖*c ≤ e*‖v‖ by linarith [mul_comm c ‖u-v‖])
  calc
    ‖u-v‖ ≤ e*‖v‖/c := h4
    _ = e/c*‖v‖ := by ring 
end M15.Semantic504Batch8.EWThinShellLimit

#print axioms M15.Semantic504Batch8.EWThinShellLimit.growth
#print axioms M15.Semantic504Batch8.EWThinShellLimit.inverse_distance_error
#print axioms M15.Semantic504Batch8.EWThinShellLimit.tail_bound
#print axioms M15.Semantic504Batch8.EWThinShellLimit.concentration_error
#print axioms M15.Semantic504Batch8.EWThinShellLimit.form_error_limit
#print axioms M15.Semantic504Batch8.EWThinShellLimit.resolvent_error
