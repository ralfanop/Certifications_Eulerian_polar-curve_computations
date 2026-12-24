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

/- Historical source: EWMagneticAsymptotic.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWMagneticAsymptotic
theorem exact_shape (M a q H p b db : ℝ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hH : H ≠ 0) (hp : p=H*b) :
    M^2*a^2/q^2 * (H^2*(H^2*db-1)/(1+p^2)^2) =
      -M^2*((1+p^2-H*(H*db+H*b^2))/(a^2*H^2*(1+p^2)^2))/(q^2/(a^4*H^4)) := by
  subst p
  have hp : 0 < 1+(H*b)^2 := by positivity
  field_simp [ha,hq,hH,hp.ne']
  <;> ring
theorem weak_field_decay (X : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => x^n*(X*Real.exp (-x))) atTop (𝓝 0) := by
  simpa [mul_assoc,mul_left_comm,mul_comm] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul X
theorem no_linear_vacuum (D : ℝ → ℝ) (C X L : ℝ) (hC : 0 < C)
    (h : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (hbound : ∀ᶠ x in atTop, |D x| ≤ L*(X*Real.exp (-x))) : False := by
  have h0 : Tendsto (fun x : ℝ => L*(x^2*(X*Real.exp (-x)))) atTop (𝓝 0) := by
    simpa using (weak_field_decay X 2).const_mul L
  have h1 : ∀ᶠ x in atTop, |x^2*D x| ≤ L*(x^2*(X*Real.exp (-x))) := by
    filter_upwards [hbound] with x hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  have h2 := le_of_tendsto_of_tendsto h.abs h0 h1
  rw [abs_of_pos hC] at h2
  linarith
theorem order_identification (D : ℝ → ℝ) (C j k : ℝ)
    (h1 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(j-1))))
    (h2 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(k-1)))) :
    j=k := by
  have h := tendsto_nhds_unique h1 h2
  linarith
theorem coefficient_identification (D : ℝ → ℝ) (C C' : ℝ)
    (h1 : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (h2 : Tendsto (fun x => x^2*D x) atTop (𝓝 C')) : C=C' :=
  tendsto_nhds_unique h1 h2
end M15.Semantic504Batch8.EWMagneticAsymptotic

#print axioms M15.Semantic504Batch8.EWMagneticAsymptotic.exact_shape
#print axioms M15.Semantic504Batch8.EWMagneticAsymptotic.weak_field_decay
#print axioms M15.Semantic504Batch8.EWMagneticAsymptotic.no_linear_vacuum
#print axioms M15.Semantic504Batch8.EWMagneticAsymptotic.order_identification
#print axioms M15.Semantic504Batch8.EWMagneticAsymptotic.coefficient_identification
