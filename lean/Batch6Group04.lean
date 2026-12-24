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

/- Historical replay, pinned toolchain adaptation: EWGlobalGeometry.lean -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Batch6.EWGlobalGeometry
def weight (u : ℝ) := if u=0 then 1 else 2*Real.sinh (u/2)/u
def h (j : ℕ) (u : ℝ) := 1+u^2/2*(weight u)^(2*j)
theorem throat (j : ℕ) : h j 0=1 := by simp [h]
theorem even_weight (u : ℝ) : weight (-u)=weight u := by
  by_cases hu : u=0
  · simp [hu]
  · simp [weight,hu,neg_div,Real.sinh_neg,div_neg]
theorem even_profile (j : ℕ) (u : ℝ) : h j (-u)=h j u := by
  simp [h,even_weight]
theorem profile_lower (j : ℕ) (u : ℝ) : 1 ≤ h j u := by
  unfold h
  have hn : 0 ≤ (weight u)^(2*j) := by rw [pow_mul]; positivity
  linarith [mul_nonneg (show 0 ≤ u^2/2 by positivity) hn]
theorem first_profile (u : ℝ) : h 1 u=Real.cosh u := by
  by_cases hu : u=0
  · simp [hu,h]
  · have hc := Real.cosh_two_mul (x:=u/2)
    rw [show 2*(u/2)=u by ring] at hc
    have hs := Real.cosh_sq_sub_sinh_sq (u/2)
    simp [h,weight,hu]
    field_simp [hu]
    nlinarith
def properSlope (p : ℝ) := p/Real.sqrt (1+p^2)
theorem slope_square (p : ℝ) : 1-properSlope p^2=1/(1+p^2) := by
  have hp : 0 < 1+p^2 := by positivity
  unfold properSlope
  rw [div_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne']
  <;> ring
theorem slope_subunit (p : ℝ) : |properSlope p| < 1 := by
  have h := slope_square p
  have hp : 0 < 1/(1+p^2) := by positivity
  have ha := abs_nonneg (properSlope p)
  nlinarith [sq_abs (properSlope p)]
theorem radial_derivative (a p q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    0 < q/(a*(1+p^2)^2) := by positivity
theorem first_member_radius (a u : ℝ) :
    (a*Real.cosh u)^2=a^2+(a*Real.sinh u)^2 := by
  nlinarith [congrArg (fun x : ℝ => a^2*x) (Real.cosh_sq_sub_sinh_sq u)]
theorem mass_aspect (a H p : ℝ) :
    (a*H)/2*(1-properSlope p^2) = a*H/(2*(1+p^2)) := by
  rw [slope_square]
  have hp : 0 < 1+p^2 := by positivity
  field_simp [hp.ne']
  <;> ring
end M15.Semantic502Batch6.EWGlobalGeometry



#print axioms M15.Semantic502Batch6.EWGlobalGeometry.throat
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.even_weight
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.even_profile
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.profile_lower
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.first_profile
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.slope_square
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.slope_subunit
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.radial_derivative
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.first_member_radius
#print axioms M15.Semantic502Batch6.EWGlobalGeometry.mass_aspect

noncomputable section
namespace M15.Semantic502Batch6.Direct4

theorem normal_margin (a u H : ℝ) (hH : 1+u^2/2 ≤ H) :
    a^2*(1+u^4/4) ≤ a^2*(H^2-u^2) := by
  have hp : 0 ≤ H + (1+u^2/2) := by nlinarith
  have hm := mul_nonneg (sub_nonneg.mpr hH) hp
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  nlinarith
theorem ellis_volume (a b : ℝ) :
    8*Real.pi*(∫ x in (0:ℝ)..b, (a^2+x^2)) =
      8*Real.pi*a^2*b+8*Real.pi*b^3/3 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => a^2) MeasureTheory.volume 0 b :=
    continuous_const.intervalIntegrable 0 b
  have h2 : IntervalIntegrable (fun x : ℝ => x^2) MeasureTheory.volume 0 b :=
    (continuous_id.pow 2).intervalIntegrable 0 b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, integral_pow]
  simp <;> ring

end M15.Semantic502Batch6.Direct4
#print axioms M15.Semantic502Batch6.Direct4.normal_margin
#print axioms M15.Semantic502Batch6.Direct4.ellis_volume
