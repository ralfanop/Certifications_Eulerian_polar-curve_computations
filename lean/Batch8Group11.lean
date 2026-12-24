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

/- Historical source: EWGaussBonnet.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M15.Semantic504Batch8.EWGaussBonnet
def invariant (q R : ℝ) := q^2/R^4
def coeff1 (k A q : ℝ) := 4*k*A/q^2
theorem coeff_positive (j a q : ℝ) (hj : 1 < j) (ha : 0 < a) (hq : q ≠ 0) :
    0 < coeff1 (2*j-2) (a^2/j^2) q := by
  have hk : 0 < 2*j-2 := by linarith
  have hj0 : 0 < j := by linarith
  unfold coeff1
  positivity
theorem shape_product (a h p : ℝ) :
    (a*h)^2*(1-(p/Real.sqrt (1+p^2))^2)=a^2*h^2/(1+p^2) := by
  have hp : 0 < 1+p^2 := by positivity
  rw [div_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne'] <;> ring
theorem order_recovery (j : ℝ) : 1-(-4*(2*j-2))/8=j := by ring
theorem order_unique (j k L : ℝ) (hj : L= -4*(2*j-2)) (hk : L= -4*(2*k-2)) :
    j=k := by linarith
theorem coupling_rhs_neg (R Rpp sig : ℝ) (hR : 0 < R) (hRpp : 0 ≤ Rpp) (hs : sig ≠ 0) :
    -(4*R^3*Rpp+sig^2)/(8*R^2)<0 := by
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hp : 0 ≤ 4*R^3*Rpp := by positivity
  nlinarith [sq_pos_of_ne_zero hs]
theorem shape_derivative (R Rp Rpp : ℝ) (hp : Rp ≠ 0) (hR : R ≠ 0) :
    (Rp*(1-Rp^2)-2*R*Rp*Rpp)/Rp - R*(1-Rp^2)/R = -2*R*Rpp := by
  field_simp [hp,hR] <;> ring
theorem two_end_obstruction (Dplus Dminus I : ℝ) (hI : 0 < I)
    (h : Dplus-Dminus= -I) : Dplus ≠ 0 ∨ Dminus ≠ 0 := by
  by_contra! hn
  linarith [hn.1,hn.2]
theorem derivative_divergence (A D R b : ℝ) (hA : 0 < A) (hD : D ≠ 0)
    (hR : 0 < R) (hb : b=A/R^2) :
    |D/b|=|D|/A*R^2 := by
  rw [hb,abs_div,abs_of_pos (by positivity : 0 < A/R^2)]
  field_simp [hA.ne',hR.ne'] <;> ring
end M15.Semantic504Batch8.EWGaussBonnet

#print axioms M15.Semantic504Batch8.EWGaussBonnet.coeff_positive
#print axioms M15.Semantic504Batch8.EWGaussBonnet.shape_product
#print axioms M15.Semantic504Batch8.EWGaussBonnet.order_recovery
#print axioms M15.Semantic504Batch8.EWGaussBonnet.order_unique
#print axioms M15.Semantic504Batch8.EWGaussBonnet.coupling_rhs_neg
#print axioms M15.Semantic504Batch8.EWGaussBonnet.shape_derivative
#print axioms M15.Semantic504Batch8.EWGaussBonnet.two_end_obstruction
#print axioms M15.Semantic504Batch8.EWGaussBonnet.derivative_divergence
