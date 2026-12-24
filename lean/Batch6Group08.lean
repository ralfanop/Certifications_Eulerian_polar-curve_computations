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

/- Historical replay, pinned toolchain adaptation: GravPFDistance20261201.lean -/
noncomputable section
namespace M15.Semantic502Batch6.GravPFDistance20261201

-- Canonical PVI at (alpha,beta,gamma,delta)=(0,0,0,1/2).
-- Substitution lambda=q^2, q'=1/(2q), q''=-1/(4q^3).
theorem picard_pvi (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    -(1/(4*q^3)) =
      (1/q+1/(q-1)+1/(q-q^2))/2*(1/(2*q))^2 -
      (1/q^2+1/(q^2-1)+1/(q-q^2))*(1/(2*q)) +
      q*(q-1)*(q-q^2)/(q^4*(q^2-1)^2)*
      (q^2*(q^2-1)/(2*(q-q^2)^2)) := by
  have h0 : q ≠ 0 := hq.ne'
  have h1 : q-1 ≠ 0 := by linarith
  have h2 : q^2-1 ≠ 0 := by
    have h := mul_neg_of_neg_of_pos (show q-1 < 0 by linarith) (show 0 < q+1 by linarith)
    nlinarith
  have h3 : q-q^2 ≠ 0 := by
    have h := mul_pos hq (show 0 < 1-q by linarith)
    nlinarith
  have h4 : 1-q ≠ 0 := by linarith
  have h5 : q+1 ≠ 0 := by linarith
  rw [show q-q^2=q*(1-q) by ring, show q^2-1=(q-1)*(q+1) by ring]
  field_simp [h0,h1,h4,h5] <;> ring

-- Indicial equation for the two exponents at infinity.
theorem indicial_infinity (a : ℝ) :
    a^2-a+5/36=(a-1/6)*(a-5/6) := by ring

theorem indicial_roots (a : ℝ) :
    a^2-a+5/36=0 ↔ a=1/6 ∨ a=5/6 := by
  rw [indicial_infinity,mul_eq_zero]
  simp only [sub_eq_zero]

def charge (h : ℝ) := 4*(1-h^2)^2/(3+h^2)^3

theorem charge_derivative_negative (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    -8*h*(1-h^2)*(9-h^2)/(3+h^2)^4 < 0 := by
  have hp := mul_pos h0 (show 0 < 1-h by linarith)
  have hsq : h^2 < 1 := by
    have hh := mul_pos (show 0 < 1-h by linarith) (show 0 < 1+h by linarith)
    nlinarith
  have hA : 0 < 1-h^2 := by linarith
  have hB : 0 < 9-h^2 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith : -8*h < 0) hA) hB) (by positivity)

theorem charge_endpoints : charge 0=4/27 ∧ charge 1=0 := by norm_num [charge]

theorem charge_positive (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : 0 < charge h := by
  have hh := mul_pos (show 0 < 1-h by linarith) (show 0 < 1+h by linarith)
  have hp : 0 < 1-h^2 := by nlinarith
  unfold charge
  positivity

-- Actual square-root derivative on the interior of the Euclidean integral.
def integrand (z : ℝ) := Real.sqrt ((1+z)/(3+z))

theorem integrand_positive (z : ℝ) (hz : -1 < z) : 0 < integrand z := by
  unfold integrand
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

theorem integrand_square (z : ℝ) (hz : -1 < z) :
    (integrand z)^2=(1+z)/(3+z) := by
  unfold integrand
  exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem integrand_endpoint : integrand 0=1/Real.sqrt 3 := by
  unfold integrand
  simp only [add_zero]
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]

end M15.Semantic502Batch6.GravPFDistance20261201


#print axioms M15.Semantic502Batch6.GravPFDistance20261201.picard_pvi
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.indicial_infinity
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.indicial_roots
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.charge_derivative_negative
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.charge_endpoints
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.charge_positive
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.integrand_positive
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.integrand_square
#print axioms M15.Semantic502Batch6.GravPFDistance20261201.integrand_endpoint

noncomputable section
namespace M15.Semantic502Batch6.Direct8

theorem pf_exact_polynomial (x c : ℝ) :
    let P := x^3-x^2+c
    let Px := 3*x^2-2*x
    let R := (15*x^4-20*x^3+3*x^2+6*c*x+2*x-2*c)/54
    let Rx := (60*x^3-60*x^2+6*x+6*c+2)/54
    P*Rx-3/2*R*Px = 3*c*(4/27-c)/4-(4/27-2*c)*P/2-5*P^2/36 := by
  dsimp
  ring

end M15.Semantic502Batch6.Direct8
#print axioms M15.Semantic502Batch6.Direct8.pf_exact_polynomial
