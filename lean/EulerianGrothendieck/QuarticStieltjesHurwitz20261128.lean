import Mathlib
import EulerianGrothendieck.QuarticStieltjesAnalytic20261128

/-! Pole cancellation for the actual Hurwitz functions and their odd functional
equation. The regularization used by Mathlib subtracts a common Gamma factor;
this cancels exactly in the difference. The final evaluation at zero and
the comparison with the ordinary Laurent coefficients require further work. -/
namespace M12.QuarticStieltjesHurwitz
noncomputable section
open HurwitzZeta Set

def quarter : UnitAddCircle := ((1/4 : ℝ) : UnitAddCircle)
def threeQuarter : UnitAddCircle := ((3/4 : ℝ) : UnitAddCircle)

theorem threeQuarter_eq_neg : threeQuarter = -quarter := by
  unfold threeQuarter quarter
  rw [show (3/4 : ℝ) = -(1/4) + 1 by norm_num]
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_neg]

def hurwitzDifference (s : ℂ) : ℂ :=
  hurwitzZeta quarter s - hurwitzZeta threeQuarter s

theorem difference_entire : Differentiable ℂ hurwitzDifference :=
  differentiable_hurwitzZeta_sub_hurwitzZeta quarter threeQuarter

theorem difference_odd (s : ℂ) :
    hurwitzDifference s = 2 * hurwitzZetaOdd quarter s := by
  rw [hurwitzDifference, threeQuarter_eq_neg, hurwitzZetaOdd_eq]
  ring

def regularized (a : UnitAddCircle) (s : ℂ) : ℂ :=
  hurwitzZeta a s - 1 / (s - 1) / s.Gammaℝ

theorem regularized_differentiable (a : UnitAddCircle) :
    DifferentiableAt ℂ (regularized a) 1 :=
  differentiableAt_hurwitzZeta_sub_one_div a

theorem regularized_difference (s : ℂ) :
    regularized quarter s - regularized threeQuarter s = hurwitzDifference s := by
  unfold regularized hurwitzDifference
  ring

def regularizedFirst (a : UnitAddCircle) : ℂ := -deriv (regularized a) 1

theorem difference_derivative :
    HasDerivAt hurwitzDifference (-(regularizedFirst quarter - regularizedFirst threeQuarter)) 1 := by
  have h := (regularized_differentiable quarter).hasDerivAt.sub
    (regularized_differentiable threeQuarter).hasDerivAt
  have he : regularized quarter - regularized threeQuarter =
      hurwitzDifference := by
    funext s
    exact regularized_difference s
  rw [he] at h
  convert h using 1
  unfold regularizedFirst
  ring

theorem difference_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n:ℂ) + ((1/4:ℝ):ℂ)) ^ s -
      1 / ((n:ℂ) + ((3/4:ℝ):ℂ)) ^ s) (hurwitzDifference s) := by
  exact (hasSum_hurwitzZeta_of_one_lt_re (a := (1/4:ℝ)) (by norm_num) hs).sub
    (hasSum_hurwitzZeta_of_one_lt_re (a := (3/4:ℝ)) (by norm_num) hs)

theorem difference_functional_equation {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n:ℂ)) :
    hurwitzDifference (1-s) = 4 * (2 * (Real.pi:ℂ)) ^ (-s) *
      Complex.Gamma s * Complex.sin ((Real.pi:ℂ)*s/2) * sinZeta quarter s := by
  rw [difference_odd, hurwitzZetaOdd_one_sub quarter hs]
  ring

theorem completed_quarter_reflection (s : ℂ) :
    completedHurwitzZetaOdd quarter (1-s) = completedSinZeta quarter s :=
  completedHurwitzZetaOdd_one_sub quarter s

#print axioms threeQuarter_eq_neg
#print axioms difference_entire
#print axioms difference_odd
#print axioms regularized_differentiable
#print axioms regularized_difference
#print axioms difference_derivative
#print axioms difference_series
#print axioms difference_functional_equation
#print axioms completed_quarter_reflection
end
end M12.QuarticStieltjesHurwitz
