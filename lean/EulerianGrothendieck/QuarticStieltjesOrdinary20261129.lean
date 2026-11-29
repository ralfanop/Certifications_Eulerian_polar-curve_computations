import Mathlib
import EulerianGrothendieck.QuarticStieltjesHurwitz20261128

namespace M12.QuarticStieltjesOrdinary
noncomputable section
open Set Filter HurwitzZeta
open M12.QuarticStieltjesHurwitz
open M12.QuarticStieltjesAnalytic
open scoped Topology

def commonCorrection : ℂ → ℂ := dslope (fun s : ℂ => s.Gammaℝ⁻¹) 1

theorem correction_differentiable : Differentiable ℂ commonCorrection := by
  unfold commonCorrection
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_dslope (s := (univ : Set ℂ))
    (c := (1:ℂ)) (by simp)).2
  exact Complex.differentiable_Gammaℝ_inv.differentiableOn

theorem correction_off_pole (s : ℂ) (hs : s ≠ 1) :
    commonCorrection s = (s.Gammaℝ⁻¹ - 1) / (s-1) := by
  rw [commonCorrection, dslope_of_ne _ hs, slope_def_field, Complex.Gammaℝ_one, inv_one]

/-- Holomorphic extension of zeta(a,s)-1/(s-1), with its value at the pole
fixed by the analytic extension rather than by the totalized inverse. -/
def ordinaryRegular (a : UnitAddCircle) (s : ℂ) : ℂ :=
  regularized a s + commonCorrection s

theorem ordinary_off_pole (a : UnitAddCircle) (s : ℂ) (hs : s ≠ 1) :
    ordinaryRegular a s = hurwitzZeta a s - 1/(s-1) := by
  rw [ordinaryRegular, regularized, correction_off_pole s hs]
  ring

theorem ordinary_differentiable (a : UnitAddCircle) :
    DifferentiableAt ℂ (ordinaryRegular a) 1 :=
  (regularized_differentiable a).add (correction_differentiable 1)

def stieltjesZero (a : UnitAddCircle) : ℂ := ordinaryRegular a 1
def stieltjesFirst (a : UnitAddCircle) : ℂ := -deriv (ordinaryRegular a) 1

theorem ordinary_first_derivative (a : UnitAddCircle) :
    HasDerivAt (ordinaryRegular a) (-stieltjesFirst a) 1 := by
  simpa [stieltjesFirst] using (ordinary_differentiable a).hasDerivAt

theorem ordinary_difference (s : ℂ) :
    ordinaryRegular quarter s - ordinaryRegular threeQuarter s = hurwitzDifference s := by
  unfold ordinaryRegular
  rw [show regularized quarter s + commonCorrection s -
      (regularized threeQuarter s + commonCorrection s) =
      regularized quarter s - regularized threeQuarter s by ring]
  exact regularized_difference s

theorem ordinary_difference_derivative :
    HasDerivAt hurwitzDifference (-(stieltjesFirst quarter - stieltjesFirst threeQuarter)) 1 := by
  have h := (ordinary_first_derivative quarter).sub (ordinary_first_derivative threeQuarter)
  have he : ordinaryRegular quarter - ordinaryRegular threeQuarter =
      hurwitzDifference := by
    funext s
    exact ordinary_difference s
  rw [he] at h
  convert h using 1
  ring

theorem ordinary_first_difference :
    stieltjesFirst quarter - stieltjesFirst threeQuarter =
      regularizedFirst quarter - regularizedFirst threeQuarter := by
  have h := ordinary_difference_derivative.unique difference_derivative
  linear_combination -h

/-- Classical first Laurent coefficient, characterized by the actual pole-subtracted
Hurwitz function on the punctured neighbourhood. -/
theorem ordinary_first_laurent (a : UnitAddCircle) :
    Tendsto (fun s : ℂ =>
      (hurwitzZeta a s - 1/(s-1) - stieltjesZero a)/(s-1))
      (𝓝[≠] (1:ℂ)) (𝓝 (-stieltjesFirst a)) := by
  have h := (ordinary_first_derivative a).tendsto_slope
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ (1:ℂ) := hs
  rw [slope_def_field, ← ordinary_off_pole a s hs']
  rfl

#print axioms correction_differentiable
#print axioms correction_off_pole
#print axioms ordinary_off_pole
#print axioms ordinary_differentiable
#print axioms ordinary_first_derivative
#print axioms ordinary_difference
#print axioms ordinary_difference_derivative
#print axioms ordinary_first_difference
#print axioms ordinary_first_laurent
end
end M12.QuarticStieltjesOrdinary
