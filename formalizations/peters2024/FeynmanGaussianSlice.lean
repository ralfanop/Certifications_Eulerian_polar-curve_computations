import FeynmanKernelContinuity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Peters et al. (2024) §5: first exact complex Gaussian time slice

The printed formula for the Feynman propagator needs a mathematical
definition, a finite-dimensional regularization, and a limit theorem.
This module certifies an actual intermediate-position integral in the
complex half-plane Re lam > 0, not just an equality of classical phases.

For the real-time oscillatory Feynman path integral (Re lam = 0), the
Lebesgue-integrability argument does not apply. Neither an unregularized
infinite-dimensional measure nor convergence of time slicing is asserted.
-/

namespace Peters2024
noncomputable section

/-- Product of two regularized free Gaussian transfer factors,
with a real intermediate position x and complex damping lam. -/
def freeTwoStepIntegrand (lam : ℂ) (a b x : ℝ) : ℂ :=
  Complex.exp (-lam * ((x : ℂ) - (a : ℂ)) ^ 2) *
    Complex.exp (-lam * ((b : ℂ) - (x : ℂ)) ^ 2)

/-- Polynomial identity underlying the Gaussian reduction. -/
theorem freeTwoStep_polynomial (lam : ℂ) (a b x : ℝ) :
    -lam * ((x : ℂ) - (a : ℂ)) ^ 2 -
        lam * ((b : ℂ) - (x : ℂ)) ^ 2 =
      (-(2 * lam)) * (x : ℂ) ^ 2 +
        (2 * lam * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
        (-lam * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
  ring

/-- The damping coefficient for the intermediate-position integral has
negative real part whenever Re lam > 0. -/
theorem freeTwoStep_negative_quadratic (lam : ℂ) (hlam : 0 < lam.re) :
    (-(2 * lam)).re < 0 := by
  have hr : (-(2 * lam)).re = -2 * lam.re := by
    simp [Complex.mul_re]
  rw [hr]
  linarith

/-- Reduction to the complex quadratic Gaussian integrand used by Mathlib. -/
theorem freeTwoStep_expand (lam : ℂ) (a b x : ℝ) :
    freeTwoStepIntegrand lam a b x =
      Complex.exp
        ((-(2 * lam)) * (x : ℂ) ^ 2 +
          (2 * lam * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-lam * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2))) := by
  unfold freeTwoStepIntegrand
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The regularized intermediate-position integral exists as a genuine
Bochner/Lebesgue integral (not merely an oscillatory symbol). -/
theorem freeTwoStep_integrable (lam : ℂ) (hlam : 0 < lam.re) (a b : ℝ) :
    MeasureTheory.Integrable (freeTwoStepIntegrand lam a b) := by
  have hf : (fun x : ℝ => freeTwoStepIntegrand lam a b x) =
      (fun x : ℝ => Complex.exp
        ((-(2 * lam)) * (x : ℂ) ^ 2 +
          (2 * lam * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-lam * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)))) :=
    funext (freeTwoStep_expand lam a b)
  change MeasureTheory.Integrable (fun x : ℝ => freeTwoStepIntegrand lam a b x)
  rw [hf]
  exact integrable_cexp_quadratic' (freeTwoStep_negative_quadratic lam hlam) _ _

/-- The complex Gaussian integral over a single intermediate position.
This is an exact finite-dimensional integral at damping Re lam > 0. -/
theorem freeTwoStep_integral (lam : ℂ) (hlam : 0 < lam.re) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand lam a b x) =
      ((Real.pi : ℂ) / (2 * lam)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(lam / 2) * ((b : ℂ) - (a : ℂ)) ^ 2) := by
  have hnz : lam ≠ 0 := by
    intro h
    rw [h] at hlam
    norm_num at hlam
  have hf : (fun x : ℝ => freeTwoStepIntegrand lam a b x) =
      (fun x : ℝ => Complex.exp
        ((-(2 * lam)) * (x : ℂ) ^ 2 +
          (2 * lam * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-lam * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)))) :=
    funext (freeTwoStep_expand lam a b)
  have hs :
      -lam * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) -
        (2 * lam * ((a : ℂ) + (b : ℂ))) ^ 2 / (4 * (-(2 * lam))) =
      -(lam / 2) * ((b : ℂ) - (a : ℂ)) ^ 2 := by
    field_simp [hnz]
    ring
  rw [hf]
  rw [integral_cexp_quadratic (freeTwoStep_negative_quadratic lam hlam)]
  have hn : - (-(2 * lam)) = 2 * lam := by ring
  rw [hn, hs]

/-- Symmetry under interchanging the two external endpoints. -/
theorem freeTwoStep_symmetric (lam : ℂ) (a b x : ℝ) :
    freeTwoStepIntegrand lam a b x = freeTwoStepIntegrand lam b a x := by
  unfold freeTwoStepIntegrand
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The exact Gaussian result inherits symmetry between endpoints. -/
theorem freeTwoStep_integral_symmetric (lam : ℂ) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand lam a b x) =
      (∫ x : ℝ, freeTwoStepIntegrand lam b a x) := by
  congr 1
  funext x
  exact freeTwoStep_symmetric lam a b x

/-- For real damping, the analytic expression is still a genuine
complex Gaussian integral and has the same endpoint-reflection symmetry. -/
theorem freeTwoStep_integral_real (r : ℝ) (hr : 0 < r) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand (r : ℂ) a b x) =
      ((Real.pi : ℂ) / (2 * (r : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (-((r : ℂ) / 2) * ((b : ℂ) - (a : ℂ)) ^ 2) := by
  exact freeTwoStep_integral (r : ℂ) (by simpa using hr) a b

end
end Peters2024

#print axioms Peters2024.freeTwoStep_polynomial
#print axioms Peters2024.freeTwoStep_negative_quadratic
#print axioms Peters2024.freeTwoStep_expand
#print axioms Peters2024.freeTwoStep_integrable
#print axioms Peters2024.freeTwoStep_integral
#print axioms Peters2024.freeTwoStep_symmetric
#print axioms Peters2024.freeTwoStep_integral_symmetric
#print axioms Peters2024.freeTwoStep_integral_real
