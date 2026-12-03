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
complex half-plane Re λ > 0, not just an equality of classical phases.

For the real-time oscillatory Feynman path integral (Re λ = 0), the
Lebesgue-integrability argument does not apply. Neither an unregularized
infinite-dimensional measure nor convergence of time slicing is asserted.
-/

namespace Peters2024
noncomputable section

/-- Product of two regularized free Gaussian transfer factors,
with a real intermediate position x and complex damping λ. -/
def freeTwoStepIntegrand (λ : ℂ) (a b x : ℝ) : ℂ :=
  Complex.exp (-λ * ((x : ℂ) - (a : ℂ)) ^ 2) *
    Complex.exp (-λ * ((b : ℂ) - (x : ℂ)) ^ 2)

/-- Polynomial identity underlying the Gaussian reduction. -/
theorem freeTwoStep_polynomial (λ : ℂ) (a b x : ℝ) :
    -λ * ((x : ℂ) - (a : ℂ)) ^ 2 -
        λ * ((b : ℂ) - (x : ℂ)) ^ 2 =
      (-(2 * λ)) * (x : ℂ) ^ 2 +
        (2 * λ * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
        (-λ * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
  ring

/-- The damping coefficient for the intermediate-position integral has
negative real part whenever Re λ > 0. -/
theorem freeTwoStep_negative_quadratic (λ : ℂ) (hλ : 0 < λ.re) :
    (-(2 * λ)).re < 0 := by
  have hr : (-(2 * λ)).re = -2 * λ.re := by
    simp [Complex.mul_re]
  rw [hr]
  linarith

/-- Reduction to the complex quadratic Gaussian integrand used by Mathlib. -/
theorem freeTwoStep_expand (λ : ℂ) (a b x : ℝ) :
    freeTwoStepIntegrand λ a b x =
      Complex.exp
        ((-(2 * λ)) * (x : ℂ) ^ 2 +
          (2 * λ * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-λ * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2))) := by
  unfold freeTwoStepIntegrand
  rw [← Complex.exp_add]
  congr 1
  exact freeTwoStep_polynomial λ a b x

/-- The regularized intermediate-position integral exists as a genuine
Bochner/Lebesgue integral (not merely an oscillatory symbol). -/
theorem freeTwoStep_integrable (λ : ℂ) (hλ : 0 < λ.re) (a b : ℝ) :
    MeasureTheory.Integrable (freeTwoStepIntegrand λ a b) := by
  have hf : (fun x : ℝ => freeTwoStepIntegrand λ a b x) =
      (fun x : ℝ => Complex.exp
        ((-(2 * λ)) * (x : ℂ) ^ 2 +
          (2 * λ * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-λ * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)))) :=
    funext (freeTwoStep_expand λ a b)
  rw [hf]
  exact integrable_cexp_quadratic' (freeTwoStep_negative_quadratic λ hλ) _ _

/-- The complex Gaussian integral over a single intermediate position.
This is an exact finite-dimensional integral at damping Re λ > 0. -/
theorem freeTwoStep_integral (λ : ℂ) (hλ : 0 < λ.re) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand λ a b x) =
      ((Real.pi : ℂ) / (2 * λ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(λ / 2) * ((b : ℂ) - (a : ℂ)) ^ 2) := by
  have hnz : λ ≠ 0 := by
    intro h
    rw [h] at hλ
    norm_num at hλ
  have hf : (fun x : ℝ => freeTwoStepIntegrand λ a b x) =
      (fun x : ℝ => Complex.exp
        ((-(2 * λ)) * (x : ℂ) ^ 2 +
          (2 * λ * ((a : ℂ) + (b : ℂ))) * (x : ℂ) +
          (-λ * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)))) :=
    funext (freeTwoStep_expand λ a b)
  have hs :
      -λ * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) -
        (2 * λ * ((a : ℂ) + (b : ℂ))) ^ 2 / (4 * (-(2 * λ))) =
      -(λ / 2) * ((b : ℂ) - (a : ℂ)) ^ 2 := by
    field_simp [hnz]
    ring
  rw [hf]
  rw [integral_cexp_quadratic (freeTwoStep_negative_quadratic λ hλ)]
  have hn : - (-(2 * λ)) = 2 * λ := by ring
  rw [hn, hs]

/-- Symmetry under interchanging the two external endpoints. -/
theorem freeTwoStep_symmetric (λ : ℂ) (a b x : ℝ) :
    freeTwoStepIntegrand λ a b x = freeTwoStepIntegrand λ b a x := by
  unfold freeTwoStepIntegrand
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The exact Gaussian result inherits symmetry between endpoints. -/
theorem freeTwoStep_integral_symmetric (λ : ℂ) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand λ a b x) =
      (∫ x : ℝ, freeTwoStepIntegrand λ b a x) := by
  congr 1
  funext x
  exact freeTwoStep_symmetric λ a b x

/-- For real damping, the analytic expression is still a genuine
complex Gaussian integral and has the same endpoint-reflection symmetry. -/
theorem freeTwoStep_integral_real (r : ℝ) (hr : 0 < r) (a b : ℝ) :
    (∫ x : ℝ, freeTwoStepIntegrand (r : ℂ) a b x) =
      ((Real.pi : ℂ) / (2 * (r : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (-((r : ℂ) / 2) * ((b : ℂ) - (a : ℂ)) ^ 2) := by
  exact freeTwoStep_integral (r : ℂ) (by simpa using hr) a b

end Peters2024

#print axioms Peters2024.freeTwoStep_polynomial
#print axioms Peters2024.freeTwoStep_negative_quadratic
#print axioms Peters2024.freeTwoStep_expand
#print axioms Peters2024.freeTwoStep_integrable
#print axioms Peters2024.freeTwoStep_integral
#print axioms Peters2024.freeTwoStep_symmetric
#print axioms Peters2024.freeTwoStep_integral_symmetric
#print axioms Peters2024.freeTwoStep_integral_real
