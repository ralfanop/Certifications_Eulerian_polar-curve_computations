import Mathlib
import Manuscript15.NormalizedGaussianMoments
import Manuscript15.SincExterior
import Manuscript15.CentralSlopeGenerators

noncomputable section
open Finset Set MeasureTheory

namespace Manuscript15.GaussianCoefficientFunctional

open Manuscript15.NormalizedGaussianMoments
open Manuscript15.CentralSlopeGenerators

def kernel (P : Polynomial ℚ) (b u : ℝ) : ℝ :=
  u^2 * Real.exp (-b*u^2) * P.eval₂ (algebraMap ℚ ℝ) (b*u^2)

theorem kernel_expansion (P : Polynomial ℚ) (b u : ℝ) :
    kernel P b u =
      ∑ r ∈ P.support, (P.coeff r:ℝ)*b^r*
        Manuscript15.SincExterior.gaussianKernel b r u := by
  unfold kernel
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold Manuscript15.SincExterior.gaussianKernel
  rw [show (algebraMap ℚ ℝ) (P.coeff r) = (P.coeff r:ℝ) by rfl,
    mul_pow, ← pow_mul, pow_add]
  ring

theorem kernel_integrable (P : Polynomial ℚ) (b : ℝ) (hb : 0<b) :
    IntegrableOn (kernel P b) (Ioi 0) := by
  have he : kernel P b = (fun u => ∑ r ∈ P.support, (P.coeff r:ℝ)*b^r*
      Manuscript15.SincExterior.gaussianKernel b r u) :=
    funext (kernel_expansion P b)
  rw [he]
  apply integrable_finset_sum
  intro r hr
  exact (Manuscript15.SincExterior.gaussianKernel_integrable b hb r).const_mul _

/-- Literal Gaussian linear functional, evaluated on every rational polynomial. -/
theorem functional (P : Polynomial ℚ) (b : ℝ) (hb : 0<b) :
    (∫ u : ℝ in Ioi 0, kernel P b u)/moment b 0 =
      ∑ r ∈ P.support, (P.coeff r:ℝ)*Manuscript15.NormalizedGaussianMoments.G r := by
  have he : kernel P b = (fun u => ∑ r ∈ P.support,(P.coeff r:ℝ)*b^r*
      Manuscript15.SincExterior.gaussianKernel b r u) :=
    funext (kernel_expansion P b)
  have hI (r : ℕ) : IntegrableOn
      (fun u => (P.coeff r:ℝ)*b^r*Manuscript15.SincExterior.gaussianKernel b r u)
      (Ioi 0) :=
    (Manuscript15.SincExterior.gaussianKernel_integrable b hb r).const_mul _
  have hm0 : moment b 0≠0 := ne_of_gt (moment_pos b hb 0)
  rw [he, integral_finset_sum _ (fun r _ => hI r), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_const_mul]
  change (P.coeff r:ℝ)*b^r*moment b r/moment b 0 = _
  rw [mul_assoc, mul_div_assoc, mul_div_assoc, moment_normalized b hb r]
  rw [div_pow, one_pow]
  field_simp [ne_of_gt hb] <;> ring

theorem G_cast (r : ℕ) :
    (Manuscript15.CentralSlopeGenerators.G r:ℝ) =
      Manuscript15.NormalizedGaussianMoments.G r := by
  unfold Manuscript15.CentralSlopeGenerators.G Manuscript15.NormalizedGaussianMoments.G
  push_cast
  rfl

/-- Exact identification of the manuscript coefficient c_j with its analytic integral. -/
theorem c_integral (j : ℕ) (M : ℝ) (hM : 0<M) :
    (∫ u : ℝ in Ioi 0, kernel (p j) (M/6) u)/moment (M/6) 0 =
      (c j:ℝ) := by
  rw [functional (p j) (M/6) (by positivity)]
  unfold c
  push_cast
  apply Finset.sum_congr rfl
  intro r hr
  rw [G_cast]

end Manuscript15.GaussianCoefficientFunctional

#print axioms Manuscript15.GaussianCoefficientFunctional.kernel_expansion
#print axioms Manuscript15.GaussianCoefficientFunctional.kernel_integrable
#print axioms Manuscript15.GaussianCoefficientFunctional.functional
#print axioms Manuscript15.GaussianCoefficientFunctional.G_cast
#print axioms Manuscript15.GaussianCoefficientFunctional.c_integral
