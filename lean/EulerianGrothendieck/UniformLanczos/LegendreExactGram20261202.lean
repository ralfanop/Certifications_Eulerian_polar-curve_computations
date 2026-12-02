import UniformLanczos.ActualLegendreEndpoint20261202
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Polynomial Finset MeasureTheory
namespace UniformLanczos.LegendreExactGram20261202

/-- Exact integration of a finite polynomial coefficient vector on
the unit interval, with no quadrature or numerical approximation. -/
theorem integral_finite_monomials (s : Finset ℕ) (a : ℕ→ℝ) :
    (∫ x in (0:ℝ)..1,∑ j ∈ s,a j*x^j)=
      ∑ j ∈ s,a j/((j:ℝ)+1) := by
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [div_eq_mul_inv]
  · intro j hj
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

theorem integral_poly_eval (p : ℝ[X]) :
    (∫ x in (0:ℝ)..1,p.eval x)=
      ∑ j ∈ p.support,p.coeff j/((j:ℝ)+1) := by
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum]
  exact integral_finite_monomials p.support p.coeff

def legendreReal (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

theorem legendreReal_coeff (n j : ℕ) :
    (legendreReal n).coeff j =
      (-1:ℝ)^j*(n.choose j:ℝ)*((n+j).choose n:ℝ) := by
  rw [legendreReal,Polynomial.coeff_map,Polynomial.coeff_shiftedLegendre]
  change ((↑((-1:ℤ)^j * (n.choose j:ℤ) * ((n+j).choose n:ℤ))):ℝ) = _
  push_cast
  <;> ring

/-- Exact rational Gram entry for arbitrary shifted Legendre orders,
expressed through the coefficients of their actual product. The
general evaluation of this finite sum to the Kronecker delta remains
a separate task. -/
theorem legendre_gram_exact (m n : ℕ) :
    (∫ x in (0:ℝ)..1,(legendreReal m).eval x*(legendreReal n).eval x)=
      ∑ j ∈ (legendreReal m*legendreReal n).support,
        (legendreReal m*legendreReal n).coeff j/((j:ℝ)+1) := by
  simp_rw [← Polynomial.eval_mul]
  exact integral_poly_eval _

end UniformLanczos.LegendreExactGram20261202
#print axioms UniformLanczos.LegendreExactGram20261202.integral_finite_monomials
#print axioms UniformLanczos.LegendreExactGram20261202.integral_poly_eval
#print axioms UniformLanczos.LegendreExactGram20261202.legendreReal_coeff
#print axioms UniformLanczos.LegendreExactGram20261202.legendre_gram_exact
