import UniformLanczos.M12CutoffComplexParity
import UniformLanczos.M12CutoffEvenExponentialPolynomial
noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffComplexOperator

open UniformLanczos.M12CutoffComplexPowerPolynomial
open UniformLanczos.M12CutoffComplexParity
open UniformLanczos.M12CutoffEvenExponentialPolynomial
open UniformLanczos.M12CutoffUniformExponentialTail
open UniformLanczos.M12CutoffDiskMajorant
namespace UniformLanczos.M12CutoffComplexExponentialPolynomial

/-- The normalized polynomial of the finite even walk series is
exactly the complex evaluation of the actual exponential truncation. -/
theorem complex_even_polynomial_eval (b : Profiles) (a t : ℝ)
    (q R L : ℕ) (w : ℂ) :
    (cutoffEvenExpPolynomial b a t q R L).eval₂ Complex.ofRealHom w =
      ∑ n∈range (2*L),cutoffTerm b a q R w ((2*t:ℝ):ℂ) 0 0 n := by
  rw [complex_cutoff_even_sum]
  unfold cutoffEvenExpPolynomial
  rw [Polynomial.eval₂_finset_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_C]
  unfold cutoffTerm
  rw [smul_pow]
  change (((2*t)^(2*l)/((2*l).factorial:ℝ):ℝ):ℂ) *
    (polynomialPowerEntry (cutBond b a q R) (2*l) 0 0).eval₂ Complex.ofRealHom w =
    (((2*l).factorial:ℂ)⁻¹)*(((2*t:ℝ):ℂ)^(2*l)*
      entry ((cutoffComplexOperator b a q R w)^(2*l)) 0 0)
  rw [complex_power_polynomial]
  push_cast
  ring

/-- Quantitative uniform convergence of the finite walk polynomials
on the entire complex disk, using the actual operator exponential. -/
theorem complex_even_polynomial_error (b : Profiles) (a t r T : ℝ)
    (q R L : ℕ) (w : ℂ) (hw : ‖w‖≤r) (ht : ‖((2*t:ℝ):ℂ)‖≤T) :
    ‖entry (NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • cutoffComplexOperator b a q R w)) 0 0 -
      (cutoffEvenExpPolynomial b a t q R L).eval₂ Complex.ofRealHom w‖ ≤
      ((T*diskBound b a r q R)^(2*L)/((2*L).factorial:ℝ))*
        (∑' n : ℕ,(T*diskBound b a r q R)^n/(n.factorial:ℝ)) := by
  rw [complex_even_polynomial_eval]
  exact cutoff_tail_uniform b a r T q R (2*L) w ((2*t:ℝ):ℂ) hw ht 0 0

end UniformLanczos.M12CutoffComplexExponentialPolynomial
#print axioms UniformLanczos.M12CutoffComplexExponentialPolynomial.complex_even_polynomial_eval
#print axioms UniformLanczos.M12CutoffComplexExponentialPolynomial.complex_even_polynomial_error
