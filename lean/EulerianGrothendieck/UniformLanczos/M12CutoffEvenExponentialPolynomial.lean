import UniformLanczos.M12CutoffOperatorPowerWalk
import UniformLanczos.M12SpatialCutoff10
import UniformLanczos.M12SpatialCutoff14

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffOperatorPolynomial
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffOperatorPowerWalk

namespace UniformLanczos.M12CutoffEvenExponentialPolynomial

/-- Exact polynomial of the even exponential partial sum, before exchanging
the coefficient and infinite sum. -/
def cutoffEvenExpPolynomial (b : Profiles) (a t : ℝ) (q R L : ℕ) : Polynomial ℝ :=
  ∑ l ∈ range L, Polynomial.C ((2*t)^(2*l)/((2*l).factorial:ℝ)) *
    polynomialPowerEntry (cutBond b a q R) (2*l) 0 0

theorem cutoff_even_exp_coeff (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    (cutoffEvenExpPolynomial b a t q R L).coeff q =
      ∑ l ∈ range L, cutTerm b a t q R l := by
  unfold cutoffEvenExpPolynomial
  rw [Polynomial.finset_sum_coeff]
  exact Finset.sum_congr rfl (fun l _ => cutoff_exponential_power_coefficient b a t q R l)

theorem cutoff_even_exp_eval (b : Profiles) (a t h : ℝ) (q R L : ℕ) :
    (((cutoffEvenExpPolynomial b a t q R L).eval h : ℝ) : ℂ) =
      ∑ l ∈ range L, (((2*t)^(2*l)/((2*l).factorial:ℝ):ℝ):ℂ) *
        entry ((cutoffOperator b a q R h)^(2*l)) 0 0 := by
  unfold cutoffEvenExpPolynomial
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  rw [cutoff_operator_power_polynomial]

theorem cutoff_even_exp_coeff_remainder (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    |(∑' l,cutTerm b a t q R l)-(cutoffEvenExpPolynomial b a t q R L).coeff q| ≤
      ∑' k : ℕ, |cutTerm b a t q R (L+k)| := by
  rw [cutoff_even_exp_coeff]
  exact cutoff_series_remainder_abs b a t q R L

end UniformLanczos.M12CutoffEvenExponentialPolynomial
#print axioms UniformLanczos.M12CutoffEvenExponentialPolynomial.cutoff_even_exp_coeff
#print axioms UniformLanczos.M12CutoffEvenExponentialPolynomial.cutoff_even_exp_eval
#print axioms UniformLanczos.M12CutoffEvenExponentialPolynomial.cutoff_even_exp_coeff_remainder
