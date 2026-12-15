import UniformLanczos.M12CutoffComplexPowerPolynomial
import UniformLanczos.KreinMetric521Contract
import UniformLanczos.M12CutoffUniformExponentialTail
noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffComplexOperator

open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12CutoffComplexPowerPolynomial
open UniformLanczos.M12CutoffUniformExponentialTail
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12CutoffComplexParity

/-- The literal walk polynomial vanishes when a return has odd length.
This applies before evaluating the perturbation parameter. -/
theorem odd_return_polynomial (u : ℤ → Polynomial ℝ) (l : ℕ) :
    polynomialPowerEntry u (2*l+1) 0 0=0 := by
  letI : IsEmpty (Walk (2*l+1) 0) := ⟨fun w => by
    have h := metric_walk_endpoint_count w.val
    rw [w.property] at h
    have he : (2:ℝ)*((Finset.univ.filter
        (fun i => w.val i = true)).card:ℝ)=((2*l+1:ℕ):ℝ) := by linarith
    have hn : 2*(Finset.univ.filter
        (fun i => w.val i = true)).card=2*l+1 := by exact_mod_cast he
    omega⟩
  rw [polynomial_power_walk]
  have hz : ((0:ℤ):ℝ)-((0:ℤ):ℝ)=0 := sub_self _
  rw [hz]
  simp

theorem complex_cutoff_odd_diagonal (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w : ℂ) (l : ℕ) :
    entry ((cutoffComplexOperator b a Q R w)^(2*l+1)) 0 0 = 0 := by
  rw [complex_power_polynomial,odd_return_polynomial,Polynomial.eval₂_zero]

theorem complex_cutoff_odd_term (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w c : ℂ) (l : ℕ) : cutoffTerm b a Q R w c 0 0 (2*l+1)=0 := by
  unfold cutoffTerm
  rw [smul_pow]
  change (((2*l+1).factorial:ℂ)⁻¹)*
    (c^(2*l+1)*entry ((cutoffComplexOperator b a Q R w)^(2*l+1)) 0 0)=0
  rw [complex_cutoff_odd_diagonal]
  simp

theorem complex_cutoff_even_sum (b : Profiles) (a : ℝ) (Q R L : ℕ)
    (w c : ℂ) :
    (∑ n∈range (2*L),cutoffTerm b a Q R w c 0 0 n) =
      ∑ l∈range L,cutoffTerm b a Q R w c 0 0 (2*l) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2*(L+1)=2*L+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,ih,complex_cutoff_odd_term,add_zero]

end UniformLanczos.M12CutoffComplexParity
#print axioms UniformLanczos.M12CutoffComplexParity.odd_return_polynomial
#print axioms UniformLanczos.M12CutoffComplexParity.complex_cutoff_odd_diagonal
#print axioms UniformLanczos.M12CutoffComplexParity.complex_cutoff_odd_term
#print axioms UniformLanczos.M12CutoffComplexParity.complex_cutoff_even_sum
