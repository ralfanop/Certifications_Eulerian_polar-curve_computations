import UniformLanczos.M12LiteralWalkOperatorIdentity
import UniformLanczos.M12CutoffOperatorPolynomial
import UniformLanczos.M12CutoffPolynomialPower
import UniformLanczos.M12CutoffScaledEvaluation
import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open M12BilateralJacobi
open Manuscript16.V166L2SpectralInverse
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffOperatorPolynomial
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffScaledEvaluation
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206 UniformLanczos.M12MetricRealPowerRecursion UniformLanczos.M12LiteralWalkPowerSum
namespace UniformLanczos.M12CutoffOperatorPowerWalk


theorem cutoff_operator_power_polynomial (b : Profiles) (a h : ℝ)
    (Q R n : ℕ) (i j : ℤ) :
    entry ((cutoffOperator b a Q R h)^n) i j =
      (((polynomialPowerEntry (cutBond b a Q R) n i j).eval h : ℝ) : ℂ) := by
  rw [polynomial_power_eval]
  induction n generalizing i with
  | zero =>
    by_cases he : i=j
    · subst i; simp [entry,realPowerEntry,lp.single_apply,Pi.single_apply]
    · simp [entry,realPowerEntry,lp.single_apply,Pi.single_apply,he,Ne.symm he]
  | succ n ih =>
    rw [pow_succ']
    change cutoffOperator b a Q R h (((cutoffOperator b a Q R h)^n) (lp.single 2 j 1)) i = _
    rw [cutoff_operator_apply]
    change (((cutBond b a Q R i).eval h : ℝ) : ℂ)*entry ((cutoffOperator b a Q R h)^n) (i-1) j+
      (((cutBond b a Q R (i+1)).eval h : ℝ) : ℂ)*entry ((cutoffOperator b a Q R h)^n) (i+1) j = _
    rw [ih,ih,realPowerEntry]
    push_cast
    rfl

theorem cutoff_even_power_walk_polynomial (b : Profiles) (a : ℝ) (Q R l : ℕ) :
    polynomialPowerEntry (cutBond b a Q R) (2*l) 0 0 =
      ∑ w : Walk (2*l) 0,cutWalk b a Q R w := by
  rw [polynomial_power_walk]
  have hz : ((0:ℤ):ℝ)-((0:ℤ):ℝ)=0 := sub_self _
  rw [hz]
  rfl

theorem cutoff_exponential_power_coefficient (b : Profiles) (a t : ℝ) (q R l : ℕ) :
    ((Polynomial.C ((2*t)^(2*l)/((2*l).factorial:ℝ)))*
      polynomialPowerEntry (cutBond b a q R) (2*l) 0 0).coeff q =
      cutTerm b a t q R l := by
  rw [Polynomial.coeff_C_mul,cutoff_even_power_walk_polynomial,Polynomial.finset_sum_coeff]
  rfl

end UniformLanczos.M12CutoffOperatorPowerWalk
#print axioms UniformLanczos.M12CutoffOperatorPowerWalk.cutoff_operator_power_polynomial
#print axioms UniformLanczos.M12CutoffOperatorPowerWalk.cutoff_even_power_walk_polynomial
#print axioms UniformLanczos.M12CutoffOperatorPowerWalk.cutoff_exponential_power_coefficient
