import UniformLanczos.M12MetricRealPowerRecursion
import UniformLanczos.M12LiteralWalkOperatorIdentity
import UniformLanczos.M12SpatialCutoffDefinitions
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
open UniformLanczos.M12MetricRealPowerRecursion
open UniformLanczos.M12LiteralWalkOperatorIdentity
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206 UniformLanczos.M12MetricRealPowerRecursion UniformLanczos.M12LiteralWalkPowerSum
namespace UniformLanczos.M12CutoffPolynomialPower


def polynomialPowerEntry (u : ℤ → Polynomial ℝ) : ℕ → ℤ → ℤ → Polynomial ℝ
  | 0, i, j => if i=j then 1 else 0
  | n+1, i, j => u i*polynomialPowerEntry u n (i-1) j+
      u (i+1)*polynomialPowerEntry u n (i+1) j

theorem polynomial_power_eval (u : ℤ → Polynomial ℝ) (h : ℝ) (n : ℕ) (i j : ℤ) :
    (polynomialPowerEntry u n i j).eval h =
      realPowerEntry (fun m => (u m).eval h) n i j := by
  induction n generalizing i with
  | zero => by_cases he : i=j <;> simp [polynomialPowerEntry,realPowerEntry,he]
  | succ n ih =>
    simp only [polynomialPowerEntry,realPowerEntry,Polynomial.eval_add,Polynomial.eval_mul,ih]

theorem polynomial_power_walk (u : ℤ → Polynomial ℝ) (n : ℕ) (i j : ℤ) :
    polynomialPowerEntry u n i j =
      ∑ w : Walk n ((j:ℝ)-(i:ℝ)), ∏ k : Fin n,u (walkBondIndex i w k) := by
  apply Polynomial.funext
  intro h
  rw [polynomial_power_eval,real_power_literal_walk]
  simp only [walkPowerSum,Polynomial.eval_finset_sum,Polynomial.eval_prod]

end UniformLanczos.M12CutoffPolynomialPower
#print axioms UniformLanczos.M12CutoffPolynomialPower.polynomial_power_eval
#print axioms UniformLanczos.M12CutoffPolynomialPower.polynomial_power_walk
