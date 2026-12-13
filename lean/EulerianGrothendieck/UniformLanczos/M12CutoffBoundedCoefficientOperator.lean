import UniformLanczos.M12BoundedJacobiExtension
import UniformLanczos.M12SpatialCutoff01
import UniformLanczos.M12SpatialCutoff02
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
open UniformLanczos.M12BoundedJacobiExtension
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12CutoffBoundedCoefficientOperator


def cutoffCoefficientBound (b : Profiles) (a : ℝ) (R k : ℕ) : ℝ :=
  |b 0 a|+bondMajorant b a k*((R:ℝ)+1)^k

theorem cutoff_coefficient_global_bound (b : Profiles) (a : ℝ) (Q R k : ℕ)
    (hk : k≤Q) (m : ℤ) :
    |(cutBond b a Q R m).coeff k|≤cutoffCoefficientBound b a R k := by
  have hB := bond_majorant_nonneg b a k
  have hR : 0≤(R:ℝ)+1 := by positivity
  by_cases h0 : k=0
  · subst k
    rw [cutoff_frozen_coefficient]
    unfold cutoffCoefficientBound
    exact le_add_of_nonneg_right (mul_nonneg (bond_majorant_nonneg b a 0) (pow_nonneg hR _))
  · rw [cutoff_positive_coefficient b a Q R k m (Nat.pos_of_ne_zero h0) hk]
    by_cases hm : |(m:ℝ)|≤(R:ℝ)
    · rw [if_pos hm]
      apply (actual_bond_polynomial_bound b a k m).trans
      unfold cutoffCoefficientBound
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤1+|(m:ℝ)|) (by linarith) k) hB).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · rw [if_neg hm,abs_zero]
      unfold cutoffCoefficientBound
      positivity

def cutoffCoeffOp (b : Profiles) (a : ℝ) (Q R k : ℕ) : Op :=
  if hk : k≤Q then boundedJacobi (fun m => (cutBond b a Q R m).coeff k)
    (cutoffCoefficientBound b a R k)
    (by
      unfold cutoffCoefficientBound
      exact add_nonneg (abs_nonneg _)
        (mul_nonneg (bond_majorant_nonneg b a k) (pow_nonneg (by positivity) _)))
    (cutoff_coefficient_global_bound b a Q R k hk)
  else 0

theorem cutoff_coeff_op_apply (b : Profiles) (a : ℝ) (Q R k : ℕ)
    (hk : k≤Q) (x : H) (m : ℤ) :
    cutoffCoeffOp b a Q R k x m =
      ((cutBond b a Q R m).coeff k:ℂ)*x (m-1)+
      ((cutBond b a Q R (m+1)).coeff k:ℂ)*x (m+1) := by
  rw [cutoffCoeffOp,dif_pos hk,bounded_jacobi_apply]

theorem cutoff_zero_op (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    cutoffCoeffOp b a Q R 0 = J (frozenBonds (b 0 a) h0 h1) := by
  ext x m
  rw [cutoff_coeff_op_apply b a Q R 0 (Nat.zero_le Q),J_apply,
    cutoff_frozen_coefficient,cutoff_frozen_coefficient]
  rfl

end UniformLanczos.M12CutoffBoundedCoefficientOperator
#print axioms UniformLanczos.M12CutoffBoundedCoefficientOperator.cutoff_coefficient_global_bound
#print axioms UniformLanczos.M12CutoffBoundedCoefficientOperator.cutoff_coeff_op_apply
#print axioms UniformLanczos.M12CutoffBoundedCoefficientOperator.cutoff_zero_op
