import UniformLanczos.M12MetricRealPowerRecursion
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.M12CutoffRecursiveGrowth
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
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206 UniformLanczos.M12MetricRealPowerRecursion
namespace UniformLanczos.M12BoundedJacobiExtension


def boundedJacobi (u : ℤ → ℝ) (B : ℝ) (hB : 0≤B) (hu : ∀ m, |u m|≤B) : Op :=
  let D := diagonal (fun m => (u m:ℂ)) B hB (fun m => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hu m)
  D*shift (-1)+shift 1*D

theorem bounded_jacobi_apply (u : ℤ → ℝ) (B : ℝ) (hB : 0≤B)
    (hu : ∀ m, |u m|≤B) (x : H) (m : ℤ) :
    boundedJacobi u B hB hu x m =
      (u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1) := by
  let D : Op := Manuscript16.V166L2SpectralInverse.diagonal
    (fun m => (u m:ℂ)) B hB (fun m => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hu m)
  change D (shift (-1) x) m + shift 1 (D x) m = _
  simp [D,sub_eq_add_neg]

theorem bounded_jacobi_norm (u : ℤ → ℝ) (B : ℝ) (hB : 0≤B)
    (hu : ∀ m, |u m|≤B) : ‖boundedJacobi u B hB hu‖≤2*B := by
  let D := diagonal (fun m => (u m:ℂ)) B hB (fun m => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hu m)
  have hD : ‖D‖≤B := diagonal_norm_le _ _ _ _
  change ‖D*shift (-1)+shift 1*D‖≤_
  calc
    _ ≤ ‖D*shift (-1)‖+‖shift 1*D‖ := norm_add_le _ _
    _ ≤ ‖D‖*‖shift (-1)‖+‖shift 1‖*‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ B*1+1*B := add_le_add (mul_le_mul hD (shift_norm_le (-1)) (norm_nonneg _) hB)
      (mul_le_mul (shift_norm_le 1) hD (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem bounded_jacobi_real_power (u : ℤ → ℝ) (B : ℝ) (hB : 0≤B)
    (hu : ∀ m, |u m|≤B) (n : ℕ) (i j : ℤ) :
    entry ((boundedJacobi u B hB hu)^n) i j =
      (UniformLanczos.M12MetricRealPowerRecursion.realPowerEntry u n i j:ℂ) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · subst i; simp [entry,UniformLanczos.M12MetricRealPowerRecursion.realPowerEntry,lp.single_apply,Pi.single_apply]
    · simp [entry,UniformLanczos.M12MetricRealPowerRecursion.realPowerEntry,lp.single_apply,Pi.single_apply,h,Ne.symm h]
  | succ n ih =>
    rw [pow_succ']
    change boundedJacobi u B hB hu (((boundedJacobi u B hB hu)^n) (lp.single 2 j 1)) i = _
    rw [bounded_jacobi_apply]
    change (u i:ℂ)*entry ((boundedJacobi u B hB hu)^n) (i-1) j +
      (u (i+1):ℂ)*entry ((boundedJacobi u B hB hu)^n) (i+1) j = _
    rw [ih,ih,UniformLanczos.M12MetricRealPowerRecursion.realPowerEntry]
    push_cast
    rfl

end UniformLanczos.M12BoundedJacobiExtension
#print axioms UniformLanczos.M12BoundedJacobiExtension.bounded_jacobi_apply
#print axioms UniformLanczos.M12BoundedJacobiExtension.bounded_jacobi_norm
#print axioms UniformLanczos.M12BoundedJacobiExtension.bounded_jacobi_real_power
