import UniformLanczos.M12CutoffBoundedCoefficientOperator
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
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12CutoffOperatorResolventJet


def cutoffOpJet (A : Op) (V : ℕ → Op) : ℕ → Op
  | 0 => A
  | q+1 => ∑ k : Fin (q+1), A*V (k.val+1)*cutoffOpJet A V (q-k.val)
termination_by q => q
decreasing_by omega

theorem cutoff_op_jet_entry (b : Profiles) (a : ℝ) (Q R q : ℕ) (hq : q≤Q)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ) (hz : z∈frozenDomain (b 0 a))
    (i j : ℤ) :
    entry (cutoffOpJet (resolvent (J (frozenBonds (b 0 a) h0 h1)) z)
      (cutoffCoeffOp b a Q R) q) i j = cutoffJet b a z Q R q i j := by
  let A := resolvent (J (frozenBonds (b 0 a) h0 h1)) z
  have hA (i m : ℤ) : entry A i m = frozenKernel (b 0 a) z i m :=
    (frozen_kernel_actual_inverse (b 0 a) h0 h1 z
      (frozen_domain_avoids_symbol (b 0 a) h0 z hz)
      (frozen_domain_resolvent (b 0 a) h0 h1 z hz) i m).symm
  change entry (cutoffOpJet A (cutoffCoeffOp b a Q R) q) i j = _
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    cases q with
    | zero => simpa only [cutoffOpJet,cutoffJet,cutoffRec] using hA i j
    | succ n =>
      rw [cutoffOpJet,cutoffJet,cutoffRec]
      unfold entry
      simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k hk
      let T := cutoffOpJet A (cutoffCoeffOp b a Q R) (n-k.val)
      change A (cutoffCoeffOp b a Q R (k.val+1) (T (lp.single 2 j 1))) i = _
      rw [absolute_kernel_apply]
      unfold localAction
      apply tsum_congr
      intro m
      rw [hA,cutoff_coeff_op_apply b a Q R (k.val+1) (by have := k.isLt; omega)]
      have hlt : n-k.val<n+1 := by omega
      have hrec (l : ℤ) : T (lp.single 2 j 1) l = cutoffJet b a z Q R (n-k.val) l j :=
        ih _ hlt (by omega) l
      rw [hrec,hrec]
      rfl

end UniformLanczos.M12CutoffOperatorResolventJet
#print axioms UniformLanczos.M12CutoffOperatorResolventJet.cutoff_op_jet_entry
