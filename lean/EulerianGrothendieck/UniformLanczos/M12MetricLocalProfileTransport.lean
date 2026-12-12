import UniformLanczos.KreinMetric521Contract
import UniformLanczos.ActualLocalRecursionUniqueness20261205

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualLocalRecursionUniqueness20261205
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12MetricLocalProfileTransport

theorem metric_local_contour_walk_transport (b c : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ) (ha : 0 < a) (q : ℕ)
    (h : ∀ k ≤ q, EqOn (b k) (c k) (Ioi 0)) :
    contourCoefficient b γ a t q = contourCoefficient c γ a t q ∧
    (∀ l, walkTerm b a t q l = walkTerm c a t q l) := by
  constructor
  · unfold contourCoefficient
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [resolvent_prefix_positive b c a ha (γ a v) q h]
  · intro l
    unfold walkTerm
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    apply congrArg (fun p : Polynomial ℝ => p.coeff q)
    apply Finset.prod_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    rw [bond_prefix_positive b c a ha i (walkBondIndex 0 w k)
      (fun j hj => h j (hj.trans (by have := Finset.mem_range.mp hi; omega)))]

end UniformLanczos.M12MetricLocalProfileTransport
#print axioms UniformLanczos.M12MetricLocalProfileTransport.metric_local_contour_walk_transport
