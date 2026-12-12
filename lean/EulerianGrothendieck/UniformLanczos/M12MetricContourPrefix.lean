import UniformLanczos.KreinMetric521Contract
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208 UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12MetricContourPrefix

/-- The metric contour coefficient depends only on the literal
profile prefix, just like the corresponding walk coefficient. -/
theorem metric_contour_prefix (b c : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ) (q : ℕ) (h : ∀ k≤q,b k=c k) :
    contourCoefficient b γ a t q = contourCoefficient c γ a t q := by
  unfold contourCoefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [resolvent_prefix b c a (γ a v) q h]

theorem metric_walk_prefix (b c : Profiles) (a t : ℝ) (q l : ℕ)
    (h : ∀ k≤q,b k=c k) :
    walkTerm b a t q l = walkTerm c a t q l := by
  unfold walkTerm
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  apply congrArg (fun p : Polynomial ℝ => p.coeff q)
  apply Finset.prod_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [bond_prefix b c a i (walkBondIndex 0 w k)
    (fun j hj => h j (hj.trans (by have := mem_range.mp hi; omega)))]

theorem metric_walk_series_prefix (b c : Profiles) (a t : ℝ) (q : ℕ)
    (h : ∀ k≤q,b k=c k) :
    (∑' l, walkTerm b a t q l) = ∑' l, walkTerm c a t q l :=
  tsum_congr (fun l => metric_walk_prefix b c a t q l h)

end UniformLanczos.M12MetricContourPrefix
#print axioms UniformLanczos.M12MetricContourPrefix.metric_contour_prefix
#print axioms UniformLanczos.M12MetricContourPrefix.metric_walk_prefix
#print axioms UniformLanczos.M12MetricContourPrefix.metric_walk_series_prefix
