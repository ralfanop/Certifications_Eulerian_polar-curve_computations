import UniformLanczos.M12MetricWalkTaylorProduct

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricClosedWalkErrorSum

open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- Sum the signed individual Taylor-product errors over the actual
closed walks. The combinatorial factor is the exact central binomial. -/
theorem closed_walk_error_sum (b : Profiles) (a h E : ℝ) (Q l : ℕ) (u : ℤ → ℝ)
    (he : ∀ w : Walk (2*l) 0, |(∏ k : Fin (2*l), u (walkBondIndex 0 w k)) -
       (truncatedWalk b a 0 Q w).eval h| ≤ E) :
    |(∑ w : Walk (2*l) 0, ∏ k : Fin (2*l), u (walkBondIndex 0 w k)) -
      ∑ w : Walk (2*l) 0, (truncatedWalk b a 0 Q w).eval h|
       ≤ (((2*l).choose l:ℕ):ℝ)*E := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w : Walk (2*l) 0, |(∏ k : Fin (2*l), u (walkBondIndex 0 w k)) -
      (truncatedWalk b a 0 Q w).eval h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Walk (2*l) 0, E := Finset.sum_le_sum (fun w _ => he w)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,metric_closed_walk_count]

end UniformLanczos.M12MetricClosedWalkErrorSum
#print axioms UniformLanczos.M12MetricClosedWalkErrorSum.closed_walk_error_sum
