import UniformLanczos.M12MetricProfileWindow

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricClosedBondWindow

open UniformLanczos.M12MetricProfileWindow
/-- Every bond crossed by the literal closed walk lies in the
positive enlarged proportional-index interval. -/
theorem closed_bond_window {n : ℕ} (w : Walk n 0) (k : Fin n)
    (M j : ℕ) (hM : 0 < M) (lo hi ε : ℝ) (hε : 0 < ε) (hlo : ε < lo)
    (hj : (j:ℝ)/(M:ℝ) ∈ Icc lo hi)
    (hn : (n:ℝ)+1 ≤ ε*(M:ℝ)) :
    0 < (j:ℤ)+walkBondIndex 0 w k ∧
    (((j:ℤ)+walkBondIndex 0 w k).toNat:ℝ)/(M:ℝ) ∈ Icc (lo-ε) (hi+ε) := by
  apply metric_window_membership M j hM _ lo hi ε hε hlo hj
  have hb := (metric_walk_bond_bound w k).trans hn
  push_cast
  convert hb using 1 <;> ring

end UniformLanczos.M12MetricClosedBondWindow
#print axioms UniformLanczos.M12MetricClosedBondWindow.closed_bond_window
