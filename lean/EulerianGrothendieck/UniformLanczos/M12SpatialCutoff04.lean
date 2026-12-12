import UniformLanczos.M12SpatialCutoffDefinitions

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12JetPolynomialDegree
open UniformLanczos.M12FixedDegreeProductMajorant
open UniformLanczos.M12FollowupM1
open UniformLanczos.M12FollowupM3
open UniformLanczos.M12FactorialPolynomialTail
open UniformLanczos.M12WalkSeriesTruncationRate
namespace UniformLanczos.M12MetricSpatialCutoff

theorem cutoff_walk_stable {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a : ℝ) (Q R : ℕ) (hR : n+1≤R) :
    cutWalk b a Q R w = truncatedWalk b a 0 Q w := by
  unfold cutWalk truncatedWalk
  apply Finset.prod_congr rfl
  intro k _
  have h : ((n:ℝ)+1)≤(R:ℝ) := by exact_mod_cast hR
  rw [cutBond,if_pos ((metric_walk_bond_bound w k).trans h)]

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_walk_stable
