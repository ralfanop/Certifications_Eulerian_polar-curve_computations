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

theorem cutoff_bond_degree (b : Profiles) (a : ℝ) (Q R : ℕ) (m : ℤ) :
    (cutBond b a Q R m).natDegree≤Q := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · rw [cutBond,if_pos hm]
    exact truncated_bond_degree b a Q m
  · simp [cutBond,hm]

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_bond_degree
