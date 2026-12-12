import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff01
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.M12SpatialCutoff03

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

theorem cutoff_walk_coefficient_bound {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a : ℝ) (Q R r : ℕ) :
    |(cutWalk b a Q R w).coeff r|≤
      (metricJetConstant b a Q*((Q:ℝ)+1))^n*((n:ℝ)+1)^r := by
  unfold cutWalk
  have hC := metric_jet_constant_ge_one b a Q
  have h := fixed_degree_product_majorant (Finset.univ : Finset (Fin n))
    (fun k => cutBond b a Q R (walkBondIndex 0 w k)) Q
    (metricJetConstant b a Q) ((n:ℝ)+1) hC (by have hn : (0:ℝ) ≤ n := by positivity; linarith)
    (fun k => cutoff_bond_degree b a Q R _) (by
      intro k p hp
      let m := walkBondIndex 0 w k
      change |(cutBond b a Q R m).coeff p| ≤ _
      have hj := metric_jet_constant_bound b a ((n:ℝ)+1) (by have hn : (0:ℝ) ≤ n := by positivity; linarith)
        Q p hp m (metric_walk_bond_bound w k)
      by_cases hm : |(m:ℝ)|≤(R:ℝ)
      · rw [cutBond,if_pos hm]
        unfold truncatedBond
        rw [metric_literal_bond_coeff b a Q p hp]
        exact hj
      · by_cases hz : p=0
        · subst p
          rw [cutoff_frozen_coefficient,← bond_zero b a m]
          exact hj
        · rw [cutoff_positive_coefficient b a Q R p m (Nat.pos_of_ne_zero hz) hp,if_neg hm,abs_zero]
          have hC0 : 0≤metricJetConstant b a Q := by linarith
          positivity) r
  simpa only [Finset.card_univ,Fintype.card_fin] using h

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_walk_coefficient_bound
