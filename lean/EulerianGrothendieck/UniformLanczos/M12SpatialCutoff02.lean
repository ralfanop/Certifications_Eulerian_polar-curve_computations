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

theorem cutoff_positive_coefficient (b : Profiles) (a : ℝ) (Q R r : ℕ)
    (m : ℤ) (hr : 0<r) (hq : r≤Q) :
    (cutBond b a Q R m).coeff r =
      if |(m:ℝ)|≤(R:ℝ) then bondJet b a r m else 0 := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · simp only [cutBond,if_pos hm]
    unfold truncatedBond
    exact metric_literal_bond_coeff b a Q r hq m
  · simp [cutBond,hm,Polynomial.coeff_C,Nat.ne_of_gt hr,Ne.symm (Nat.ne_of_gt hr)]

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_positive_coefficient
