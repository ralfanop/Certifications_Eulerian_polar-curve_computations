import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff10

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

theorem cutoff_series_remainder (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    (∑' l,cutTerm b a t q R l) - ∑ l∈range L,cutTerm b a t q R l =
      ∑' k : ℕ,cutTerm b a t q R (L+k) := by
  have h := (cutoff_series_summable b a t q R).sum_add_tsum_nat_add L
  have he : (∑' k : ℕ,cutTerm b a t q R (k+L)) =
      ∑' k : ℕ,cutTerm b a t q R (L+k) := by
    apply tsum_congr
    intro k
    rw [Nat.add_comm]
  rw [← he,← h]
  abel

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_series_remainder
