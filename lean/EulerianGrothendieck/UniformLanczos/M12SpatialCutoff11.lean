import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff05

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

theorem cutoff_finite_sum_stable (b : Profiles) (a t : ℝ) (q R L : ℕ)
    (hR : 2*L≤R) :
    (∑ l∈range L,cutTerm b a t q R l) = ∑ l∈range L,walkTerm b a t q l := by
  apply Finset.sum_congr rfl
  intro l hl
  exact cutoff_term_stable b a t q R l (by have := Finset.mem_range.mp hl; omega)

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_finite_sum_stable
