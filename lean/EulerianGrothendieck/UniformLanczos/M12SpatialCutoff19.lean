import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff11
import UniformLanczos.M12SpatialCutoff14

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

theorem cutoff_full_difference (b : Profiles) (a t : ℝ) (q R L : ℕ)
    (hR : 2*L≤R) :
    |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)| ≤
      (∑' k : ℕ,|cutTerm b a t q R (L+k)|)+
      (∑' k : ℕ,|walkTerm b a t q (L+k)|) := by
  let x := ∑' l,cutTerm b a t q R l
  let y := ∑' l,walkTerm b a t q l
  let z := ∑ l∈range L,walkTerm b a t q l
  have hx := cutoff_series_remainder_abs b a t q R L
  rw [cutoff_finite_sum_stable b a t q R L hR] at hx
  have hy := walk_series_remainder_abs b a t q L
  change |x-y|≤_
  calc
    _ = |(x-z)+(z-y)| := by congr 1; ring
    _ ≤ |x-z|+|z-y| := abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm z y]; exact add_le_add hx hy

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_full_difference
