import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff12
import UniformLanczos.M12SpatialCutoff16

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

theorem cutoff_tail_bound (b : Profiles) (a t D : ℝ) (q R L : ℕ)
    (hD : 0≤D) (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    (∑' k : ℕ,|cutTerm b a t q R (L+k)|)≤
      (D^L/(L.factorial:ℝ))*(∑' k : ℕ,D^k/(k.factorial:ℝ)) := by
  have hs := cutoff_shifted_abs_summable b a t q R L
  have hm := (Real.summable_pow_div_factorial D).mul_left (D^L/(L.factorial:ℝ))
  calc
    _ ≤ ∑' k : ℕ,(D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) :=
      hs.tsum_le_tsum (cutoff_shifted_envelope b a t D q R L hD he) hm
    _ = _ := tsum_mul_left

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_tail_bound
