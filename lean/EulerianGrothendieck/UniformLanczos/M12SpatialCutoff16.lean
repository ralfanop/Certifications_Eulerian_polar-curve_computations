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

theorem cutoff_shifted_envelope (b : Profiles) (a t D : ℝ) (q R L : ℕ)
    (hD : 0≤D) (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    ∀ k : ℕ, |cutTerm b a t q R (L+k)|≤
      (D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) :=
  fun k => (he (L+k)).trans (shifted_factorial_majorant D hD L k)

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_shifted_envelope
