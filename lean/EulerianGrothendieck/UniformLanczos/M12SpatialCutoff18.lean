import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff17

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

theorem cutoff_tail_inverse_power (b : Profiles) (a t D : ℝ)
    (q R n P : ℕ) (hD : 0≤D)
    (he : ∀ l, |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ)) :
    (∑' k : ℕ,|cutTerm b a t q R (n+P+k)|)≤
      D^P*(∑' k : ℕ,D^k/(k.factorial:ℝ))^2/((n:ℝ)+1)^P := by
  let A := ∑' k : ℕ,D^k/(k.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ (D^(n+P)/((n+P).factorial:ℝ))*A := cutoff_tail_bound b a t D q R (n+P) hD he
    _ ≤ (D^P*A/((n:ℝ)+1)^P)*A :=
      mul_le_mul_of_nonneg_right (factorial_inverse_power D hD n P) hA
    _ = _ := by ring

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_tail_inverse_power
