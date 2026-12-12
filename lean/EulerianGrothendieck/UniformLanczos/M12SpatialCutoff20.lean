import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff15
import UniformLanczos.M12SpatialCutoff18
import UniformLanczos.M12SpatialCutoff19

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

theorem cutoff_compact_inverse_rate (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R n : ℕ,
      2*(n+P)≤R →
      |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)|≤
        C/((n:ℝ)+1)^P := by
  obtain ⟨D,hD,h⟩ := cutoff_compact_envelope b S hS hpos q hb T hT
  obtain ⟨E,hE,g⟩ := compact_walk_inverse_power_tail b S hS hpos q P hb T hT
  let A := ∑' k : ℕ,D^k/(k.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  refine ⟨1+D^P*A^2+E,by positivity,?_⟩
  intro a ha t ht R n hR
  have hc := cutoff_tail_inverse_power b a t D q R n P hD
    (fun l => (h a ha t ht R l).1)
  have hw := g a ha t ht n
  calc
    _ ≤ _ := cutoff_full_difference b a t q R (n+P) hR
    _ ≤ D^P*A^2/((n:ℝ)+1)^P+E/((n:ℝ)+1)^P := add_le_add hc hw
    _ ≤ _ := by rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_compact_inverse_rate
