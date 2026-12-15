import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff08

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

theorem cutoff_compact_envelope (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0)) (T : ℝ) (hT : 0≤T) :
    ∃ D : ℝ, 0≤D ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R l : ℕ,
      |cutTerm b a t q R l|≤D^l/(l.factorial:ℝ) ∧
      |walkTerm b a t q l|≤D^l/(l.factorial:ℝ) := by
  obtain ⟨C,hC,hc⟩ := metric_compact_jet_constant b S hS hpos q hb
  let D := (2*T*(C*((q:ℝ)+1)))^2*(3:ℝ)^q
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro a ha t ht R l
  have hj : 0 ≤ metricJetConstant b a q := by
    linarith [metric_jet_constant_ge_one b a q]
  have hC0 : 0≤C := by linarith
  have ht' : |2*t|≤2*T := by
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    linarith
  have hA : |2*t| * (metricJetConstant b a q*((q:ℝ)+1))≤2*T*(C*((q:ℝ)+1)) :=
    mul_le_mul ht' (mul_le_mul_of_nonneg_right (hc a ha) (by positivity))
      (by positivity) (by positivity)
  have hD : envelope b a t q≤D := by
    unfold envelope
    dsimp only [D]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2) (by positivity)
  have hpow := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (show 0≤envelope b a t q by unfold envelope; positivity) hD l)
    (show 0≤(l.factorial:ℝ) by positivity)
  exact ⟨(cutoff_term_exponential_majorant b a t q R l).trans hpow,
    (metric_walk_exponential_majorant b a t q l).trans hpow⟩

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_compact_envelope
