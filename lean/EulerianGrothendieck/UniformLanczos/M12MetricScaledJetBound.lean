import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricScaledJetBound

/-- A bounded proportional displacement keeps each entire finite
bond Taylor polynomial bounded independently of the lattice size. -/
theorem scaled_jet_bound (b : Profiles) (a h L : ℝ) (Q : ℕ) (m : ℤ)
    (hh : 0 ≤ h) (hL : 1 ≤ L) (hm : |(m:ℝ)| ≤ L) (hs : h*L ≤ 1) :
    |∑ q ∈ range (Q+1), h^q*bondJet b a q m|
      ≤ ((Q:ℝ)+1)*metricJetConstant b a Q := by
  have hC := metric_jet_constant_ge_one b a Q
  calc
    _ ≤ ∑ q ∈ range (Q+1), |h^q*bondJet b a q m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ range (Q+1), metricJetConstant b a Q := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul,abs_pow,abs_of_nonneg hh]
      have hjet := metric_jet_constant_bound b a L hL Q q (by have := mem_range.mp hq; omega) m hm
      calc
        _ ≤ h^q*(metricJetConstant b a Q*L^q) :=
          mul_le_mul_of_nonneg_left hjet (pow_nonneg hh _)
        _ = metricJetConstant b a Q*(h*L)^q := by rw [mul_pow]; ring
        _ ≤ _ := by
          have hp : (h*L)^q ≤ 1 := by
            simpa using pow_le_pow_left₀ (show 0 ≤ h*L by positivity) hs q
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0 ≤ metricJetConstant b a Q by linarith)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul] <;> push_cast <;> ring

end UniformLanczos.M12MetricScaledJetBound
#print axioms UniformLanczos.M12MetricScaledJetBound.scaled_jet_bound
