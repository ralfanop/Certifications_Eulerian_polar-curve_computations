import UniformLanczos.M12MetricFiniteErrorAssembly

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricContourRateTransport

/-- Reassemble the manuscript's leading Bessel term and the
positive-order contour correction from a genuine walk-rate estimate.
The contour/walk identity is explicitly retained as an open input. -/
theorem contour_rate_transport (b : Profiles) (γ : ℝ → ℝ → ℂ) (M j N : ℕ)
    (hM : 4 ≤ M) (hN : 0 < N) (t C : ℝ)
    (htransfer : ∀ q < N, contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q =
      ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ))
    (hr : ‖metric M hM j t -
      ∑ q ∈ range N, ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖ ≤ C/(M:ℝ)^N) :
    ‖metric M hM j t - (besselLeading (b 0 ((j:ℝ)/(M:ℝ))) t:ℂ) -
      ∑ q ∈ range N, (if q=0 then 0 else contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q)‖
      ≤ C/(M:ℝ)^N := by
  have hsum : (∑ q ∈ range N, ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q) =
      (besselLeading (b 0 ((j:ℝ)/(M:ℝ))) t:ℂ) +
      ∑ q ∈ range N, (if q=0 then 0 else contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q) := by
    have hzero : (0:ℕ) ∈ range N := mem_range.mpr hN
    rw [← Finset.sum_erase_add _ _ hzero]
    rw [pow_zero,div_one,metric_walk_bessel_series]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_erase_add _ _ hzero]
    simp only [if_true,if_pos rfl,add_zero]
    apply Finset.sum_congr rfl
    intro q hq
    rw [if_neg (Finset.mem_erase.mp hq).1,htransfer q (mem_range.mp (Finset.mem_erase.mp hq).2)]
  rw [hsum] at hr
  simpa only [sub_add_eq_sub_sub] using hr

end UniformLanczos.M12MetricContourRateTransport
#print axioms UniformLanczos.M12MetricContourRateTransport.contour_rate_transport
