import UniformLanczos.M12MetricRealExponentialTerm

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricFiniteLengthError

open M12BilateralJacobi UniformLanczos.M12MetricFiniteWindow
/-- Uniform summation of lengthwise estimates using one nonnegative
summable majorant. This is the finite-window comparison required by M3,
once the per-length estimate has been supplied. -/
theorem finite_length_error (b : Profiles) (M j N L : ℕ) (hM : 4 ≤ M) (t : ℝ)
    (d : ℕ → ℝ) (hd : ∀ l, 0 ≤ d l) (hs : Summable d)
    (he : ∀ l < L,
      ‖expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) -
        ∑ q ∈ range N, (walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℂ)/(M:ℂ)^q‖ ≤ d l/(M:ℝ)^N) :
    ‖(∑ l ∈ range L, expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l)) -
      ∑ q ∈ range N, ((∑ l ∈ range L, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
      ≤ (∑' l, d l)/(M:ℝ)^N := by
  simp only [Complex.ofReal_sum]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm (s:=range N) (t:=range L),← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ l ∈ range L, ‖expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) -
        ∑ q ∈ range N, (walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℂ)/(M:ℂ)^q‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ range L, d l/(M:ℝ)^N := Finset.sum_le_sum (fun l hl => he l (mem_range.mp hl))
    _ = (∑ l ∈ range L, d l)/(M:ℝ)^N := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (hs.sum_le_tsum _ (fun l _ => hd l)) (by positivity)

end UniformLanczos.M12MetricFiniteLengthError
#print axioms UniformLanczos.M12MetricFiniteLengthError.finite_length_error
