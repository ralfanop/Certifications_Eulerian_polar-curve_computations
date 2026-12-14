import UniformLanczos.M12ActualTailNorm
import UniformLanczos.M12MetricEvenFiniteSum

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open M12BilateralJacobi
open UniformLanczos.KreinMetric521Contract UniformLanczos.M12MetricFiniteWindow UniformLanczos.M12MetricEvenFiniteSum UniformLanczos.M12ActualTailNorm
namespace UniformLanczos.M12MetricTruncationRate

/-- Uniform O(M^-P) error for the actual metric after truncating
at n+P even lengths, simultaneously in every lattice site. -/
theorem actual_metric_truncation_rate (T : ℝ) (hT : 0≤T)
    (P : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : ℕ) (hM : 4≤M) (j n : ℕ) (t : ℝ),
      |t|≤T → δ*(M:ℝ)≤(n:ℝ)+1 →
      ‖metric M hM j t -
        ∑ l∈range (n+P), expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l)‖ ≤ C/(M:ℝ)^P := by
  obtain ⟨C,hC,h⟩ := actual_complex_tail_uniform_rate (2*T) (by positivity) P δ hδ
  refine ⟨C,hC,?_⟩
  intro M hM j n t ht hcut
  have hc : ‖((2*t:ℝ):ℂ)‖≤2*T := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  have hcut' : δ*(M:ℝ)≤((2*n+P:ℕ):ℝ)+1 := by
    push_cast
    linarith [show (0:ℝ)≤(n:ℝ) by positivity,show (0:ℝ)≤(P:ℝ) by positivity]
  rw [actual_metric_even_truncation]
  rw [show 2*(n+P)=2*n+P+P by omega]
  exact h (bonds M hM) ((2*t:ℝ):ℂ) hc (j:ℤ) (2*n+P) M (by omega) hcut'

end UniformLanczos.M12MetricTruncationRate
#print axioms UniformLanczos.M12MetricTruncationRate.actual_metric_truncation_rate
