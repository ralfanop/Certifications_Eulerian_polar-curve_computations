import UniformLanczos.M12MetricUniformWalkComparison
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricUniformWalkComparison UniformLanczos.M12MetricContourRateTransport
namespace UniformLanczos.M12MetricUniformTransportFinal

theorem uniform_contour_rate_from_transfer (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hp : ProfileConditions b f γ N) (hr : FiniteRate b N)
    (htransfer : ∀ a > 0, ∀ t : ℝ, ∀ q < N,
      contourCoefficient b γ a t q = ((∑' l, walkTerm b a t q l):ℝ))
    (S : Set ℝ) (hS : IsCompact S) (hpos : S ⊆ Ioi 0)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∃ M0 : ℕ, 4 ≤ M0 ∧
      ∀ M j : ℕ, ∀ hM : 4 ≤ M, M0 ≤ M →
      (j:ℝ)/(M:ℝ) ∈ S → ∀ t : ℝ, |t| ≤ T →
      ‖metric M hM j t -
        (besselLeading (b 0 ((j:ℝ)/(M:ℝ))) t:ℂ) -
        ∑ q ∈ range N, (if q=0 then 0 else
          contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q)‖ ≤ C/(M:ℝ)^N := by
  obtain ⟨Q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  obtain ⟨C,hC,M0,hM0,h⟩ := uniform_metric_walk_rate_compact b Q hp.1 hr S hS hpos T hT.le
  refine ⟨C,hC,M0,hM0,?_⟩
  intro M j hM hMM hj t ht
  exact contour_rate_transport b γ M j (Q+1) hM (by omega) t C
    (htransfer _ (hpos hj) t) (h M j hM t hMM hj ht)

end UniformLanczos.M12MetricUniformTransportFinal
#print axioms UniformLanczos.M12MetricUniformTransportFinal.uniform_contour_rate_from_transfer
