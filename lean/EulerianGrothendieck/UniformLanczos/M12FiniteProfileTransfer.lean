import UniformLanczos.Theorem516Conditional20261207
import UniformLanczos.M12MetricContourPrefix
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516Conditional20261207 UniformLanczos.M12MetricContourPrefix
open UniformLanczos.Theorem59 UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12FiniteProfileTransfer

theorem finite_profile_rate_and_metric (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (hp : ProfileConditions b f γ N) (hr : FiniteRate b N) :
    (∀ k, AnalyticOnNhd ℝ (finiteProfile b N k) (Ioi 0)) ∧
    FiniteRate (finiteProfile b N) N ∧
    (∀ a t : ℝ, ∀ q<N, contourCoefficient (finiteProfile b N) γ a t q =
      contourCoefficient b γ a t q ∧
      (∑' l, walkTerm (finiteProfile b N) a t q l) = ∑' l, walkTerm b a t q l) := by
  refine ⟨finite_profile_analytic b N hp.1,?_,?_⟩
  · intro S hS hpos
    obtain ⟨C,hC,M0,hM0,h⟩ := hr S hS hpos
    refine ⟨C,hC,M0,hM0,?_⟩
    intro M j hM hj
    have he : (∑ q∈range N, finiteProfile b N q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q) =
        ∑ q∈range N, b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [finiteProfile,Finset.mem_range.mp hq]
    rw [he]
    exact h M j hM hj
  · intro a t q hq
    have h : ∀ k≤q, finiteProfile b N k=b k := by
      intro k hk
      simp [finiteProfile,hk.trans_lt hq]
    exact ⟨metric_contour_prefix _ _ γ a t q h,metric_walk_series_prefix _ _ a t q h⟩

end UniformLanczos.M12FiniteProfileTransfer
#print axioms UniformLanczos.M12FiniteProfileTransfer.finite_profile_rate_and_metric
