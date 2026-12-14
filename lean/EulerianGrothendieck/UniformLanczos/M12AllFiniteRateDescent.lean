import UniformLanczos.M12FiniteRateDescent
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12FiniteRateDescent
namespace UniformLanczos.M12AllFiniteRateDescent

theorem finite_rate_all_lower_orders (b : Profiles) (N : ℕ)
    (hr : FiniteRate b N)
    (hb : ∀ k<N, AnalyticOnNhd ℝ (b k) (Ioi 0)) :
    ∀ K≤N, FiniteRate b K := by
  induction N with
  | zero =>
    intro K hK
    have he : K=0 := by omega
    subst K
    exact hr
  | succ N ih =>
    intro K hK
    by_cases he : K=N+1
    · simpa only [he] using hr
    · have hKN : K≤N := by omega
      exact ih (finite_rate_drop_one b N hr (hb N (by omega)).continuousOn)
        (fun k hk => hb k (by omega)) K hKN

end UniformLanczos.M12AllFiniteRateDescent
#print axioms UniformLanczos.M12AllFiniteRateDescent.finite_rate_all_lower_orders
