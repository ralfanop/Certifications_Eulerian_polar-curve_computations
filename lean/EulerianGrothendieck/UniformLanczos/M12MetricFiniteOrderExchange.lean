import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
namespace UniformLanczos.M12MetricFiniteOrderExchange

theorem metric_walk_finite_order_exchange (b : Profiles) (a t h : ℝ) (N : ℕ) :
    (∑' l : ℕ, ∑ q∈range N, h^q*walkTerm b a t q l) =
      ∑ q∈range N, h^q*(∑' l : ℕ,walkTerm b a t q l) := by
  have hs (q : ℕ) : Summable (fun l : ℕ => h^q*walkTerm b a t q l) :=
    (metric_walk_all_orders_summable b a t q).mul_left _
  have hsum (s : Finset ℕ) : Summable (fun l : ℕ => ∑ q∈s,h^q*walkTerm b a t q l) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      exact (hs q).add ih
  have he (s : Finset ℕ) :
      (∑' l : ℕ,∑ q∈s,h^q*walkTerm b a t q l) =
        ∑ q∈s,h^q*(∑' l : ℕ,walkTerm b a t q l) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      rw [(hs q).tsum_add (hsum s),tsum_mul_left,ih]
  exact he (range N)

end UniformLanczos.M12MetricFiniteOrderExchange
#print axioms UniformLanczos.M12MetricFiniteOrderExchange.metric_walk_finite_order_exchange
