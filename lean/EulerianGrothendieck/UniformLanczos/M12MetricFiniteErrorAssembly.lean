import UniformLanczos.M12MetricFiniteOrderTail
import UniformLanczos.M12MetricTruncationRate

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open M12BilateralJacobi
open UniformLanczos.M12MetricFiniteWindow UniformLanczos.M12MetricFiniteOrderTail UniformLanczos.M12MetricTruncationRate
namespace UniformLanczos.M12MetricFiniteErrorAssembly

/-- Convert the sum of real coefficient tails into the exact
complex norm used in the metric contract. -/
theorem metric_coefficient_tail_norm (b : Profiles) (a t : ℝ) (M N L : ℕ) :
    ‖(∑ q∈range N, ((∑' l, walkTerm b a t q l:ℝ):ℂ)/(M:ℂ)^q) -
      ∑ q∈range N, ((∑ l∈range L, walkTerm b a t q l:ℝ):ℂ)/(M:ℂ)^q‖ ≤
      ∑ q∈range N, |(∑' l, walkTerm b a t q l) -
        ∑ l∈range L, walkTerm b a t q l|/(M:ℝ)^q := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← sub_div,← Complex.ofReal_sub,norm_div,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs]

/-- M3 assembly with a single explicit finite-window comparison
obligation. The two infinite tails are discharged by existing rates;
the finite comparison is not silently assumed proved. -/
theorem metric_error_from_finite_comparison (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (N P : ℕ)
    (hb : ∀ k<N,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) (δ : ℝ) (hδ : 0<δ)
    (F : ℝ) (hF : 0≤F) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : ℕ) (hM : 4≤M) (j n : ℕ) (t : ℝ),
      (j:ℝ)/(M:ℝ)∈S → |t|≤T → δ*(M:ℝ)≤(n:ℝ)+1 →
      ‖(∑ l∈range (n+P), expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l)) -
        ∑ q∈range N,
          ((∑ l∈range (n+P), walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
        ≤ F/(M:ℝ)^P →
      ‖metric M hM j t -
        ∑ q∈range N, ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q‖
        ≤ C/(M:ℝ)^P := by
  obtain ⟨A,hA,h⟩ := actual_metric_truncation_rate T hT P δ hδ
  obtain ⟨B,hB,g⟩ := finite_order_walk_tail_rate b S hS hpos N P hb T hT δ hδ
  refine ⟨A+F+B,by positivity,?_⟩
  intro M hM j n t ha ht hcut hfinite
  let x := metric M hM j t
  let y := ∑ l∈range (n+P), expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l)
  let z := ∑ q∈range N, ((∑ l∈range (n+P), walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q
  let w := ∑ q∈range N, ((∑' l, walkTerm b ((j:ℝ)/(M:ℝ)) t q l:ℝ):ℂ)/(M:ℂ)^q
  have hxy : ‖x-y‖≤A/(M:ℝ)^P := h M hM j n t ht hcut
  have hyz : ‖y-z‖≤F/(M:ℝ)^P := hfinite
  have hwz : ‖w-z‖≤B/(M:ℝ)^P :=
    (metric_coefficient_tail_norm b ((j:ℝ)/(M:ℝ)) t M N (n+P)).trans
      (g _ ha t ht n M (by omega) hcut)
  change ‖x-w‖≤_
  calc
    _ = ‖(x-y)+(y-z)+(z-w)‖ := by congr 1; abel
    _ ≤ ‖x-y‖+‖y-z‖+‖z-w‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ A/(M:ℝ)^P+F/(M:ℝ)^P+B/(M:ℝ)^P := by
      rw [norm_sub_rev z w]
      exact add_le_add (add_le_add hxy hyz) hwz
    _ = _ := by ring

end UniformLanczos.M12MetricFiniteErrorAssembly
#print axioms UniformLanczos.M12MetricFiniteErrorAssembly.metric_coefficient_tail_norm
#print axioms UniformLanczos.M12MetricFiniteErrorAssembly.metric_error_from_finite_comparison
