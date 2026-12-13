import UniformLanczos.M12CutoffProportionalTransfer

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.M12CutoffProportionalTransfer
namespace UniformLanczos.M12CutoffUniformCauchy

theorem cutoff_uniform_cauchy_at_proportional_scale (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q, AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T δ : ℝ) (hT : 0≤T) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R R' n M : ℕ,
      0<M → 2*(n+P)≤R → 2*(n+P)≤R' → δ*(M:ℝ)≤(n:ℝ)+1 →
      |(∑' l,cutTerm b a t q R l)-(∑' l,cutTerm b a t q R' l)|≤C/(M:ℝ)^P := by
  obtain ⟨D,hD,h⟩ := cutoff_proportional_transfer b S hS hpos q P hb T δ hT hδ
  refine ⟨D+D,by positivity,?_⟩
  intro a ha t ht R R' n M hM hR hR' hn
  let x := ∑' l,cutTerm b a t q R l
  let y := ∑' l,cutTerm b a t q R' l
  let z := ∑' l,walkTerm b a t q l
  have hx := h a ha t ht R n M hM hR hn
  have hy := h a ha t ht R' n M hM hR' hn
  change |x-y|≤_
  calc
    _ = |(x-z)+(z-y)| := by congr 1; ring
    _ ≤ |x-z|+|z-y| := abs_add_le _ _
    _ ≤ D/(M:ℝ)^P+D/(M:ℝ)^P := by
      rw [abs_sub_comm z y]
      exact add_le_add hx hy
    _ = _ := by rw [add_div]

end UniformLanczos.M12CutoffUniformCauchy
#print axioms UniformLanczos.M12CutoffUniformCauchy.cutoff_uniform_cauchy_at_proportional_scale
