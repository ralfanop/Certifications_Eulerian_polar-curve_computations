import UniformLanczos.M12SpatialCutoff20
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.KreinMetric521Contract
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualLocalizedRemainder20261205
import UniformLanczos.Theorem516Contract20261205

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12SpatialCutoff20
namespace UniformLanczos.M12CutoffWalkSeriesLimit


theorem cutoff_walk_series_limit (b : Profiles) (a t : ℝ) (ha : 0<a)
    (q : ℕ) (hb : ∀ k≤q, AnalyticOnNhd ℝ (b k) (Ioi 0)) :
    Tendsto (fun R : ℕ => ∑' l,cutTerm b a t q R l) atTop
      (𝓝 (∑' l,walkTerm b a t q l)) := by
  let S : Set ℝ := {a}
  have hpos : S⊆Ioi 0 := by
    intro x hx
    have he : x=a := hx
    simpa only [he] using ha
  obtain ⟨C,hC,h⟩ := cutoff_compact_inverse_rate b S isCompact_singleton hpos q 1 hb |t| (abs_nonneg t)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  refine ⟨2*(n+1),?_⟩
  intro R hR
  have hrate := h a (by simp [S]) t le_rfl R n hR
  have hnp : 0<(n:ℝ)+1 := by positivity
  have hlt : C/((n:ℝ)+1)<ε := by
    apply (div_lt_iff₀ hnp).mpr
    have h := (div_lt_iff₀ hε).mp hn
    linarith
  rw [Real.dist_eq]
  exact (by simpa only [pow_one] using hrate : |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)|≤C/((n:ℝ)+1)).trans_lt hlt

end UniformLanczos.M12CutoffWalkSeriesLimit
#print axioms UniformLanczos.M12CutoffWalkSeriesLimit.cutoff_walk_series_limit
