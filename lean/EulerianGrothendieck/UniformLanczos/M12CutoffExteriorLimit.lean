import UniformLanczos.M12CutoffRecursiveLimit
import UniformLanczos.M12CutoffRecursiveGrowth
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
open UniformLanczos.M12CutoffRecursiveLimit
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
namespace UniformLanczos.M12CutoffExteriorLimit


theorem cutoff_exterior_limit (b : Profiles) (a : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ) (hz : z∈frozenDomain (b 0 a))
    (Q q : ℕ) (hq : q≤Q) (i j : ℤ) :
    Tendsto (fun R : ℕ => cutoffJet b a z Q R q i j) atTop
      (𝓝 (resolventJet b a z q i j)) := by
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ := frozen_local_decay (b 0 a) h0 h1 z hz
  exact cutoff_jet_limit b a z A c hA hc (hK z hzU) Q q hq i j

end UniformLanczos.M12CutoffExteriorLimit
#print axioms UniformLanczos.M12CutoffExteriorLimit.cutoff_exterior_limit
