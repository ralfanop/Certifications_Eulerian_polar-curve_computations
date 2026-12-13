import UniformLanczos.M12CutoffRecursivePrefix
import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.ActualLocalRecursionUniqueness20261205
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
open UniformLanczos.M12CutoffRecursivePrefix
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.ActualLocalRecursionUniqueness20261205
namespace UniformLanczos.M12CutoffLocalProfileTransport


theorem cutoff_local_profile_transport (b c : Profiles) (a : ℝ) (ha : 0<a)
    (z : ℂ) (Q R q : ℕ) (hq : q≤Q)
    (h : ∀ k≤q, EqOn (b k) (c k) (Ioi 0)) :
    cutoffJet b a z Q R q = cutoffJet c a z Q R q := by
  unfold cutoffJet
  have h0 : b 0 a=c 0 a := h 0 (Nat.zero_le q) ha
  rw [h0]
  apply cutoff_rec_prefix
  intro k hk
  funext m
  by_cases hz : k=0
  · subst k
    rw [cutoff_frozen_coefficient,cutoff_frozen_coefficient,h0]
  · rw [cutoff_positive_coefficient b a Q R k m (Nat.pos_of_ne_zero hz) (hk.trans hq),
      cutoff_positive_coefficient c a Q R k m (Nat.pos_of_ne_zero hz) (hk.trans hq),
      bond_prefix_positive b c a ha k m (fun l hl => h l (hl.trans hk))]

end UniformLanczos.M12CutoffLocalProfileTransport
#print axioms UniformLanczos.M12CutoffLocalProfileTransport.cutoff_local_profile_transport
