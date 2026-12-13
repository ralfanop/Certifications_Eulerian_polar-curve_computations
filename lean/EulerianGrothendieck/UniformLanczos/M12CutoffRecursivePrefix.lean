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
open UniformLanczos.M12CutoffRecursiveGrowth
namespace UniformLanczos.M12CutoffRecursivePrefix


theorem cutoff_rec_prefix (K : Kernel) (u v : ℕ → ℤ → ℝ) (q : ℕ)
    (h : ∀ k≤q, u k=v k) :
    cutoffRec K u q = cutoffRec K v q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => simp only [cutoffRec]
    | succ n =>
      funext i j
      rw [cutoffRec,cutoffRec]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k.val+1≤n+1 := by have := k.isLt; omega
      rw [h _ hk',ih (n-k.val) (by omega) (fun l hl => h l (by omega))]

theorem cutoff_jet_order_prefix (b : Profiles) (a : ℝ) (z : ℂ)
    (Q P R q : ℕ) (hQ : q≤Q) (hP : q≤P) :
    cutoffJet b a z Q R q = cutoffJet b a z P R q := by
  unfold cutoffJet
  apply cutoff_rec_prefix
  intro k hk
  funext m
  by_cases hz : k=0
  · subst k
    rw [cutoff_frozen_coefficient,cutoff_frozen_coefficient]
  · rw [cutoff_positive_coefficient b a Q R k m (Nat.pos_of_ne_zero hz) (hk.trans hQ),
      cutoff_positive_coefficient b a P R k m (Nat.pos_of_ne_zero hz) (hk.trans hP)]

end UniformLanczos.M12CutoffRecursivePrefix
#print axioms UniformLanczos.M12CutoffRecursivePrefix.cutoff_rec_prefix
#print axioms UniformLanczos.M12CutoffRecursivePrefix.cutoff_jet_order_prefix
