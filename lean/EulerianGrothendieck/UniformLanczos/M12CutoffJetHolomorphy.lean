import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.M12CutoffFiniteAction
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205
import UniformLanczos.M12SpatialCutoff02

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ActualResolventAssembly20261205
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffFiniteAction
namespace UniformLanczos.M12CutoffJetHolomorphy

theorem cutoff_jet_holomorphic (b : Profiles) (a : ℝ) (U : Set ℂ)
    (hhol : ∀ i j, DifferentiableOn ℂ (fun z => frozenKernel (b 0 a) z i j) U)
    (Q R q : ℕ) (hq : q≤Q) (i j : ℤ) :
    DifferentiableOn ℂ (fun z => cutoffJet b a z Q R q i j) U := by
  induction q using Nat.strong_induction_on generalizing i j with
  | h q ih =>
    cases q with
    | zero => simpa only [cutoffJet,cutoffRec] using hhol i j
    | succ n =>
      simp only [cutoffJet,cutoffRec]
      apply DifferentiableOn.fun_sum
      intro k hk
      have hkQ : k.val+1≤Q := by have := k.isLt; omega
      have hp : n-k.val<n+1 := by omega
      have he : (fun z => localAction (frozenKernel (b 0 a) z)
          (fun m => (cutBond b a Q R m).coeff (k.val+1))
          (fun m => cutoffRec (frozenKernel (b 0 a) z)
            (fun l m => (cutBond b a Q R m).coeff l) (n-k.val) m j) i) =
        fun z => ∑ m∈Finset.Icc (-(R:ℤ)-1) (R:ℤ), frozenKernel (b 0 a) z i m *
          (((cutBond b a Q R m).coeff (k.val+1):ℂ)*cutoffJet b a z Q R (n-k.val) (m-1) j+
           ((cutBond b a Q R (m+1)).coeff (k.val+1):ℂ)*cutoffJet b a z Q R (n-k.val) (m+1) j) := by
        funext z
        exact cutoff_action_finite _ _ b a Q R _ (by omega) hkQ i
      rw [he]
      apply DifferentiableOn.fun_sum
      intro m hm
      have hleft : DifferentiableOn ℂ (fun _ : ℂ => ((cutBond b a Q R m).coeff (k.val+1):ℂ)) U :=
        differentiableOn_const _
      have hright : DifferentiableOn ℂ (fun _ : ℂ => ((cutBond b a Q R (m+1)).coeff (k.val+1):ℂ)) U :=
        differentiableOn_const _
      exact (hhol i m).mul
        ((hleft.mul (ih _ hp (by omega) (m-1) j)).add
         (hright.mul (ih _ hp (by omega) (m+1) j)))

end UniformLanczos.M12CutoffJetHolomorphy
#print axioms UniformLanczos.M12CutoffJetHolomorphy.cutoff_jet_holomorphic
