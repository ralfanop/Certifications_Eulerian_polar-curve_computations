import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualLocalizedRemainder20261205
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205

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

namespace UniformLanczos.M12CutoffFiniteAction

theorem cutoff_action_finite (K : Kernel) (x : ℤ → ℂ) (b : Profiles)
    (a : ℝ) (Q R k : ℕ) (hk : 0<k) (hkQ : k≤Q) (i : ℤ) :
    localAction K (fun m => (cutBond b a Q R m).coeff k) x i =
      ∑ m∈Finset.Icc (-(R:ℤ)-1) (R:ℤ), K i m*
        (((cutBond b a Q R m).coeff k:ℂ)*x (m-1)+
         ((cutBond b a Q R (m+1)).coeff k:ℂ)*x (m+1)) := by
  unfold localAction
  apply tsum_eq_sum
  intro m hm
  have hn : ¬ (-(R:ℤ)-1 ≤ m ∧ m ≤ (R:ℤ)) := by simpa only [Finset.mem_Icc] using hm
  have h0 : ¬ |(m:ℝ)| ≤ (R:ℝ) := by
    intro h
    obtain ⟨hl,hr⟩ := abs_le.mp h
    have hl' : -(R:ℤ) ≤ m := by exact_mod_cast hl
    have hr' : m ≤ (R:ℤ) := by exact_mod_cast hr
    exact hn ⟨by omega,hr'⟩
  have h1 : ¬ |((m+1:ℤ):ℝ)| ≤ (R:ℝ) := by
    intro h
    obtain ⟨hl,hr⟩ := abs_le.mp h
    have hl' : -(R:ℤ) ≤ m+1 := by exact_mod_cast hl
    have hr' : m+1 ≤ (R:ℤ) := by exact_mod_cast hr
    exact hn ⟨by omega,by omega⟩
  dsimp only
  rw [cutoff_positive_coefficient b a Q R k m hk hkQ,if_neg h0,
    cutoff_positive_coefficient b a Q R k (m+1) hk hkQ,if_neg h1]
  simp

end UniformLanczos.M12CutoffFiniteAction
#print axioms UniformLanczos.M12CutoffFiniteAction.cutoff_action_finite
