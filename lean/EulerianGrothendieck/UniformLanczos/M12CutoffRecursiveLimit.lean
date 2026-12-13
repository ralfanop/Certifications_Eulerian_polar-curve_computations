import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.M12MovingWeightedActionLimit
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
open UniformLanczos.M12MovingWeightedActionLimit
namespace UniformLanczos.M12CutoffRecursiveLimit

theorem cutoff_jet_limit (b : Profiles) (a : ℝ) (z : ℂ)
    (A c : ℝ) (hA : 0≤A) (hc : 0<c)
    (hK : ∀ i m, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m))
    (Q q : ℕ) (hq : q≤Q) (i j : ℤ) :
    Tendsto (fun R : ℕ => cutoffJet b a z Q R q i j) atTop
      (𝓝 (resolventJet b a z q i j)) := by
  let U : Set ℂ := {z}
  have hKU : ∀ w∈U, ∀ i m, ‖frozenKernel (b 0 a) w i m‖≤A*Real.exp (-c*d i m) := by
    intro w hw i m
    have he : w=z := hw
    simpa only [he] using hK i m
  obtain ⟨D,hD,hg⟩ := cutoff_jet_growth b a U A c Q hA hc hKU j
  obtain ⟨E,hE,he⟩ := uniform_jet_growth b a U A c Q hA hc hKU j
  have hU : z∈U := by simp [U]
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    cases q with
    | zero =>
      simpa only [cutoffJet,cutoffRec,resolvent_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => frozenKernel (b 0 a) z i j) atTop (𝓝 (frozenKernel (b 0 a) z i j)))
    | succ n =>
      simp only [cutoffJet,cutoffRec,resolventJet]
      apply tendsto_finset_sum
      intro k hk
      have hk' : k.val+1≤Q := by have := k.isLt; omega
      have hp : n-k.val≤Q := by omega
      have hlt : n-k.val<n+1 := by omega
      have huL (m : ℤ) : Tendsto (fun R : ℕ => (cutBond b a Q R m).coeff (k.val+1)) atTop
          (𝓝 (bondJet b a (k.val+1) m)) := by
        obtain ⟨R0,hR0⟩ := exists_nat_gt |(m:ℝ)|
        have hEq : (fun R : ℕ => (cutBond b a Q R m).coeff (k.val+1)) =ᶠ[atTop]
            fun _ => bondJet b a (k.val+1) m := by
          filter_upwards [eventually_ge_atTop R0] with R hR
          have hr : (R0:ℝ)≤(R:ℝ) := by exact_mod_cast hR
          rw [cutoff_positive_coefficient b a Q R (k.val+1) m (by omega) hk',
            if_pos (hR0.le.trans hr)]
        exact tendsto_const_nhds.congr' hEq.symm
      exact moving_weighted_action_limit (frozenKernel (b 0 a) z)
        (fun R m => (cutBond b a Q R m).coeff (k.val+1)) (bondJet b a (k.val+1))
        (fun R m => cutoffJet b a z Q R (n-k.val) m j)
        (fun m => resolventJet b a z (n-k.val) m j)
        A c (bondMajorant b a (k.val+1)) (max D E) (n-k.val) (k.val+1)
        hA hc (bond_majorant_nonneg b a _) (hD.trans (le_max_left _ _)) hK
        (fun R m => cutoff_coefficient_bound b a Q R _ hk' m)
        (actual_bond_polynomial_bound b a _)
        (fun R m => (hg _ hp R z hU m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _)))
        (fun m => (he _ hp z hU m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _)))
        huL (fun m => ih _ hlt hp m) i

end UniformLanczos.M12CutoffRecursiveLimit
#print axioms UniformLanczos.M12CutoffRecursiveLimit.cutoff_jet_limit
