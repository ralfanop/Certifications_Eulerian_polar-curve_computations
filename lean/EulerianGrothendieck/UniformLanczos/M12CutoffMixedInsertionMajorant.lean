import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205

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
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ActualResolventAssembly20261205
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.M12CutoffMixedInsertionMajorant

theorem cutoff_mixed_insertion_majorant (b : Profiles) (a : ℝ)
    (U : Set ℂ) (A c : ℝ) (hA : 0≤A) (hc : 0<c)
    (hK : ∀ z∈U, ∀ i m : ℤ, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m))
    (p k Q : ℕ) (hk : 0<k) (hkQ : k≤Q) (i j : ℤ) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ R z, z∈U → ∀ m,
      ‖frozenKernel (b 0 a) z i m *
        (((cutBond b a Q R m).coeff k:ℂ)*resolventJet b a z p (m-1) j+
         ((cutBond b a Q R (m+1)).coeff k:ℂ)*resolventJet b a z p (m+1) j)‖≤M m := by
  have hu (R : ℕ) (m : ℤ) : |(cutBond b a Q R m).coeff k| ≤ bondMajorant b a k*W m^k := by
    rw [cutoff_positive_coefficient b a Q R k m hk hkQ]
    by_cases hm : |(m:ℝ)|≤(R:ℝ)
    · rw [if_pos hm]
      exact actual_bond_polynomial_bound b a k m
    · rw [if_neg hm,abs_zero]
      exact mul_nonneg (bond_majorant_nonneg b a k) (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _)
  obtain ⟨D,hD,hgrowth⟩ := uniform_jet_growth b a U A c p hA hc hK j
  let B := bondMajorant b a k
  let L := 2*A*B*D*2^(p+k)*W i^(p+k)*UniformLanczos.ResolventPolynomialProducts20261129.C c (p+k)
  refine ⟨fun m => L*((1+d i m)^2)⁻¹, (shifted_envelope_summable i).mul_left L,?_⟩
  intro R z hz m
  exact weighted_action_term_bound (frozenKernel (b 0 a) z)
    (fun m => (cutBond b a Q R m).coeff k) (fun l => resolventJet b a z p l j)
    A c B D p k hA hc (bond_majorant_nonneg b a k) hD
    (hK z hz) (hu R) (fun l => hgrowth p le_rfl z hz l) i m

end UniformLanczos.M12CutoffMixedInsertionMajorant
#print axioms UniformLanczos.M12CutoffMixedInsertionMajorant.cutoff_mixed_insertion_majorant
