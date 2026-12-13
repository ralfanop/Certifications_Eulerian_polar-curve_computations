import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count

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
namespace UniformLanczos.M12CutoffMixedInsertionLimit

/-- Dominated convergence for one actual mixed insertion. The next
step is to replace the fixed inner jet by the recursively cutoff jet. -/
theorem cutoff_mixed_insertion_limit (b : Profiles) (a : ℝ) (z : ℂ)
    (A c : ℝ) (hA : 0≤A) (hc : 0<c)
    (hK : ∀ i m : ℤ, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m))
    (p k Q : ℕ) (hk : 0<k) (hkQ : k≤Q) (i j : ℤ) :
    Tendsto (fun R : ℕ => localAction (frozenKernel (b 0 a) z)
      (fun m => (cutBond b a Q R m).coeff k) (fun l => resolventJet b a z p l j) i)
      atTop (𝓝 (localAction (frozenKernel (b 0 a) z) (bondJet b a k)
        (fun l => resolventJet b a z p l j) i)) := by
  have hu (R : ℕ) (m : ℤ) : |(cutBond b a Q R m).coeff k| ≤ bondMajorant b a k*W m^k := by
    rw [cutoff_positive_coefficient b a Q R k m hk hkQ]
    by_cases hm : |(m:ℝ)|≤(R:ℝ)
    · rw [if_pos hm]
      exact actual_bond_polynomial_bound b a k m
    · rw [if_neg hm,abs_zero]
      exact mul_nonneg (bond_majorant_nonneg b a k) (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _)
  let U : Set ℂ := {z}
  have hKU : ∀ w∈U, ∀ i m : ℤ, ‖frozenKernel (b 0 a) w i m‖≤A*Real.exp (-c*d i m) := by
    intro w hw i m
    have he : w=z := hw
    simpa only [he] using hK i m
  obtain ⟨D,hD,hgrowth⟩ := uniform_jet_growth b a U A c p hA hc hKU j
  let B := bondMajorant b a k
  let L := 2*A*B*D*2^(p+k)*W i^(p+k)*UniformLanczos.ResolventPolynomialProducts20261129.C c (p+k)
  let bound : ℤ → ℝ := fun m => L*((1+d i m)^2)⁻¹
  have hs : Summable bound := (shifted_envelope_summable i).mul_left L
  let F : ℕ → ℤ → ℂ := fun R m => frozenKernel (b 0 a) z i m *
    (((cutBond b a Q R m).coeff k:ℂ)*resolventJet b a z p (m-1) j+
     ((cutBond b a Q R (m+1)).coeff k:ℂ)*resolventJet b a z p (m+1) j)
  let G : ℤ → ℂ := fun m => frozenKernel (b 0 a) z i m *
    ((bondJet b a k m:ℂ)*resolventJet b a z p (m-1) j+
     (bondJet b a k (m+1):ℂ)*resolventJet b a z p (m+1) j)
  have hbound (R : ℕ) (m : ℤ) : ‖F R m‖≤bound m := by
    exact weighted_action_term_bound (frozenKernel (b 0 a) z)
      (fun m => (cutBond b a Q R m).coeff k) (fun l => resolventJet b a z p l j)
      A c B D p k hA hc (bond_majorant_nonneg b a k) hD hK (hu R)
      (fun l => hgrowth p le_rfl z (by simp [U]) l) i m
  have hlim (m : ℤ) : Tendsto (fun R => F R m) atTop (𝓝 (G m)) := by
    obtain ⟨R0,hR0⟩ := exists_nat_gt (max |(m:ℝ)| |((m+1:ℤ):ℝ)|)
    have he : (fun R => F R m) =ᶠ[atTop] fun _ => G m := by
      filter_upwards [eventually_ge_atTop R0] with R hR
      have hr : (R0:ℝ)≤(R:ℝ) := by exact_mod_cast hR
      have hm : |(m:ℝ)|≤(R:ℝ) := (le_max_left _ _).trans (hR0.le.trans hr)
      have hm' : |((m+1:ℤ):ℝ)|≤(R:ℝ) := (le_max_right _ _).trans (hR0.le.trans hr)
      simp only [F,G,cutoff_positive_coefficient b a Q R k _ hk hkQ,if_pos hm,if_pos hm']
    exact tendsto_const_nhds.congr' he.symm
  have hb0 (m : ℤ) : 0≤bound m := (norm_nonneg _).trans (hbound 0 m)
  have hbi : Integrable bound (Measure.count : Measure ℤ) :=
    integrable_count_iff.mpr (by
      have he : (fun m => ‖bound m‖) = bound := by
        funext m
        rw [Real.norm_eq_abs,abs_of_nonneg (hb0 m)]
      rw [he]
      exact hs)
  have hFi (R : ℕ) : Integrable (F R) (Measure.count : Measure ℤ) :=
    integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound R) hs)
  have hGi : Integrable G (Measure.count : Measure ℤ) := by
    apply integrable_count_iff.mpr
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro m
    exact weighted_action_term_bound (frozenKernel (b 0 a) z)
      (bondJet b a k) (fun l => resolventJet b a z p l j)
      A c B D p k hA hc (bond_majorant_nonneg b a k) hD hK
      (actual_bond_polynomial_bound b a k)
      (fun l => hgrowth p le_rfl z (by simp [U]) l) i m
  have ht := tendsto_integral_of_dominated_convergence (μ:=Measure.count) bound
    (fun R => (hFi R).aestronglyMeasurable) hbi
    (fun R => Filter.Eventually.of_forall (hbound R)) (Filter.Eventually.of_forall hlim)
  have hFint (R : ℕ) : (∫ m, F R m ∂(Measure.count : Measure ℤ)) = ∑' m, F R m := by
    rw [integral_countable' (hFi R)]
    simp only [count_real_singleton,one_smul]
  have hGint : (∫ m, G m ∂(Measure.count : Measure ℤ)) = ∑' m, G m := by
    rw [integral_countable' hGi]
    simp only [count_real_singleton,one_smul]
  simp_rw [hFint,hGint] at ht
  exact ht

end UniformLanczos.M12CutoffMixedInsertionLimit
#print axioms UniformLanczos.M12CutoffMixedInsertionLimit.cutoff_mixed_insertion_limit
