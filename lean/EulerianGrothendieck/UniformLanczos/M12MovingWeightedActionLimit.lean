import UniformLanczos.M12CutoffMixedInsertionLimit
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

namespace UniformLanczos.M12MovingWeightedActionLimit

theorem moving_weighted_action_limit (K : Kernel)
    (u : ℕ → ℤ → ℝ) (v : ℤ → ℝ) (x : ℕ → ℤ → ℂ) (y : ℤ → ℂ)
    (A c B D : ℝ) (p k : ℕ) (hA : 0≤A) (hc : 0<c)
    (hB : 0≤B) (hD : 0≤D)
    (hK : ∀ i m, ‖K i m‖≤A*Real.exp (-c*d i m))
    (hu : ∀ R m, |u R m|≤B*W m^k) (hv : ∀ m, |v m|≤B*W m^k)
    (hx : ∀ R m, ‖x R m‖≤D*W m^p) (hy : ∀ m, ‖y m‖≤D*W m^p)
    (huL : ∀ m, Tendsto (fun R => u R m) atTop (𝓝 (v m)))
    (hxL : ∀ m, Tendsto (fun R => x R m) atTop (𝓝 (y m))) (i : ℤ) :
    Tendsto (fun R => localAction K (u R) (x R) i) atTop (𝓝 (localAction K v y i)) := by
  let L := 2*A*B*D*2^(p+k)*W i^(p+k)*UniformLanczos.ResolventPolynomialProducts20261129.C c (p+k)
  let bound : ℤ → ℝ := fun m => L*((1+d i m)^2)⁻¹
  have hs : Summable bound := (shifted_envelope_summable i).mul_left L
  let F : ℕ → ℤ → ℂ := fun R m => K i m *
    ((u R m:ℂ)*x R (m-1)+(u R (m+1):ℂ)*x R (m+1))
  let G : ℤ → ℂ := fun m => K i m *
    ((v m:ℂ)*y (m-1)+(v (m+1):ℂ)*y (m+1))
  have hbound (R : ℕ) (m : ℤ) : ‖F R m‖≤bound m :=
    weighted_action_term_bound K (u R) (x R) A c B D p k hA hc hB hD hK (hu R) (hx R) i m
  have hlim (m : ℤ) : Tendsto (fun R => F R m) atTop (𝓝 (G m)) := by
    have huC (l : ℤ) : Tendsto (fun R => (u R l:ℂ)) atTop (𝓝 (v l:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (huL l)
    exact tendsto_const_nhds.mul (((huC m).mul (hxL (m-1))).add
      ((huC (m+1)).mul (hxL (m+1))))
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
    exact weighted_action_term_bound K v y A c B D p k hA hc hB hD hK hv hy i m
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

end UniformLanczos.M12MovingWeightedActionLimit
#print axioms UniformLanczos.M12MovingWeightedActionLimit.moving_weighted_action_limit
