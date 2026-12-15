import UniformLanczos.M12NormalizedSimplePole
import UniformLanczos.Theorem516CommonContour20261206
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12AdmissibleSpectralWinding

open UniformLanczos.Theorem516CommonContour20261206
/-- Every Fourier symbol is in the spectral interval quantified
over by the exact admissibility contract. -/
theorem admissible_spectral_winding (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a θ : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    ContDiff ℝ 1 (γ a) ∧ γ a 0 = γ a 1 ∧
    (∀ v ∈ Icc (0:ℝ) 1, γ a v ≠ symbol (b 0 a) θ) ∧
    IntervalIntegrable (fun v => (γ a v-symbol (b 0 a) θ)⁻¹*deriv (γ a) v) volume 0 1 ∧
    contourNorm*(∫ v in (0:ℝ)..1, (γ a v-symbol (b 0 a) θ)⁻¹*deriv (γ a) v)=1 := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have hx : 2*b 0 a*Real.cos θ ∈ Icc (-2*b 0 a) (2*b 0 a) := by
    simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
  refine ⟨hs,hclose,?_,?_,?_⟩
  · intro v hv
    exact (havoid v hv).2 _ hx
  · exact (hw _ hx).1
  · exact (hw _ hx).2

end UniformLanczos.M12AdmissibleSpectralWinding
#print axioms UniformLanczos.M12AdmissibleSpectralWinding.admissible_spectral_winding
