import UniformLanczos.M12FollowupR4
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

set_option maxHeartbeats 6000000
noncomputable section
open Set
open UniformLanczos.M12FollowupR4
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12CanonicalReflection

theorem canonical_reflection_on_convex_domain (q : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (ho : IsOpen U) (hc : Convex ℝ U) (h0 : (0:ℂ)∈U)
    (hs : ∀ z∈U, (starRingEnd ℂ) z∈U)
    (hf : AnalyticOnNhd ℂ f U)
    (hr : ∀ x∈Ioo (-(1/2):ℝ) (1/2),f (x:ℂ)=(canonicalF q x:ℂ)) :
    ∀ z∈U, (starRingEnd ℂ) (f z)=f ((starRingEnd ℂ) z) := by
  let g : ℂ → ℂ := fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))
  have hd : DifferentiableOn ℂ g U := by
    intro z hz
    have h := (hf _ (hs z hz)).differentiableAt
    have h' : DifferentiableAt ℂ g z := by
      first
      | simpa [g,Function.comp_def] using h.star_conj
      | simpa [g,Function.comp_def] using h.conj_conj
      | simpa [g,Function.comp_def] using (differentiableAt_conj_conj_iff.mpr h)
    exact h'.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := hd.analyticOnNhd ho
  have hgr : ∀ x∈Ioo (-(1/2):ℝ) (1/2),g (x:ℂ)=(canonicalF q x:ℂ) := by
    intro x hx
    simp [g,hr x hx]
  have he := common_convex_extension_agreement q f g U U ho ho hc hc h0 h0 hf hg hr hgr
  intro z hz
  have h := he ⟨hs z hz,hs z hz⟩
  simpa [g] using h.symm

end UniformLanczos.M12CanonicalReflection
#print axioms UniformLanczos.M12CanonicalReflection.canonical_reflection_on_convex_domain
