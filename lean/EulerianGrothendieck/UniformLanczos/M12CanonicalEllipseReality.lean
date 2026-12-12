import UniformLanczos.M12CanonicalReflection
import UniformLanczos.Theorem516CommonContour20261206
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12CanonicalReflection UniformLanczos.Theorem516CommonContour20261206
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12CanonicalEllipseReality

theorem canonical_ellipse_all_reality (b : Profiles) (f : ℕ → ℂ → ℂ)
    (N q : ℕ) (hq : q<N) (a r e : ℝ) (U : Set ℂ)
    (ho : IsOpen U) (hc : Convex ℝ U) (h0 : (0:ℂ)∈U)
    (hs : ∀ z∈U, (starRingEnd ℂ) z∈U)
    (hf : ∀ k<N, AnalyticOnNhd ℂ (f k) U)
    (hr : ∀ k<N, ∀ x∈Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hmem : ∀ t : ℝ, ellipse r e t∈U) :
    (contourG f (fun _ => ellipse r e) b a q).im=0 ∧
    (contourG f (fun _ => ellipse r e) (withoutTop b q) a q).im=0 := by
  have hreflection : ∀ k≤q, ∀ t : ℝ,
      conj (f k (ellipse r e t)) = f k (conj (ellipse r e t)) := by
    intro k hk t
    exact canonical_reflection_on_convex_domain k (f k) U ho hc h0 hs
      (hf k (hk.trans_lt hq)) (hr k (hk.trans_lt hq)) _ (hmem t)
  exact ⟨ellipse_contour_real f b a r e q hreflection,
    ellipse_contour_real f (withoutTop b q) a r e q hreflection⟩

end UniformLanczos.M12CanonicalEllipseReality
#print axioms UniformLanczos.M12CanonicalEllipseReality.canonical_ellipse_all_reality
