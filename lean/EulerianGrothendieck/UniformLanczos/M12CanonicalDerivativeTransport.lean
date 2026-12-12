import UniformLanczos.M12FollowupR4
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12FollowupR4
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12CanonicalDerivativeTransport

theorem canonical_derivatives_on_common_domain (q : ℕ) (F G : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (h0U : (0:ℂ)∈U) (h0V : (0:ℂ)∈V)
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G V)
    (hFr : ∀ x∈Ioo (-(1/2):ℝ) (1/2), F (x:ℂ)=(canonicalF q x:ℂ))
    (hGr : ∀ x∈Ioo (-(1/2):ℝ) (1/2), G (x:ℂ)=(canonicalF q x:ℂ)) :
    ∀ n : ℕ, EqOn (iteratedDeriv n F) (iteratedDeriv n G) (U∩V) := by
  have he := common_convex_extension_agreement q F G U V hU hV hUc hVc h0U h0V hF hG hFr hGr
  intro n z hz
  exact he.iteratedDeriv_of_isOpen (hU.inter hV) n hz

end UniformLanczos.M12CanonicalDerivativeTransport
#print axioms UniformLanczos.M12CanonicalDerivativeTransport.canonical_derivatives_on_common_domain
