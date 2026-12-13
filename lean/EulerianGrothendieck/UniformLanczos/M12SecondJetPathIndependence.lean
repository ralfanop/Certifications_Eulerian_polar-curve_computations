import UniformLanczos.Theorem516ExplicitWalksContract
import UniformLanczos.M12CanonicalDerivativeTransport
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract
open UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.M12CanonicalDerivativeTransport
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12SecondJetPathIndependence

theorem second_jet_path_independent (b B : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (a : ℝ) (ha : 0<a)
    (hp : ProfileConditions b f γ 3) (hp' : ProfileConditions b g η 3)
    (hbase : B 0 a=b 0 a) (k : ℕ) (hk : k<3) :
    contourApply (f k) (γ a) (fun z => resolventJet B a z 2 0 (-1)) =
      contourApply (g k) (η a) (fun z => resolventJet B a z 2 0 (-1)) := by
  have hb := (walks_actual_band b f γ hp a ha).1.le
  have hγ := hp.2.2.2.1 a ha
  have hη := hp'.2.2.2.1 a ha
  have hreal := hp.2.2.1
  have hreal' := hp'.2.2.1
  obtain ⟨U,hU,hUc,hUb,hF,_,_,_,_,_⟩ := hγ
  obtain ⟨V,hV,hVc,hVb,hG,_,_,_,_,_⟩ := hη
  have hzero : (0:ℝ) ∈ Set.Icc (-2*b 0 a) (2*b 0 a) := ⟨by linarith,by linarith⟩
  have h0U : (0:ℂ)∈U := by simpa using hUb 0 hzero
  have h0V : (0:ℂ)∈V := by simpa using hVb 0 hzero
  have hder (n : ℕ) (θ : ℝ) :
      iteratedDeriv n (f k) (symbol (b 0 a) θ) =
      iteratedDeriv n (g k) (symbol (b 0 a) θ) := by
    have hy : 2*b 0 a*Real.cos θ ∈ Set.Icc (-2*b 0 a) (2*b 0 a) := by
      simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
    exact canonical_derivatives_on_common_domain k (f k) (g k) U V
      hU hV hUc hVc h0U h0V (hF k hk) (hG k hk) (hreal k hk) (hreal' k hk)
      n ⟨hUb _ hy,hVb _ hy⟩
  have he (n : ℕ) : walksAngularResponse b B f a k n =
      walksAngularResponse b B g a k n := by
    unfold walksAngularResponse
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [hder (n+1) θ]
  simp only [walks_second_contour_poles b B f γ hp a ha hbase k hk,
    walks_second_contour_poles b B g η hp' a ha hbase k hk, he]

end UniformLanczos.M12SecondJetPathIndependence
#print axioms UniformLanczos.M12SecondJetPathIndependence.second_jet_path_independent
