import UniformLanczos.M12SecondJetAllCanonicalOrders
import UniformLanczos.M12CanonicalDerivativeTransport

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12SecondJetAllCanonicalOrders
open UniformLanczos.M12CanonicalDerivativeTransport
namespace UniformLanczos.M12SecondCarrierAllOrderPath


theorem second_carrier_all_order_path (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N k : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hk : k<N) (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η b N a)
    (hreal : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hreal' : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), g k (x:ℂ)=(canonicalF k x:ℂ))
    (hb' : b 0 a ≤ 1/2) (B : Profiles) (hbase : B 0 a=b 0 a) :
    contourApply (f k) (γ a) (fun z => resolventJet B a z 2 0 (-1)) =
      contourApply (g k) (η a) (fun z => resolventJet B a z 2 0 (-1)) := by
  rw [second_jet_all_canonical_orders b B f γ N a hb hb' hγ hbase k hk,
    second_jet_all_canonical_orders b B g η N a hb hb' hη hbase k hk]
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
  simp only [he]

end UniformLanczos.M12SecondCarrierAllOrderPath
#print axioms UniformLanczos.M12SecondCarrierAllOrderPath.second_carrier_all_order_path
