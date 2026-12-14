import UniformLanczos.M12LowJetCarrierContourTransport
import UniformLanczos.M12BandRestrictedUniqueness

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12LowJetCarrierContourTransport
open UniformLanczos.M12BandRestrictedUniqueness
namespace UniformLanczos.M12LowOrderProfileUniqueness


theorem low_order_profile_uniqueness (b c : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N : ℕ) (hN : N≤3)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c g η N) :
    ∀ q<N, EqOn (b q) (c q) (Ioi 0) := by
  apply recursive_unique_on_common_band b c f g γ η N hb hc
  intro d a ha hd q hq
  have hd' : d 0 a=leading a := hd.trans (leading_sqrt ha).symm
  have hdb : d 0 a=b 0 a := hd.trans (hb.2.1 a ha).symm
  have hdc : d 0 a=c 0 a := hd.trans (hc.2.1 a ha).symm
  have hγ : AdmissibleAt f γ d N a := by
    unfold AdmissibleAt
    rw [hdb]
    exact hb.2.2.2.1 a ha
  have hη : AdmissibleAt g η d N a := by
    unfold AdmissibleAt
    rw [hdc]
    exact hc.2.2.2.1 a ha
  exact low_jet_carrier_contour_transport d f g γ η N q a ha hd' hq (by omega)
    hγ hη hb.2.2.1 hc.2.2.1

end UniformLanczos.M12LowOrderProfileUniqueness
#print axioms UniformLanczos.M12LowOrderProfileUniqueness.low_order_profile_uniqueness
