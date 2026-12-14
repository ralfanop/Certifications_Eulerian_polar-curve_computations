import UniformLanczos.M12FirstCarrierAllOrderPath
import UniformLanczos.M12SecondCarrierAllOrderPath
import UniformLanczos.M12FrozenAllEntriesCanonical
import UniformLanczos.M12RecursiveContourDecomposition

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12FirstCarrierAllOrderPath
open UniformLanczos.M12SecondCarrierAllOrderPath
open UniformLanczos.M12FrozenAllEntriesCanonical
open UniformLanczos.M12RecursiveContourDecomposition
namespace UniformLanczos.M12LowJetCarrierContourTransport


theorem low_jet_carrier_contour_transport (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N q : ℕ) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hq : q<N) (hq3 : q<3)
    (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η b N a)
    (hreal : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hreal' : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), g k (x:ℂ)=(canonicalF k x:ℂ)) :
    contourG f γ b a q = contourG g η b a q := by
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a<1/4 := by rw [hb]; exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2
  have h2 : b 0 a≤1/2 := by linarith
  rw [recursive_contour_finite_decomposition b f γ N q hq a ha hb hγ,
    recursive_contour_finite_decomposition b g η N q hq a ha hb hη]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k<N := by have := Finset.mem_range.mp hk; omega
  have hr : q-k=0 ∨ q-k=1 ∨ q-k=2 := by omega
  rcases hr with he|he|he
  · rw [he]
    simp only [resolvent_zero]
    rw [frozen_all_entries_canonical b f γ N a h0 hγ k hkN h1 hreal,
      frozen_all_entries_canonical b g η N a h0 hη k hkN h1 hreal']
  · rw [he]
    exact first_carrier_all_order_path b f g γ η N k a h0 hkN hγ hη hreal hreal' h2 b rfl
  · rw [he]
    exact second_carrier_all_order_path b f g γ η N k a h0 hkN hγ hη hreal hreal' h2 b rfl

end UniformLanczos.M12LowJetCarrierContourTransport
#print axioms UniformLanczos.M12LowJetCarrierContourTransport.low_jet_carrier_contour_transport
