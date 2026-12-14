import UniformLanczos.M12AllJetFinitePoleRepresentation
import UniformLanczos.M12FinitePoleContourTransport
import UniformLanczos.M12RecursiveContourDecomposition
import UniformLanczos.M12BandRestrictedUniqueness
import UniformLanczos.Theorem516ExplicitWalksContract

set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex AddCircle
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516ExplicitWalksContract
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.ActualFourierCauchy20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
local instance : Fact (0 < 2*Real.pi) := ⟨by linarith [Real.pi_pos]⟩
open UniformLanczos.M12AllJetFinitePoleRepresentation
open UniformLanczos.M12FinitePoleContourTransport
open UniformLanczos.M12RecursiveContourDecomposition
open UniformLanczos.M12BandRestrictedUniqueness
namespace UniformLanczos.M12AllOrderCanonicalJetPath


theorem all_order_canonical_jet_path (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N k q : ℕ) (a : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (hk : k<N) (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η b N a)
    (hf : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hg : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), g k (x:ℂ)=(canonicalF k x:ℂ))
    (i j : ℤ) :
    contourApply (f k) (γ a) (fun z => resolventJet b a z q i j) =
      contourApply (g k) (η a) (fun z => resolventJet b a z q i j) := by
  obtain ⟨L,w,hw,h⟩ := all_jet_finite_pole_representation b a h0 h1 q i j
  apply finite_pole_contour_transport b f g γ η N k a h0 hk hγ hη hf hg L id w hw
  · intro v hv
    obtain ⟨U,ho,hc,hband,hf,hcd,hcont,hclose,hpath,hidx⟩ := hγ
    have hv' : v∈Set.Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
    exact h _ (fun hz => by obtain ⟨x,hx,he⟩ := hz; exact (hpath v hv').2 x hx he.symm)
  · intro v hv
    obtain ⟨U,ho,hc,hband,hg,hcd,hcont,hclose,hpath,hidx⟩ := hη
    have hv' : v∈Set.Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
    exact h _ (fun hz => by obtain ⟨x,hx,he⟩ := hz; exact (hpath v hv').2 x hx he.symm)

theorem all_order_carrier_contour_transport (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N q : ℕ) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hq : q<N)
    (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η b N a)
    (hf : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hg : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), g k (x:ℂ)=(canonicalF k x:ℂ)) :
    contourG f γ b a q = contourG g η b a q := by
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  rw [recursive_contour_finite_decomposition b f γ N q hq a ha hb hγ,
    recursive_contour_finite_decomposition b g η N q hq a ha hb hη]
  apply Finset.sum_congr rfl
  intro k hk
  exact all_order_canonical_jet_path b f g γ η N k (q-k) a h0 h1
    (by have := Finset.mem_range.mp hk; omega) hγ hη hf hg 0 (-1)

theorem all_order_profile_uniqueness (b c : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N : ℕ)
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
  exact all_order_carrier_contour_transport d f g γ η N q a ha hd' hq hγ hη hb.2.2.1 hc.2.2.1

end UniformLanczos.M12AllOrderCanonicalJetPath
#print axioms UniformLanczos.M12AllOrderCanonicalJetPath.all_order_canonical_jet_path
#print axioms UniformLanczos.M12AllOrderCanonicalJetPath.all_order_carrier_contour_transport
#print axioms UniformLanczos.M12AllOrderCanonicalJetPath.all_order_profile_uniqueness
