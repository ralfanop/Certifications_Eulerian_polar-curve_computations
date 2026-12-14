import UniformLanczos.M12CanonicalAllPoleEvaluation
import UniformLanczos.M12CanonicalDerivativeTransport
import UniformLanczos.M12CanonicalFubiniAllOrders
import UniformLanczos.M12CanonicalScalarAllOrders
import UniformLanczos.M12FirstJetPathIndependence
import UniformLanczos.M12SecondJetPathIndependence

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12CanonicalAllPoleEvaluation UniformLanczos.M12CanonicalDerivativeTransport
open UniformLanczos.M12CanonicalFubiniAllOrders UniformLanczos.M12CanonicalScalarAllOrders
open UniformLanczos.M12FirstJetPathIndependence UniformLanczos.M12SecondJetPathIndependence
namespace UniformLanczos.M12FrozenAllEntriesCanonical

theorem frozen_all_entries_canonical (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N)
    (hb' : b 0 a < 1/4)
    (hreal : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (i j : ℤ) :
    contourApply (f k) (γ a) (fun z => frozenKernel (b 0 a) z i j) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((i-j:ℤ):ℂ)*(θ:ℂ)*I)*(canonicalF k (2*b 0 a*Real.cos θ):ℂ) := by
  let w : ℝ → ℂ := fun θ => Complex.exp (((i-j:ℤ):ℂ)*(θ:ℂ)*I)
  have he : (fun z => frozenKernel (b 0 a) z i j) = multiplierEntry (b 0 a) 1 w := by
    funext z
    simp only [frozenKernel,multiplierEntry,fourierNorm,symbol,w,pow_one]
  rw [he]
  apply literal_cauchy_evaluation
  · exact canonical_product_integrable b f γ N a hγ hb k hk 1 w (by unfold w; fun_prop)
  · intro θ hθ
    exact canonical_scalar_one b f γ N a hγ hb hb' hreal k hk θ

end UniformLanczos.M12FrozenAllEntriesCanonical
#print axioms UniformLanczos.M12FrozenAllEntriesCanonical.frozen_all_entries_canonical
