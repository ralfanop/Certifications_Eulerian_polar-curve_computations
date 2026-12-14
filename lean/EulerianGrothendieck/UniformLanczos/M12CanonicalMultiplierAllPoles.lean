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
namespace UniformLanczos.M12CanonicalMultiplierAllPoles

theorem canonical_multiplier_all_poles (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N)
    (n : ℕ) (w : ℝ → ℂ) (hw : Continuous w) :
    contourApply (f k) (γ a) (multiplierEntry (b 0 a) (n+1) w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        w θ*(iteratedDeriv n (f k) (symbol (b 0 a) θ)/(n.factorial:ℂ)) := by
  apply literal_cauchy_evaluation
  · exact canonical_product_integrable b f γ N a hγ hb k hk (n+1) w hw
  · intro θ hθ
    exact canonical_scalar_all_poles b f γ N a hb hγ k hk θ n

end UniformLanczos.M12CanonicalMultiplierAllPoles
#print axioms UniformLanczos.M12CanonicalMultiplierAllPoles.canonical_multiplier_all_poles
