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
namespace UniformLanczos.M12FirstJetAllCanonicalOrders

theorem first_jet_all_canonical_orders (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N)
    (hb' : b 0 a ≤ 1/2) (B : Profiles) (hbase : B 0 a=b 0 a) :
    contourApply (f k) (γ a) (fun z => resolventJet B a z 1 0 (-1)) =
      (B 1 a:ℂ)*(fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        (mode θ*((2*Real.cos θ:ℝ):ℂ))*
          (iteratedDeriv 1 (f k) (symbol (b 0 a) θ)/(1:ℂ))) := by
  let w : ℝ → ℂ := fun θ => mode θ*((2*Real.cos θ:ℝ):ℂ)
  have he : contourApply (f k) (γ a) (fun z => resolventJet B a z 1 0 (-1)) =
      (B 1 a:ℂ)*contourApply (f k) (γ a) (multiplierEntry (b 0 a) 2 w) := by
    obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ := hγ
    unfold contourApply
    rw [← mul_assoc, mul_comm (B 1 a:ℂ) contourNorm, mul_assoc]
    apply congrArg (fun z : ℂ => contourNorm*z)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hz : γ a t ∈ frozenDomain (b 0 a) := by
      intro hm
      obtain ⟨y,hy,hye⟩ := hm
      exact (hpath t ht').2 y hy hye.symm
    have hzB : γ a t ∈ frozenDomain (B 0 a) := by simpa only [hbase] using hz
    dsimp only
    rw [walks_first_jet_affine B a (by rw [hbase]; exact hb)
      (by rw [hbase]; exact hb') (γ a t) hzB,hbase,
      walks_shift_multiplier (b 0 a) hb hb' (γ a t) hz]
    dsimp only [w]
    ring
  rw [he]
  congr 1
  apply literal_cauchy_evaluation
  · exact canonical_product_integrable b f γ N a hγ hb k hk 2 w (by unfold w mode; fun_prop)
  · intro θ hθ
    simpa using canonical_scalar_all_poles b f γ N a hb hγ k hk θ 1

end UniformLanczos.M12FirstJetAllCanonicalOrders
#print axioms UniformLanczos.M12FirstJetAllCanonicalOrders.first_jet_all_canonical_orders
