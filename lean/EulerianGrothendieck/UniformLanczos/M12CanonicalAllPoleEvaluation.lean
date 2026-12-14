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
namespace UniformLanczos.M12CanonicalAllPoleEvaluation

theorem canonical_scalar_all_poles (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N) (θ : ℝ) (n : ℕ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ (n+1) =
      iteratedDeriv n (f k) (symbol (b 0 a) θ)/(n.factorial:ℂ) := by
  have hy : 2*b 0 a*Real.cos θ ∈ Set.Icc (-2*b 0 a) (2*b 0 a) := by
    simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ := hγ
  let y := 2*b 0 a*Real.cos θ
  let w : ℂ := (y:ℂ)
  have hw : w ∈ U := hband y hy
  have hmap : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U := fun t ht => (hpath t ht).1
  have hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ a t ≠ w := fun t ht => (hpath t ht).2 y hy
  have he := walks_pole_all U hU hconv (γ a) hcd w hw hclose hmap hn
    (hindex y hy).2 (f k) (hf k hk).differentiableOn n
  simpa only [walksPole,scalarCauchy,symbol,div_eq_mul_inv,inv_pow,w,y] using he

end UniformLanczos.M12CanonicalAllPoleEvaluation
#print axioms UniformLanczos.M12CanonicalAllPoleEvaluation.canonical_scalar_all_poles
