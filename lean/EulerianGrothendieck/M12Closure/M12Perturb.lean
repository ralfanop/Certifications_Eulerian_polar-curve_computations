import UniformLanczos.M12CutoffCFCTransfer
import M12Winding
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi M12AnalyticResolvent
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.M12NormalizedSimplePole
open UniformLanczos.M12BoundedJacobiExtension
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffPerturbationNorm
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.Theorem516Contract20261205

namespace UniformLanczos.M12CutoffCFCTransfer

theorem perturbed_exponential_contour (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N Q R : ℕ) (a t : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (hγ : AdmissibleAt f γ b N a) :
    ∀ᶠ h : ℝ in 𝓝 0,
    (∫ v in Ioc (0:ℝ) 1,
      (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ a v)*deriv (γ a) v) •
        resolvent (cutoffComplexOperator b a Q R (h:ℂ)) (γ a v)) =
      NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • cutoffComplexOperator b a Q R (h:ℂ)) := by
  obtain ⟨U,_,_,_,_,hcd,_,hclose,havoid,hw⟩ := hγ
  have H := M12Winding.spectral_transfer (γ a) hcd hclose (-2*b 0 a) (2*b 0 a)
    (by linarith) contourNorm (fun x hx v hv => (havoid v hv).2 x hx)
    (fun x hx => (hw x hx).2)
    (fun h => spectrum ℂ (cutoffComplexOperator b a Q R (h:ℂ)))
    (perturbationBound b a Q R)
    (fun h ε => real_cutoff_spectrum_enlarged b a h ε Q R h0 h1)
  filter_upwards [H] with h hh
  let A := cutoffComplexOperator b a Q R (h:ℂ)
  have hA : IsStarNormal A := (real_cutoff_selfadjoint b a h Q R).isStarNormal
  exact (normal_contour_cfc A hA (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a)
    (by fun_prop) hcd hclose (fun v hv x hx => (hh x hx).1 v hv)
    (fun x hx => (hh x hx).2)).trans (normal_exponential_cfc A hA _)
#print axioms perturbed_exponential_contour
end UniformLanczos.M12CutoffCFCTransfer
