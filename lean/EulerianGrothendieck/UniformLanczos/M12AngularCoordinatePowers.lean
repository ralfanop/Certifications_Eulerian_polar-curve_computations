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
open UniformLanczos.Theorem516ExplicitWalksContract
namespace UniformLanczos.M12AngularCoordinatePowers


def angularCoordinatePower (x : ℝ) : ℕ → WalksAngularExpr → WalksAngularExpr
  | 0, g => g
  | r+1, g => .times (.scalar Complex.I) (walksAngularDeriv x (angularCoordinatePower x r g))

theorem angular_scale_coeff (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (c : ℂ)
    (g : WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval x z hz (.times (.scalar c) g)) m =
      c*walksCircleVector (walksEval x z hz g) m := by
  have he : walksEval x z hz (.times (.scalar c) g) = c • walksEval x z hz g := by
    ext t
    rfl
  rw [he,walks_circle_smul]

theorem angular_coordinate_power_coeff (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (r : ℕ) (g : WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval x z hz (angularCoordinatePower x r g)) m =
      (m:ℂ)^r*walksCircleVector (walksEval x z hz g) m := by
  induction r with
  | zero => simp [angularCoordinatePower]
  | succ r ih =>
    rw [angularCoordinatePower,angular_scale_coeff,
      ← walks_circle_coordinate (walksEval x z hz (angularCoordinatePower x r g))
        (walksEval x z hz (walksAngularDeriv x (angularCoordinatePower x r g)))
        (walks_angular_deriv_correct x z hz (angularCoordinatePower x r g)) m,ih]
    ring

end UniformLanczos.M12AngularCoordinatePowers
#print axioms UniformLanczos.M12AngularCoordinatePowers.angular_scale_coeff
#print axioms UniformLanczos.M12AngularCoordinatePowers.angular_coordinate_power_coeff
