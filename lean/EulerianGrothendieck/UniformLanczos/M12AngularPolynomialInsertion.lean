import UniformLanczos.M12AngularCoordinatePowers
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
open UniformLanczos.M12AngularCoordinatePowers
namespace UniformLanczos.M12AngularPolynomialInsertion


def angularFiniteSum (n : ℕ) (g : ℕ → WalksAngularExpr) : WalksAngularExpr :=
  Nat.rec (.scalar 0) (fun k h => .plus h (g k)) n

theorem angular_sum_coeff (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (n : ℕ)
    (g : ℕ → WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval x z hz (angularFiniteSum n g)) m =
      ∑ k ∈ range n, walksCircleVector (walksEval x z hz (g k)) m := by
  induction n with
  | zero =>
    rw [walks_circle_interval]
    simp [angularFiniteSum,walksEval]
  | succ n ih =>
    change walksCircleVector
      (walksEval x z hz (angularFiniteSum n g)+walksEval x z hz (g n)) m = _
    rw [walks_circle_add,ih,Finset.sum_range_succ]

def angularBondMonomial (x : ℝ) (r : ℕ) (g : WalksAngularExpr) : WalksAngularExpr :=
  .plus (angularCoordinatePower x r (.times (.character (-1)) g))
    (.times (.character 1) (angularCoordinatePower x r g))

theorem angular_bond_monomial_coeff (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (r : ℕ) (g : WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval x z hz (angularBondMonomial x r g)) m =
      (m:ℂ)^r*walksCircleVector (walksEval x z hz g) (m-1)+
      ((m+1:ℤ):ℂ)^r*walksCircleVector (walksEval x z hz g) (m+1) := by
  change walksCircleVector (walksEval x z hz
      (angularCoordinatePower x r (.times (.character (-1)) g))+
      walksCircleRight (walksEval x z hz (angularCoordinatePower x r g))) m = _
  rw [walks_circle_add,angular_coordinate_power_coeff,walks_circle_right,
    angular_coordinate_power_coeff]
  change (m:ℂ)^r*walksCircleVector (walksCircleLeft (walksEval x z hz g)) m+_ = _
  rw [walks_circle_left]

def angularActualBond (b : Profiles) (a : ℝ) (q : ℕ) (g : WalksAngularExpr) : WalksAngularExpr :=
  angularFiniteSum (q+1) (fun k => .times
    (.scalar ((iteratedDeriv (q-k) (b k) a/((q-k).factorial:ℝ):ℝ):ℂ))
    (angularBondMonomial (b 0 a) (q-k) g))

theorem angular_actual_bond_coeff (b : Profiles) (a : ℝ) (q : ℕ)
    (z : ℂ) (hz : ∀ t : ℝ, z ≠ ((2*b 0 a*Real.cos t:ℝ):ℂ))
    (g : WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval (b 0 a) z hz (angularActualBond b a q g)) m =
      (bondJet b a q m:ℂ)*walksCircleVector (walksEval (b 0 a) z hz g) (m-1)+
      (bondJet b a q (m+1):ℂ)*walksCircleVector (walksEval (b 0 a) z hz g) (m+1) := by
  unfold angularActualBond
  rw [angular_sum_coeff]
  simp_rw [angular_scale_coeff,angular_bond_monomial_coeff]
  unfold bondJet
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end UniformLanczos.M12AngularPolynomialInsertion
#print axioms UniformLanczos.M12AngularPolynomialInsertion.angular_sum_coeff
#print axioms UniformLanczos.M12AngularPolynomialInsertion.angular_bond_monomial_coeff
#print axioms UniformLanczos.M12AngularPolynomialInsertion.angular_actual_bond_coeff
