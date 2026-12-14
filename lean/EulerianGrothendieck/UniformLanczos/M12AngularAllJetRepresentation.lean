import UniformLanczos.M12AngularPolynomialInsertion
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
open UniformLanczos.M12AngularPolynomialInsertion
namespace UniformLanczos.M12AngularAllJetRepresentation


def angularJetNumerator (b : Profiles) (a : ℝ) (j : ℤ) : ℕ → WalksAngularExpr
  | 0 => .character (-j)
  | q+1 => angularFiniteSum (q+1) (fun k => angularActualBond b a (k+1)
      (.times .inverseDen (angularJetNumerator b a j (q-k))))
termination_by q => q
decreasing_by omega

def angularFullJet (b : Profiles) (a : ℝ) (j : ℤ) (q : ℕ) : WalksAngularExpr :=
  .times .inverseDen (angularJetNumerator b a j q)

theorem angular_actual_insertion (b : Profiles) (a : ℝ) (q : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (z : ℂ) (hz : z∈frozenDomain (b 0 a)) (g : WalksAngularExpr) (i : ℤ) :
    let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
    let G := walksEval (b 0 a) z hs g
    (∑' m : ℤ, frozenKernel (b 0 a) z i m *
      ((bondJet b a q m:ℂ)*walksCircleVector G (m-1)+
       (bondJet b a q (m+1):ℂ)*walksCircleVector G (m+1))) =
      walksCircleVector (walksEval (b 0 a) z hs (.times .inverseDen (angularActualBond b a q g))) i := by
  dsimp only
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  let G := walksEval (b 0 a) z hs g
  let U := walksEval (b 0 a) z hs (angularActualBond b a q g)
  have he := walks_circle_insertion (b 0 a) h0 h1 z hz G U (bondJet b a q) i
    (angular_actual_bond_coeff b a q z hs g)
  have hU : walksCircleDivide (b 0 a) z hs U =
      walksEval (b 0 a) z hs (.times .inverseDen (angularActualBond b a q g)) := by
    ext t
    change U t/circleDen (b 0 a) z t = (1/circleDen (b 0 a) z t)*U t
    ring
  rw [hU] at he
  exact he

theorem angular_inverse_sum (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (n : ℕ)
    (g : ℕ → WalksAngularExpr) (i : ℤ) :
    walksCircleVector (walksEval x z hz (.times .inverseDen (angularFiniteSum n g))) i =
      ∑ k ∈ range n, walksCircleVector (walksEval x z hz (.times .inverseDen (g k))) i := by
  induction n with
  | zero =>
    rw [walks_circle_interval]
    simp [angularFiniteSum,walksEval]
  | succ n ih =>
    have he : walksEval x z hz (.times .inverseDen (angularFiniteSum (n+1) g)) =
        walksEval x z hz (.times .inverseDen (angularFiniteSum n g))+
        walksEval x z hz (.times .inverseDen (g n)) := by
      ext t
      change walksEval x z hz .inverseDen t*
        (walksEval x z hz (angularFiniteSum n g) t+walksEval x z hz (g n) t) = _
      exact mul_add _ _ _
    rw [he,walks_circle_add,ih,Finset.sum_range_succ]

theorem angular_all_jet_actual (b : Profiles) (a : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ) (hz : z∈frozenDomain (b 0 a))
    (q : ℕ) (i j : ℤ) :
    resolventJet b a z q i j =
      walksCircleVector (walksEval (b 0 a) z
        (frozen_domain_avoids_symbol (b 0 a) h0 z hz) (angularFullJet b a j q)) i := by
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    cases q with
    | zero =>
      rw [walks_angular_zero_actual b a h0 z hz]
      have he : walksEval (b 0 a) z hs (walksAngularZero j) =
          walksEval (b 0 a) z hs (angularFullJet b a j 0) := by
        ext t
        simp only [walksAngularZero,angularFullJet,angularJetNumerator,
          walksEval,ContinuousMap.mul_apply]
        ring
      rw [he]
    | succ n =>
      rw [resolventJet,angularFullJet,angularJetNumerator,angular_inverse_sum,
        ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : n-k.val<n+1 := by omega
      unfold resolventStep
      simp_rw [ih _ hlt]
      exact angular_actual_insertion b a (k.val+1) h0 h1 z hz
        (angularFullJet b a j (n-k.val)) i

end UniformLanczos.M12AngularAllJetRepresentation
#print axioms UniformLanczos.M12AngularAllJetRepresentation.angular_actual_insertion
#print axioms UniformLanczos.M12AngularAllJetRepresentation.angular_inverse_sum
#print axioms UniformLanczos.M12AngularAllJetRepresentation.angular_all_jet_actual
