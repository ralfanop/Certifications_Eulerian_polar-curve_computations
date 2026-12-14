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
namespace UniformLanczos.M12AngularPolePolynomial


def angularPolePolynomial : WalksAngularExpr → Polynomial (C(ℝ,ℂ))
  | .scalar c => Polynomial.C (ContinuousMap.const _ c)
  | .character n => Polynomial.C ⟨fun θ => Complex.exp ((n:ℂ)*(θ:ℂ)*I),by fun_prop⟩
  | .inverseDen => Polynomial.X
  | .plus g h => angularPolePolynomial g+angularPolePolynomial h
  | .times g h => angularPolePolynomial g*angularPolePolynomial h

def angularEvalAt (θ : ℝ) : C(ℝ,ℂ) →+* ℂ where
  toFun f := f θ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem angular_pole_polynomial_eval (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (g : WalksAngularExpr) (θ : ℝ) :
    walksEval x z hz g (θ:TCircle) =
      (angularPolePolynomial g).eval₂ (angularEvalAt θ) ((z-symbol x θ)⁻¹) := by
  induction g with
  | scalar c => simp [walksEval,angularPolePolynomial,angularEvalAt]
  | character n =>
    change fourier n (θ:TCircle) =
      (Polynomial.C (⟨fun t : ℝ => Complex.exp ((n:ℂ)*(t:ℂ)*I),by fun_prop⟩ : C(ℝ,ℂ))).eval₂
        (angularEvalAt θ) ((z-symbol x θ)⁻¹)
    rw [Polynomial.eval₂_C]
    exact mode_at_real n θ
  | inverseDen =>
    rw [walks_eval_inverse_at,angularPolePolynomial,Polynomial.eval₂_X,circle_den_at_real]
    rfl
  | plus g h hg hh =>
    rw [walks_eval_plus_at,angularPolePolynomial,Polynomial.eval₂_add,hg,hh]
  | times g h hg hh =>
    rw [walks_eval_times_at,angularPolePolynomial,Polynomial.eval₂_mul,hg,hh]

theorem angular_pole_polynomial_range (P : Polynomial (C(ℝ,ℂ))) (θ : ℝ) (v : ℂ) :
    P.eval₂ (angularEvalAt θ) v =
      ∑ n ∈ range (P.natDegree+1), P.coeff n θ*v^n := by
  have hs : P.support ⊆ range (P.natDegree+1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hn)))
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_eq_of_subset
    (fun n a => angularEvalAt θ a*v^n) (by intro n; simp) hs]
  rfl

end UniformLanczos.M12AngularPolePolynomial
#print axioms UniformLanczos.M12AngularPolePolynomial.angular_pole_polynomial_eval
#print axioms UniformLanczos.M12AngularPolePolynomial.angular_pole_polynomial_range
