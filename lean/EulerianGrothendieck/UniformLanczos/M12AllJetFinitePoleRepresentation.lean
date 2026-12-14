import UniformLanczos.M12AngularAllJetRepresentation
import UniformLanczos.M12AngularPolePolynomial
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
open UniformLanczos.M12AngularAllJetRepresentation
open UniformLanczos.M12AngularPolePolynomial
namespace UniformLanczos.M12AllJetFinitePoleRepresentation


theorem all_jet_finite_pole_representation (b : Profiles) (a : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (q : ℕ) (i j : ℤ) :
    ∃ L : ℕ, ∃ w : ℕ → ℝ → ℂ, (∀ n, Continuous (w n)) ∧
      ∀ z∈frozenDomain (b 0 a), resolventJet b a z q i j =
        ∑ n∈range L, multiplierEntry (b 0 a) (n+1) (w n) z := by
  let P := angularPolePolynomial (angularJetNumerator b a j q)
  let w : ℕ → ℝ → ℂ := fun n θ => Complex.exp ((i:ℂ)*(θ:ℂ)*I)*P.coeff n θ
  refine ⟨P.natDegree+1,w,fun n => (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((i:ℂ)*(θ:ℂ)*I))).mul (P.coeff n).continuous,?_⟩
  intro z hz
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  have hi (n : ℕ) (hn : n∈range (P.natDegree+1)) :
      IntervalIntegrable (fun θ => w n θ/(z-symbol (b 0 a) θ)^(n+1)) volume (-Real.pi) Real.pi := by
    have hc : Continuous (w n) := (by unfold w; fun_prop)
    have hsym : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
    exact (hc.div ((continuous_const.sub hsym).pow (n+1))
      (fun θ => pow_ne_zero _ (sub_ne_zero.mpr (hs θ)))).intervalIntegrable _ _
  rw [angular_all_jet_actual b a h0 h1 z hz q i j,walks_circle_interval]
  have he : (∫ θ in (-Real.pi)..Real.pi, fourier i (θ:TCircle)*
      walksEval (b 0 a) z hs (angularFullJet b a j q) (θ:TCircle)) =
      ∫ θ in (-Real.pi)..Real.pi, ∑ n∈range (P.natDegree+1),
        w n θ/(z-symbol (b 0 a) θ)^(n+1) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [angularFullJet,walks_eval_times_at,walks_eval_inverse_at,circle_den_at_real,
      angular_pole_polynomial_eval,angular_pole_polynomial_range,mode_at_real]
    change Complex.exp ((i:ℂ)*(θ:ℂ)*I)*
      ((z-symbol (b 0 a) θ)⁻¹*∑ n∈range (P.natDegree+1),
        P.coeff n θ*((z-symbol (b 0 a) θ)⁻¹)^n) = _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [w,div_eq_mul_inv]
    rw [← inv_pow, pow_succ]
    ac_rfl
  rw [he,intervalIntegral.integral_finset_sum hi,Finset.mul_sum]
  rfl

end UniformLanczos.M12AllJetFinitePoleRepresentation
#print axioms UniformLanczos.M12AllJetFinitePoleRepresentation.all_jet_finite_pole_representation
