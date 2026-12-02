import UniformLanczos.ActualPolynomialCalculus20261202
import UniformLanczos.ActualFreudAllOrders20261201
import UniformLanczos.ActualWeightedTailBridge
noncomputable section
open Polynomial MeasureTheory Set
open EulerianBridge.Saddle
open UniformLanczos.ActualPolynomialCalculus20261202
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualWeightedTailBridge
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualSpectralFreudBridge20261202

theorem polynomial_integral_entry (M : ℕ) [h : Fact (4≤M)] (f : ℝ[X]) (i j : ℕ) :
    polynomialOperator M f (lp.single 2 j (1:ℝ)) i =
      ∫ x : ℝ, f.eval x*(actualPoly M h.out i x*actualPoly M h.out j x)*gM M x := by
  rw [actual_polynomial_entry]
  change (∫ x : ℝ, (normalized M h.out i*(f*normalized M h.out j)).eval x*gM M x) = _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [Polynomial.eval_mul,actualPoly]; ring)

theorem polynomial_entry_weighted_measure (M : ℕ) [h : Fact (4≤M)] (f : ℝ[X]) (i j : ℕ) :
    polynomialOperator M f (lp.single 2 j (1:ℝ)) i =
      ∫ x, f.eval x*(actualPoly M h.out i x*actualPoly M h.out j x) ∂actualMeasure M := by
  rw [actual_integral_measure M h.out,polynomial_integral_entry]

/-- The Freud residual bound transferred to the genuine polynomial
Jacobi calculus. The analytical approximation of the log derivative
and the two tail estimates remain explicit inputs. -/
theorem polynomial_freud_residual (M : ℕ) [h : Fact (4≤M)] (n N : ℕ)
    (f : ℝ[X]) (r A Cf T₁ T₂ : ℝ)
    (hA : 0≤A) (hCf : 0≤Cf) (hr : r≤1/2)
    (hinner : ∀ x, |x|<r → |f.eval x-deriv (φM M) x|≤A/(M:ℝ)^N)
    (hfb : ∀ x, |x|≤1/2 → |f.eval x|≤Cf)
    (hTp : tailMass M (actualPoly M h.out (n+1)) r≤T₁/(M:ℝ)^N)
    (hTq : tailMass M (actualPoly M h.out n) r≤T₁/(M:ℝ)^N)
    (hTw : weightedTail M (actualPoly M h.out (n+1)) (actualPoly M h.out n) r≤T₂/(M:ℝ)^N) :
    |polynomialOperator M f (lp.single 2 n (1:ℝ)) (n+1) -
      ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1))|≤
      (A+Cf*T₁+T₂)/(M:ℝ)^N := by
  rw [polynomial_integral_entry]
  let clamp : ℝ → ℝ := fun x => max (-(1/2:ℝ)) (min (1/2) x)
  let F : ℝ → ℝ := fun x => f.eval (clamp x)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hF : Continuous F := f.continuous.comp hc
  have hcl : ∀ x, |clamp x|≤1/2 := by
    intro x
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have he : ∀ x, |x|≤1/2 → F x=f.eval x := by
    intro x hx
    dsimp [F,clamp]
    rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have hI : (∫ x : ℝ, f.eval x*(actualPoly M h.out (n+1) x*actualPoly M h.out n x)*gM M x) =
      ∫ x : ℝ, F x*(actualPoly M h.out (n+1) x*actualPoly M h.out n x)*gM M x := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change f.eval x*(actualPoly M h.out (n+1) x*actualPoly M h.out n x)*gM M x =
      F x*(actualPoly M h.out (n+1) x*actualPoly M h.out n x)*gM M x
    by_cases hx : |x|≤1/2
    · rw [he x hx]
    · rw [actual_gM_zero_closed_outside (by have := h.out; omega : 3≤M) (le_of_not_ge hx)]
      simp
  rw [hI]
  exact actual_freud_residual_order M h.out n N F hF r A Cf T₁ T₂
    hA hCf (fun x hx => by rw [he x (hx.le.trans hr)]; exact hinner x hx)
    (fun x => hfb (clamp x) (hcl x)) hTp hTq hTw

end UniformLanczos.ActualSpectralFreudBridge20261202
#print axioms UniformLanczos.ActualSpectralFreudBridge20261202.polynomial_integral_entry
#print axioms UniformLanczos.ActualSpectralFreudBridge20261202.polynomial_entry_weighted_measure
#print axioms UniformLanczos.ActualSpectralFreudBridge20261202.polynomial_freud_residual
