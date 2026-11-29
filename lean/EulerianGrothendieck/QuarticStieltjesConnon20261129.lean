import Mathlib
import EulerianGrothendieck.QuarticStieltjesMellin20261129

/-! Connon reduction via the completed functional equation, with the
remaining Lerch derivative and sine-zeta/Dirichlet-beta identification
explicitly separated. -/
namespace M12.QuarticStieltjesConnon
noncomputable section
open Set Filter HurwitzZeta
open M12.QuarticStieltjesHurwitz M12.QuarticStieltjesOrdinary
open M12.QuarticStieltjesMellin
open scoped Topology

theorem completed_reflection_actual (s : ℂ)
    (hs1 : 0 < (s+1).re) (hs2 : 0 < (2-s).re) :
    hurwitzDifference (1-s) =
      2 * ((s+1).Gammaℝ/(2-s).Gammaℝ) * sinZeta quarter s := by
  rw [difference_odd, hurwitzZetaOdd, sinZeta, completed_quarter_reflection]
  rw [show (1-s+1:ℂ) = 2-s by ring]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos hs1,
    Complex.Gammaℝ_ne_zero_of_re_pos hs2]

theorem gamma_quarter_reflection :
    Real.Gamma (1/4) * Real.Gamma (3/4) = Real.pi * Real.sqrt 2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℝ)-1/4=3/4 by norm_num,
    show Real.pi*(1/4)=Real.pi/4 by ring, Real.sin_pi_div_four] at h
  rw [h]
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hp]
  nlinarith

theorem lerch_log_reduction :
    Real.log (Real.Gamma (1/4)) - Real.log (Real.Gamma (3/4)) =
      2*Real.log (Real.Gamma (1/4)) - Real.log Real.pi - Real.log 2/2 := by
  have h1 : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have h := congrArg Real.log gamma_quarter_reflection
  rw [Real.log_mul h1.ne' h3.ne', Real.log_mul Real.pi_ne_zero (by positivity),
    Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

theorem beta_derivative_at_zero (d : ℂ)
    (h0 : hurwitzDifference 0 = 1/2)
    (hD : HasDerivAt hurwitzDifference d 0) :
    HasDerivAt beta (d - Complex.log 4 / 2) 0 := by
  have he : HasDerivAt (fun s : ℂ => -s * Complex.log 4)
      (-Complex.log 4) 0 := by
    convert (hasDerivAt_id (0:ℂ)).neg.mul_const (Complex.log 4) using 1 <;> simp
  have h := he.cexp.mul hD
  convert h using 1
  · funext z
    simp [beta, Pi.mul_apply]
  · simp [h0]
    ring

/-- The exact algebraic conclusion of the differentiated reflection.
The premise is the analytic value of the ordinary Laurent difference
obtained by differentiating the completed functional equation and using Lerch. -/
theorem connon_from_lerch_reflection (d : ℝ)
    (h : d = -Real.pi*(Real.eulerMascheroniConstant + 3*Real.log 2 +
      Real.log Real.pi - 2*(Real.log (Real.Gamma (1/4)) -
        Real.log (Real.Gamma (3/4))))) :
    d = -Real.pi*(Real.eulerMascheroniConstant + 4*Real.log 2 +
      3*Real.log Real.pi - 4*Real.log (Real.Gamma (1/4))) := by
  rw [h, lerch_log_reduction]
  ring

theorem connon_quartic_from_lerch_reflection (d : ℝ)
    (h : d = -Real.pi*(Real.eulerMascheroniConstant + 3*Real.log 2 +
      Real.log Real.pi - 2*(Real.log (Real.Gamma (1/4)) -
        Real.log (Real.Gamma (3/4))))) :
    d = -Real.pi*(Real.eulerMascheroniConstant +
      Real.log (5*Real.pi/(2*Manuscript13.CrossThroatElliptic20261125.criticalF0^4))) :=
  M12.QuarticStieltjes.connon_quartic Real.eulerMascheroniConstant d
    (connon_from_lerch_reflection d h)

#print axioms completed_reflection_actual
#print axioms gamma_quarter_reflection
#print axioms lerch_log_reduction
#print axioms beta_derivative_at_zero
#print axioms connon_from_lerch_reflection
#print axioms connon_quartic_from_lerch_reflection
end
end M12.QuarticStieltjesConnon
