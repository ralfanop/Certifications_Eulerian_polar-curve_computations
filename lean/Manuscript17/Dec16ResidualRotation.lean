import Mathlib
noncomputable section
namespace Manuscript17.Dec16ResidualRotation
/-! §8.4: the specific amplitude/weight rotation used in the frozen
residual symbol. Analytic interchange of differentiation and integration
and strict covariance for the actual angular measure remain separate. -/
open Real
def R (p e : ℝ) := p+e^2*(1-p)
def N (p e : ℝ) := p-e^2*(1-p)
def radius (p e : ℝ) := Real.sqrt (R p e)
def gamma (p e : ℝ) := N p e/R p e
def dR (e : ℝ) := 1-e^2
def dg (p e : ℝ) := 2*e^2/(R p e)^2
def dr (p e : ℝ) := (1-e^2)/(2*radius p e)

theorem R_convex (p e : ℝ) : R p e = e^2+p*(1-e^2) := by unfold R; ring
theorem R_ge_p (p e : ℝ) (hp : p ≤ 1) : p ≤ R p e := by
  unfold R; linarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hp)]
theorem R_ge_e_sq (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e) (he' : e ≤ 1) : e^2 ≤ R p e := by
  rw [R_convex]
  have h : 0 ≤ 1-e^2 := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  linarith [mul_nonneg hp h]
theorem R_le_one (p e : ℝ) (hp : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) : R p e ≤ 1 := by
  unfold R
  have h : 0 ≤ 1-e^2 := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) h]
theorem R_positive (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) : 0 < R p e :=
  hp.trans_le (R_ge_p p e hp')
theorem radius_sq (p e : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : radius p e^2 = R p e := by
  unfold radius
  exact Real.sq_sqrt (hp.trans (R_ge_p p e hp'))
theorem radius_le_one (p e : ℝ) (hp : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) : radius p e ≤ 1 := by
  unfold radius
  simpa using Real.sqrt_le_sqrt (R_le_one p e hp he he')
theorem radius_lower (p e : ℝ) (hp : p ≤ 1) : Real.sqrt p ≤ radius p e :=
  Real.sqrt_le_sqrt (R_ge_p p e hp)
theorem numerator_upper (p e : ℝ) (hp : p ≤ 1) : N p e ≤ R p e := by
  unfold N R; linarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hp)]
theorem numerator_lower (p e : ℝ) (hp : 0 ≤ p) : -R p e ≤ N p e := by
  unfold N R; linarith
theorem gamma_range (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    -1 ≤ gamma p e ∧ gamma p e ≤ 1 := by
  have h := R_positive p e hp hp'
  unfold gamma
  constructor
  · apply (le_div_iff₀ h).2
    simpa using numerator_lower p e hp.le
  · apply (div_le_iff₀ h).2
    simpa using numerator_upper p e hp'
theorem gamma_plus (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    1+gamma p e=2*p/R p e := by
  unfold gamma
  field_simp [(R_positive p e hp hp').ne']
  unfold N R; ring
theorem gamma_minus (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    1-gamma p e=2*e^2*(1-p)/R p e := by
  unfold gamma
  field_simp [(R_positive p e hp hp').ne']
  unfold N R; ring
theorem rotation_norm (p e : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (Real.sqrt p)^2+(e*Real.sqrt (1-p))^2=R p e := by
  rw [mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hp')]
  rfl
theorem rotated_weight_square (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    (Real.sqrt p/radius p e)^2-(e*Real.sqrt (1-p)/radius p e)^2=gamma p e := by
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (sub_nonneg.mpr hp'),radius_sq p e hp.le hp']
  unfold gamma N
  rw [sub_div]
theorem amplitude_derivative (p e : ℝ) : HasDerivAt (fun q => R q e) (dR e) p := by
  unfold R dR
  convert (hasDerivAt_id p).add ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p) |>.const_mul (e^2)) using 1
  · funext q
    simp [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring
  · ring
theorem numerator_derivative (p e : ℝ) : HasDerivAt (fun q => N q e) (1+e^2) p := by
  unfold N
  convert (hasDerivAt_id p).sub ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p) |>.const_mul (e^2)) using 1
  · funext q
    simp [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring
  · ring
theorem radius_derivative (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    HasDerivAt (fun q => radius q e) (dr p e) p := by
  unfold radius dr
  convert (amplitude_derivative p e).sqrt (R_positive p e hp hp').ne' using 1
  unfold dR radius; ring
theorem gamma_derivative (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    HasDerivAt (fun q => gamma q e) (dg p e) p := by
  unfold gamma dg
  convert (numerator_derivative p e).div (amplitude_derivative p e) (R_positive p e hp hp').ne' using 1
  unfold R N dR
  ring
theorem radius_derivative_nonneg (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    0 ≤ dr p e := by
  unfold dr radius
  apply div_nonneg
  · nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  · positivity
theorem gamma_derivative_positive (p e : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < e) :
    0 < dg p e := by
  have h := R_positive p e hp hp'
  unfold dg
  positivity
theorem angular_weight_nonneg (p e c : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ 1+gamma p e*c := by
  have hg := gamma_range p e hp hp'
  have habs : |gamma p e| ≤ 1 := abs_le.mpr hg
  have h := mul_le_mul habs hc (abs_nonneg c) (by norm_num : (0:ℝ) ≤ 1)
  rw [← abs_mul] at h
  linarith [(abs_le.mp h).1]
theorem rotated_integrand_nonneg (p e c fpp : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : |c| ≤ 1) (hf : 0 ≤ fpp) :
    0 ≤ (1+gamma p e*c)*fpp := mul_nonneg (angular_weight_nonneg p e c hp hp' hc) hf
theorem symbol_derivative_strict (p e W V : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (he : 0 < e) (he' : e ≤ 1) (hW : 0 ≤ W) (hV : 0 < V) :
    0 < dr p e*W+dg p e*V :=
  add_pos_of_nonneg_of_pos (mul_nonneg (radius_derivative_nonneg p e hp hp' he.le he') hW)
    (mul_pos (gamma_derivative_positive p e hp hp' he) hV)
theorem boundary_amplitude_weight (e : ℝ) (he : e ≠ 0) :
    R 0 e=e^2 ∧ gamma 0 e= -1 := by
  constructor
  · simp [R]
  · unfold gamma R N
    simp [pow_ne_zero 2 he]
#print axioms R_convex
#print axioms R_ge_p
#print axioms R_ge_e_sq
#print axioms R_le_one
#print axioms R_positive
#print axioms radius_sq
#print axioms radius_le_one
#print axioms radius_lower
#print axioms numerator_upper
#print axioms numerator_lower
#print axioms gamma_range
#print axioms gamma_plus
#print axioms gamma_minus
#print axioms rotation_norm
#print axioms rotated_weight_square
#print axioms amplitude_derivative
#print axioms numerator_derivative
#print axioms radius_derivative
#print axioms gamma_derivative
#print axioms radius_derivative_nonneg
#print axioms gamma_derivative_positive
#print axioms angular_weight_nonneg
#print axioms rotated_integrand_nonneg
#print axioms symbol_derivative_strict
#print axioms boundary_amplitude_weight
end Manuscript17.Dec16ResidualRotation
