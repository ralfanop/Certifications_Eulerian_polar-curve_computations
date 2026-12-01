import Mathlib

/-! M15 SECTION11_COMPLETE, §§11.1–11.2 and the conformal ODE in §11.3.
Actual null-coordinate derivatives and angular metric factor; homogeneous
Friedmann reduction from the standard constraint and acceleration equations.
Not a variation of the four-dimensional Einstein action. -/
noncomputable section
namespace Manuscript15.GravConformalFriedmann20261201

def nullCoord (R q : ℝ) : ℝ := 2*R*Real.arctan (q/(2*R))
def nullFactor (R q : ℝ) : ℝ := 1/(1+q^2/(4*R^2))
def omega (R t r : ℝ) : ℝ :=
  1/Real.sqrt ((1+(t-r)^2/(4*R^2))*(1+(t+r)^2/(4*R^2)))

theorem nullCoord_derivative (R q : ℝ) (hR : R ≠ 0) :
    HasDerivAt (nullCoord R) (nullFactor R q) q := by
  have h := ((Real.hasDerivAt_arctan (q/(2*R))).comp q
    ((hasDerivAt_id q).div_const (2*R))).const_mul (2*R)
  have he : 2*R*((1+ (q/(2*R))^2)⁻¹ * (1/(2*R))) = nullFactor R q := by
    unfold nullFactor
    have hden : 1+(q/(2*R))^2 ≠ 0 := by positivity
    have hden' : 1+q^2/(4*R^2) ≠ 0 := by positivity
    field_simp [hR,hden,hden'] <;> ring
  convert h using 1
  · rfl
  · rw [← he]
    simp [mul_assoc] <;> ring

theorem omega_square (R t r : ℝ) (hR : R ≠ 0) :
    omega R t r ^ 2 = nullFactor R (t-r)*nullFactor R (t+r) := by
  unfold omega nullFactor
  rw [div_pow,Real.sq_sqrt (by positivity)]
  simp only [one_pow, one_div, mul_inv_rev, mul_comm]

theorem radial_null_metric (R t r dt dr : ℝ) (hR : R ≠ 0) :
    -(nullFactor R (t-r)*(dt-dr))*(nullFactor R (t+r)*(dt+dr)) =
      omega R t r ^ 2*(-dt^2+dr^2) := by
  rw [omega_square R t r hR]
  ring

theorem angular_metric (R t r : ℝ) (hR : R ≠ 0) :
    R^2*(Real.sin (Real.arctan ((t+r)/(2*R))-
      Real.arctan ((t-r)/(2*R))))^2 = omega R t r ^ 2*r^2 := by
  rw [Real.sin_sub,Real.sin_arctan,Real.cos_arctan,Real.cos_arctan,Real.sin_arctan]
  rw [omega_square R t r hR]
  unfold nullFactor
  have h1 : 0 < 1+((t+r)/(2*R))^2 := by positivity
  have h2 : 0 < 1+((t-r)/(2*R))^2 := by positivity
  have he : ((t+r)/(2*R)/Real.sqrt (1+((t+r)/(2*R))^2))*
      (1/Real.sqrt (1+((t-r)/(2*R))^2)) -
      (1/Real.sqrt (1+((t+r)/(2*R))^2))*
      ((t-r)/(2*R)/Real.sqrt (1+((t-r)/(2*R))^2)) =
      (r/R)/(Real.sqrt (1+((t+r)/(2*R))^2)*Real.sqrt (1+((t-r)/(2*R))^2)) := by
    field_simp [hR,ne_of_gt (Real.sqrt_pos.2 h1),ne_of_gt (Real.sqrt_pos.2 h2)] <;> ring
  rw [he,div_pow,mul_pow,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]
  have ha : 1+(t+r)^2/(4*R^2) ≠ 0 := by positivity
  have hb : 1+(t-r)^2/(4*R^2) ≠ 0 := by positivity
  field_simp [hR,ha,hb,h1.ne',h2.ne'] <;> ring

theorem omega_origin (R t : ℝ) (hR : R ≠ 0) :
    omega R t 0 = 1/(1+t^2/(4*R^2)) := by
  unfold omega
  simp only [sub_zero,add_zero]
  rw [← pow_two,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

def chargeConstant (Q M : ℝ) : ℝ := Q^2/(6*M^2)
def density (a Q : ℝ) : ℝ := Q^2/(2*a^6)

theorem scalar_charge_conservation (a v Q : ℝ) (ha : a ≠ 0)
    (h : a^3*v=Q) : v=Q/a^3 := by
  apply (eq_div_iff (pow_ne_zero 3 ha)).2
  rw [mul_comm]
  exact h

theorem scalar_energy_density (a v Q : ℝ) (ha : a ≠ 0)
    (h : a^3*v=Q) : v^2/2=density a Q := by
  rw [scalar_charge_conservation a v Q ha h]
  unfold density
  field_simp [ha] <;> ring

theorem friedmann_constraint_reduction (a L Q M : ℝ) (ha : a ≠ 0)
    (hM : M ≠ 0) :
    -1+a^2/L^2+a^2*density a Q/(3*M^2) =
      -1+a^2/L^2+chargeConstant Q M/a^4 := by
  unfold density chargeConstant
  field_simp [ha,hM] <;> ring

theorem friedmann_acceleration_reduction (a L Q M : ℝ) (ha : a ≠ 0)
    (hM : M ≠ 0) :
    a/L^2-a*(density a Q+3*density a Q)/(6*M^2) =
      a/L^2-2*chargeConstant Q M/a^5 := by
  unfold density chargeConstant
  field_simp [ha,hM] <;> ring

theorem euclidean_constraint_polynomial (a L C : ℝ)
    (ha : a ≠ 0) (hL : L ≠ 0) :
    (2*a^2/L^2)^2*(1-a^2/L^2-C/a^4) =
      -4*((a^2/L^2)^3-(a^2/L^2)^2+C/L^4) := by
  field_simp [ha,hL] <;> ring

theorem lorentzian_constraint_polynomial (a L C : ℝ)
    (ha : a ≠ 0) (hL : L ≠ 0) :
    (2*a^2/L^2)^2*(-1+a^2/L^2+C/a^4) =
      4*((a^2/L^2)^3-(a^2/L^2)^2+C/L^4) := by
  field_simp [ha,hL] <;> ring

end Manuscript15.GravConformalFriedmann20261201
#print axioms Manuscript15.GravConformalFriedmann20261201.nullCoord_derivative
#print axioms Manuscript15.GravConformalFriedmann20261201.omega_square
#print axioms Manuscript15.GravConformalFriedmann20261201.radial_null_metric
#print axioms Manuscript15.GravConformalFriedmann20261201.angular_metric
#print axioms Manuscript15.GravConformalFriedmann20261201.omega_origin
#print axioms Manuscript15.GravConformalFriedmann20261201.scalar_charge_conservation
#print axioms Manuscript15.GravConformalFriedmann20261201.scalar_energy_density
#print axioms Manuscript15.GravConformalFriedmann20261201.friedmann_constraint_reduction
#print axioms Manuscript15.GravConformalFriedmann20261201.friedmann_acceleration_reduction
#print axioms Manuscript15.GravConformalFriedmann20261201.euclidean_constraint_polynomial
#print axioms Manuscript15.GravConformalFriedmann20261201.lorentzian_constraint_polynomial
