import Mathlib

noncomputable section
open Polynomial
open scoped BigOperators
namespace Manuscript15.EulerianOctant20261203

/-- Iterated signed difference of a finite coefficient row. -/
def row {R : Type*} [CommRing R] (p : R[X]) : ℕ → R[X]
  | 0 => p
  | k+1 => (X-1)*row p k

theorem row_factor {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    row p k = (X-1)^k*p := by
  induction k with
  | zero => simp [row]
  | succ k ih => rw [row, ih, pow_succ]; ring

theorem row_zero_coefficient {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (row p (k+1)).coeff 0 = -(row p k).coeff 0 := by
  rw [row, sub_mul, coeff_sub, coeff_X_mul_zero, one_mul, zero_sub]

theorem row_difference {R : Type*} [CommRing R] (p : R[X]) (j k : ℕ) :
    (row p (k+1)).coeff (j+1) =
      (row p k).coeff j - (row p k).coeff (j+1) := by
  rw [row, sub_mul, coeff_sub, coeff_X_mul, one_mul]

theorem row_eval {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) (z : R) :
    (row p k).eval z = (z-1)^k*p.eval z := by
  rw [row_factor]
  simp

theorem row_mass_zero {R : Type*} [CommRing R] (p : R[X]) {k : ℕ} (hk : k ≠ 0) :
    (row p k).eval 1 = 0 := by
  rw [row_eval, sub_self, zero_pow hk, zero_mul]

/-- Algebraic centred transform, with the centring factors made explicit.
The trigonometric identification of q*(z-1) is a separate analytic step. -/
theorem centred_row_factor (p : ℂ[X]) (k : ℕ) (z q c : ℂ) :
    c*q^k*(row p k).eval z = (q*(z-1))^k*(c*p.eval z) := by
  rw [row_eval, mul_pow]
  ring

def agnesi (x : ℝ) : ℝ := 1/(1+x^2)

theorem agnesi_continuous : Continuous agnesi := by
  unfold agnesi
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

theorem agnesi_pos (x : ℝ) : 0 < agnesi x := by
  unfold agnesi
  positivity

theorem agnesi_le_one (x : ℝ) : agnesi x ≤ 1 := by
  unfold agnesi
  apply (div_le_iff₀ (show 0 < 1+x^2 by positivity)).2
  nlinarith [sq_nonneg x]

def discreteSymbol (h theta : ℝ) : ℝ :=
  1/(1+4/h^2*Real.sin (h*theta/2)^2)

theorem discrete_symbol_agnesi (h theta : ℝ) :
    discreteSymbol h theta = agnesi (2*Real.sin (h*theta/2)/h) := by
  unfold discreteSymbol agnesi
  congr 1
  rw [div_pow, mul_pow]
  ring

/-- Continuity transfers convergence of the discrete derivative multiplier
to the resolvent. This does not assume the desired resolvent convergence. -/
theorem resolvent_from_multiplier {ι : Type*} {l : Filter ι}
    (m : ι → ℝ) (theta : ℝ) (hm : Filter.Tendsto m l (nhds theta)) :
    Filter.Tendsto (fun x => agnesi (m x)) l (nhds (agnesi theta)) :=
  (agnesi_continuous.continuousAt.tendsto).comp hm

/-- Unit-speed meridian determinant for the derivatives in (452). -/
theorem meridian_signed_curvature (a p q v : ℝ) (ha : a ≠ 0)
    (h : v^2+q^2=1) :
    v*(-p*q*v/a)-q*(p*q^2/a) = -p*q/a := by
  field_simp [ha]
  linear_combination -p*q*h

theorem meridian_radius_product (a p q C : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : a ≠ 0) :
    (a/(p*q))*(C*p*q/a)=C := by
  field_simp [hp,hq,ha]

theorem genus_arithmetic (g : ℤ) (h : 2*g-2 = -6+3*(3-1)) : g=1 := by
  omega

end Manuscript15.EulerianOctant20261203

#print axioms Manuscript15.EulerianOctant20261203.row_factor
#print axioms Manuscript15.EulerianOctant20261203.row_zero_coefficient
#print axioms Manuscript15.EulerianOctant20261203.row_difference
#print axioms Manuscript15.EulerianOctant20261203.row_eval
#print axioms Manuscript15.EulerianOctant20261203.row_mass_zero
#print axioms Manuscript15.EulerianOctant20261203.centred_row_factor
#print axioms Manuscript15.EulerianOctant20261203.agnesi_continuous
#print axioms Manuscript15.EulerianOctant20261203.agnesi_pos
#print axioms Manuscript15.EulerianOctant20261203.agnesi_le_one
#print axioms Manuscript15.EulerianOctant20261203.discrete_symbol_agnesi
#print axioms Manuscript15.EulerianOctant20261203.resolvent_from_multiplier
#print axioms Manuscript15.EulerianOctant20261203.meridian_signed_curvature
#print axioms Manuscript15.EulerianOctant20261203.meridian_radius_product
#print axioms Manuscript15.EulerianOctant20261203.genus_arithmetic
