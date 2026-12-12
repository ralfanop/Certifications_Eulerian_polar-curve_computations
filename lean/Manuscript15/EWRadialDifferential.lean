import Mathlib
noncomputable section
open MeasureTheory
open scoped Interval
namespace Manuscript15.EWRadialDifferential
def slope (p : ℝ) := p/Real.sqrt (1+p^2)
theorem slope_derivative (p : ℝ) :
    HasDerivAt slope (1/(Real.sqrt (1+p^2))^3) p := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs := ((hasDerivAt_const p (1:ℝ)).add ((hasDerivAt_id p).pow 2)).sqrt hpos.ne'
  unfold slope
  convert (hasDerivAt_id p).div hs (Real.sqrt_ne_zero'.mpr hpos) using 1
  · funext t; rfl
  · simp
    have hs2 := Real.sq_sqrt hpos.le
    field_simp [Real.sqrt_ne_zero'.mpr hpos]
    nlinarith
def distance (a : ℝ) (p : ℝ → ℝ) (u : ℝ) := a*∫ x in 0..u,Real.sqrt (1+p x^2)
theorem distance_derivative (a : ℝ) (p : ℝ → ℝ) (hp : Continuous p) (u : ℝ) :
    HasDerivAt (distance a p) (a*Real.sqrt (1+p u^2)) u := by
  have hc : Continuous (fun x => Real.sqrt (1+p x^2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul a
theorem distance_lower (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ) (hp : Continuous p) (u : ℝ) :
    a ≤ deriv (distance a p) u := by
  rw [(distance_derivative a p hp u).deriv]
  have hs : 1 ≤ Real.sqrt (1+p u^2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1+p u^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p u)])
  nlinarith [mul_le_mul_of_nonneg_left hs ha.le]
theorem distance_strictMono (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ) (hp : Continuous p) :
    StrictMono (distance a p) := by
  apply strictMono_of_deriv_pos
  intro u
  exact ha.trans_le (distance_lower a ha p hp u)
theorem radial_chain (a : ℝ) (ha : 0 < a) (h p : ℝ → ℝ) (u : ℝ)
    (hh : HasDerivAt h (p u) u) (dp : ℝ)
    (hp : HasDerivAt p dp u) :
    HasDerivAt (fun x => slope (p x)) (dp/(Real.sqrt (1+p u^2))^3) u := by
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
    (slope_derivative (p u)).comp u hp
theorem curvature_quotient (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) :
    1/((a*h)^2*(1+p^2))-q/(a*(1+p^2)^2)/(a*h) =
      (1+p^2-h*q)/(a^2*h^2*(1+p^2)^2) := by
  have hp : 0 < 1+p^2 := by positivity
  field_simp [ha.ne',hh.ne',hp.ne']
  <;> ring
theorem radial_potential_pos (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) (hq : 0 < q) :
    0 < q/(a*(1+p^2)^2)/(a*h) := by positivity
end Manuscript15.EWRadialDifferential
#print axioms Manuscript15.EWRadialDifferential.slope_derivative
#print axioms Manuscript15.EWRadialDifferential.distance_derivative
#print axioms Manuscript15.EWRadialDifferential.distance_lower
#print axioms Manuscript15.EWRadialDifferential.distance_strictMono
#print axioms Manuscript15.EWRadialDifferential.radial_chain
#print axioms Manuscript15.EWRadialDifferential.curvature_quotient
#print axioms Manuscript15.EWRadialDifferential.radial_potential_pos
