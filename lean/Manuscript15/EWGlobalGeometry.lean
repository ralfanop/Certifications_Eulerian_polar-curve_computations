import Mathlib
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.EWGlobalGeometry
def weight (u : ℝ) := if u=0 then 1 else 2*Real.sinh (u/2)/u
def h (j : ℕ) (u : ℝ) := 1+u^2/2*(weight u)^(2*j)
theorem throat (j : ℕ) : h j 0=1 := by simp [h]
theorem even_weight (u : ℝ) : weight (-u)=weight u := by
  by_cases hu : u=0
  · simp [hu]
  · simp [weight,hu,neg_div,Real.sinh_neg,div_neg]
theorem even_profile (j : ℕ) (u : ℝ) : h j (-u)=h j u := by
  simp [h,even_weight]
theorem profile_lower (j : ℕ) (u : ℝ) : 1 ≤ h j u := by
  unfold h
  have hn : 0 ≤ (weight u)^(2*j) := by rw [pow_mul]; positivity
  linarith [mul_nonneg (show 0 ≤ u^2/2 by positivity) hn]
theorem first_profile (u : ℝ) : h 1 u=Real.cosh u := by
  by_cases hu : u=0
  · simp [hu,h]
  · have hc := Real.cosh_two_mul (x:=u/2)
    rw [show 2*(u/2)=u by ring] at hc
    have hs := Real.cosh_sq_sub_sinh_sq (u/2)
    simp [h,weight,hu]
    field_simp [hu]
    nlinarith
def properSlope (p : ℝ) := p/Real.sqrt (1+p^2)
theorem slope_square (p : ℝ) : 1-properSlope p^2=1/(1+p^2) := by
  have hp : 0 < 1+p^2 := by positivity
  unfold properSlope
  rw [div_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne']
  <;> ring
theorem slope_subunit (p : ℝ) : |properSlope p| < 1 := by
  have h := slope_square p
  have hp : 0 < 1/(1+p^2) := by positivity
  have ha := abs_nonneg (properSlope p)
  nlinarith [sq_abs (properSlope p)]
theorem radial_derivative (a p q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    0 < q/(a*(1+p^2)^2) := by positivity
theorem first_member_radius (a u : ℝ) :
    (a*Real.cosh u)^2=a^2+(a*Real.sinh u)^2 := by
  nlinarith [congrArg (fun x : ℝ => a^2*x) (Real.cosh_sq_sub_sinh_sq u)]
theorem mass_aspect (a H p : ℝ) :
    (a*H)/2*(1-properSlope p^2) = a*H/(2*(1+p^2)) := by
  rw [slope_square]
  have hp : 0 < 1+p^2 := by positivity
  field_simp [hp.ne']
  <;> ring
end Manuscript15.EWGlobalGeometry
#print axioms Manuscript15.EWGlobalGeometry.throat
#print axioms Manuscript15.EWGlobalGeometry.even_weight
#print axioms Manuscript15.EWGlobalGeometry.even_profile
#print axioms Manuscript15.EWGlobalGeometry.profile_lower
#print axioms Manuscript15.EWGlobalGeometry.first_profile
#print axioms Manuscript15.EWGlobalGeometry.slope_square
#print axioms Manuscript15.EWGlobalGeometry.slope_subunit
#print axioms Manuscript15.EWGlobalGeometry.radial_derivative
#print axioms Manuscript15.EWGlobalGeometry.first_member_radius
#print axioms Manuscript15.EWGlobalGeometry.mass_aspect
