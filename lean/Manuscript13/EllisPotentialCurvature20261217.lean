import Manuscript13.EllisOperatorSensitivity20261217
/-! Dimensionless curvature and inflection of the actual Ellis potential. -/
open Set
namespace Manuscript13.EllisPotentialCurvature20261217
noncomputable section
open Manuscript13.EllisFourier20261124 (potential)
def profile (x : ℝ) : ℝ := 1/(1+x^2)^2
def profileSlope (x : ℝ) : ℝ := -4*x/(1+x^2)^3
def profileCurvature (x : ℝ) : ℝ := 4*(5*x^2-1)/(1+x^2)^4
theorem potential_normalized (a x : ℝ) (ha : 0<a) :
    potential a (a*x)=profile x/a^2 := by
  unfold potential profile
  field_simp [ha.ne',show 1+x^2≠0 by positivity,show (a*x)^2+a^2≠0 by positivity] <;> ring
theorem profile_deriv (x : ℝ) : HasDerivAt profile (profileSlope x) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1 <;> simp [id_eq]
  have h' := (hasDerivAt_const x (1:ℝ)).div (h.pow 2) (show (1+x^2)^2 ≠ 0 by positivity)
  convert h' using 1
  · rfl
  · unfold profileSlope
    simp [id_eq]
    field_simp [show 1+x^2≠0 by positivity] <;> ring
theorem slope_deriv (x : ℝ) : HasDerivAt profileSlope (profileCurvature x) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1 <;> simp [id_eq]
  have h' := ((hasDerivAt_id x).const_mul (-4:ℝ)).div (h.pow 3) (show (1+x^2)^3 ≠ 0 by positivity)
  convert h' using 1
  · rfl
  · unfold profileCurvature
    simp [id_eq]
    field_simp [show 1+x^2≠0 by positivity] <;> ring
theorem profile_second_derivative (x : ℝ) : deriv (deriv profile) x=profileCurvature x := by
  have h : deriv profile=profileSlope := funext (fun t => (profile_deriv t).deriv)
  rw [h,(slope_deriv x).deriv]
theorem profile_even (x : ℝ) : profile (-x)=profile x := by simp [profile]
theorem slope_odd (x : ℝ) : profileSlope (-x) = -profileSlope x := by
  simp only [profileSlope,neg_pow_two,mul_neg,neg_div]
theorem curvature_even (x : ℝ) : profileCurvature (-x)=profileCurvature x := by simp [profileCurvature]
theorem slope_zero_iff (x : ℝ) : profileSlope x=0 ↔ x=0 := by
  unfold profileSlope
  rw [div_eq_zero_iff]
  simp [show (1+x^2)^3 ≠ 0 by positivity]
theorem slope_negative (x : ℝ) (hx : 0<x) : profileSlope x<0 := by
  unfold profileSlope
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)
theorem slope_positive (x : ℝ) (hx : x<0) : 0<profileSlope x := by
  unfold profileSlope
  exact div_pos (by linarith) (by positivity)
theorem curvature_zero_iff (x : ℝ) : profileCurvature x=0 ↔ x^2=1/5 := by
  unfold profileCurvature
  rw [div_eq_zero_iff]
  simp only [show (1+x^2)^4 ≠ 0 by positivity,or_false,mul_eq_zero,show (4:ℝ)≠0 by norm_num,false_or]
  constructor <;> intro h <;> linarith
theorem curvature_negative_iff (x : ℝ) : profileCurvature x<0 ↔ x^2<1/5 := by
  unfold profileCurvature
  constructor
  · intro h
    have hh := (div_lt_iff₀ (show 0<(1+x^2)^4 by positivity)).1 h
    linarith
  · intro h
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
theorem curvature_positive_iff (x : ℝ) : 0<profileCurvature x ↔ 1/5<x^2 := by
  unfold profileCurvature
  constructor
  · intro h
    have hh := (lt_div_iff₀ (show 0<(1+x^2)^4 by positivity)).1 h
    linarith
  · intro h
    exact div_pos (by linarith) (by positivity)
theorem inflection_positive : profileCurvature (1/Real.sqrt 5)=0 := by
  apply (curvature_zero_iff _).2
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  norm_num
theorem inflection_negative : profileCurvature (-(1/Real.sqrt 5))=0 := by
  rw [curvature_even,inflection_positive]
theorem profile_at_inflection : profile (1/Real.sqrt 5)=25/36 := by
  unfold profile
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  norm_num
theorem slope_at_inflection : profileSlope (1/Real.sqrt 5)= -125/(54*Real.sqrt 5) := by
  unfold profileSlope
  have h : (1/Real.sqrt 5)^2=1/5 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    norm_num
  rw [h]
  field_simp [show Real.sqrt 5≠0 by positivity] <;> ring
theorem curvature_origin : profileCurvature 0= -4 := by norm_num [profileCurvature]
theorem curvature_lower (x : ℝ) : -4≤profileCurvature x := by
  unfold profileCurvature
  apply (le_div_iff₀ (show 0<(1+x^2)^4 by positivity)).2
  nlinarith [sq_nonneg x,sq_nonneg (x^2),sq_nonneg (x^3),sq_nonneg (x^4)]
theorem curvature_minimum_unique (x : ℝ) : profileCurvature x= -4 ↔ x=0 := by
  constructor
  · intro h
    unfold profileCurvature at h
    have he := (div_eq_iff (show (1+x^2)^4≠0 by positivity)).1 h
    have hz : x^2=0 := by nlinarith [sq_nonneg x,sq_nonneg (x^2),sq_nonneg (x^3),sq_nonneg (x^4)]
    nlinarith
  · rintro rfl
    exact curvature_origin
theorem slope_curvature_identity (x : ℝ) :
    (1+x^2)*profileCurvature x+6*x*profileSlope x= -4*profile x := by
  unfold profileCurvature profileSlope profile
  field_simp [show 1+x^2≠0 by positivity] <;> ring
theorem curvature_at_unit : profileCurvature 1=1 := by norm_num [profileCurvature]
end
end Manuscript13.EllisPotentialCurvature20261217
#print axioms Manuscript13.EllisPotentialCurvature20261217.profile
#print axioms Manuscript13.EllisPotentialCurvature20261217.profileSlope
#print axioms Manuscript13.EllisPotentialCurvature20261217.profileCurvature
#print axioms Manuscript13.EllisPotentialCurvature20261217.potential_normalized
#print axioms Manuscript13.EllisPotentialCurvature20261217.profile_deriv
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_deriv
#print axioms Manuscript13.EllisPotentialCurvature20261217.profile_second_derivative
#print axioms Manuscript13.EllisPotentialCurvature20261217.profile_even
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_odd
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_even
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_zero_iff
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_negative
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_positive
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_zero_iff
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_negative_iff
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_positive_iff
#print axioms Manuscript13.EllisPotentialCurvature20261217.inflection_positive
#print axioms Manuscript13.EllisPotentialCurvature20261217.inflection_negative
#print axioms Manuscript13.EllisPotentialCurvature20261217.profile_at_inflection
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_at_inflection
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_origin
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_lower
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_minimum_unique
#print axioms Manuscript13.EllisPotentialCurvature20261217.slope_curvature_identity
#print axioms Manuscript13.EllisPotentialCurvature20261217.curvature_at_unit
