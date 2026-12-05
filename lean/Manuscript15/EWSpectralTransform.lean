import Mathlib
noncomputable section
open MeasureTheory Finset
open scoped Interval
namespace Manuscript15.EWSpectralTransform
theorem log_det_finite {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ lam i) :
    ∏ i ∈ s, (1+lam i) ≤ Real.exp (∑ i ∈ s, lam i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Real.exp_add]
    have hi0 := h i (Finset.mem_insert_self _ _)
    apply mul_le_mul
    · linarith [Real.add_one_le_exp (lam i)]
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    · exact Finset.prod_nonneg fun j hj => by linarith [h j (Finset.mem_insert_of_mem hj)]
    · positivity
theorem trace_exponential_bound (I a η : ℝ) (ha : 0 < a) (hη : 0 < η) (hI : I < 2/a) :
    Real.exp (I/(2*η)) < Real.exp (1/(a*η)) := by
  apply Real.exp_lt_exp.mpr
  have hh : (2/a)/(2*η)=1/(a*η) := by field_simp [ha.ne',hη.ne'] <;> ring
  rw [← hh]
  exact div_lt_div_of_pos_right hI (by positivity)
theorem transform_derivative (V : ℝ → ℝ) (hV : Continuous V) (p : ℝ) :
    HasDerivAt (fun x => ∫ q in 0..x,V q) (V p) p := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hV.intervalIntegrable _ _) hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
theorem transform_unique (V W E : ℝ → ℝ) (hV : Continuous V) (hW : Continuous W)
    (h1 : ∀ p, p*E p=∫ q in 0..p,V q)
    (h2 : ∀ p, p*E p=∫ q in 0..p,W q) : V=W := by
  have he : (fun p => ∫ q in 0..p,V q)=(fun p => ∫ q in 0..p,W q) := by
    funext p
    exact (h1 p).symm.trans (h2 p)
  funext p
  have hh := transform_derivative V hV p
  rw [he] at hh
  exact hh.unique (transform_derivative W hW p)
theorem slope_comparison (y yp w : ℝ) (hy : y ≠ 0) (hw : 1 < w)
    (h : 1+y^2 < w) (h' : w ≤ 4*yp^2) :
    (4*y*yp)^2>(1+2*y^2)^2-1 := by
  have hh := mul_pos (sq_pos_of_ne_zero hy) (show 0 < 4*yp^2-(1+y^2) by linarith)
  nlinarith
theorem transmission_bounds (a J : ℝ) (ha : 0 < a) (hJ : 2/a < J) (hJ' : J < Real.pi/a) :
    4/Real.pi^2 < 4/(a^2*J^2) ∧ 4/(a^2*J^2) < 1 := by
  have h0 : 0 < a*J := by
    have h := (div_lt_iff₀ ha).mp hJ
    nlinarith
  have h1 := (div_lt_iff₀ ha).mp hJ
  have h2 := (lt_div_iff₀ ha).mp hJ'
  have h3 : a^2*J^2 < Real.pi^2 := by
    nlinarith [mul_pos (show 0 < Real.pi-a*J by linarith [mul_comm J a]) (show 0 < Real.pi+a*J by positivity)]
  have h4 : 4 < a^2*J^2 := by
    nlinarith [mul_pos (show 0 < a*J-2 by linarith [mul_comm J a]) (show 0 < a*J+2 by positivity)]
  constructor
  · exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  · exact (div_lt_iff₀ (by positivity)).2 (by linarith)
end Manuscript15.EWSpectralTransform
#print axioms Manuscript15.EWSpectralTransform.log_det_finite
#print axioms Manuscript15.EWSpectralTransform.trace_exponential_bound
#print axioms Manuscript15.EWSpectralTransform.transform_derivative
#print axioms Manuscript15.EWSpectralTransform.transform_unique
#print axioms Manuscript15.EWSpectralTransform.slope_comparison
#print axioms Manuscript15.EWSpectralTransform.transmission_bounds
