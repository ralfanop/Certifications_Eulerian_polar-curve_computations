import Mathlib

/-! M15 DEDEKIND_COMPLETE, Proposition ph-wick-shape, Theorem
ph-junction-maxwell, Proposition ph-F-defect, Corollary ph-F-defect-action,
and Proposition ph-F-circular-obstruction.
Explicit coordinate identities and quantitative scalar/fibre bounds;
the integral Green identity and infinite-dimensional functional calculus
are not claimed by this module. -/
noncomputable section
set_option maxHeartbeats 0
namespace Manuscript15.JunctionDefectReduction

def metricNorm (a b : ℂ) : ℝ :=
  Complex.normSq (a-b)+Complex.normSq b
def realPair (a b c d : ℂ) : ℝ :=
  (star (a-b)*(c-d)+star b*d).re
def defect (x : ℝ) : ℝ := 1-4*x^2
def spectralCost (x : ℝ) : ℝ := 1/2-|x|
def circleFrequencySq (x : ℝ) : ℝ := 9/20-x^2

theorem marked_inverse_metric_norm (ar ai br bi : ℝ) :
    ar^2+ai^2-2*(ar*br+ai*bi)+2*(br^2+bi^2)=
    (ar-br)^2+(ai-bi)^2+br^2+bi^2 := by ring

theorem marked_inverse_metric_positive (a b : ℂ) :
    0 ≤ metricNorm a b := by
  unfold metricNorm
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem marked_inverse_metric_zero (a b : ℂ) :
    metricNorm a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    unfold metricNorm at h
    have h1 := Complex.normSq_nonneg (a-b)
    have h2 := Complex.normSq_nonneg b
    have h3 : Complex.normSq (a-b)=0 := by linarith
    have h4 : Complex.normSq b=0 := by linarith
    have hb : b=0 := Complex.normSq_eq_zero.mp h4
    have hab : a-b=0 := Complex.normSq_eq_zero.mp h3
    exact ⟨by simpa [hb] using hab,hb⟩
  · rintro ⟨rfl,rfl⟩
    simp [metricNorm]

theorem lead_cross_terms_cancel (a b c d p q r s : ℝ) :
    ((a+c)*(a-c)+(b+d)*(b-d))
      + ((p+r)*(p-r)+(q+s)*(q-s)) =
    (a^2+b^2+p^2+q^2)-(c^2+d^2+r^2+s^2) := by ring

theorem marked_left_boundary (ω ar ai br bi cr ci dr di : ℝ) :
    -ω*((ar+cr-br-dr)*(ar-cr-br+dr)
      +(ai+ci-bi-di)*(ai-ci-bi+di)
      +(br+dr)*(br-dr)+(bi+di)*(bi-di)) =
    -ω*((ar-br)^2+(ai-bi)^2+br^2+bi^2
      -((cr-dr)^2+(ci-di)^2+dr^2+di^2)) := by ring

theorem lapse_inverse_real_part (u v : ℝ) (h : u^2+v^2=1) :
    u/(u^2+v^2)=u := by rw [h,div_one]

theorem wick_linear_imaginary_obstruction (x : ℝ)
    (h : (Complex.I*(x:ℂ)).im=0) : x=0 := by
  simpa [Complex.mul_im] using h

theorem junction_density_strict (c ω p q : ℝ)
    (hc : 0 < c) (hω : 0 < ω) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < c*(p+ω^2*q) := by
  exact mul_pos hc (add_pos_of_nonneg_of_pos hp (mul_pos (pow_pos hω _) hq))

theorem outgoing_homogeneous_unique_norm (ω R T E : ℝ)
    (hω : 0 < ω) (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (h : ω*(0-R-T)=E) :
    R=0 ∧ T=0 ∧ E=0 := by
  have hh : 0 ≤ ω*(R+T) := mul_nonneg hω.le (add_nonneg hR hT)
  have hs : ω*(R+T)=0 := by nlinarith
  have hs' : R+T=0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt hω)
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem junction_flux_deficit (ω I R T E : ℝ) (hω : 0 < ω)
    (hE : 0 < E) (h : ω*(I-R-T)=E) :
    R+T<I := by
  have hp : 0 < ω*(I-R-T) := by rw [h]; exact hE
  have hd : 0 < I-R-T := by
    by_contra hn
    have hnp : I-R-T ≤ 0 := by linarith
    have hh := mul_nonpos_of_nonneg_of_nonpos hω.le hnp
    linarith
  linarith

theorem junction_transmitted_strict (ω I R T E : ℝ) (hω : 0 < ω)
    (hR : 0 ≤ R) (hE : 0 < E) (h : ω*(I-R-T)=E) :
    T<I := by linarith [junction_flux_deficit ω I R T E hω hE h]

theorem defect_nonnegative (x : ℝ) (hx : |x| ≤ 1/2) :
    0 ≤ defect x := by
  unfold defect
  have ha := abs_le.mp hx
  nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 1/2+x by linarith)]

theorem defect_strict_interior (x : ℝ) (hx : |x| < 1/2) :
    0 < defect x := by
  unfold defect
  have ha := abs_lt.mp hx
  nlinarith [mul_pos (show 0 < 1/2-x by linarith) (show 0 < 1/2+x by linarith)]

theorem defect_zero_endpoints (x : ℝ) :
    defect x=0 ↔ x=1/2 ∨ x= -1/2 := by
  unfold defect
  constructor
  · intro h
    have hp : (x-1/2)*(x+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem curvature_defect_coefficient (A J Y : ℂ) :
    (J-Y)+(-4*A^2*J+Y)=J*(1-4*A^2) := by ring

theorem spectral_cost_from_defect (x : ℝ) :
    (1-Real.sqrt (1-defect x))/2=spectralCost x := by
  unfold defect spectralCost
  rw [show 1-(1-4*x^2)= (2*x)^2 by ring,Real.sqrt_sq_eq_abs,abs_mul]
  norm_num <;> ring

theorem spectral_cost_strict (x : ℝ) (hx : |x|<1/2) :
    0<spectralCost x := by unfold spectralCost; linarith

theorem circle_frequency_gap (x : ℝ) (hx : |x|≤1/2) :
    1/5≤circleFrequencySq x := by
  have hd := defect_nonnegative x hx
  unfold defect at hd
  unfold circleFrequencySq
  linarith

theorem circle_inverse_frequency_bound (x : ℝ) (hx : |x|≤1/2) :
    1/Real.sqrt (circleFrequencySq x) ≤ Real.sqrt 5 := by
  have hgap := circle_frequency_gap x hx
  have hroot : 0 < Real.sqrt (circleFrequencySq x) :=
    Real.sqrt_pos.2 (by linarith)
  apply (div_le_iff₀ hroot).2
  have h : Real.sqrt (1/5) ≤ Real.sqrt (circleFrequencySq x) := Real.sqrt_le_sqrt hgap
  have hp := Real.sqrt_nonneg (1/5:ℝ)
  have h5 := Real.sqrt_pos.2 (by norm_num : 0 < (5:ℝ))
  have hp' : Real.sqrt 5*Real.sqrt (1/5)=1 := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (5:ℝ))]
    norm_num
  calc
    1 = Real.sqrt 5*Real.sqrt (1/5) := hp'.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h h5.le

theorem circle_frequency_orientation (x κ : ℝ) :
    x^2-(-κ)^2/4=x^2-κ^2/4 := by ring

theorem normalised_spectral_evolution_scalar (t x : ℝ) :
    Real.exp (-t*spectralCost x)=Real.exp (-t/2)*Real.exp (t*|x|) := by
  unfold spectralCost
  rw [← Real.exp_add]
  congr 1
  ring

theorem interior_mass_no_concentration (c C M N M' N' : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    (hN' : 0 < N') (hlo : c*M ≤ M') (hhi : N' ≤ C*N) :
    0<c*M/(C*N) ∧ c*M/(C*N)≤M'/N' := by
  have hd : 0 < C*N := mul_pos hC hN
  have hp : 0 < c*M := mul_pos hc hM
  have hM' : 0 < M' := lt_of_lt_of_le hp hlo
  refine ⟨div_pos hp hd,?_⟩
  apply (div_le_div_iff₀ hd hN').2
  calc
    c*M*N' ≤ M'*N' := mul_le_mul_of_nonneg_right hlo hN'.le
    _ ≤ M'*(C*N) := mul_le_mul_of_nonneg_left hhi hM'.le

end Manuscript15.JunctionDefectReduction
#print axioms Manuscript15.JunctionDefectReduction.marked_inverse_metric_norm
#print axioms Manuscript15.JunctionDefectReduction.marked_inverse_metric_positive
#print axioms Manuscript15.JunctionDefectReduction.marked_inverse_metric_zero
#print axioms Manuscript15.JunctionDefectReduction.lead_cross_terms_cancel
#print axioms Manuscript15.JunctionDefectReduction.marked_left_boundary
#print axioms Manuscript15.JunctionDefectReduction.lapse_inverse_real_part
#print axioms Manuscript15.JunctionDefectReduction.wick_linear_imaginary_obstruction
#print axioms Manuscript15.JunctionDefectReduction.junction_density_strict
#print axioms Manuscript15.JunctionDefectReduction.outgoing_homogeneous_unique_norm
#print axioms Manuscript15.JunctionDefectReduction.junction_flux_deficit
#print axioms Manuscript15.JunctionDefectReduction.junction_transmitted_strict
#print axioms Manuscript15.JunctionDefectReduction.defect_nonnegative
#print axioms Manuscript15.JunctionDefectReduction.defect_strict_interior
#print axioms Manuscript15.JunctionDefectReduction.defect_zero_endpoints
#print axioms Manuscript15.JunctionDefectReduction.curvature_defect_coefficient
#print axioms Manuscript15.JunctionDefectReduction.spectral_cost_from_defect
#print axioms Manuscript15.JunctionDefectReduction.spectral_cost_strict
#print axioms Manuscript15.JunctionDefectReduction.circle_frequency_gap
#print axioms Manuscript15.JunctionDefectReduction.circle_inverse_frequency_bound
#print axioms Manuscript15.JunctionDefectReduction.circle_frequency_orientation
#print axioms Manuscript15.JunctionDefectReduction.normalised_spectral_evolution_scalar
#print axioms Manuscript15.JunctionDefectReduction.interior_mass_no_concentration
