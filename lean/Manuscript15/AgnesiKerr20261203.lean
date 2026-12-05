import Mathlib

noncomputable section
namespace Manuscript15.AgnesiKerr20261203

def agnesi (x : ℝ) : ℝ := 1 / (1+x^2)
def upper (x : ℝ) : ℝ := (1-x^2)/(2*(1+x^2))
def lower (x : ℝ) : ℝ := -upper x
def firstJet (x : ℝ) : ℝ := -2*x/(1+x^2)^2
def secondJet (x : ℝ) : ℝ := 2*(3*x^2-1)/(1+x^2)^3
def cm : ℝ := Real.sqrt (5/2)
def curvature : ℝ := 4/(5*Real.sqrt 5)
def radius : ℝ := 5*Real.sqrt 5/4

theorem denom_pos (x : ℝ) : 0 < 1+x^2 := by positivity

theorem centered_profile (x : ℝ) : upper x = agnesi x - 1/2 := by
  unfold upper agnesi
  field_simp [ne_of_gt (denom_pos x)] <;> ring

theorem complementary_profile (x : ℝ) (hx : x ≠ 0) :
    agnesi x + agnesi (1/x) = 1 := by
  unfold agnesi
  field_simp [hx, ne_of_gt (denom_pos x), ne_of_gt (denom_pos (1/x))] <;> ring

theorem endpoints : upper 1 = 0 ∧ upper (-1) = 0 ∧
    lower 1 = 0 ∧ lower (-1) = 0 := by
  norm_num [upper, lower]

theorem circle_difference (x : ℝ) :
    upper x ^ 2 - (1/4-x^2) = x^4*(2+x^2)/(1+x^2)^2 := by
  unfold upper
  field_simp [ne_of_gt (denom_pos x)] <;> ring

theorem disk_inside_lens (x y : ℝ) (h : x^2+y^2 ≤ 1/4) :
    -1 ≤ x ∧ x ≤ 1 ∧ lower x ≤ y ∧ y ≤ upper x := by
  have hx : x^2 ≤ 1/4 := by nlinarith [sq_nonneg y]
  have hu : 0 ≤ upper x := by
    unfold upper
    exact div_nonneg (by linarith) (by positivity)
  have hd : 0 ≤ x^4*(2+x^2)/(1+x^2)^2 := by positivity
  have he := circle_difference x
  have hy : y^2 ≤ upper x ^ 2 := by linarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · unfold lower
    by_contra! hh
    have ha : 0 < -y - upper x := by linarith
    have hb : 0 < -y + upper x := by linarith
    nlinarith [mul_pos ha hb]
  · by_contra! hh
    have ha : 0 < y-upper x := by linarith
    have hb : 0 < y+upper x := by linarith
    nlinarith [mul_pos ha hb]

theorem first_derivative (x : ℝ) : HasDerivAt upper (firstJet x) x := by
  have hp : HasDerivAt (fun t : ℝ => 1-t^2) (0-2*x) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2) using 1 <;>
      first | rfl | (funext t; rfl) | (simp [Pi.sub_apply, Pi.pow_apply, id_def] <;> ring)
  have hq : HasDerivAt (fun t : ℝ => 2*(1+t^2)) (2*(0+2*x)) x := by
    simpa using ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).const_mul (2:ℝ)
  have h := hp.div hq (show 2*(1+x^2) ≠ 0 by positivity)
  convert h using 1
  · funext t
    rfl
  · unfold firstJet
    field_simp [ne_of_gt (denom_pos x)] <;> ring

theorem second_derivative (x : ℝ) : HasDerivAt firstJet (secondJet x) x := by
  have hp : HasDerivAt (fun t : ℝ => -2*t) (-2:ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (-2:ℝ)
  have hq : HasDerivAt (fun t : ℝ => (1+t^2)^2) (2*(1+x^2)*(2*x)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).pow 2 using 1 <;>
      first | rfl | (funext t; rfl) | (simp [Pi.add_apply, Pi.pow_apply, id_def] <;> ring)
  have h := hp.div hq (show (1+x^2)^2 ≠ 0 by positivity)
  convert h using 1
  · funext t
    rfl
  · unfold secondJet
    field_simp [ne_of_gt (denom_pos x)] <;> ring

theorem endpoint_jets : firstJet 1 = -1/2 ∧ secondJet 1 = 1/2 ∧
    firstJet (-1) = 1/2 ∧ secondJet (-1) = 1/2 := by
  norm_num [firstJet, secondJet]

theorem contact_jets : upper 0 = 1/2 ∧ firstJet 0 = 0 ∧ secondJet 0 = -2 := by
  norm_num [upper, firstJet, secondJet]

theorem radius_reciprocal : radius * curvature = 1 := by
  unfold radius curvature
  field_simp [show Real.sqrt (5:ℝ) ≠ 0 by positivity]

def spin (f : ℝ) : ℝ := 2*f/(1+f^2)
def gap (f : ℝ) : ℝ := (1-f^2)/(1+f^2)
def plusHorizon (M f : ℝ) : ℝ := M*(1+gap f)
def minusHorizon (M f : ℝ) : ℝ := M*(1-gap f)

theorem spin_gap_circle (f : ℝ) : spin f ^ 2 + gap f ^ 2 = 1 := by
  unfold spin gap
  field_simp [ne_of_gt (denom_pos f)] <;> ring

theorem gap_is_sqrt (f : ℝ) (hf : f^2 ≤ 1) :
    Real.sqrt (1-spin f ^ 2) = gap f := by
  have h := spin_gap_circle f
  have hg : 0 ≤ gap f := by
    unfold gap
    exact div_nonneg (sub_nonneg.mpr hf) (by positivity)
  have he : 1-spin f^2 = gap f^2 := by linarith
  rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg hg]

theorem signed_spin_inversion (f : ℝ) (hf : f^2 ≤ 1) :
    spin f / (1+Real.sqrt (1-spin f^2)) = f := by
  rw [gap_is_sqrt f hf]
  unfold spin gap
  have hd := ne_of_gt (denom_pos f)
  have h : 1+(1-f^2)/(1+f^2) = 2/(1+f^2) := by
    field_simp [hd] <;> ring
  rw [h]
  field_simp [hd] <;> ring

theorem outer_horizon (M f : ℝ) (hM : M ≠ 0) :
    plusHorizon M f / (2*M) = agnesi f := by
  unfold plusHorizon gap agnesi
  field_simp [hM, ne_of_gt (denom_pos f)] <;> ring

theorem inner_horizon (M f : ℝ) (hM : M ≠ 0) :
    minusHorizon M f / (2*M) = 1-agnesi f := by
  unfold minusHorizon gap agnesi
  field_simp [hM, ne_of_gt (denom_pos f)] <;> ring

theorem inner_horizon_reciprocal (M f : ℝ) (hM : M ≠ 0) (hf : f ≠ 0) :
    minusHorizon M f / (2*M) = agnesi (1/f) := by
  rw [inner_horizon M f hM]
  linarith [complementary_profile f hf]

theorem horizon_product (M f : ℝ) :
    plusHorizon M f * minusHorizon M f = M^2*spin f^2 := by
  unfold plusHorizon minusHorizon
  nlinarith [congrArg (fun t : ℝ => M^2*t) (spin_gap_circle f)]

theorem horizon_sum (M f : ℝ) :
    plusHorizon M f + minusHorizon M f = 2*M := by
  unfold plusHorizon minusHorizon
  ring

theorem extremal_horizons (M : ℝ) :
    plusHorizon M 1 = M ∧ minusHorizon M 1 = M ∧
    plusHorizon M (-1) = M ∧ minusHorizon M (-1) = M := by
  norm_num [plusHorizon, minusHorizon, gap]

theorem half_spin : spin (1/2) = 4/5 ∧ gap (1/2) = 3/5 := by
  norm_num [spin, gap]

theorem residual_area_arithmetic :
    ((Real.pi-2)-Real.pi/4)/2 = 3*Real.pi/8-1 := by ring

end Manuscript15.AgnesiKerr20261203

#print axioms Manuscript15.AgnesiKerr20261203.denom_pos
#print axioms Manuscript15.AgnesiKerr20261203.centered_profile
#print axioms Manuscript15.AgnesiKerr20261203.complementary_profile
#print axioms Manuscript15.AgnesiKerr20261203.endpoints
#print axioms Manuscript15.AgnesiKerr20261203.circle_difference
#print axioms Manuscript15.AgnesiKerr20261203.disk_inside_lens
#print axioms Manuscript15.AgnesiKerr20261203.first_derivative
#print axioms Manuscript15.AgnesiKerr20261203.second_derivative
#print axioms Manuscript15.AgnesiKerr20261203.endpoint_jets
#print axioms Manuscript15.AgnesiKerr20261203.contact_jets
#print axioms Manuscript15.AgnesiKerr20261203.radius_reciprocal
#print axioms Manuscript15.AgnesiKerr20261203.spin_gap_circle
#print axioms Manuscript15.AgnesiKerr20261203.gap_is_sqrt
#print axioms Manuscript15.AgnesiKerr20261203.signed_spin_inversion
#print axioms Manuscript15.AgnesiKerr20261203.outer_horizon
#print axioms Manuscript15.AgnesiKerr20261203.inner_horizon
#print axioms Manuscript15.AgnesiKerr20261203.inner_horizon_reciprocal
#print axioms Manuscript15.AgnesiKerr20261203.horizon_product
#print axioms Manuscript15.AgnesiKerr20261203.horizon_sum
#print axioms Manuscript15.AgnesiKerr20261203.extremal_horizons
#print axioms Manuscript15.AgnesiKerr20261203.half_spin
#print axioms Manuscript15.AgnesiKerr20261203.residual_area_arithmetic
