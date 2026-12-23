import Mathlib
/- M15 PHYSICS v3, 448 pp. SHA-256 of 15.tex
ca4748c86d82851fc2b032d4da920acffc68d3c133584c277bd497e30ba1305d
Propositions 8.8 and 19.1, Corollary 19.2. Substitution x = c tan t, c² = 1-b².
The integral K uses the modulus convention, with endpoints omitted (null sets).
-/
open MeasureTheory Filter Set Topology Real
noncomputable section
namespace EllipticRay

def Q (c x : ℝ) := 1 / √((1+x^2)*(c^2+x^2))
def J (b t : ℝ) := 1 / √(1-b^2*sin t ^ 2)
def K (b : ℝ) := ∫ t in Ioo 0 (π/2), J b t
def arc (c t : ℝ) := c * tan t
def jac (c t : ℝ) := c * (1 / cos t ^ 2)

variable {b c : ℝ}

theorem continuous_Q (hc : 0 < c) : Continuous (Q c) := by
  unfold Q
  apply continuous_const.div
  · fun_prop
  · intro x; positivity

theorem continuous_J (hc : 0 < c) (h : c^2 = 1-b^2) : Continuous (J b) := by
  unfold J
  apply continuous_const.div
  · fun_prop
  · intro t
    apply (sqrt_pos.2 _).ne'
    have ht : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
    nlinarith [mul_le_of_le_one_right (sq_nonneg b) ht, sq_pos_of_pos hc]

theorem arc_image (hc : 0 < c) : arc c '' Ioo 0 (π/2) = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos hc (tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2)
  · intro hx
    refine ⟨arctan (x/c), ⟨arctan_pos.mpr (div_pos hx hc), arctan_lt_pi_div_two _⟩, ?_⟩
    unfold arc
    rw [tan_arctan, mul_div_cancel₀ _ hc.ne']

theorem arc_inj (hc : 0 < c) : InjOn (arc c) (Ioo 0 (π/2)) := by
  intro x hx y hy he
  have e : tan x = tan y := mul_left_cancel₀ hc.ne' he
  rw [← arctan_tan (by linarith [hx.1, pi_pos] : -(π/2) < x) hx.2, e,
    arctan_tan (by linarith [hy.1, pi_pos] : -(π/2) < y) hy.2]

theorem arc_deriv (c : ℝ) (t : ℝ) (ht : t ∈ Ioo 0 (π/2)) :
    HasDerivWithinAt (arc c) (jac c t) (Ioo 0 (π/2)) t := by
  have hp := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos], ht.2⟩)
  exact ((hasDerivAt_tan hp.ne').const_mul c).hasDerivWithinAt

theorem transformed (hc : 0 < c) (h : c^2 = 1-b^2) {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    |jac c t| • Q c (arc c t) = J b t := by
  have hp := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos], ht.2⟩)
  have hj : 0 < jac c t := by unfold jac; positivity
  have e1 : 1+(arc c t)^2 = (1-b^2*sin t ^ 2) / cos t ^ 2 := by
    unfold arc
    rw [tan_eq_sin_div_cos, mul_pow, h, div_pow]
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  have e2 : c^2+(arc c t)^2 = c^2 / cos t ^ 2 := by
    unfold arc
    rw [tan_eq_sin_div_cos, mul_pow, div_pow]
    field_simp
    nlinarith [sin_sq_add_cos_sq t, congrArg (fun z : ℝ => c^2*z) (sin_sq_add_cos_sq t)]
  have eq : (1+(arc c t)^2)*(c^2+(arc c t)^2) = (jac c t)^2*(1-b^2*sin t ^ 2) := by
    rw [e1,e2]; unfold jac; ring
  unfold Q J
  rw [smul_eq_mul, abs_of_pos hj, eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hj.le,
    ← mul_div_assoc, mul_div_mul_left _ _ hj.ne']

theorem ray_integrable (hc : 0 < c) (h : c^2 = 1-b^2) : IntegrableOn (Q c) (Ioi 0) := by
  rw [← arc_image hc, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (arc_deriv c) (arc_inj hc)]
  apply ((continuous_J hc h).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
  intro t ht
  exact (transformed hc h ht).symm

theorem ray_period (hc : 0 < c) (h : c^2 = 1-b^2) :
    (∫ x in Ioi 0, Q c x) = K b := by
  rw [← arc_image hc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (arc_deriv c) (arc_inj hc)]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => transformed hc h ht)

def orbit (b c u : ℝ) := ∫ x in (0:ℝ)..u, b * Q c x

theorem orbit_zero (b c : ℝ) : orbit b c 0 = 0 := by simp [orbit]

theorem orbit_deriv (b : ℝ) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (orbit b c) (b * Q c x) x := by
  have hf : Continuous (fun y => b * Q c y) := continuous_const.mul (continuous_Q hc)
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem orbit_unique (b : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (b * Q c x) x) : f = orbit b c := by
  funext u
  have hf : Continuous (fun y => b * Q c y) := continuous_const.mul (continuous_Q hc)
  unfold orbit
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hf.intervalIntegrable 0 u), h0, sub_zero]

theorem orbit_limit (hc : 0 < c) (h : c^2 = 1-b^2) :
    Tendsto (orbit b c) atTop (𝓝 (b * K b)) := by
  have hi : Integrable (Q c) (volume.restrict (Ioi 0)) := ray_integrable hc h
  have hf : IntegrableOn (fun x => b * Q c x) (Ioi 0) := hi.const_mul b
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
  rw [integral_const_mul, ray_period hc h] at ht
  exact ht

end EllipticRay

#print axioms EllipticRay.continuous_Q
#print axioms EllipticRay.continuous_J
#print axioms EllipticRay.arc_image
#print axioms EllipticRay.arc_inj
#print axioms EllipticRay.arc_deriv
#print axioms EllipticRay.transformed
#print axioms EllipticRay.ray_integrable
#print axioms EllipticRay.ray_period
#print axioms EllipticRay.orbit_zero
#print axioms EllipticRay.orbit_deriv
#print axioms EllipticRay.orbit_unique
#print axioms EllipticRay.orbit_limit
