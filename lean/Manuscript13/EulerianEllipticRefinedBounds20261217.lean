import Manuscript13.EulerianEllipticSensitivity20261217
/-! Sharper modulus sensitivity from the exact angular second moment.
No generic elliptic-integral theorem is reproved. -/
open MeasureTheory Set
namespace Manuscript13.EulerianEllipticRefinedBounds20261217
noncomputable section
open Manuscript13.CrossThroatElliptic20261125
open Manuscript13.EulerianThroatApplications20261216
open Manuscript13.EulerianEllipticSensitivity20261217
def angularMoment (t : ℝ) : ℝ := Real.sin t^2
def modulusDensity (b c t : ℝ) : ℝ := (c^2-b^2)*angularMoment t

theorem angularMoment_nonneg (t : ℝ) : 0≤angularMoment t := sq_nonneg _
theorem angularMoment_le_one (t : ℝ) : angularMoment t≤1 := by
  unfold angularMoment
  nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
theorem angularMoment_integral : (∫ t in (0:ℝ)..(Real.pi/2), angularMoment t)=Real.pi/4 := by
  unfold angularMoment
  rw [integral_sin_sq]
  simp [Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring
theorem modulusDensity_nonneg (b c t : ℝ) (hb : 0≤b) (hbc : b≤c) :
    0≤ modulusDensity b c t := by
  unfold modulusDensity
  apply mul_nonneg _ (angularMoment_nonneg t)
  nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0≤b+c by linarith)]
theorem modulusDensity_integral (b c : ℝ) :
    (∫ t in (0:ℝ)..(Real.pi/2), modulusDensity b c t)=(c^2-b^2)*Real.pi/4 := by
  unfold modulusDensity
  rw [intervalIntegral.integral_const_mul,angularMoment_integral]
  ring
theorem root_le_one (b t : ℝ) : Real.sqrt (radicand b t)≤1 := by
  simpa using Real.sqrt_le_sqrt (radicand_upper b t)
theorem root_product_upper (b c t : ℝ) :
    Real.sqrt (radicand b t)*Real.sqrt (radicand c t)*
      (Real.sqrt (radicand b t)+Real.sqrt (radicand c t))≤2 := by
  have hx := root_le_one b t
  have hy := root_le_one c t
  have hxy : Real.sqrt (radicand b t)*Real.sqrt (radicand c t)≤1 := by
    simpa using mul_le_mul hx hy (Real.sqrt_nonneg _) zero_le_one
  have hs : Real.sqrt (radicand b t)+Real.sqrt (radicand c t)≤2 := by linarith
  have h := mul_le_mul hxy hs (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one
  simpa using h
theorem integrand_lower_increment (b c t : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    modulusDensity b c t/2≤ellipticIntegrand c t-ellipticIntegrand b t := by
  rw [integrand_difference b c t hb hbc hc]
  change modulusDensity b c t/2≤ modulusDensity b c t/_
  have h1 := Real.sqrt_pos.2 (radicand_pos b t hb (hbc.trans_lt hc))
  have h2 := Real.sqrt_pos.2 (radicand_pos c t (hb.trans hbc) hc)
  exact div_le_div_of_nonneg_left (modulusDensity_nonneg b c t hb hbc)
    (mul_pos (mul_pos h1 h2) (add_pos h1 h2)) (root_product_upper b c t)
theorem integrand_upper_increment (b c R t : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticIntegrand c t-ellipticIntegrand b t≤ modulusDensity b c t/(2*complementary R^3) := by
  rw [integrand_difference b c t hb hbc (hcr.trans_lt hR)]
  let d := complementary R
  let x := Real.sqrt (radicand b t)
  let y := Real.sqrt (radicand c t)
  have hd : 0<d := complementary_pos R (hb.trans (hbc.trans hcr)) hR
  have hx : d≤x := root_uniform_lower b R t hb (hbc.trans hcr) hR
  have hy : d≤y := root_uniform_lower c R t (hb.trans hbc) hcr hR
  have hxy : d*d≤x*y := mul_le_mul hx hy hd.le (hd.le.trans hx)
  have hs : 2*d≤x+y := by linarith
  have hden : 2*d^3≤x*y*(x+y) := by
    nlinarith only [mul_le_mul hxy hs (by positivity : 0≤2*d) (mul_nonneg (hd.le.trans hx) (hd.le.trans hy))]
  change modulusDensity b c t/(x*y*(x+y))≤ modulusDensity b c t/(2*d^3)
  exact div_le_div_of_nonneg_left (modulusDensity_nonneg b c t hb hbc) (by positivity) hden
theorem elliptic_lower_increment (b c : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    Real.pi*(c^2-b^2)/8≤ellipticK c-ellipticK b := by
  have hi := (integrand_continuous c (hb.trans hbc) hc).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hj := (integrand_continuous b hb (hbc.trans_lt hc)).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hd : Continuous (fun t => modulusDensity b c t/2) := by unfold modulusDensity angularMoment; fun_prop
  have h : (∫ t in (0:ℝ)..(Real.pi/2), modulusDensity b c t/2)≤
    ∫ t in (0:ℝ)..(Real.pi/2), ellipticIntegrand c t-ellipticIntegrand b t := by
    apply intervalIntegral.integral_mono_on (by positivity) (hd.intervalIntegrable _ _) (hi.sub hj)
    intro t ht
    exact integrand_lower_increment b c t hb hbc hc
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_div,modulusDensity_integral] at h
  unfold ellipticK
  convert h using 1 <;> ring
theorem elliptic_upper_increment (b c R : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticK c-ellipticK b≤Real.pi*(c^2-b^2)/(8*complementary R^3) := by
  have hi := (integrand_continuous c (hb.trans hbc) (hcr.trans_lt hR)).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hj := (integrand_continuous b hb (hbc.trans_lt (hcr.trans_lt hR))).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hd : Continuous (fun t => modulusDensity b c t/(2*complementary R^3)) := by
    unfold modulusDensity angularMoment
    exact ((continuous_const.mul (Real.continuous_sin.pow 2))).div_const _
  have h : (∫ t in (0:ℝ)..(Real.pi/2), ellipticIntegrand c t-ellipticIntegrand b t)≤
    ∫ t in (0:ℝ)..(Real.pi/2), modulusDensity b c t/(2*complementary R^3) := by
    apply intervalIntegral.integral_mono_on (by positivity) (hi.sub hj) (hd.intervalIntegrable _ _)
    intro t ht
    exact integrand_upper_increment b c R t hb hbc hcr hR
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_div,modulusDensity_integral] at h
  unfold ellipticK
  convert h using 1 <;> ring
theorem elliptic_strict_mono (b c : ℝ) (hb : 0≤b) (hbc : b<c) (hc : c<1) :
    ellipticK b<ellipticK c := by
  have h := elliptic_lower_increment b c hb hbc.le hc
  have hp : 0<c^2-b^2 := by nlinarith [mul_pos (sub_pos.mpr hbc) (show 0<c+b by linarith)]
  have h' : 0<Real.pi*(c^2-b^2)/8 := by positivity
  linarith
theorem elliptic_injective_modulus (b c : ℝ) (hb : 0≤b) (hb1 : b<1) (hc : 0≤c) (hc1 : c<1)
    (he : ellipticK b=ellipticK c) : b=c := by
  rcases lt_trichotomy b c with h|h|h
  · exact False.elim ((ne_of_lt (elliptic_strict_mono b c hb h hc1)) he)
  · exact h
  · exact False.elim ((ne_of_lt (elliptic_strict_mono c b hc h hb1)) he.symm)
theorem elliptic_gap_lower (b : ℝ) (hb : 0≤b) (hb1 : b<1) :
    Real.pi*b^2/8≤ellipticK b-Real.pi/2 := by
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,elliptic_zero] using
    elliptic_lower_increment 0 b le_rfl hb hb1
theorem elliptic_gap_upper (b : ℝ) (hb : 0≤b) (hb1 : b<1) :
    ellipticK b-Real.pi/2≤Real.pi*b^2/(8*complementary b^3) := by
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,elliptic_zero] using
    elliptic_upper_increment 0 b b le_rfl hb le_rfl hb1
theorem elliptic_quadratic_bracket (b : ℝ) (hb : 0≤b) (hb1 : b<1) :
    Real.pi/2+Real.pi*b^2/8≤ellipticK b ∧
    ellipticK b≤Real.pi/2+Real.pi*b^2/(8*complementary b^3) := by
  constructor
  · linarith [elliptic_gap_lower b hb hb1]
  · linarith [elliptic_gap_upper b hb hb1]
theorem elliptic_normalized_deficit (b : ℝ) (hb : 0<b) (hb1 : b<1) :
    Real.pi/8≤(ellipticK b-Real.pi/2)/b^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  nlinarith only [elliptic_gap_lower b hb.le hb1]
theorem elliptic_normalized_upper (b : ℝ) (hb : 0<b) (hb1 : b<1) :
    (ellipticK b-Real.pi/2)/b^2≤Real.pi/(8*complementary b^3) := by
  apply (div_le_iff₀ (sq_pos_of_pos hb)).2
  have h := elliptic_gap_upper b hb.le hb1
  convert h using 1 <;> ring
theorem elliptic_modulus_inverse_bound (b c : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    c^2-b^2≤8/Real.pi*(ellipticK c-ellipticK b) := by
  have h := mul_le_mul_of_nonneg_left (elliptic_lower_increment b c hb hbc hc) (show 0≤8/Real.pi by positivity)
  have he : 8/Real.pi*(Real.pi*(c^2-b^2)/8)=c^2-b^2 := by field_simp [Real.pi_ne_zero] <;> ring
  rwa [he] at h
theorem elliptic_refined_lipschitz (b c R : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticK c-ellipticK b≤(Real.pi*R/(4*complementary R^3))*(c-b) := by
  apply (elliptic_upper_increment b c R hb hbc hcr hR).trans
  have hd := complementary_pos R (hb.trans (hbc.trans hcr)) hR
  have he : c^2-b^2≤2*R*(c-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0≤2*R-(c+b) by linarith)]
  calc
    _ ≤ Real.pi*(2*R*(c-b))/(8*complementary R^3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he Real.pi_pos.le) (by positivity)
    _ = _ := by ring
theorem throat_refined_lower (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hb1 : b<1) :
    complementary b*(Real.pi/2+Real.pi*b^2/8)≤ overlap a (complementary b) := by
  rw [overlap,actual_throat_period a b ha hb hb1]
  exact mul_le_mul_of_nonneg_left (elliptic_quadratic_bracket b hb hb1).1 (complementary_pos b hb hb1).le
theorem throat_refined_upper (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hb1 : b<1) :
    overlap a (complementary b)≤complementary b*(Real.pi/2+Real.pi*b^2/(8*complementary b^3)) := by
  rw [overlap,actual_throat_period a b ha hb hb1]
  exact mul_le_mul_of_nonneg_left (elliptic_quadratic_bracket b hb hb1).2 (complementary_pos b hb hb1).le
theorem elliptic_origin_unique (b : ℝ) (hb : 0≤b) (hb1 : b<1) :
    ellipticK b=Real.pi/2 ↔ b=0 := by
  constructor
  · intro h
    apply elliptic_injective_modulus b 0 hb hb1 le_rfl (by norm_num)
    rw [h,elliptic_zero]
  · rintro rfl
    exact elliptic_zero
end
end Manuscript13.EulerianEllipticRefinedBounds20261217
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.angularMoment
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.modulusDensity
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.angularMoment_nonneg
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.angularMoment_le_one
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.angularMoment_integral
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.modulusDensity_nonneg
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.modulusDensity_integral
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.root_le_one
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.root_product_upper
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.integrand_lower_increment
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.integrand_upper_increment
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_lower_increment
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_upper_increment
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_strict_mono
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_injective_modulus
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_gap_lower
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_gap_upper
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_quadratic_bracket
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_normalized_deficit
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_normalized_upper
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_modulus_inverse_bound
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_refined_lipschitz
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.throat_refined_lower
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.throat_refined_upper
#print axioms Manuscript13.EulerianEllipticRefinedBounds20261217.elliptic_origin_unique
