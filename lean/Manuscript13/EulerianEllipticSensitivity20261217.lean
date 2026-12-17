import Manuscript13.EulerianThroatApplications20261216
/-! Modulus dependence of the concrete elliptic integral in the Eulerian
cross-throat formula, including uniform bounds away from the singular endpoint. -/
open MeasureTheory Set
namespace Manuscript13.EulerianEllipticSensitivity20261217
noncomputable section
open Manuscript13.CrossThroatElliptic20261125
open Manuscript13.EulerianThroatApplications20261216

def radicand (b t : ℝ) : ℝ := 1-b^2*Real.sin t^2

theorem radicand_lower (b t : ℝ) : 1-b^2≤radicand b t := by
  unfold radicand
  have h : Real.sin t^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h)]

theorem radicand_upper (b t : ℝ) : radicand b t≤1 := by
  unfold radicand
  nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (Real.sin t))]

theorem radicand_pos (b t : ℝ) (hb : 0≤b) (hb1 : b<1) : 0<radicand b t := by
  have h : 0<1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb1) (show 0<1+b by linarith)]
  exact h.trans_le (radicand_lower b t)

theorem radicand_order (b c t : ℝ) (hb : 0≤b) (h : b≤c) :
    radicand c t≤radicand b t := by
  unfold radicand
  have he : b^2≤c^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤c+b by linarith)]
  nlinarith [mul_nonneg (sq_nonneg (Real.sin t)) (sub_nonneg.mpr he)]

theorem integrand_radicand (b t : ℝ) : ellipticIntegrand b t=1/Real.sqrt (radicand b t) := rfl

theorem integrand_pos (b t : ℝ) (hb : 0≤b) (hb1 : b<1) : 0<ellipticIntegrand b t := by
  rw [integrand_radicand]
  exact one_div_pos.mpr (Real.sqrt_pos.2 (radicand_pos b t hb hb1))

theorem integrand_lower (b t : ℝ) (hb : 0≤b) (hb1 : b<1) : 1≤ellipticIntegrand b t := by
  rw [integrand_radicand]
  have h : Real.sqrt (radicand b t)≤1 := by
    simpa using Real.sqrt_le_sqrt (radicand_upper b t)
  exact (le_div_iff₀ (Real.sqrt_pos.2 (radicand_pos b t hb hb1))).2 (by simpa using h)

theorem integrand_upper (b t : ℝ) (hb : 0≤b) (hb1 : b<1) :
    ellipticIntegrand b t≤1/complementary b := by
  rw [integrand_radicand]
  apply one_div_le_one_div_of_le (complementary_pos b hb hb1)
  exact Real.sqrt_le_sqrt (radicand_lower b t)

theorem integrand_mono (b c t : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    ellipticIntegrand b t≤ellipticIntegrand c t := by
  simp only [integrand_radicand]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (radicand_pos c t (hb.trans hbc) hc))
    (Real.sqrt_le_sqrt (radicand_order b c t hb hbc))

theorem integrand_continuous (b : ℝ) (hb : 0≤b) (hb1 : b<1) :
    Continuous (ellipticIntegrand b) := by
  unfold ellipticIntegrand
  exact continuous_const.div (by fun_prop) (fun t => (Real.sqrt_pos.2 (radicand_pos b t hb hb1)).ne')

theorem elliptic_mono_modulus (b c : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    ellipticK b≤ellipticK c := by
  unfold ellipticK
  apply intervalIntegral.integral_mono_on (by positivity)
    ((integrand_continuous b hb (hbc.trans_lt hc)).intervalIntegrable _ _)
    ((integrand_continuous c (hb.trans hbc) hc).intervalIntegrable _ _)
  intro t ht
  exact integrand_mono b c t hb hbc hc

theorem integrand_origin (b : ℝ) : ellipticIntegrand b 0=1 := by simp [ellipticIntegrand]

theorem integrand_endpoint (b : ℝ) : ellipticIntegrand b (Real.pi/2)=1/complementary b := by
  simp [ellipticIntegrand,complementary,Real.sin_pi_div_two]

theorem integrand_modulus_zero (t : ℝ) : ellipticIntegrand 0 t=1 := by simp [ellipticIntegrand]

theorem elliptic_zero : ellipticK 0=Real.pi/2 := by simp [ellipticK,integrand_modulus_zero]

theorem radicand_difference (b c t : ℝ) :
    radicand b t-radicand c t=(c^2-b^2)*Real.sin t^2 := by
  unfold radicand
  ring

theorem integrand_difference (b c t : ℝ) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    ellipticIntegrand c t-ellipticIntegrand b t=
      ((c^2-b^2)*Real.sin t^2)/
      (Real.sqrt (radicand b t)*Real.sqrt (radicand c t)*
        (Real.sqrt (radicand b t)+Real.sqrt (radicand c t))) := by
  have hB := Real.sqrt_pos.2 (radicand_pos b t hb (hbc.trans_lt hc))
  have hC := Real.sqrt_pos.2 (radicand_pos c t (hb.trans hbc) hc)
  have hS : 0<Real.sqrt (radicand b t)+Real.sqrt (radicand c t) := add_pos hB hC
  rw [integrand_radicand,integrand_radicand,← radicand_difference b c t]
  have he : radicand b t-radicand c t =
      Real.sqrt (radicand b t)^2-Real.sqrt (radicand c t)^2 := by
    rw [Real.sq_sqrt (radicand_pos b t hb (hbc.trans_lt hc)).le,
      Real.sq_sqrt (radicand_pos c t (hb.trans hbc) hc).le]
  rw [he]
  field_simp [hB.ne',hC.ne',hS.ne'] <;> ring

theorem root_uniform_lower (b R t : ℝ) (hb : 0≤b) (hbr : b≤R) (hR : R<1) :
    complementary R≤Real.sqrt (radicand b t) := by
  apply Real.sqrt_le_sqrt
  unfold radicand
  have h : b^2≤R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (show 0≤R+b by linarith)]
  have hs : Real.sin t^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hs)]

theorem integrand_uniform_difference (b c R t : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticIntegrand c t-ellipticIntegrand b t≤(c^2-b^2)/(2*complementary R^3) := by
  rw [integrand_difference b c t hb hbc (hcr.trans_lt hR)]
  let d := complementary R
  let x := Real.sqrt (radicand b t)
  let y := Real.sqrt (radicand c t)
  have hd : 0<d := complementary_pos R (hb.trans (hbc.trans hcr)) hR
  have hx : d≤x := root_uniform_lower b R t hb (hbc.trans hcr) hR
  have hy : d≤y := root_uniform_lower c R t (hb.trans hbc) hcr hR
  have hxy : d*d≤x*y := mul_le_mul hx hy hd.le (hd.le.trans hx)
  have hsum : 2*d≤x+y := by linarith
  have hden : 2*d^3≤x*y*(x+y) := by
    have h := mul_le_mul hxy hsum (by positivity : 0≤2*d) (mul_nonneg (hd.le.trans hx) (hd.le.trans hy))
    nlinarith only [h]
  have hdiff : 0≤c^2-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0≤b+c by linarith)]
  have hs : Real.sin t^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
  change (c^2-b^2)*Real.sin t^2/(x*y*(x+y))≤(c^2-b^2)/(2*d^3)
  calc
    _ ≤ (c^2-b^2)/(x*y*(x+y)) := div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hs hdiff) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hdiff (by positivity) hden

theorem elliptic_uniform_difference (b c R : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticK c-ellipticK b≤Real.pi*(c^2-b^2)/(4*complementary R^3) := by
  have hi := (integrand_continuous c (hb.trans hbc) (hcr.trans_lt hR)).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hj := (integrand_continuous b hb (hbc.trans_lt (hcr.trans_lt hR))).intervalIntegrable (μ := volume) 0 (Real.pi/2)
  unfold ellipticK
  rw [← intervalIntegral.integral_sub hi hj]
  have h : (∫ t in (0:ℝ)..(Real.pi/2), ellipticIntegrand c t-ellipticIntegrand b t)≤
    ∫ t in (0:ℝ)..(Real.pi/2), (c^2-b^2)/(2*complementary R^3) := by
    apply intervalIntegral.integral_mono_on (by positivity) (hi.sub hj) (continuous_const.intervalIntegrable _ _)
    intro t ht
    exact integrand_uniform_difference b c R t hb hbc hcr hR
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  convert h using 1 <;> ring

theorem elliptic_gap (b R : ℝ) (hb : 0≤b) (hbr : b≤R) (hR : R<1) :
    0≤ellipticK b-Real.pi/2 ∧ ellipticK b-Real.pi/2≤Real.pi*b^2/(4*complementary R^3) := by
  constructor
  · exact sub_nonneg.mpr (elliptic_lower b hb (hbr.trans_lt hR))
  · have h := elliptic_uniform_difference 0 b R le_rfl hb hbr hR
    simpa [elliptic_zero] using h

theorem elliptic_local_lipschitz (b c R : ℝ) (hb : 0≤b) (hbc : b≤c) (hcr : c≤R) (hR : R<1) :
    ellipticK c-ellipticK b≤(Real.pi*R/(2*complementary R^3))*(c-b) := by
  apply (elliptic_uniform_difference b c R hb hbc hcr hR).trans
  have hd := complementary_pos R (hb.trans (hbc.trans hcr)) hR
  have he : c^2-b^2≤2*R*(c-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0≤2*R-(c+b) by linarith)]
  calc
    _ ≤ Real.pi*(2*R*(c-b))/(4*complementary R^3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he Real.pi_pos.le) (by positivity)
    _ = _ := by ring

theorem elliptic_local_abs_lipschitz (b c R : ℝ) (hb : 0≤b) (hc : 0≤c)
    (hbr : b≤R) (hcr : c≤R) (hR : R<1) :
    |ellipticK c-ellipticK b|≤(Real.pi*R/(2*complementary R^3))*|c-b| := by
  rcases le_total b c with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (elliptic_mono_modulus b c hb h (hcr.trans_lt hR))),abs_of_nonneg (sub_nonneg.mpr h)]
    exact elliptic_local_lipschitz b c R hb h hcr hR
  · rw [abs_of_nonpos (sub_nonpos.mpr (elliptic_mono_modulus c b hc h (hbr.trans_lt hR))),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using elliptic_local_lipschitz c b R hc h hbr hR

theorem overlap_modulus_comparison (a b c : ℝ) (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hc : c<1) :
    overlap a (complementary b)/complementary b≤overlap a (complementary c)/complementary c := by
  have h1 : overlap a (complementary b)=complementary b*ellipticK b :=
    actual_throat_period a b ha hb (hbc.trans_lt hc)
  have h2 : overlap a (complementary c)=complementary c*ellipticK c :=
    actual_throat_period a c ha (hb.trans hbc) hc
  rw [h1,h2]
  rw [mul_comm (complementary b),mul_div_cancel_right₀ _ (complementary_pos b hb (hbc.trans_lt hc)).ne',
    mul_comm (complementary c),mul_div_cancel_right₀ _ (complementary_pos c (hb.trans hbc) hc).ne']
  exact elliptic_mono_modulus b c hb hbc hc
end
end Manuscript13.EulerianEllipticSensitivity20261217
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand_lower
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand_upper
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand_pos
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand_order
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_radicand
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_pos
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_lower
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_upper
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_mono
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_continuous
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_mono_modulus
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_origin
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_endpoint
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_modulus_zero
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_zero
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.radicand_difference
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_difference
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.root_uniform_lower
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.integrand_uniform_difference
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_uniform_difference
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_gap
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_local_lipschitz
#print axioms Manuscript13.EulerianEllipticSensitivity20261217.elliptic_local_abs_lipschitz

#print axioms Manuscript13.EulerianEllipticSensitivity20261217.overlap_modulus_comparison
