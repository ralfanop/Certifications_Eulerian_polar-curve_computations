import Manuscript13.EllisGreenConvolution20261127
import Manuscript13.EulerianPositiveDefinite20261124
import Mathlib.Analysis.Fourier.Inversion

/-! Proposition 4.11: discharge the classical Cauchy Fourier input by
ordinary L1 Fourier inversion of the independently integrated Green
kernel. Then prove complex positive definiteness of the actual sinc
potential average, with an explicit integrable product majorant. -/
open MeasureTheory Set Filter FourierTransform
open scoped FourierTransform Topology BigOperators
namespace Manuscript13.EllisFourierClosure20261129
noncomputable section
open Manuscript13.EllisFourier20261124
open Manuscript13.EllisGreenKernel20261127 (green)
open Manuscript13.EllisGreenConvolution20261127 (green_integrable green_fourier)
open Manuscript13.EllisComplexResolvent20261127 (multiplier symbol)
open Manuscript13.EulerianPositiveDefinite20261124 (sinc cosine_average cosine_gram_nonneg)

theorem multiplier_cauchy (a x : ℝ) :
    multiplier a x = (cauchy a (2*Real.pi*x) : ℂ) := by
  simp [multiplier,symbol,cauchy,one_div]

theorem multiplier_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (multiplier a) := by
  have h : Integrable (fun u : ℝ => (cauchy a u : ℂ)) := (cauchy_integrable a ha).ofReal
  have hc : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hi : Integrable (fun x : ℝ => (cauchy a (2*Real.pi*x) : ℂ)) := by
    first
    | exact (Measure.integrable_comp_mul_left_iff _ hc).2 h
    | exact (integrable_comp_mul_left_iff _ hc).2 h
    | exact?
  have he : multiplier a = fun x : ℝ => (cauchy a (2*Real.pi*x) : ℂ) := funext (multiplier_cauchy a)
  rw [he]
  exact hi

theorem cauchy_fourier_unconditional (a q : ℝ) (ha : 0 < a) :
    cauchyTransform q a = Real.pi/a * Real.exp (-a*|q|) := by
  have he : 𝓕 (green a) = multiplier a := funext (green_fourier a ha)
  have hc : Continuous (green a) := by unfold green; fun_prop
  have hInt : Integrable (𝓕 (green a)) := by rw [he]; exact multiplier_integrable a ha
  have hinv := (green_integrable a ha).fourierInv_fourier_eq
    hInt (hc.continuousAt (x := q))
  rw [he, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hfun : (fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*(-q)) : ℂ)*Complex.I) • multiplier a x) =
      fun x : ℝ => Complex.exp (((2*Real.pi*x)*q : ℝ)*Complex.I) * (cauchy a (2*Real.pi*x) : ℂ) := by
    funext x
    rw [multiplier_cauchy,smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hfun] at hinv
  let F : ℝ → ℂ := fun u => Complex.exp ((q*u : ℝ)*Complex.I) * (cauchy a u : ℂ)
  have hF : Integrable F := by
    apply (cauchy_integrable a ha).mono'
    · unfold F cauchy
      have hd : ∀ u : ℝ, u^2+a^2 ≠ 0 := fun u => by positivity
      apply Continuous.aestronglyMeasurable
      exact (by fun_prop : Continuous (fun u : ℝ => Complex.exp ((q*u : ℝ)*Complex.I))).mul
        (Complex.continuous_ofReal.comp ((continuous_id.pow 2 |>.add continuous_const).inv₀ hd))
    · filter_upwards [] with u
      unfold F
      rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cauchy a u by unfold cauchy; positivity)]
  have hscale : (∫ x : ℝ, F (2*Real.pi*x)) =
      (2*Real.pi)⁻¹ • ∫ u : ℝ, F u := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)]
  have hrewrite : (fun x : ℝ => Complex.exp (((2*Real.pi*x)*q : ℝ)*Complex.I) * (cauchy a (2*Real.pi*x) : ℂ)) =
      fun x : ℝ => F (2*Real.pi*x) := by
    funext x
    unfold F
    rw [mul_comm q]
  rw [hrewrite,hscale] at hinv
  have hr := congrArg Complex.re hinv
  have hreal : (∫ u : ℝ, F u).re = cauchyTransform q a := by
    change RCLike.re (K := ℂ) (∫ u : ℝ, F u) = _
    rw [← integral_re hF]
    unfold cauchyTransform
    apply integral_congr_ae
    filter_upwards [] with u
    unfold F kernel
    change (Complex.exp ((↑(q*u) : ℂ)*Complex.I) * (cauchy a u : ℂ)).re = Real.cos (q*u)*cauchy a u
    rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change ((2*Real.pi)⁻¹ • (∫ u : ℝ, F u)).re = (green a q).re at hr
  rw [Complex.smul_re,hreal] at hr
  simp only [green,Complex.ofReal_re,smul_eq_mul] at hr
  field_simp [Real.pi_ne_zero,ne_of_gt ha] at hr ⊢
  linarith

theorem potential_fourier_unconditional (a q : ℝ) (ha : 0 < a) :
    potentialTransform a q = Real.pi/(2*a)*(1+a*|q|)*Real.exp (-a*|q|) :=
  actual_cosine_fourier a q ha (fun x hx => cauchy_fourier_unconditional x q hx)

theorem potential_integrable (a : ℝ) (ha : 0 < a) : Integrable (potential a) := by
  apply (cauchy_integrable a ha).mono'
  · unfold potential
    have hd (u : ℝ) : (u^2+a^2)^2 ≠ 0 := by positivity
    exact (continuous_const.div ((continuous_id.pow 2 |>.add continuous_const).pow 2)
      hd).aestronglyMeasurable
  · filter_upwards [] with u
    unfold potential cauchy
    rw [Real.norm_of_nonneg (by positivity)]
    have hd : 0 < u^2+a^2 := by positivity
    rw [← one_div]
    apply (le_div_iff₀ hd).2
    calc
      a^2 / (u^2+a^2)^2 * (u^2+a^2) = a^2/(u^2+a^2) := by field_simp [hd.ne'] <;> ring
      _ ≤ 1 := (div_le_one hd).2 (by nlinarith [sq_nonneg u])

theorem sinc_abs_le (x : ℝ) : |sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,sinc]
  · rw [sinc,if_neg hx,abs_div]
    exact (div_le_one (abs_pos.mpr hx)).2 Real.abs_sin_le_abs

theorem cosine_product_integrable (a q : ℝ) (ha : 0 < a) :
    Integrable (fun z : ℝ × ℝ => potential a z.1 * Real.cos (z.2*q*z.1))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp⟩
  apply ((potential_integrable a ha).comp_fst (volume.restrict (Ioc (0:ℝ) 1))).mono'
  · unfold potential
    have hd : ∀ z : ℝ × ℝ, (z.1^2+a^2)^2 ≠ 0 := fun z => by positivity
    exact ((continuous_const.div ((continuous_fst.pow 2 |>.add continuous_const).pow 2) hd).mul
      (Real.continuous_cos.comp ((continuous_snd.mul continuous_const).mul continuous_fst))).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ potential a z.1 by unfold potential; positivity)]
    exact mul_le_of_le_one_right (by unfold potential; positivity) (Real.abs_cos_le_one _)

def averagedKernel (a q : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, potential a z.1 * Real.cos (z.2*z.1*q)
    ∂(volume.prod (volume.restrict (Ioc (0:ℝ) 1)))

theorem averagedKernel_eq_fourier (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q = ∫ t in (0:ℝ)..1, potentialTransform a (t*q) := by
  have hi := cosine_product_integrable a q ha
  have hfun : (fun z : ℝ × ℝ => potential a z.1 * Real.cos (z.2*z.1*q)) =
      fun z => potential a z.1 * Real.cos (z.2*q*z.1) := by
    funext z
    congr 2
    ring
  unfold averagedKernel
  rw [hfun,integral_prod_symm _ hi,intervalIntegral.integral_of_le (by norm_num)]
  rfl

theorem averagedKernel_eq_closed (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q = ∫ t in (0:ℝ)..1,
      Real.pi/(2*a)*(1+a*|t*q|)*Real.exp (-a*|t*q|) := by
  rw [averagedKernel_eq_fourier a q ha]
  apply intervalIntegral.integral_congr
  intro t ht
  exact potential_fourier_unconditional a (t*q) ha

theorem complex_cosine_gram_re {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (p : ι → ℝ) (v : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.cos (v*(p i-p j)) : ℂ)).re =
      (∑ i ∈ s, ∑ j ∈ s, (c i).re*(c j).re*Real.cos (v*(p i-p j))) +
      (∑ i ∈ s, ∑ j ∈ s, (c i).im*(c j).im*Real.cos (v*(p i-p j))) := by
  simp only [Complex.re_sum, Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,sub_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem complex_cosine_gram_nonneg {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (p : ι → ℝ) (v : ℝ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (Real.cos (v*(p i-p j)) : ℂ)).re := by
  rw [complex_cosine_gram_re]
  exact add_nonneg (cosine_gram_nonneg s (fun i => (c i).re) p v)
    (cosine_gram_nonneg s (fun i => (c i).im) p v)

theorem averagedKernel_real_positive {ι : Type*} (s : Finset ι)
    (c p : ι → ℝ) (a : ℝ) (ha : 0 < a) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i*c j*averagedKernel a (p i-p j) := by
  classical
  have hi (i j : ι) : Integrable (fun z : ℝ × ℝ =>
      c i*c j*(potential a z.1 * Real.cos (z.2*z.1*(p i-p j))))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    have h := (cosine_product_integrable a (p i-p j) ha).const_mul (c i*c j)
    apply h.congr
    filter_upwards [] with z
    congr 2
    ring
  have hEq : (∑ i ∈ s, ∑ j ∈ s, c i*c j*averagedKernel a (p i-p j)) =
      ∫ z : ℝ × ℝ, ∑ i ∈ s, ∑ j ∈ s, c i*c j*(potential a z.1 * Real.cos (z.2*z.1*(p i-p j)))
      ∂(volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i h_i
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [averagedKernel,integral_const_mul]
  rw [hEq]
  apply integral_nonneg
  intro z
  have h := cosine_gram_nonneg s c p (z.2*z.1)
  have he : (∑ i ∈ s, ∑ j ∈ s,
      c i*c j*(potential a z.1 * Real.cos (z.2*z.1*(p i-p j)))) =
      potential a z.1 * ∑ i ∈ s, ∑ j ∈ s, c i*c j*Real.cos ((z.2*z.1)*(p i-p j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i h_i
    apply Finset.sum_congr rfl
    intro j h_j
    ring
  change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i*c j*(potential a z.1 * Real.cos (z.2*z.1*(p i-p j)))
  rw [he]
  exact mul_nonneg (by unfold potential; positivity) h

theorem averagedKernel_eq_sinc (a q : ℝ) (ha : 0 < a) :
    averagedKernel a q = ∫ u : ℝ, potential a u * sinc (u*q) := by
  have he : (fun z : ℝ × ℝ => potential a z.1 * Real.cos (z.2*z.1*q)) =
      fun z => potential a z.1 * Real.cos (z.2*q*z.1) := by
    funext z
    congr 2
    ring
  have hi : Integrable (fun z : ℝ × ℝ => potential a z.1 * Real.cos (z.2*z.1*q))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [he]
    exact cosine_product_integrable a q ha
  unfold averagedKernel
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [integral_const_mul,← cosine_average (u*q),
    intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  ring

theorem averagedKernel_even (a q : ℝ) : averagedKernel a (-q) = averagedKernel a q := by
  unfold averagedKernel
  apply integral_congr_ae
  filter_upwards [] with z
  rw [mul_neg,Real.cos_neg]

theorem complex_averaged_gram_re {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (p : ι → ℝ) (a : ℝ) (ha : 0 < a) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*(averagedKernel a (p i-p j) : ℂ)).re := by
  have he : (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*(averagedKernel a (p i-p j) : ℂ)).re =
      (∑ i ∈ s, ∑ j ∈ s, (c i).re*(c j).re*averagedKernel a (p i-p j)) +
      (∑ i ∈ s, ∑ j ∈ s, (c i).im*(c j).im*averagedKernel a (p i-p j)) := by
    simp only [Complex.re_sum, Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,mul_zero,sub_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact add_nonneg (averagedKernel_real_positive s (fun i => (c i).re) p a ha)
    (averagedKernel_real_positive s (fun i => (c i).im) p a ha)

theorem complex_averaged_gram_real {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (p : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*(averagedKernel a (p i-p j) : ℂ)).im = 0 := by
  let F : ι → ι → ℂ := fun i j => star (c i)*c j*(averagedKernel a (p i-p j) : ℂ)
  have h (i j : ι) : star (F i j) = F j i := by
    unfold F
    simp only [star_mul,star_star]
    rw [show star (↑(averagedKernel a (p i-p j)) : ℂ) = (↑(averagedKernel a (p i-p j)) : ℂ) from Complex.conj_ofReal _]
    rw [show p i-p j = -(p j-p i) by ring,averagedKernel_even]
    ring
  have hs : star (∑ i ∈ s, ∑ j ∈ s, F i j) = ∑ i ∈ s, ∑ j ∈ s, F i j := by
    simp only [star_sum,h]
    exact Finset.sum_comm
  have hi := congrArg Complex.im hs
  change -(∑ i ∈ s, ∑ j ∈ s, F i j).im = (∑ i ∈ s, ∑ j ∈ s, F i j).im at hi
  change (∑ i ∈ s, ∑ j ∈ s, F i j).im = 0
  linarith

theorem actual_sinc_complex_positive {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (p : ι → ℝ) (a : ℝ) (ha : 0 < a) :
    let z := ∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*
      ((∫ u : ℝ, potential a u * sinc (u*(p i-p j))) : ℂ)
    z.im = 0 ∧ 0 ≤ z.re := by
  change (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*((∫ u : ℝ, potential a u * sinc (u*(p i-p j))) : ℂ)).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*((∫ u : ℝ, potential a u * sinc (u*(p i-p j))) : ℂ)).re
  have he (q : ℝ) : (∫ u : ℝ, potential a u * sinc (u*q)) = averagedKernel a q :=
    (averagedKernel_eq_sinc a q ha).symm
  have hs : (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*((∫ u : ℝ, potential a u * sinc (u*(p i-p j))) : ℂ)) =
      ∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*(averagedKernel a (p i-p j) : ℂ) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hc : (∫ u : ℝ, (potential a u : ℂ) * (sinc (u*(p i-p j)) : ℂ)) =
        Complex.ofReal (∫ u : ℝ, (potential a u * sinc (u*(p i-p j)) : ℝ)) := by
      simp only [← Complex.ofReal_mul]
      exact _root_.integral_complex_ofReal (f := fun u : ℝ => potential a u * sinc (u*(p i-p j)))
    exact congrArg (fun z : ℂ => star (c i)*c j*z)
      (hc.trans (congrArg Complex.ofReal (he (p i-p j))))
  rw [hs]
  exact ⟨complex_averaged_gram_real s c p a,complex_averaged_gram_re s c p a ha⟩

end
end Manuscript13.EllisFourierClosure20261129
#print axioms Manuscript13.EllisFourierClosure20261129.multiplier_cauchy
#print axioms Manuscript13.EllisFourierClosure20261129.multiplier_integrable
#print axioms Manuscript13.EllisFourierClosure20261129.cauchy_fourier_unconditional
#print axioms Manuscript13.EllisFourierClosure20261129.potential_fourier_unconditional
#print axioms Manuscript13.EllisFourierClosure20261129.potential_integrable
#print axioms Manuscript13.EllisFourierClosure20261129.sinc_abs_le
#print axioms Manuscript13.EllisFourierClosure20261129.cosine_product_integrable
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel_eq_fourier
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel_eq_closed
#print axioms Manuscript13.EllisFourierClosure20261129.complex_cosine_gram_re
#print axioms Manuscript13.EllisFourierClosure20261129.complex_cosine_gram_nonneg
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel_real_positive
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel_eq_sinc
#print axioms Manuscript13.EllisFourierClosure20261129.averagedKernel_even
#print axioms Manuscript13.EllisFourierClosure20261129.complex_averaged_gram_re
#print axioms Manuscript13.EllisFourierClosure20261129.complex_averaged_gram_real
#print axioms Manuscript13.EllisFourierClosure20261129.actual_sinc_complex_positive
