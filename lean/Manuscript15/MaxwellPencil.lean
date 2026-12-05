import Mathlib
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Manuscript15.MaxwellPencil

def lapse (mu : ℂ) (psi : ℝ) : ℂ := Complex.exp (-mu*(psi:ℂ))
def invLapse (mu : ℂ) (psi : ℝ) : ℂ := Complex.exp (mu*(psi:ℂ))
def margin (mu : ℂ) : ℝ := Real.exp (-2*Real.pi*|mu.re|)*Real.cos (2*Real.pi*mu.im)

theorem lapse_inverse (mu : ℂ) (psi : ℝ) : invLapse mu psi=(lapse mu psi)⁻¹ := by
  unfold invLapse lapse
  rw [neg_mul,Complex.exp_neg,inv_inv]

theorem lapse_holomorphic (psi : ℝ) : Differentiable ℂ (fun mu => lapse mu psi) := by
  unfold lapse
  fun_prop

theorem inverse_lapse_holomorphic (psi : ℝ) : Differentiable ℂ (fun mu => invLapse mu psi) := by
  unfold invLapse
  fun_prop

theorem margin_positive (mu : ℂ) (h : |mu.im| < 1/4) : 0 < margin mu := by
  unfold margin
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have hh := abs_lt.mp h
  constructor
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < mu.im+1/4 by linarith [hh.1])]
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < 1/4-mu.im by linarith [hh.2])]

theorem cos_lower (eta psi : ℝ) (h : |eta| < 1/4) (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) :
    Real.cos (2*Real.pi*eta)≤Real.cos (eta*psi) := by
  rw [← Real.cos_abs (2*Real.pi*eta),← Real.cos_abs (eta*psi)]
  have hpi : 0 < 2*Real.pi := by positivity
  rw [abs_mul,abs_of_nonneg hpi.le,abs_mul,abs_of_nonneg hp]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have hh := mul_lt_mul_of_pos_left h hpi
    linarith [Real.pi_pos]
  · nlinarith [mul_nonneg (abs_nonneg eta) (sub_nonneg.mpr hp')]

theorem exp_cos_lower (beta eta psi : ℝ) (h : |eta| < 1/4)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) :
    Real.exp (-2*Real.pi*|beta|)*Real.cos (2*Real.pi*eta) ≤
      Real.exp (beta*psi)*Real.cos (eta*psi) := by
  have he : -2*Real.pi*|beta|≤beta*psi := by
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le beta) hp
    have h2 := mul_le_mul_of_nonneg_left hp' (abs_nonneg beta)
    nlinarith
  have hc := cos_lower eta psi h hp hp'
  have hc0 : 0 ≤ Real.cos (2*Real.pi*eta) := by
    apply (Real.cos_pos_of_mem_Ioo _).le
    have hh := abs_lt.mp h
    constructor
    · nlinarith [mul_pos Real.pi_pos (show 0 < eta+1/4 by linarith [hh.1])]
    · nlinarith [mul_pos Real.pi_pos (show 0 < 1/4-eta by linarith [hh.2])]
  exact mul_le_mul (Real.exp_le_exp.mpr he) hc hc0 (Real.exp_pos _).le

theorem lapse_real_lower (mu : ℂ) (h : |mu.im| < 1/4) (psi : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) : margin mu ≤ (lapse mu psi).re := by
  unfold margin lapse
  rw [Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add,zero_mul,Real.cos_neg,neg_mul]
  simpa only [abs_neg,mul_neg,neg_mul,neg_neg,Real.cos_neg] using exp_cos_lower (-mu.re) (-mu.im) psi (by simpa using h) hp hp'

theorem inv_lapse_real_lower (mu : ℂ) (h : |mu.im| < 1/4) (psi : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) : margin mu ≤ (invLapse mu psi).re := by
  unfold margin invLapse
  rw [Complex.exp_re]
  simpa [Complex.mul_re,Complex.mul_im] using exp_cos_lower mu.re mu.im psi h hp hp'

theorem energy_density_bound (mu : ℂ) (h : |mu.im| < 1/4) (psi k c v w : ℝ)
    (hp : 0 ≤ psi) (hp' : psi≤2*Real.pi) (hc : 0 ≤ c) :
    margin mu*min 1 (k^2)*(v^2+w^2) ≤
      (lapse mu psi).re*v^2 + (c*(lapse mu psi).re+k^2*(invLapse mu psi).re)*w^2 := by
  have hf := lapse_real_lower mu h psi hp hp'
  have hg := inv_lapse_real_lower mu h psi hp hp'
  have hm := margin_positive mu h
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (k^2)) hm.le) (sq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (k^2)) hm.le) (sq_nonneg w)
  have h3 := mul_le_mul_of_nonneg_right hf (sq_nonneg v)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg k)) (sq_nonneg w)
  have h5 := mul_nonneg (mul_nonneg hc (hm.le.trans hf)) (sq_nonneg w)
  nlinarith

theorem integrated_coercivity (mu : ℂ) (h : |mu.im| < 1/4) (k : ℝ)
    (psi c v w : ℝ → ℝ) (hp : ∀ x, 0 ≤ psi x) (hp' : ∀ x, psi x≤2*Real.pi)
    (hc : ∀ x, 0 ≤ c x) (hv : Integrable (fun x => v x^2+w x^2))
    (he : Integrable (fun x => (lapse mu (psi x)).re*v x^2+
      (c x*(lapse mu (psi x)).re+k^2*(invLapse mu (psi x)).re)*w x^2)) :
    margin mu*min 1 (k^2)*(∫ x : ℝ, v x^2+w x^2) ≤
      ∫ x : ℝ, (lapse mu (psi x)).re*v x^2+
        (c x*(lapse mu (psi x)).re+k^2*(invLapse mu (psi x)).re)*w x^2 := by
  rw [← integral_const_mul]
  exact integral_mono (hv.const_mul _) he
    (fun x => energy_density_bound mu h (psi x) k (c x) (v x) (w x) (hp x) (hp' x) (hc x))

theorem pole_free_denominator (beta eta j : ℝ) (hj : 0 < j) (h : |eta| < j) :
    0 < j^2+beta^2-eta^2 := by
  have ha := abs_lt.mp h
  have hs : eta^2<j^2 := by nlinarith [mul_pos (show 0 < j-eta by linarith [ha.2]) (show 0 < j+eta by linarith [ha.1])]
  nlinarith [sq_nonneg beta]

end Manuscript15.MaxwellPencil
#print axioms Manuscript15.MaxwellPencil.lapse_inverse
#print axioms Manuscript15.MaxwellPencil.lapse_holomorphic
#print axioms Manuscript15.MaxwellPencil.inverse_lapse_holomorphic
#print axioms Manuscript15.MaxwellPencil.margin_positive
#print axioms Manuscript15.MaxwellPencil.cos_lower
#print axioms Manuscript15.MaxwellPencil.exp_cos_lower
#print axioms Manuscript15.MaxwellPencil.lapse_real_lower
#print axioms Manuscript15.MaxwellPencil.inv_lapse_real_lower
#print axioms Manuscript15.MaxwellPencil.energy_density_bound
#print axioms Manuscript15.MaxwellPencil.integrated_coercivity
#print axioms Manuscript15.MaxwellPencil.pole_free_denominator
