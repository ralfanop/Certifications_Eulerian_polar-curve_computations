import Mathlib

noncomputable section
open Set MeasureTheory

namespace Manuscript15.SincExterior

/-- Absolute sinc estimate on the actual positive integration variable. -/
theorem abs_sinc_le_inv (u : ℝ) (hu : 0 < u) :
    |Real.sinc u| ≤ u⁻¹ := by
  rw [Real.sinc_of_ne_zero hu.ne', abs_div, abs_of_pos hu, ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) hu.le

theorem sinc_integrand_le (M : ℕ) (u : ℝ) (hu : 0 < u) :
    u^2 * |Real.sinc u|^M ≤ u^((2:ℝ)-(M:ℝ)) := by
  calc
    u^2 * |Real.sinc u|^M ≤ u^2 * (u⁻¹)^M := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv u hu) M) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hu, Real.rpow_two, Real.rpow_natCast, inv_pow, div_eq_mul_inv]

/-- Unconditional integral bound, including the improper infinite exterior. -/
theorem sinc_exterior (M : ℕ) (hM : 3 < M) :
    (∫ u : ℝ in Ioi Real.pi, u^2 * |Real.sinc u|^M) ≤
      Real.pi^((3:ℝ)-(M:ℝ))/((M:ℝ)-3) := by
  have hm : (3:ℝ) < M := by exact_mod_cast hM
  have ha : (2:ℝ)-(M:ℝ) < -1 := by linarith
  calc
    (∫ u : ℝ in Ioi Real.pi, u^2 * |Real.sinc u|^M) ≤
        ∫ u : ℝ in Ioi Real.pi, u^((2:ℝ)-(M:ℝ)) := by
      apply setIntegral_mono_of_nonneg
      · intro u _
        positivity
      · intro u hu
        exact sinc_integrand_le M u (Real.pi_pos.trans hu)
      · exact integrableOn_Ioi_rpow_of_lt ha Real.pi_pos
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt ha Real.pi_pos]
      rw [show (2:ℝ)-(M:ℝ)+1 = 3-(M:ℝ) by ring]
      have hn : (M:ℝ)-3 ≠ 0 := by linarith
      have hn' : 3-(M:ℝ) ≠ 0 := by linarith
      field_simp [hn, hn'] <;> ring

theorem sinc_even_exterior (M : ℕ) (hM : 3 < M) (he : Even M) :
    (∫ u : ℝ in Ioi Real.pi, u^2 * (Real.sinc u)^M) ≤
      Real.pi^((3:ℝ)-(M:ℝ))/((M:ℝ)-3) := by
  have h : (fun u : ℝ => u^2 * (Real.sinc u)^M) =
      (fun u : ℝ => u^2 * |Real.sinc u|^M) := by
    funext u
    rw [← abs_pow, abs_of_nonneg (he.pow_nonneg _)]
  rw [h]
  exact sinc_exterior M hM

def gaussianKernel (b : ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  u^(2*r+2) * Real.exp (-b*u^2)

theorem gaussianKernel_integrable (b : ℝ) (hb : 0 < b) (r : ℕ) :
    IntegrableOn (gaussianKernel b r) (Ioi 0) := by
  have hs : (-1:ℝ) < ((2*r+2:ℕ):ℝ) := by
    have h : (0:ℝ) ≤ ((2*r+2:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  unfold gaussianKernel
  simpa only [Real.rpow_natCast] using
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hs)

theorem gaussianKernel_pointwise (b : ℝ) (hb : 0 ≤ b) (r : ℕ)
    (u : ℝ) (hu : 1 ≤ u) :
    gaussianKernel b r u ≤ Real.exp (-b/2) * gaussianKernel (b/2) r u := by
  have hp : 0 ≤ u^(2*r+2) := by positivity
  have he : Real.exp (-b*u^2) ≤
      Real.exp (-b/2) * Real.exp (-(b/2)*u^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 1 ≤ u^2 := by nlinarith
    have hprod := mul_nonneg hb (sub_nonneg.mpr hsq)
    nlinarith
  unfold gaussianKernel
  calc
    u^(2*r+2) * Real.exp (-b*u^2) ≤
        u^(2*r+2) * (Real.exp (-b/2)*Real.exp (-(b/2)*u^2)) :=
      mul_le_mul_of_nonneg_left he hp
    _ = _ := by ring

/-- Integrate the literal Gaussian tail over the half-line outside u=1. -/
theorem gaussian_exterior (b : ℝ) (hb : 0 < b) (r : ℕ) :
    (∫ u : ℝ in Ioi 1, gaussianKernel b r u) ≤
      Real.exp (-b/2) * (∫ u : ℝ in Ioi 0, gaussianKernel (b/2) r u) := by
  have hI := gaussianKernel_integrable (b/2) (by positivity) r
  have hsub : Ioi (1:ℝ) ⊆ Ioi 0 := by
    intro u hu
    exact lt_trans (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < u from hu)
  have hpos : ∀ u ∈ Ioi (0:ℝ), 0 ≤ gaussianKernel (b/2) r u := by
    intro u hu
    have hu0 : 0 < u := hu
    unfold gaussianKernel
    positivity
  calc
    (∫ u : ℝ in Ioi 1, gaussianKernel b r u) ≤
        ∫ u : ℝ in Ioi 1, Real.exp (-b/2) * gaussianKernel (b/2) r u := by
      apply setIntegral_mono_of_nonneg
      · intro u hu
        have hu0 : 0 < u := hsub hu
        unfold gaussianKernel
        positivity
      · intro u hu
        exact gaussianKernel_pointwise b hb.le r u hu.le
      · exact (hI.mono_set hsub).const_mul _
    _ = Real.exp (-b/2) * (∫ u : ℝ in Ioi 1, gaussianKernel (b/2) r u) := by
      rw [integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply setIntegral_mono_set hI
      · change ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ gaussianKernel (b/2) r u
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact ae_of_all _ hpos
      · exact ae_of_all _ hsub

end Manuscript15.SincExterior

#print axioms Manuscript15.SincExterior.abs_sinc_le_inv
#print axioms Manuscript15.SincExterior.sinc_integrand_le
#print axioms Manuscript15.SincExterior.sinc_exterior
#print axioms Manuscript15.SincExterior.sinc_even_exterior
#print axioms Manuscript15.SincExterior.gaussianKernel_integrable
#print axioms Manuscript15.SincExterior.gaussianKernel_pointwise
#print axioms Manuscript15.SincExterior.gaussian_exterior
