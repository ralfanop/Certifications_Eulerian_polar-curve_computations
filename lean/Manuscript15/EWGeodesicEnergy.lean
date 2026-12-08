import Mathlib
noncomputable section
namespace Manuscript15.EWGeodesicEnergy

-- The meridional great-circle reduction of dℓ²+R(ℓ)² dΩ².
theorem angular_momentum_derivative (R l v w : ℝ → ℝ) (t p : ℝ)
    (hR : HasDerivAt R p (l t)) (hl : HasDerivAt l (v t) t)
    (hR0 : R (l t) ≠ 0)
    (hw : HasDerivAt w (-2*p/R (l t)*v t*w t) t) :
    HasDerivAt (fun s => (R (l s))^2*w s) 0 t := by
  have hd := ((hR.comp t hl).pow 2).mul hw
  have he : (2*(R (l t))^(2-1)*(p*v t))*w t+
      (R (l t))^2*(-2*p/R (l t)*v t*w t)=0 := by
    norm_num
    field_simp [hR0] <;> ring
  convert hd using 1
  · rfl
  · simp only [Function.comp_def, Pi.pow_apply]
    norm_num at he ⊢
    exact he.symm

theorem spatial_energy_derivative (R l v w : ℝ → ℝ) (t p : ℝ)
    (hR : HasDerivAt R p (l t)) (hl : HasDerivAt l (v t) t)
    (hR0 : R (l t) ≠ 0)
    (hv : HasDerivAt v (R (l t)*p*(w t)^2) t)
    (hw : HasDerivAt w (-2*p/R (l t)*v t*w t) t) :
    HasDerivAt (fun s => (v s)^2+(R (l s))^2*(w s)^2) 0 t := by
  have hd := (hv.pow 2).add (((hR.comp t hl).pow 2).mul (hw.pow 2))
  have he : 2*(v t)^(2-1)*(R (l t)*p*(w t)^2)+
      (2*(R (l t))^(2-1)*(p*v t))*(w t)^2+
        (R (l t))^2*(2*(w t)^(2-1)*(-2*p/R (l t)*v t*w t))=0 := by
    norm_num
    field_simp [hR0] <;> ring
  convert hd using 1
  · rfl
  · simp only [Function.comp_def, Pi.pow_apply] at *
    linear_combination -he

theorem geodesic_conserved_quantities (R l v w p : ℝ → ℝ)
    (a b : ℝ) (hab : a < b)
    (hR : ∀ x, HasDerivAt R (p x) x)
    (hl : ∀ t, HasDerivAt l (v t) t)
    (hR0 : ∀ t, R (l t) ≠ 0)
    (hv : ∀ t, HasDerivAt v (R (l t)*p (l t)*(w t)^2) t)
    (hw : ∀ t, HasDerivAt w (-2*p (l t)/R (l t)*v t*w t) t) :
    (R (l a))^2*w a=(R (l b))^2*w b ∧
    (v a)^2+(R (l a))^2*(w a)^2=(v b)^2+(R (l b))^2*(w b)^2 := by
  have hJ (t : ℝ) := angular_momentum_derivative R l v w t (p (l t))
    (hR (l t)) (hl t) (hR0 t) (hw t)
  have hE (t : ℝ) := spatial_energy_derivative R l v w t (p (l t))
    (hR (l t)) (hl t) (hR0 t) (hv t) (hw t)
  constructor
  · exact is_const_of_deriv_eq_zero (fun t => (hJ t).differentiableAt)
      (fun t => (hJ t).deriv) a b
  · exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
      (fun t => (hE t).deriv) a b

theorem geodesic_velocity_bounds (a R v w E : ℝ) (ha : 0 < a)
    (hR : a ≤ R) (hE : v^2+R^2*w^2=E) :
    |v| ≤ Real.sqrt E ∧ |w| ≤ Real.sqrt E/a := by
  have hr : 0 < R := ha.trans_le hR
  have he : 0 ≤ E := by rw [← hE]; positivity
  have hv : v^2 ≤ E := by nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg w)]
  have hw : (a*|w|)^2 ≤ E := by
    have hr2 : a^2 ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+a by positivity)]
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg w),sq_nonneg v]
  constructor
  · have hh := Real.sqrt_le_sqrt hv
    simpa [Real.sqrt_sq_eq_abs] using hh
  · apply (le_div_iff₀ ha).2
    have hh := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a*|w|)] at hh
    simpa [mul_comm] using hh

end Manuscript15.EWGeodesicEnergy

#print axioms Manuscript15.EWGeodesicEnergy.angular_momentum_derivative
#print axioms Manuscript15.EWGeodesicEnergy.spatial_energy_derivative
#print axioms Manuscript15.EWGeodesicEnergy.geodesic_conserved_quantities
#print axioms Manuscript15.EWGeodesicEnergy.geodesic_velocity_bounds
