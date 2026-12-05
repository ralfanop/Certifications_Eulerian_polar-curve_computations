import Manuscript15.MaxwellSobolev
noncomputable section
open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace
namespace Manuscript15.MaxwellLpCoercivity
open Manuscript15.MaxwellSobolev
theorem multiplier_energy (f : Linfty) (u : L2) :
    (fun x : ℝ => (⟪u x,(multiplier f u) x⟫_ℂ).re) =ᵐ[volume]
    fun x => (f x).re * ‖u x‖^2 := by
  filter_upwards [multiplier_ae f u] with x hx
  rw [hx]
  have he : ⟪u x,f x*u x⟫_ℂ = f x * ⟪u x,u x⟫_ℂ := by
    change ⟪u x,(f x) • (u x)⟫_ℂ = _
    rw [inner_smul_right]
  rw [he,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow,Complex.mul_re]
theorem lp_coercive (f : Linfty) (c : ℝ) (hf : ∀ᵐ x ∂volume, c ≤ (f x).re) (u : L2) :
    c*‖u‖^2 ≤ (⟪u,multiplier f u⟫_ℂ).re := by
  have hi := (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) u u)
  have hj := (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) u (multiplier f u))
  have hnorm : ‖u‖^2 = ∫ x : ℝ, (⟪u x,u x⟫_ℂ).re := by
    have h : ‖u‖^2 = RCLike.re ⟪u,u⟫_ℂ := norm_sq_eq_re_inner u
    rw [MeasureTheory.L2.inner_def] at h
    exact h.trans (integral_re hi).symm
  have hj' : (⟪u,multiplier f u⟫_ℂ).re = ∫ x : ℝ, (⟪u x,(multiplier f u) x⟫_ℂ).re := by
    change RCLike.re ⟪u,multiplier f u⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    exact (integral_re hj).symm
  rw [hnorm,hj',← integral_const_mul]
  apply integral_mono_ae (hi.re.const_mul _) hj.re
  filter_upwards [hf,multiplier_energy f u] with x hx he
  change c*(⟪u x,u x⟫_ℂ).re ≤ (⟪u x,(multiplier f u) x⟫_ℂ).re
  rw [he]
  have hself : (⟪u x,u x⟫_ℂ).re = ‖u x‖^2 := by
    change RCLike.re ⟪u x,u x⟫_ℂ = ‖u x‖^2
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (u x)).symm
  rw [hself]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
theorem coercive_pencil (f g : Linfty) (c : ℝ)
    (hf : ∀ᵐ x ∂volume, c ≤ (f x).re) (hg : ∀ᵐ x ∂volume, c ≤ (g x).re) (u : H1) :
    c*‖u‖^2 ≤ (⟪u,pencil f g u⟫_ℂ).re :=
  pencil_coercive f g c (lp_coercive f c hf) (lp_coercive g c hg) u
theorem coercive_bijection (f g : Linfty) (c : ℝ) (hc : 0 < c)
    (hf : ∀ᵐ x ∂volume, c ≤ (f x).re) (hg : ∀ᵐ x ∂volume, c ≤ (g x).re) :
    Function.Bijective (pencil f g) :=
  complex_bijective _ c hc (coercive_pencil f g c hf hg)
theorem inverse_norm (f g : Linfty) (c : ℝ) (hc : 0 < c)
    (hf : ∀ᵐ x ∂volume, c ≤ (f x).re) (hg : ∀ᵐ x ∂volume, c ≤ (g x).re) :
    ‖(complexInverse (pencil f g) (coercive_bijection f g c hc hf hg)).symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  let e := complexInverse (pencil f g) (coercive_bijection f g c hc hf hg)
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro y
  have h := inverse_bound (pencil f g) c hc (coercive_pencil f g c hf hg) (e.symm y)
  change c*‖e.symm y‖ ≤ ‖e (e.symm y)‖ at h
  rw [e.apply_symm_apply] at h
  simpa [div_eq_inv_mul] using (le_div_iff₀ hc).2 (by simpa [mul_comm] using h)
end Manuscript15.MaxwellLpCoercivity
#print axioms Manuscript15.MaxwellLpCoercivity.multiplier_energy
#print axioms Manuscript15.MaxwellLpCoercivity.lp_coercive
#print axioms Manuscript15.MaxwellLpCoercivity.coercive_pencil
#print axioms Manuscript15.MaxwellLpCoercivity.coercive_bijection
#print axioms Manuscript15.MaxwellLpCoercivity.inverse_norm
