import Mathlib
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Manuscript15.EWRadialTraceIntegral

-- Proposition ew-spectral-trace, equations ew-v-integral and ew-v-bs.
-- p and q are the first and second proper-distance derivatives of R.
theorem radial_second_mass (p q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, 0 ≤ q x)
    (h0 : p 0=0) (hLim : Tendsto p atTop (𝓝 1)) :
    IntegrableOn q (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ), q x)=1 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg'
    (a := (0:ℝ)) (fun x _ => hp x) (fun x _ => hq x) hLim
  refine ⟨hi,?_⟩
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hp x) hi hLim
  simpa [h0] using he

theorem radial_potential_integrable (a : ℝ) (ha : 0 < a) (R q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x) (hq : ∀ x, 0 ≤ q x)
    (hRc : Continuous R) (hqc : Continuous q)
    (hi : IntegrableOn q (Ioi (0:ℝ))) :
    IntegrableOn (fun x => q x/R x) (Ioi (0:ℝ)) := by
  have hRp : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hc : Continuous (fun x => q x/R x) :=
    hqc.div hRc (fun x => (hRp x).ne')
  have hia : Integrable (fun x => q x/a) (volume.restrict (Ioi (0:ℝ))) :=
    hi.div_const a
  apply hia.mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hq x) (hRp x).le)]
  exact div_le_div_of_nonneg_left (hq x) ha (hR x)

theorem radial_potential_trace_identity (a : ℝ) (ha : 0 < a)
    (R p q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x)
    (hRp : ∀ x, HasDerivAt R (p x) x)
    (hpq : ∀ x, HasDerivAt p (q x) x)
    (hqc : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (hp0 : p 0=0) (hpLim : Tendsto p atTop (𝓝 1))
    (hp01 : ∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1)
    (hInv : Tendsto (fun x => (R x)⁻¹) atTop (𝓝 0)) :
    IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), q x/R x) =
      ∫ x in Ioi (0:ℝ), (p x/R x)^2 := by
  have hpos : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hRc : Continuous R := continuous_iff_continuousAt.mpr
    (fun x => (hRp x).continuousAt)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr
    (fun x => (hpq x).continuousAt)
  have hmass := radial_second_mass p q hpq hq hp0 hpLim
  have hV := radial_potential_integrable a ha R q hR hq hRc hqc hmass.1
  have hder (x : ℝ) : HasDerivAt (fun y => -(R y)⁻¹) (p x/(R x)^2) x := by
    have hd := ((hRp x).inv (hpos x).ne').neg
    convert hd using 1 <;> ring
  have hdom : IntegrableOn (fun x => p x/(R x)^2) (Ioi (0:ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hder x)
      (fun x hx => div_nonneg (hp01 x hx.le).1 (sq_nonneg _))
      (by simpa using hInv.neg)
  have hcont : Continuous (fun x => (p x/R x)^2) :=
    (hpc.div hRc (fun x => (hpos x).ne')).pow 2
  have hsq : IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) := by
    apply hdom.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := hp01 x (le_of_lt hx)
    have hp2 : (p x)^2 ≤ p x := by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow]
    exact div_le_div_of_nonneg_right hp2 (sq_nonneg _)
  have hlog (x : ℝ) : HasDerivAt (fun y => p y/R y)
      (q x/R x-(p x/R x)^2) x := by
    have hd := (hpq x).div (hRp x) (hpos x).ne'
    convert hd using 1 <;> field_simp [(hpos x).ne'] <;> ring
  have hlim : Tendsto (fun x => p x/R x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hpLim.mul hInv
  have hdint : IntegrableOn (fun x => q x/R x-(p x/R x)^2) (Ioi (0:ℝ)) :=
    hV.sub hsq
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hlog x) hdint hlim
  rw [integral_sub hV hsq] at h
  simp [hp0] at h
  exact ⟨hsq,sub_eq_zero.mp h⟩

end Manuscript15.EWRadialTraceIntegral
#print axioms Manuscript15.EWRadialTraceIntegral.radial_second_mass
#print axioms Manuscript15.EWRadialTraceIntegral.radial_potential_integrable
#print axioms Manuscript15.EWRadialTraceIntegral.radial_potential_trace_identity
