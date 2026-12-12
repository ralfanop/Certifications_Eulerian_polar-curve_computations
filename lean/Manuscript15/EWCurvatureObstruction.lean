import Mathlib
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.EWCurvatureObstruction
theorem angular_inequality (F K V R Rp Fp T : ℝ)
    (hF : 0 < F) (hR : 0 < R) (hp : 0 < Rp) (hT : 0 ≤ T)
    (h : F*(K-V)=T+Rp/R*Fp) :
    Fp/F ≤ R*(K-V)/Rp := by
  apply (div_le_div_iff₀ hF hp).2
  have hh : F*(K-V)*R=T*R+Rp*Fp := by
    calc
      _ = (T+Rp/R*Fp)*R := by rw [h]
      _ = _ := by field_simp [hR.ne'] <;> ring
  nlinarith [mul_nonneg hT hR.le]
theorem exact_D (a h p q b : ℝ) (ha : a ≠ 0) (hh : h ≠ 0) (hp : p ≠ 0)
    (hb : h^2*b=h*q-p^2) :
    (1-(p/Real.sqrt (1+p^2))^2-h*q/(1+p^2)^2) /
      (a*h*(p/Real.sqrt (1+p^2))) =
    (1-h^2*b)/(a*h*p*(Real.sqrt (1+p^2))^3) := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs : Real.sqrt (1+p^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq := Real.sq_sqrt hpos.le
  field_simp [ha,hh,hp,hs,hpos.ne']
  rw [hsq, hb]
  ring
theorem log_rate (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.log (R/a)/R) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop
  have ht := h.tendsto_div_nhds_zero
  have he : Tendsto (fun R : ℝ => R/a) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
  have hh := (ht.comp he).div_const a
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply, id_eq]
  field_simp [ha.ne',hR] <;> ring
theorem incompatible_rates (f g : ℝ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : Tendsto g atTop (𝓝 0))
    (hl : ∀ᶠ R in atTop, c ≤ f R)
    (hu : ∀ᶠ R in atTop, f R ≤ C*(g R)^2) : False := by
  have hlim : Tendsto (fun R => C*(g R)^2) atTop (𝓝 0) := by
    simpa using (hg.pow 2).const_mul C
  have hs := hl.and hu
  have hb : ∀ᶠ R in atTop, c ≤ C*(g R)^2 := hs.mono fun R h => h.1.trans h.2
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb
  linarith
theorem vacuum_obstruction (F : ℝ → ℝ) (a c C : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : ∀ᶠ R in atTop, c/(R^2*(Real.log (R/a))^2) ≤ F R)
    (hu : ∀ᶠ R in atTop, F R ≤ C/R^4) : False := by
  apply incompatible_rates (fun R => F R*(R^2*(Real.log (R/a))^2))
    (fun R => Real.log (R/a)/R) c C hc hC (log_rate a ha)
  · filter_upwards [hl,eventually_gt_atTop a] with R hR hRa
    have hpos : 0 < R := ha.trans hRa
    have hlog : 0 < Real.log (R/a) := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hRa))
    exact (div_le_iff₀ (by positivity : 0 < R^2*(Real.log (R/a))^2)).mp hR
  · filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R hR hRp
    have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^2*(Real.log (R/a))^2 by positivity)
    convert h using 1
    field_simp [hRp.ne'] <;> ring
end Manuscript15.EWCurvatureObstruction
#print axioms Manuscript15.EWCurvatureObstruction.angular_inequality
#print axioms Manuscript15.EWCurvatureObstruction.exact_D
#print axioms Manuscript15.EWCurvatureObstruction.log_rate
#print axioms Manuscript15.EWCurvatureObstruction.incompatible_rates
#print axioms Manuscript15.EWCurvatureObstruction.vacuum_obstruction
