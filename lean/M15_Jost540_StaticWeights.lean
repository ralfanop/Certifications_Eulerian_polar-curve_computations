import M15_Jost522_ExplicitPotential

/-! The static half-line measure is different from the outgoing measure.
Here the actual Eulerian radius and curvature determine both weights.
We prove an integrable diagonal majorant, without a numerical estimate. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
namespace M15.Jost522.Fredholm.Eulerian

def staticC : ℝ := p 1/2

theorem staticC_pos : 0 < staticC := by
  unfold staticC
  exact div_pos (p_range 1 zero_lt_one).1 (by norm_num)

theorem staticC_le_half : staticC ≤ 1/2 := by
  unfold staticC
  linarith [(p_range 1 zero_lt_one).2]

theorem static_radius_lower (x : ℝ) (hx : 0 ≤ x) : staticC*(1+x) ≤ r x := by
  by_cases h : x ≤ 1
  · calc
      staticC*(1+x) ≤ (1/2)*(1+x) := mul_le_mul_of_nonneg_right staticC_le_half (by positivity)
      _ ≤ 1 := by linarith
      _ ≤ _ := r_ge_one x
  · have hl : 1 ≤ x := le_of_not_ge h
    have hp := (p_range 1 zero_lt_one).2
    have hr := r_growth x hl
    have hr1 : p 1 ≤ r 1 := hp.le.trans (r_ge_one 1)
    have hpx : p 1*x ≤ r x := by nlinarith
    calc
      staticC*(1+x) ≤ p 1*x := by unfold staticC; nlinarith [mul_nonneg (p_range 1 zero_lt_one).1.le (sub_nonneg.mpr hl)]
      _ ≤ _ := hpx

theorem static_radius_upper (x : ℝ) (hx : 0 ≤ x) : r x ≤ 1+x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r_deriv t) (p_cont.intervalIntegrable 0 x)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hx (p_cont.intervalIntegrable 0 x)
    (continuous_const.intervalIntegrable 0 x) (fun t _ => (abs_lt.mp (p_abs_lt_one t)).2.le)
  rw [he,r_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hm
  linarith

theorem static_radius_lower_abs (x : ℝ) : staticC*(1+|x|) ≤ r x := by
  have h := static_radius_lower |x| (abs_nonneg x)
  rcases le_total 0 x with hx|hx
  · simpa [abs_of_nonneg hx] using h
  · simpa [abs_of_nonpos hx,r_even] using h

def staticDensity (x : ℝ) : ℝ := (r x^2)⁻¹
def staticMassDensity (x : ℝ) : ℝ := r x^2*W x

theorem staticDensity_nonneg (x : ℝ) : 0 ≤ staticDensity x := by unfold staticDensity; positivity
theorem staticMassDensity_nonneg (x : ℝ) : 0 ≤ staticMassDensity x := mul_nonneg (sq_nonneg _) (W_pos x).le

theorem staticDensity_cont : Continuous staticDensity :=
  (r_cont.pow 2).inv₀ (fun x => pow_ne_zero _ (r_pos x).ne')

theorem staticMassDensity_cont : Continuous staticMassDensity := (r_cont.pow 2).mul W_cont

theorem staticDensity_bound (x : ℝ) (hx : 0 ≤ x) :
    staticDensity x ≤ (staticC^2)⁻¹*((1+x)^2)⁻¹ := by
  have hp := staticC_pos
  have h := static_radius_lower x hx
  have hs : staticC^2*(1+x)^2 ≤ r x^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 2
  rw [← mul_inv_rev,mul_comm ((1+x)^2),staticDensity]
  exact (inv_le_inv₀ (pow_pos (r_pos x) 2) (mul_pos (pow_pos hp 2) (pow_pos (by linarith : 0 < 1+x) 2))).2 hs

theorem staticMajorant_deriv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => - (1+y)⁻¹) ((1+x)^2)⁻¹ x := by
  have h := ((hasDerivAt_id x).const_add (1:ℝ)).inv (by positivity : (1+x) ≠ 0)
  convert h.neg using 1
  rw [neg_div,neg_neg,one_div]; rfl

theorem staticMajorant_limit :
    Tendsto (fun y : ℝ => -(1+y)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => 1+y) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  simpa only [neg_zero] using (tendsto_inv_atTop_zero.comp h).neg

theorem staticMajorant_integrable (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ => ((1+y)^2)⁻¹) (Ici x) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun y hy => staticMajorant_deriv y (hx.trans hy))
    (fun y _ => inv_nonneg.mpr (sq_nonneg _)) staticMajorant_limit

theorem staticMajorant_integral (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Ici x, ((1+y)^2)⁻¹) = (1+x)⁻¹ := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y hy => staticMajorant_deriv y (hx.trans hy))
    (fun y _ => inv_nonneg.mpr (sq_nonneg _)) staticMajorant_limit
  simpa using h

theorem staticDensity_integrableOn (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn staticDensity (Ici x) := by
  refine ((staticMajorant_integrable x hx).const_mul ((staticC^2)⁻¹)).mono'
    staticDensity_cont.stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [Real.norm_of_nonneg (staticDensity_nonneg y)]
  exact staticDensity_bound y (hx.trans hy)

def staticBaseMeasure : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun x => ENNReal.ofReal (staticDensity x))

def staticMassMeasure : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun x => ENNReal.ofReal (staticMassDensity x))

instance : IsFiniteMeasure staticBaseMeasure := by
  exact isFiniteMeasure_withDensity_ofReal (staticDensity_integrableOn 0 le_rfl).2

def staticJ (x : ℝ) : ℝ := staticBaseMeasure.real (Ici x)

theorem staticJ_nonneg (x : ℝ) : 0 ≤ staticJ x := ENNReal.toReal_nonneg

theorem staticJ_antitone : Antitone staticJ := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr hxy))

theorem staticJ_meas : Measurable staticJ := staticJ_antitone.measurable

theorem staticJ_integral (x : ℝ) (hx : 0 ≤ x) :
    staticJ x = ∫ y in Ici x, staticDensity y := by
  unfold staticJ Measure.real staticBaseMeasure
  rw [withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr hx),
    ← ofReal_integral_eq_lintegral_ofReal (staticDensity_integrableOn x hx) (ae_of_all _ staticDensity_nonneg)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => staticDensity_nonneg _)

theorem staticJ_crude_bound (x : ℝ) (hx : 0 ≤ x) :
    staticJ x ≤ (staticC^2)⁻¹*(1+x)⁻¹ := by
  rw [staticJ_integral x hx,← staticMajorant_integral x hx,← integral_const_mul]
  apply integral_mono_ae (staticDensity_integrableOn x hx) ((staticMajorant_integrable x hx).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact staticDensity_bound y (hx.trans hy)

theorem staticMassDensity_bound (x : ℝ) :
    staticMassDensity x ≤ 4*r x*q x := by
  unfold staticMassDensity
  have hh := mul_le_mul_of_nonneg_left (W_le x) (sq_nonneg (r x))
  unfold v radialV at hh
  have he : r x^2*(4*(q x/r x)) = 4*r x*q x := by
    field_simp [(r_pos x).ne']
    ring
  rwa [he] at hh

end M15.Jost522.Fredholm.Eulerian
