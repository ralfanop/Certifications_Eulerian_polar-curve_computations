import M15_V574B_RawRows

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace M15.LensEnvelope.RawRows
open M15.BrokenStick
set_option linter.unnecessarySeqFocus false

def gapRadius : ℝ := cutoff (15/16)
def annularHeight (c r : ℝ) : ℝ := (Ici gapRadius).indicator (fun x => c*thickness x) r
def annulusLens (c : ℝ) : Set (ℂ × ℝ) := solid (annularHeight c)

theorem gapRadius_nonneg : 0 ≤ gapRadius := cutoff_nonneg _
theorem gapRadius_le_one : gapRadius ≤ 1 := cutoff_le_one (by norm_num) (by norm_num)
theorem gapRadius_sq : gapRadius^2 = 15/17 := by
  unfold gapRadius
  rw [cutoff_sq (by norm_num) (by norm_num)]
  norm_num

theorem gapRadius_pos : 0 < gapRadius := by
  have h := gapRadius_nonneg
  nlinarith [gapRadius_sq]

theorem annularHeight_measurable (c : ℝ) : Measurable (annularHeight c) :=
  (continuous_const.mul thickness_cont).measurable.indicator measurableSet_Ici

theorem annular_height_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ annularHeight c r := by
  have h : 0 ≤ thickness r := by
    rw [← chart_tent]
    apply tent_nonneg
    rw [abs_of_nonneg (chart_nonneg _)]
    exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)
  unfold annularHeight
  by_cases hx : r ∈ Ici gapRadius
  · rw [indicator_of_mem hx]; exact mul_nonneg hc h
  · rw [indicator_of_not_mem hx]

theorem annulus_measure (c : ℝ) (hc : 0 ≤ c) :
    MeasureTheory.volume (annulusLens c) =
      ENNReal.ofReal (Real.pi*c*(radialPrimitive 1-radialPrimitive gapRadius)) := by
  rw [annulusLens,solid_lintegral_meas _ (annularHeight_measurable c)]
  have he : (∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (annularHeight c r)) =
      ∫⁻ r in Icc gapRadius 1, ENNReal.ofReal (r*(c*thickness r)) := by
    have hh : (∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (annularHeight c r)) =
        ∫⁻ r in Ioc (0:ℝ) 1, (Ici gapRadius).indicator (fun x => ENNReal.ofReal (x*(c*thickness x))) r := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hx : r ∈ Ici gapRadius
      · rw [annularHeight,indicator_of_mem hx,indicator_of_mem hx,ENNReal.ofReal_mul hr.1.le]
      · rw [annularHeight,indicator_of_not_mem hx,indicator_of_not_mem hx,ENNReal.ofReal_zero,mul_zero]
    rw [hh,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici gapRadius ∩ Ioc (0:ℝ) 1 = Icc gapRadius 1 := by
      ext x
      simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]
      constructor
      · rintro ⟨h,_,h'⟩; exact ⟨h,h'⟩
      · rintro ⟨h,h'⟩; exact ⟨h,gapRadius_pos.trans_le h,h'⟩
    rw [hs]
  rw [he]
  have hi : IntegrableOn (fun r : ℝ => r*(c*thickness r)) (Icc gapRadius 1) :=
    (continuous_id.mul (continuous_const.mul thickness_cont)).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← ENNReal.ofReal_mul (by positivity),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le gapRadius_le_one]
    congr 1
    have hf : (fun r : ℝ => r*(c*thickness r)) = fun r => (c/2)*radialIntegrand r := by
      funext r; unfold radialIntegrand; ring
    rw [hf,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_primitive_deriv r)
        (radialIntegrand_cont.intervalIntegrable _ _)]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨gapRadius_nonneg.trans hr.1,hr.2⟩
    have h := annular_height_nonneg hc hr'
    rw [annularHeight,indicator_of_mem (show r ∈ Ici gapRadius from hr.1)] at h
    exact mul_nonneg hr'.1 h

theorem annulus_primitive_gap :
    radialPrimitive 1-radialPrimitive gapRadius = 2*(Real.log (17/16)-1/17) := by
  unfold radialPrimitive
  rw [gapRadius_sq]
  norm_num
  have h : Real.log 2 - Real.log ((32:ℝ)/17) = Real.log (17/16) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

theorem annulus_primitive_pos :
    0 < radialPrimitive 1-radialPrimitive gapRadius := by
  rw [annulus_primitive_gap]
  have h := Real.log_lt_sub_one_of_pos (show 0 < (16:ℝ)/17 by norm_num) (by norm_num)
  have he : Real.log (16/17:ℝ) = -Real.log (17/16:ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [he] at h
  linarith

theorem annulus_small_subset : annulusLens (2/3) ⊆ annulusLens 1 := by
  apply solid_mono
  intro r hr
  by_cases h : r ∈ Ici gapRadius
  · have hh := annular_height_nonneg (show (0:ℝ) ≤ 1 by norm_num) hr
    rw [annularHeight,indicator_of_mem h,one_mul] at hh
    simp only [annularHeight,indicator_of_mem h,one_mul]
    linarith
  · simp [annularHeight,indicator_of_not_mem h]

theorem annulus_big_subset_lens : annulusLens 1 ⊆ lens := by
  apply solid_mono
  intro r hr
  by_cases h : r ∈ Ici gapRadius
  · simp [annularHeight,indicator_of_mem h]
  · rw [annularHeight,indicator_of_not_mem h]
    rw [← chart_tent]
    apply tent_nonneg
    rw [abs_of_nonneg (chart_nonneg _)]
    exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)

theorem raw_gap_contains_annulus (N : ℕ) :
    annulusLens 1 \ annulusLens (2/3) ⊆ lens \ rawSolid N := by
  rintro a ⟨ha,hn⟩
  refine ⟨annulus_big_subset_lens ha,?_⟩
  intro hraw
  rcases ha with ⟨hr,hlo,hhi⟩
  apply hn
  by_cases h : ‖a.1‖ ∈ Ici gapRadius
  · have hchart : 15/16 ≤ chart ‖a.1‖ :=
      (chart_ge_contact_iff (by norm_num) (by norm_num) (norm_nonneg _)).2 h
    have hh := raw_outer_bound hraw hchart
    have hh' := abs_le.mp hh
    refine ⟨hr,?_,?_⟩ <;>
      rw [annularHeight,indicator_of_mem h] <;> linarith
  · rw [annularHeight,indicator_of_not_mem h] at hlo hhi
    exact ⟨hr,by rw [annularHeight,indicator_of_not_mem h]; linarith,
      by rw [annularHeight,indicator_of_not_mem h]; linarith⟩

theorem annulus_gap_measure :
    MeasureTheory.volume (annulusLens 1 \ annulusLens (2/3)) =
      ENNReal.ofReal ((2*Real.pi/3)*(Real.log (17/16)-1/17)) := by
  rw [measure_diff annulus_small_subset
    (solid_measurable_of_measurable _ (annularHeight_measurable _)).nullMeasurableSet
      (by rw [annulus_measure _ (by norm_num)]; exact ENNReal.ofReal_ne_top),
    annulus_measure _ (by norm_num),annulus_measure _ (by norm_num),← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) annulus_primitive_pos.le)]
  congr 1
  rw [annulus_primitive_gap]
  ring

theorem raw_uniform_volume_deficit (N : ℕ) :
    ENNReal.ofReal ((2*Real.pi/3)*(Real.log (17/16)-1/17)) ≤
      MeasureTheory.volume (lens \ rawSolid N) := by
  rw [← annulus_gap_measure]
  exact measure_mono (raw_gap_contains_annulus N)

theorem raw_uniform_deficit_positive :
    0 < (2*Real.pi/3)*(Real.log (17/16)-1/17) := by
  have h := annulus_primitive_pos
  rw [annulus_primitive_gap] at h
  exact mul_pos (by positivity) (by linarith)

theorem raw_uniform_volume_deficit_real (N : ℕ) :
    (2*Real.pi/3)*(Real.log (17/16)-1/17) ≤
      (MeasureTheory.volume (lens \ rawSolid N)).toReal := by
  have hf : MeasureTheory.volume (lens \ rawSolid N) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono diff_subset)
    rw [lens_measure]
    exact ENNReal.ofReal_lt_top
  have h := ENNReal.toReal_mono hf (raw_uniform_volume_deficit N)
  rw [ENNReal.toReal_ofReal raw_uniform_deficit_positive.le] at h
  exact h

end M15.LensEnvelope.RawRows
