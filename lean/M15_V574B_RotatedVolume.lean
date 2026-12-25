import M15_V574B_LensLimit
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace M15.LensEnvelope
open M15.BrokenStick
set_option linter.unnecessarySeqFocus false

/- The solid of revolution is a measurable subset of ℂ × ℝ, with ordinary
product Lebesgue measure: no radial integration formula is postulated. -/
def solid (h : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ -(h ‖p.1‖)/2 ≤ p.2 ∧ p.2 ≤ h ‖p.1‖/2}

theorem solid_measurable (h : ℝ → ℝ) (hc : Continuous h) :
    MeasurableSet (solid h) := by
  unfold solid
  exact (isClosed_le continuous_fst.norm continuous_const).measurableSet.inter
    ((isClosed_le ((hc.comp continuous_fst.norm).neg.div_const 2) continuous_snd).measurableSet.inter
    (isClosed_le continuous_snd ((hc.comp continuous_fst.norm).div_const 2)).measurableSet)

theorem solid_measurable_of_measurable (h : ℝ → ℝ) (hm : Measurable h) :
    MeasurableSet (solid h) := by
  unfold solid
  exact (measurableSet_le measurable_fst.norm measurable_const).inter
    ((measurableSet_le ((hm.comp measurable_fst.norm).neg.div_const 2) measurable_snd).inter
    (measurableSet_le measurable_snd ((hm.comp measurable_fst.norm).div_const 2)))

theorem solid_section (h : ℝ → ℝ) (z : ℂ) :
    MeasureTheory.volume (Prod.mk z ⁻¹' solid h) =
      (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r)) ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [show Prod.mk z ⁻¹' solid h = Icc (-(h ‖z‖)/2) (h ‖z‖/2) by ext t; simp [solid,hz]]
    rw [Real.volume_Icc,indicator_of_mem (show ‖z‖ ∈ Iic (1:ℝ) from hz)]
    congr 1; ring
  · rw [show Prod.mk z ⁻¹' solid h = ∅ by ext t; simp [solid,hz],
      measure_empty,indicator_of_not_mem (show ‖z‖ ∉ Iic (1:ℝ) from hz)]

theorem solid_lintegral_meas (h : ℝ → ℝ) (hc : Measurable h) :
    MeasureTheory.volume (solid h) =
      ENNReal.ofReal (2*Real.pi) * ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal r*ENNReal.ofReal (h r) := by
  change ((MeasureTheory.volume : Measure ℂ).prod (MeasureTheory.volume : Measure ℝ)) (solid h) = _
  rw [Measure.prod_apply (solid_measurable_of_measurable h hc)]
  simp_rw [solid_section]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r))
      ‖Complex.polarCoord.symm p‖) = _
  have he : (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r))
      ‖Complex.polarCoord.symm p‖) =
    ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r)) p.1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards with p hp
    rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
  rw [he]
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal r *
      (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r)) r) :=
    measurable_id.ennreal_ofReal.mul (hc.ennreal_ofReal.indicator measurableSet_Iic)
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r)) p.1 ∂(MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume) = _
  rw [setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (h r)) p.1) (hm.comp measurable_fst).aemeasurable]
  simp_rw [setLIntegral_const,Real.volume_Ioo,show Real.pi - -Real.pi = 2*Real.pi by ring]
  rw [lintegral_mul_const _ hm,mul_comm]
  simp_rw [← indicator_mul_right]
  rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic (1:ℝ) ∩ Ioi 0 = Ioc 0 1 := by ext r; simp [and_comm]
  rw [hset]

theorem solid_volume (h : ℝ → ℝ) (hc : Continuous h)
    (hn : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ h r) :
    MeasureTheory.volume (solid h) =
      ENNReal.ofReal (Real.pi*(∫ r in (0:ℝ)..1, 2*r*h r)) := by
  rw [solid_lintegral_meas h hc.measurable]
  have he : (∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal r*ENNReal.ofReal (h r)) =
      ENNReal.ofReal (∫ r in Ioc (0:ℝ) 1, r*h r) := by
    have hi : IntegrableOn (fun r : ℝ => r*h r) (Ioc 0 1) :=
      ((continuous_id.mul hc).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => mul_nonneg hr.1.le (hn _ (Ioc_subset_Icc_self hr)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ENNReal.ofReal_mul hr.1.le).symm
  rw [he,← ENNReal.ofReal_mul (by positivity),← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have heq : (fun r : ℝ => 2*r*h r) = fun r => 2*(r*h r) := by funext r; ring
  rw [heq,intervalIntegral.integral_const_mul]
  ring

theorem solid_mono {h k : ℝ → ℝ} (hle : ∀ r ∈ Icc (0:ℝ) 1, h r ≤ k r) :
    solid h ⊆ solid k := by
  rintro ⟨z,t⟩ ⟨hz,h1,h2⟩
  have h := hle ‖z‖ ⟨norm_nonneg _,hz⟩
  exact ⟨hz,by linarith,by linarith⟩

def lens : Set (ℂ × ℝ) := solid thickness
def finiteLens (N : ℕ) : Set (ℂ × ℝ) := solid (fun r => envelope (Bn N) (dn N) (chart r))

theorem lens_measure : MeasureTheory.volume lens = ENNReal.ofReal lensVolume := by
  unfold lens lensVolume
  exact solid_volume thickness thickness_cont (fun r hr => by rw [← chart_tent]; apply tent_nonneg; rw [abs_of_nonneg (chart_nonneg _)]; exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩))

theorem finiteLens_measure {N : ℕ} (hN : 3 ≤ N) :
    MeasureTheory.volume (finiteLens N) = ENNReal.ofReal (volume (Bn N) (dn N)) := by
  unfold finiteLens volume volumeIntegrand
  apply solid_volume _ ((envelope_cont _ _).comp chart_cont)
  intro r hr
  apply envelope_nonneg (Bn_nonneg (by omega)) (dn_lt_one hN)
  rw [abs_of_nonneg (chart_nonneg _)]
  exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)

theorem finiteLens_subset {N : ℕ} (hN : 3 ≤ N) : finiteLens N ⊆ lens := by
  apply solid_mono
  intro r hr
  rw [← chart_tent r]
  apply envelope_le_tent (by linarith [dn_le_missing hN]) (dn_lt_one hN)
  rw [abs_of_nonneg (chart_nonneg _)]
  exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)

theorem lens_measure_real : (MeasureTheory.volume : Measure (ℂ × ℝ)).real lens = lensVolume := by
  rw [Measure.real,lens_measure,ENNReal.toReal_ofReal]
  rw [lens_as_factor]
  exact mul_nonneg (by positivity) volumeFactor_zero_pos.le

theorem finiteLens_measure_real {N : ℕ} (hN : 3 ≤ N) :
    (MeasureTheory.volume : Measure (ℂ × ℝ)).real (finiteLens N) = volume (Bn N) (dn N) := by
  rw [Measure.real,finiteLens_measure hN,ENNReal.toReal_ofReal]
  unfold volume
  apply mul_nonneg Real.pi_pos.le
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r hr
  unfold volumeIntegrand
  apply mul_nonneg (by linarith [hr.1]) (envelope_nonneg (Bn_nonneg (by omega)) (dn_lt_one hN) _)
  rw [abs_of_nonneg (chart_nonneg _)]
  exact chart_le_one (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)

theorem actual_volume_deficit {N : ℕ} (hN : 3 ≤ N) :
    (MeasureTheory.volume : Measure (ℂ × ℝ)).real (lens \ finiteLens N) = lensVolume - volume (Bn N) (dn N) := by
  have hmeas : MeasurableSet (finiteLens N) := solid_measurable _ ((envelope_cont _ _).comp chart_cont)
  unfold Measure.real
  rw [measure_diff (finiteLens_subset hN) hmeas.nullMeasurableSet (by rw [finiteLens_measure hN]; exact ENNReal.ofReal_ne_top),
    ENNReal.toReal_sub_of_le (measure_mono (finiteLens_subset hN))
      (by rw [lens_measure]; exact ENNReal.ofReal_ne_top)]
  exact congrArg₂ (· - ·) lens_measure_real (finiteLens_measure_real hN)

theorem actual_scaled_volume_deficit_limit :
    Tendsto (fun N : ℕ => ((N:ℝ)+1)*(MeasureTheory.volume : Measure (ℂ × ℝ)).real (lens \ finiteLens N)/
      (MeasureTheory.volume : Measure (ℂ × ℝ)).real lens) atTop (𝓝 2) := by
  apply scaled_volume_deficit_limit.congr'
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [actual_volume_deficit hN,lens_measure_real]

end M15.LensEnvelope
