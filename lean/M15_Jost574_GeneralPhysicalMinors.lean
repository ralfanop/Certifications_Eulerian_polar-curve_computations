import M15_Jost574_GeneralScattering
import M15_Jost540_ParamPhysicalKernel
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Topology Matrix ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "ν" => base.measure
local notation "H" => Ltwo (Profile.measure P)

theorem general_frequency_measure_map :
    Measure.map (fun s : ℝ => s/q) (dilatedProfile base q hq).measure = ENNReal.ofReal q⁻¹ • ν := by
  ext S hS
  rw [Measure.map_apply (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q) hS, Measure.smul_apply,
    Profile.measure, Profile.measure, withDensity_apply _ (hS.preimage (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q)),
    withDensity_apply _ hS]
  have h1 : Integrable (dilatedProfile base q hq).density := (dilatedProfile base q hq).density_integrable
  have h2 : Integrable base.density := base.density_integrable
  rw [← ofReal_integral_eq_lintegral_ofReal h1.integrableOn
    (ae_of_all _ fun s => ((dilatedProfile base q hq).density_pos s).le),
    ← ofReal_integral_eq_lintegral_ofReal h2.integrableOn
    (ae_of_all _ fun s => (base.density_pos s).le)]
  change ENNReal.ofReal _ = ENNReal.ofReal q⁻¹ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
  congr 1
  rw [← integral_indicator (hS.preimage (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q)), ← integral_indicator hS]
  let g : ℝ → ℝ := S.indicator base.density
  have he : (fun s : ℝ => ((fun s : ℝ => s/q) ⁻¹' S).indicator (dilatedProfile base q hq).density s) =
      fun s => g (s/q)/q^2 := by
    funext s
    by_cases hs : s/q ∈ S
    · rw [indicator_of_mem (show s ∈ (fun s : ℝ => s/q) ⁻¹' S from hs)]
      unfold g
      rw [indicator_of_mem hs,dilated_density]
      rfl
    · rw [indicator_of_not_mem (show s ∉ (fun s : ℝ => s/q) ⁻¹' S from hs)]
      unfold g
      rw [indicator_of_not_mem hs,zero_div]
  rw [he,integral_div,Measure.integral_comp_div,abs_of_pos hq]
  simp only [smul_eq_mul]
  change q * (∫ x, g x) / q^2 = q⁻¹*(∫ x, g x)
  field_simp [hq.ne']
  ring


theorem general_frequencyWeight_at (σ : ℝ) (z : ℂ) (x : ℝ) :
    couplingWeight P σ z (q*x) = couplingWeight base σ z x := by
  unfold couplingWeight Profile.mv Profile.mw 
  rw [dilated_v_at,dilated_W_at,dilated_density,
    mul_comm q x,mul_div_cancel_right₀ _ hq.ne']
  have hd : base.v x+base.W x ≠ 0 := (base.density_pos x).ne'
  change (↑(base.v x/q^2/((base.v x+base.W x)/q^2)):ℂ) -
    (σ:ℂ)*z*(↑(base.W x/q^2/((base.v x+base.W x)/q^2)):ℂ) = _
  have hv : base.v x/q^2/((base.v x+base.W x)/q^2) = base.v x/(base.v x+base.W x) := by
    field_simp [hq.ne',hd]
  have hw : base.W x/q^2/((base.v x+base.W x)/q^2) = base.W x/(base.v x+base.W x) := by
    field_simp [hq.ne',hd]
  rw [hv,hw]
  rfl

theorem general_frequencyOperator_physical_kernel (σ : ℝ) (z : ℂ) (f : H) :
    (fun s => generalFrequencyOperator base q hq σ z f s) =ᵐ[Profile.measure P]
      fun s => ∫ y, freeGreenQ q (s/q) y * physicalPotential base σ z y * f (q*y) := by
  filter_upwards [concrete_pencil_kernel P σ z f] with s hs
  rw [show generalFrequencyOperator base q hq σ z f s = _ from hs]
  calc
    _ = ∫ w, freeGreen s w * physicalPotential P σ z w * f w := by
      calc
        _ = ∫ w, couplingWeight P σ z w * (freeGreen s w * f w) ∂Profile.measure P := by
          apply integral_congr_ae
          exact ae_of_all _ (fun _ => by ring)
        _ = _ := by
          rw [coupling_integral_density P]
          apply integral_congr_ae
          exact ae_of_all _ (fun w => by unfold physicalPotential; ring)
    _ = (q:ℂ) * ∫ y, freeGreen s (q*y) * physicalPotential P σ z (q*y) * f (q*y) := by
      let g : ℝ → ℂ := fun w => freeGreen s w * physicalPotential P σ z w * f w
      change (∫ w, g w) = (q:ℂ)*(∫ y, g (q*y))
      rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hq),Complex.real_smul]
      push_cast
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp [hn]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [general_scaled_physicalPotential_at base q hq]
      unfold freeGreenQ
      rw [mul_comm q (s/q),div_mul_cancel₀ _ hq.ne']
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

theorem general_frequencyDilation_preserving :
    MeasurePreserving (frequencyDilation q hq) (Profile.measure P) (ENNReal.ofReal q⁻¹ • ν) := by
  refine ⟨(frequencyDilation q hq).measurable,?_⟩
  rw [show (frequencyDilation q hq : ℝ → ℝ) = fun s => s/q from funext (frequencyDilation_apply q hq)]
  exact general_frequency_measure_map base q hq

theorem general_productMeasure_smul (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    productMeasure n (c • ν) = c^n • productMeasure n ν := by
  letI : IsFiniteMeasure (c • ν) := base.measure.smul_finite hc
  unfold productMeasure
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem general_frequencyTupleDilation_preserving (n : ℕ) :
    MeasurePreserving (frequencyTupleDilation q hq n) (productMeasure n (Profile.measure P))
      (productMeasure n (ENNReal.ofReal q⁻¹ • ν)) := by
  letI := base.measure.smul_finite (ENNReal.ofReal_ne_top (r := q⁻¹))
  exact measurePreserving_pi _ _ (fun _ : Fin n => general_frequencyDilation_preserving base q hq)

def general_physicalWeightedMinor {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => freeGreenQ q (x i) (x j)).det * ∏ j, couplingWeight base σ z (x j)

theorem general_physicalWeightedMinor_dilation {n : ℕ} (σ : ℝ) (z : ℂ) (s : TupleSpace n) :
    general_physicalWeightedMinor base q σ z (frequencyTupleDilation q hq n s) =
      ((q:ℂ)⁻¹)^n * weightedMinor (couplingWeight P σ z) s := by
  unfold general_physicalWeightedMinor weightedMinor
  simp only [frequencyTupleDilation_apply]
  have hx (j : Fin n) : q*(s j/q) = s j := by rw [mul_comm q,div_mul_cancel₀ _ hq.ne']
  have hM : (Matrix.of fun i j => freeGreenQ q (s i/q) (s j/q)) =
      (q:ℂ)⁻¹ • (Matrix.of fun i j => freeGreen (s i) (s j)) := by
    ext i j
    change freeGreenQ q (s i/q) (s j/q) = (q:ℂ)⁻¹*freeGreen (s i) (s j)
    unfold freeGreenQ
    rw [hx,hx,div_eq_mul_inv,mul_comm]
  rw [hM,Matrix.det_smul,Fintype.card_fin]
  have hw (j : Fin n) : couplingWeight base σ z (s j/q) = couplingWeight P σ z (s j) := by
    rw [← general_frequencyWeight_at base q hq σ z (s j/q),hx]
  simp_rw [hw]
  ring

theorem general_frequency_full_minor_physical (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullFredholmTerm n (Profile.measure P) (couplingWeight P σ z) =
      (∫ x, general_physicalWeightedMinor base q σ z x ∂productMeasure (n+1) ν) / ((n+1).factorial:ℂ) := by
  have h := (general_frequencyTupleDilation_preserving base q hq (n+1)).integral_comp'
    (general_physicalWeightedMinor base q σ z)
  simp_rw [general_physicalWeightedMinor_dilation base q hq] at h
  rw [integral_const_mul,general_productMeasure_smul base _ _ ENNReal.ofReal_ne_top,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le),Complex.real_smul] at h
  push_cast at h
  have hn : ((q:ℂ)⁻¹)^(n+1) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hq.ne'))
  unfold fullFredholmTerm
  rw [mul_left_cancel₀ hn h]

theorem general_frequency_det_physical_minors (σ : ℝ) (z : ℂ) :
    generalFrequencyDet base q hq σ z = 1 + ∑' n : ℕ,
      (∫ x, general_physicalWeightedMinor base q σ z x ∂productMeasure (n+1) ν) / ((n+1).factorial:ℂ) := by
  rw [generalFrequencyDet_full_minors]
  simp_rw [general_frequency_full_minor_physical base q hq]


end M15.Jost522.Fredholm.Parametric.General
