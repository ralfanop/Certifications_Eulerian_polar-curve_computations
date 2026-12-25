import M15_Jost540_ParamFrequencyProfile

/-! Exact change of density under the physical dilation. -/
noncomputable section
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm.Parametric

variable (q : ℝ) (hq : 0 < q)

local notation "P" => frequencyProfile q hq
local notation "ν" => Eulerian.potential.measure

theorem frequency_measure_map :
    Measure.map (fun s : ℝ => s/q) (frequencyProfile q hq).measure = ENNReal.ofReal q⁻¹ • ν := by
  ext S hS
  rw [Measure.map_apply (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q) hS, Measure.smul_apply,
    Profile.measure, PotentialData.measure, withDensity_apply _ (hS.preimage (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q)),
    withDensity_apply _ hS]
  have h1 : Integrable (frequencyProfile q hq).density := (frequencyProfile q hq).density_integrable
  have h2 : Integrable Eulerian.potential.density := Eulerian.potential.density_integrable
  rw [← ofReal_integral_eq_lintegral_ofReal h1.integrableOn
    (ae_of_all _ fun s => ((frequencyProfile q hq).density_pos s).le),
    ← ofReal_integral_eq_lintegral_ofReal h2.integrableOn
    (ae_of_all _ fun s => (Eulerian.potential.density_pos s).le)]
  change ENNReal.ofReal _ = ENNReal.ofReal q⁻¹ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
  congr 1
  rw [← integral_indicator (hS.preimage (show Measurable (fun s : ℝ => s/q) from measurable_id.div_const q)), ← integral_indicator hS]
  let g : ℝ → ℝ := S.indicator Eulerian.potential.density
  have he : (fun s : ℝ => ((fun s : ℝ => s/q) ⁻¹' S).indicator (frequencyProfile q hq).density s) =
      fun s => g (s/q)/q^2 := by
    funext s
    by_cases hs : s/q ∈ S
    · rw [indicator_of_mem (show s ∈ (fun s : ℝ => s/q) ⁻¹' S from hs)]
      unfold g
      rw [indicator_of_mem hs,frequencyProfile_density]
      rfl
    · rw [indicator_of_not_mem (show s ∉ (fun s : ℝ => s/q) ⁻¹' S from hs)]
      unfold g
      rw [indicator_of_not_mem hs,zero_div]
  rw [he,integral_div,Measure.integral_comp_div,abs_of_pos hq]
  simp only [smul_eq_mul]
  change q * (∫ x, g x) / q^2 = q⁻¹*(∫ x, g x)
  field_simp [hq.ne']
  ring

end M15.Jost522.Fredholm.Parametric
