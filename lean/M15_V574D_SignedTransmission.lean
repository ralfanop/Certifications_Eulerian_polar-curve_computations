import M15_V574D_SignedBoundary

noncomputable section
set_option maxHeartbeats 1200000
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General

variable (base : Profile) (q : ℝ) (hq : q ≠ 0)

def signedIncoming (σ : ℝ) (z : ℂ) : ℝ → ℂ :=
  if hp : 0 < q then generalFrequencyIncoming base q hp σ z
  else fun x => conj (generalFrequencyIncoming base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)

def signedLocalReflected (σ : ℝ) (z : ℂ) : ℝ → ℂ :=
  if hp : 0 < q then generalFrequencyLocalReflected base q hp σ z
  else fun x => conj (generalFrequencyLocalReflected base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)

def signedReflected (σ : ℝ) (z : ℂ) : ℂ :=
  if hp : 0 < q then generalFrequencyReflected base q hp σ z
  else conj (generalFrequencyReflected base (-q) (neg_frequency_pos q hq hp) σ (conj z))

theorem signedIncoming_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => signedIncoming base q hq σ z (-x)) atTop (𝓝 (signedDet base q hq σ z)) := by
  by_cases hp : 0 < q
  · simpa only [signedIncoming,signedDet,dif_pos hp,generalFrequencyDet_amplitude] using
      generalFrequencyIncoming_left base q hp σ z
  · have h := Complex.continuous_conj.continuousAt.tendsto.comp
      (generalFrequencyIncoming_left base (-q) (neg_frequency_pos q hq hp) σ (conj z))
    simpa only [signedIncoming,signedDet,dif_neg hp,generalFrequencyDet_amplitude,Function.comp_def] using h

theorem signedReflected_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => signedLocalReflected base q hq σ z (-x)) atTop (𝓝 (signedReflected base q hq σ z)) := by
  by_cases hp : 0 < q
  · simpa only [signedLocalReflected,signedReflected,dif_pos hp] using
      generalFrequencyReflected_left base q hp σ z
  · have h := Complex.continuous_conj.continuousAt.tendsto.comp
      (generalFrequencyReflected_left base (-q) (neg_frequency_pos q hq hp) σ (conj z))
    simpa only [signedLocalReflected,signedReflected,dif_neg hp,Function.comp_def] using h

theorem signedIncoming_right (σ : ℝ) (z : ℂ) :
    Tendsto (signedIncoming base q hq σ z) atTop (𝓝 1) := by
  by_cases hp : 0 < q
  · simpa only [signedIncoming,dif_pos hp] using generalFrequencyIncoming_right base q hp σ z
  · have h := Complex.continuous_conj.continuousAt.tendsto.comp
      (generalFrequencyIncoming_right base (-q) (neg_frequency_pos q hq hp) σ (conj z))
    simpa only [signedIncoming,dif_neg hp,Function.comp_def,map_one] using h

theorem signedReflected_right (σ : ℝ) (z : ℂ) :
    Tendsto (signedLocalReflected base q hq σ z) atTop (𝓝 0) := by
  by_cases hp : 0 < q
  · simpa only [signedLocalReflected,dif_pos hp] using generalFrequencyReflected_right base q hp σ z
  · have h := Complex.continuous_conj.continuousAt.tendsto.comp
      (generalFrequencyReflected_right base (-q) (neg_frequency_pos q hq hp) σ (conj z))
    simpa only [signedLocalReflected,dif_neg hp,Function.comp_def,map_zero] using h

theorem signedRight_plane (σ : ℝ) (z : ℂ) (x : ℝ) :
    signedRightJost base q hq σ z x =
      expPhase ((q:ℂ)*Complex.I) x*signedIncoming base q hq σ z x +
      expPhase (-(q:ℂ)*Complex.I) x*signedLocalReflected base q hq σ z x := by
  by_cases hp : 0 < q
  · simpa only [signedRightJost,signedIncoming,signedLocalReflected,dif_pos hp] using
      generalFrequencyRightJost_plane base q hp σ z x
  · have h := congrArg conj (generalFrequencyRightJost_plane base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)
    simpa only [signedRightJost,signedIncoming,signedLocalReflected,dif_neg hp,map_add,map_mul,expPhase,
      ← Complex.exp_conj,Complex.ofReal_neg,map_neg,Complex.conj_I,Complex.conj_ofReal,
      neg_neg,mul_neg,neg_mul] using h

theorem signedTransmission_input (σ d : ℝ) :
    Tendsto (fun x => signedTransmission base q hq σ d * signedIncoming base q hq σ (d:ℂ) (-x)) atTop (𝓝 1) := by
  have h := (signedIncoming_left base q hq σ (d:ℂ)).const_mul (signedTransmission base q hq σ d)
  simpa only [signedTransmission,inv_mul_cancel₀ (signedDet_real_nonzero base q hq σ d)] using h

theorem signedTransmission_output (σ d : ℝ) :
    Tendsto (fun x => signedTransmission base q hq σ d * signedIncoming base q hq σ (d:ℂ) x) atTop
      (𝓝 (signedTransmission base q hq σ d)) := by
  simpa only [mul_one] using (signedIncoming_right base q hq σ (d:ℂ)).const_mul (signedTransmission base q hq σ d)

theorem signedTransmission_no_right_incident (σ d : ℝ) :
    Tendsto (fun x => signedTransmission base q hq σ d*signedLocalReflected base q hq σ (d:ℂ) x)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using (signedReflected_right base q hq σ (d:ℂ)).const_mul (signedTransmission base q hq σ d)

theorem signedFlux_identity (σ d : ℝ) :
    Complex.normSq (signedDet base q hq σ (d:ℂ)) -
      Complex.normSq (signedReflected base q hq σ (d:ℂ)) = 1 := by
  by_cases hp : 0 < q
  · simpa only [signedDet,signedReflected,dif_pos hp,generalFrequencyDet_amplitude] using
      generalFrequency_flux_conservation base q hp σ d
  · simpa only [signedDet,signedReflected,dif_neg hp,Complex.conj_ofReal,Complex.normSq_conj,
      generalFrequencyDet_amplitude] using generalFrequency_flux_conservation base (-q) (neg_frequency_pos q hq hp) σ d

def signedTransmissionFlux (σ d : ℝ) : ℝ := Complex.normSq (signedTransmission base q hq σ d)
def signedReflectionFlux (σ d : ℝ) : ℝ := Complex.normSq (signedReflected base q hq σ (d:ℂ)*signedTransmission base q hq σ d)

theorem signedTransmissionFlux_pos (σ d : ℝ) : 0 < signedTransmissionFlux base q hq σ d := by
  unfold signedTransmissionFlux signedTransmission
  exact Complex.normSq_pos.mpr (inv_ne_zero (signedDet_real_nonzero base q hq σ d))

theorem signedFlux_unitarity (σ d : ℝ) :
    signedTransmissionFlux base q hq σ d + signedReflectionFlux base q hq σ d = 1 := by
  unfold signedTransmissionFlux signedReflectionFlux signedTransmission
  rw [Complex.normSq_mul,Complex.normSq_inv]
  have h := signedFlux_identity base q hq σ d
  have hn : Complex.normSq (signedDet base q hq σ (d:ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr (signedDet_real_nonzero base q hq σ d)).ne'
  field_simp
  linarith

theorem signedTransmissionFlux_le_one (σ d : ℝ) : signedTransmissionFlux base q hq σ d ≤ 1 := by
  have h := signedFlux_unitarity base q hq σ d
  have h' : 0 ≤ signedReflectionFlux base q hq σ d := Complex.normSq_nonneg _
  linarith

end M15.Jost522.Fredholm.Parametric.General
