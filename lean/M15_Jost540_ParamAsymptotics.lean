import M15_Jost540_ParamFrequency

/-! Physical asymptotics and incident-normalized transmission at arbitrary
positive wave number in the original coordinate. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric
variable (q : ℝ) (hq : 0 < q)
local notation "P" => frequencyProfile q hq

include hq in
theorem frequency_dilation_top : Tendsto (fun x : ℝ => q*x) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos hq).2 tendsto_id

def frequencyIncoming (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := localIncoming P σ z (q*x)
def frequencyLocalReflected (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := localReflected P σ z (q*x)

theorem frequencySolution_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (frequencySolution q hq σ z) atTop (𝓝 1) :=
  (concrete_solution_normalized P σ z).comp (frequency_dilation_top q hq)

theorem frequencyIncoming_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => frequencyIncoming q hq σ z (-x)) atTop (𝓝 (frequencyAmplitude q hq σ z)) := by
  simpa only [frequencyIncoming,frequencyAmplitude,mul_neg,Function.comp_apply] using
    (localIncoming_left P σ z).comp (frequency_dilation_top q hq)

theorem frequencyReflected_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => frequencyLocalReflected q hq σ z (-x)) atTop (𝓝 (frequencyReflected q hq σ z)) := by
  simpa only [frequencyLocalReflected,frequencyReflected,mul_neg,Function.comp_apply] using
    (localReflected_left P σ z).comp (frequency_dilation_top q hq)

theorem frequencyIncoming_right (σ : ℝ) (z : ℂ) :
    Tendsto (frequencyIncoming q hq σ z) atTop (𝓝 1) :=
  (localIncoming_right P σ z).comp (frequency_dilation_top q hq)

theorem frequencyReflected_right (σ : ℝ) (z : ℂ) :
    Tendsto (frequencyLocalReflected q hq σ z) atTop (𝓝 0) :=
  (localReflected_right P σ z).comp (frequency_dilation_top q hq)

theorem frequencyRightJost_plane (σ : ℝ) (z : ℂ) (x : ℝ) :
    frequencyRightJost q hq σ z x =
      expPhase ((q:ℂ)*Complex.I) x*frequencyIncoming q hq σ z x +
      expPhase (-(q:ℂ)*Complex.I) x*frequencyLocalReflected q hq σ z x := by
  unfold frequencyRightJost frequencyIncoming frequencyLocalReflected
  rw [rightJost_plane_decomposition]
  unfold expPhase
  push_cast
  ring_nf

theorem frequencyRightJost_plane_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    deriv (frequencyRightJost q hq σ z) x = (q:ℂ)*Complex.I*
      (expPhase ((q:ℂ)*Complex.I) x*frequencyIncoming q hq σ z x -
        expPhase (-(q:ℂ)*Complex.I) x*frequencyLocalReflected q hq σ z x) := by
  rw [(frequencyRightJost_deriv q hq σ z x).deriv,rightJost_deriv_plane_decomposition]
  unfold frequencyIncoming frequencyLocalReflected expPhase
  push_cast
  ring_nf

theorem frequency_transmitted_input (σ d : ℝ) :
    Tendsto (fun x => frequencyTransmission q hq σ d * frequencyIncoming q hq σ (d:ℂ) (-x))
      atTop (𝓝 1) := by
  have h := (frequencyIncoming_left q hq σ (d:ℂ)).const_mul (frequencyTransmission q hq σ d)
  have he : frequencyTransmission q hq σ d * frequencyAmplitude q hq σ (d:ℂ) = 1 :=
    transmission_normalizes_incoming P σ d
  rwa [he] at h

theorem frequency_transmitted_output (σ d : ℝ) :
    Tendsto (fun x => frequencyTransmission q hq σ d * frequencyIncoming q hq σ (d:ℂ) x)
      atTop (𝓝 (frequencyTransmission q hq σ d)) := by
  simpa only [mul_one] using
    (frequencyIncoming_right q hq σ (d:ℂ)).const_mul (frequencyTransmission q hq σ d)

theorem frequency_no_right_incoming (σ d : ℝ) :
    Tendsto (fun x => frequencyTransmission q hq σ d * frequencyLocalReflected q hq σ (d:ℂ) x)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (frequencyReflected_right q hq σ (d:ℂ)).const_mul (frequencyTransmission q hq σ d)

end M15.Jost522.Fredholm.Parametric
