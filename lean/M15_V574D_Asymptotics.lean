import M15_V574D_SignedMinors
import M15_Jost540_ParamAsymptotics

/-! Physical asymptotics and incident-normalized transmission at arbitrary
positive wave number in the original coordinate. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq

def generalFrequencyIncoming (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := localIncoming P σ z (q*x)
def generalFrequencyLocalReflected (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := localReflected P σ z (q*x)

theorem generalFrequencySolution_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (generalFrequencySolution base q hq σ z) atTop (𝓝 1) :=
  (concrete_solution_normalized P σ z).comp (frequency_dilation_top q hq)

theorem generalFrequencyIncoming_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => generalFrequencyIncoming base q hq σ z (-x)) atTop (𝓝 (generalFrequencyAmplitude base q hq σ z)) := by
  simpa only [generalFrequencyIncoming,generalFrequencyAmplitude,mul_neg,Function.comp_apply] using
    (localIncoming_left P σ z).comp (frequency_dilation_top q hq)

theorem generalFrequencyReflected_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => generalFrequencyLocalReflected base q hq σ z (-x)) atTop (𝓝 (generalFrequencyReflected base q hq σ z)) := by
  simpa only [generalFrequencyLocalReflected,generalFrequencyReflected,mul_neg,Function.comp_apply] using
    (localReflected_left P σ z).comp (frequency_dilation_top q hq)

theorem generalFrequencyIncoming_right (σ : ℝ) (z : ℂ) :
    Tendsto (generalFrequencyIncoming base q hq σ z) atTop (𝓝 1) :=
  (localIncoming_right P σ z).comp (frequency_dilation_top q hq)

theorem generalFrequencyReflected_right (σ : ℝ) (z : ℂ) :
    Tendsto (generalFrequencyLocalReflected base q hq σ z) atTop (𝓝 0) :=
  (localReflected_right P σ z).comp (frequency_dilation_top q hq)

theorem generalFrequencyRightJost_plane (σ : ℝ) (z : ℂ) (x : ℝ) :
    generalFrequencyRightJost base q hq σ z x =
      expPhase ((q:ℂ)*Complex.I) x*generalFrequencyIncoming base q hq σ z x +
      expPhase (-(q:ℂ)*Complex.I) x*generalFrequencyLocalReflected base q hq σ z x := by
  unfold generalFrequencyRightJost generalFrequencyIncoming generalFrequencyLocalReflected
  rw [rightJost_plane_decomposition]
  unfold expPhase
  push_cast
  ring_nf

theorem generalFrequencyRightJost_plane_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    deriv (generalFrequencyRightJost base q hq σ z) x = (q:ℂ)*Complex.I*
      (expPhase ((q:ℂ)*Complex.I) x*generalFrequencyIncoming base q hq σ z x -
        expPhase (-(q:ℂ)*Complex.I) x*generalFrequencyLocalReflected base q hq σ z x) := by
  rw [(generalFrequencyRightJost_deriv base q hq σ z x).deriv,rightJost_deriv_plane_decomposition]
  unfold generalFrequencyIncoming generalFrequencyLocalReflected expPhase
  push_cast
  ring_nf

theorem generalFrequency_transmitted_input (σ d : ℝ) :
    Tendsto (fun x => generalFrequencyTransmission base q hq σ d * generalFrequencyIncoming base q hq σ (d:ℂ) (-x))
      atTop (𝓝 1) := by
  have h := (generalFrequencyIncoming_left base q hq σ (d:ℂ)).const_mul (generalFrequencyTransmission base q hq σ d)
  have he : generalFrequencyTransmission base q hq σ d * generalFrequencyAmplitude base q hq σ (d:ℂ) = 1 :=
    transmission_normalizes_incoming P σ d
  rwa [he] at h

theorem generalFrequency_transmitted_output (σ d : ℝ) :
    Tendsto (fun x => generalFrequencyTransmission base q hq σ d * generalFrequencyIncoming base q hq σ (d:ℂ) x)
      atTop (𝓝 (generalFrequencyTransmission base q hq σ d)) := by
  simpa only [mul_one] using
    (generalFrequencyIncoming_right base q hq σ (d:ℂ)).const_mul (generalFrequencyTransmission base q hq σ d)

theorem generalFrequency_no_right_incoming (σ d : ℝ) :
    Tendsto (fun x => generalFrequencyTransmission base q hq σ d * generalFrequencyLocalReflected base q hq σ (d:ℂ) x)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (generalFrequencyReflected_right base q hq σ (d:ℂ)).const_mul (generalFrequencyTransmission base q hq σ d)

end M15.Jost522.Fredholm.Parametric.General
