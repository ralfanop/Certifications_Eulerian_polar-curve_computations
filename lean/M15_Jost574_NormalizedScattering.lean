import M15_Jost574_NormalizedOrderTwo
import M15_Jost574_GeneralPhysicalMinors
import M15_Jost574_NormalizedNonnegative

/-! Nonvanishing, flux conservation and throat evaluation of the
physical scattering data for every normalized natural order and q > 0. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq

theorem generalDet_center (σ : ℝ) (z : ℂ) :
    generalFrequencyDet base q hq σ z =
      generalFrequencyRightJost base q hq σ z 0 *
        deriv (generalFrequencyRightJost base q hq σ z) 0 / (Complex.I*(q:ℂ)) := by
  have hh := generalFrequencyWronskian_identity base q hq σ z 0
  unfold generalFrequencyWronskian at hh
  rw [(generalFrequencyRightJost_deriv base q hq σ z 0).deriv,
    (generalFrequencyLeftJost_deriv base q hq σ z 0).deriv] at hh
  rw [(generalFrequencyRightJost_deriv base q hq σ z 0).deriv]
  simp only [generalFrequencyLeftJost,generalFrequencyRightJost,mul_zero,leftJost,neg_zero,
    (leftJost_deriv P σ z 0).deriv] at hh ⊢
  have hqn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [Complex.I_ne_zero,hqn]
  linear_combination -hh/2

theorem generalIncoming_normSq_ge_one (σ d : ℝ) :
    1 ≤ Complex.normSq (generalFrequencyAmplitude base q hq σ (d:ℂ)) := by
  linarith [generalFrequency_flux_conservation base q hq σ d,
    Complex.normSq_nonneg (generalFrequencyReflected base q hq σ (d:ℂ))]

theorem generalDet_normSq_ge_one (σ d : ℝ) :
    1 ≤ Complex.normSq (generalFrequencyDet base q hq σ (d:ℂ)) := by
  rw [generalFrequencyDet_amplitude]
  exact generalIncoming_normSq_ge_one base q hq σ d

theorem generalFlux_pos (σ d : ℝ) : 0 < generalFrequencyFlux base q hq σ d := by
  rw [generalFrequencyFlux_det]
  exact inv_pos.mpr (zero_lt_one.trans_le (generalDet_normSq_ge_one base q hq σ d))

theorem generalFlux_le_one (σ d : ℝ) : generalFrequencyFlux base q hq σ d ≤ 1 := by
  rw [generalFrequencyFlux_det]
  exact inv_le_one_of_one_le₀ (generalDet_normSq_ge_one base q hq σ d)

def generalReflection (σ d : ℝ) : ℂ :=
  generalFrequencyReflected base q hq σ (d:ℂ) * generalFrequencyTransmission base q hq σ d

def generalReflectionFlux (σ d : ℝ) : ℝ := Complex.normSq (generalReflection base q hq σ d)

theorem generalReflectionFlux_identity (σ d : ℝ) :
    generalReflectionFlux base q hq σ d =
      Complex.normSq (generalFrequencyReflected base q hq σ (d:ℂ)) *
      generalFrequencyFlux base q hq σ d := by
  unfold generalReflectionFlux generalReflection generalFrequencyFlux transmissionFlux
  rw [Complex.normSq_mul]
  rfl

theorem generalFlux_unitarity (σ d : ℝ) :
    generalFrequencyFlux base q hq σ d+generalReflectionFlux base q hq σ d = 1 := by
  rw [generalReflectionFlux_identity,generalFrequencyFlux_det,generalFrequencyDet_amplitude]
  have ha := generalIncoming_normSq_ge_one base q hq σ d
  have he := generalFrequency_flux_conservation base q hq σ d
  have hn := (zero_lt_one.trans_le ha).ne'
  field_simp [hn]
  linarith

theorem generalReflectionFlux_lt_one (σ d : ℝ) : generalReflectionFlux base q hq σ d < 1 := by
  linarith [generalFlux_unitarity base q hq σ d,generalFlux_pos base q hq σ d]

theorem generalDet_throat_nonzero (σ d : ℝ) :
    generalFrequencyRightJost base q hq σ (d:ℂ) 0 ≠ 0 ∧
    deriv (generalFrequencyRightJost base q hq σ (d:ℂ)) 0 ≠ 0 := by
  have he := generalDet_center base q hq σ (d:ℂ)
  have hn := generalFrequencyDet_nonzero base q hq σ d
  constructor
  · intro h
    rw [h,zero_mul,zero_div] at he
    exact hn he
  · intro h
    rw [h,mul_zero,zero_div] at he
    exact hn he

end M15.Jost522.Fredholm.Parametric.General

namespace M15.Normalized
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric
open M15.Jost522.Fredholm.Parametric.General


theorem all_order_fredholm_jost (n : ℕ) (q : ℝ) (hq : 0 < q) (σ : ℝ) (z : ℂ) :
    generalFrequencyDet (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z = generalFrequencyAmplitude (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z ∧
      ∀ x, generalFrequencyWronskian (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z x = 2*Complex.I*(q:ℂ)*generalFrequencyDet (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z :=
  ⟨generalFrequencyDet_amplitude (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z, generalFrequencyWronskian_identity (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z⟩

theorem all_order_physical_minors (n : ℕ) (q : ℝ) (hq : 0 < q) (σ : ℝ) (z : ℂ) :
    generalFrequencyDet (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z = 1+∑' j : ℕ,
      (∫ x, general_physicalWeightedMinor (Generator.scatteringProfile (normalizedGenerator n)) q σ z x ∂productMeasure (j+1) (Profile.measure (Generator.scatteringProfile (normalizedGenerator n)))) / ((j+1).factorial:ℂ) :=
  general_frequency_det_physical_minors (Generator.scatteringProfile (normalizedGenerator n)) q hq σ z

theorem all_order_transmission (n : ℕ) (q : ℝ) (hq : 0 < q) (σ d : ℝ) :
    0 < generalFrequencyFlux (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d ∧ generalFrequencyFlux (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d ≤ 1 ∧
    generalFrequencyFlux (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d + generalReflectionFlux (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d = 1 :=
  ⟨generalFlux_pos (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d,generalFlux_le_one (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d,generalFlux_unitarity (Generator.scatteringProfile (normalizedGenerator n)) q hq σ d⟩

end M15.Normalized
