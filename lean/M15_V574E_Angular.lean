import M15_V574D_SignedTransmission
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The exact angular parametrization in eq:jp-flux (1322).
The logarithmic derivative is that of the actual outgoing solution. -/
noncomputable section
set_option maxHeartbeats 1000000
open Filter Topology
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General

variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "f" => generalFrequencyRightJost base q hq

theorem generalBaseCurrent_one (σ d x : ℝ) : baseCurrent P σ (d:ℂ) x = 1 := by
  have h := baseCurrent_right_limit P σ (d:ℂ)
  rw [baseCurrent_const P σ d] at h
  have he : baseCurrent P σ (d:ℂ) 0 = 1 := tendsto_nhds_unique tendsto_const_nhds h
  rw [baseCurrent_const P σ d,he]

theorem generalPhysicalCurrent (σ d x : ℝ) :
    (conj (f σ (d:ℂ) x)*deriv (f σ (d:ℂ)) x).im = q := by
  rw [(generalFrequencyRightJost_deriv base q hq σ (d:ℂ) x).deriv, generalFrequencyRightJost,
     show conj (rightJost P σ (d:ℂ) (q*x))*((q:ℂ)*deriv (rightJost P σ (d:ℂ)) (q*x)) =
       (q:ℂ)*(conj (rightJost P σ (d:ℂ) (q*x))*deriv (rightJost P σ (d:ℂ)) (q*x)) by ring]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change q*baseCurrent P σ (d:ℂ) (q*x) = q
  rw [generalBaseCurrent_one base q hq,mul_one]

def throatLogDerivative (σ d : ℝ) : ℂ := deriv (f σ (d:ℂ)) 0 / f σ (d:ℂ) 0

def throatAngle (σ d : ℝ) : ℝ := Complex.arg (throatLogDerivative base q hq σ d)

theorem throatLogDerivative_im (σ d : ℝ) :
    (throatLogDerivative base q hq σ d).im = q / Complex.normSq (f σ (d:ℂ) 0) := by
  unfold throatLogDerivative
  rw [Complex.div_im,← sub_div]
  have h := generalPhysicalCurrent base q hq σ d 0
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at h
  congr 1
  linarith

theorem throatLogDerivative_im_pos (σ d : ℝ) :
    0 < (throatLogDerivative base q hq σ d).im := by
  rw [throatLogDerivative_im]
  exact div_pos hq (Complex.normSq_pos.mpr (generalDet_throat_nonzero base q hq σ d).1)

theorem throatLogDerivative_nonzero (σ d : ℝ) : throatLogDerivative base q hq σ d ≠ 0 := by
  intro h
  have hh := throatLogDerivative_im_pos base q hq σ d
  rw [h,Complex.zero_im] at hh
  exact (lt_irrefl 0) hh

theorem throatAngle_interval (σ d : ℝ) :
    0 < throatAngle base q hq σ d ∧ throatAngle base q hq σ d < Real.pi := by
  unfold throatAngle
  have hp := throatLogDerivative_im_pos base q hq σ d
  have hn := Complex.arg_nonneg_iff.mpr hp.le
  have hs := Complex.sin_arg (throatLogDerivative base q hq σ d)
  constructor
  · refine lt_of_le_of_ne hn ?_
    intro he
    rw [← he,Real.sin_zero] at hs
    exact (div_pos hp (norm_pos_iff.mpr (throatLogDerivative_nonzero base q hq σ d))).ne' hs.symm
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')

theorem generalFlux_center (σ d : ℝ) :
    generalFrequencyFlux base q hq σ d =
      q^2 / Complex.normSq (f σ (d:ℂ) 0 * deriv (f σ (d:ℂ)) 0) := by
  rw [generalFrequencyFlux_det,generalDet_center,Complex.normSq_div,Complex.normSq_mul Complex.I,
      Complex.normSq_I,one_mul,Complex.normSq_ofReal,inv_div]
  ring

theorem generalFlux_logDerivative (σ d : ℝ) :
    generalFrequencyFlux base q hq σ d =
      (throatLogDerivative base q hq σ d).im^2 / Complex.normSq (throatLogDerivative base q hq σ d) := by
  rw [generalFlux_center,throatLogDerivative_im,throatLogDerivative,Complex.normSq_div,Complex.normSq_mul]
  have ha := (Complex.normSq_pos.mpr (generalDet_throat_nonzero base q hq σ d).1).ne'
  have hb := (Complex.normSq_pos.mpr (generalDet_throat_nonzero base q hq σ d).2).ne'
  field_simp [ha,hb]; ring

theorem generalFlux_angular (σ d : ℝ) :
    generalFrequencyFlux base q hq σ d = Real.sin (throatAngle base q hq σ d)^2 := by
  rw [generalFlux_logDerivative,throatAngle,Complex.sin_arg,div_pow,Complex.normSq_eq_norm_sq]

theorem eq1322_exact (σ d : ℝ) :
    let f₀ := generalFrequencyRightJost base 1 (by norm_num) σ (d:ℂ)
    let m := deriv f₀ 0 / f₀ 0
    let θ := Complex.arg m
    generalFrequencyFlux base 1 (by norm_num) σ d = 1 / ‖f₀ 0 * deriv f₀ 0‖^2 ∧
    generalFrequencyFlux base 1 (by norm_num) σ d = m.im^2 / ‖m‖^2 ∧
    generalFrequencyFlux base 1 (by norm_num) σ d = Real.sin θ^2 := by
  dsimp
  constructor
  · rw [generalFlux_center,Complex.normSq_eq_norm_sq]
    norm_num
  constructor
  · rw [generalFlux_logDerivative,Complex.normSq_eq_norm_sq]
    rfl
  · exact generalFlux_angular base 1 (by norm_num) σ d

theorem angular_sector_balance (σ₁ σ₂ d : ℝ) :
    generalFrequencyFlux base q hq σ₁ d = 4*generalFrequencyFlux base q hq σ₂ d ↔
      Real.sin (throatAngle base q hq σ₁ d) = 2*Real.sin (throatAngle base q hq σ₂ d) := by
  rw [generalFlux_angular, generalFlux_angular]
  have hp₁ := Real.sin_pos_of_pos_of_lt_pi (throatAngle_interval base q hq σ₁ d).1 (throatAngle_interval base q hq σ₁ d).2
  have hp₂ := Real.sin_pos_of_pos_of_lt_pi (throatAngle_interval base q hq σ₂ d).1 (throatAngle_interval base q hq σ₂ d).2
  constructor
  · intro h
    have he : (Real.sin (throatAngle base q hq σ₁ d) - 2*Real.sin (throatAngle base q hq σ₂ d)) *
      (Real.sin (throatAngle base q hq σ₁ d) + 2*Real.sin (throatAngle base q hq σ₂ d)) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with he | he
    · linarith
    · linarith
  · intro h
    rw [h]
    ring

end M15.Jost522.Fredholm.Parametric.General
