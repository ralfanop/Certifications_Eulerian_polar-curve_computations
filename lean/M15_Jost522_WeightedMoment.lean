import Mathlib.MeasureTheory.Integral.Layercake
import M15_Jost522_Green

/-! Exact first-moment majorant for the weighted same-half-line rank-one
decomposition. The first moment of the specific Eulerian measure remains
an analytic hypothesis here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace M15.Jost522.Fredholm

theorem weighted_tail_mass (ν : Measure ℝ) :
    (∫⁻ s in Ioi (0:ℝ), ν {x : ℝ | s < |x|}) =
    ∫⁻ x, ENNReal.ofReal |x| ∂ν := by
  symm
  exact lintegral_eq_lintegral_meas_lt ν
    (Eventually.of_forall fun x => abs_nonneg x) continuous_abs.measurable.aemeasurable

theorem weighted_tail_mass_finite (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    (∫⁻ s in Ioi (0:ℝ), ν {x : ℝ | s < |x|}) < ∞ := by
  rw [weighted_tail_mass]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : ℝ => abs_nonneg x)).1 hm.hasFiniteIntegral

-- Squared norm of the oscillatory tail factors has exactly this tail mass.
theorem weighted_factor_sq_norm (ν : Measure ℝ) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal ‖(if s < |x| then waveKernel x 0 else 0)‖^2 ∂ν) =
       ν {x : ℝ | s < |x|} := by
  have hm : MeasurableSet {x : ℝ | s < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  calc
    _ = ∫⁻ x, {x : ℝ | s < |x|}.indicator (fun _ => (1:ℝ≥0∞)) x ∂ν := by
      apply lintegral_congr
      intro x
      by_cases h : s < |x| <;> simp [h,wave_abs]
    _ = _ := lintegral_indicator_one hm

theorem weighted_factor_integrated_mass (ν : Measure ℝ) :
    (∫⁻ s in Ioi (0:ℝ), ∫⁻ x,
      ENNReal.ofReal ‖(if s < |x| then waveKernel x 0 else 0)‖^2 ∂ν) =
      ∫⁻ x, ENNReal.ofReal |x| ∂ν := by
  simp_rw [weighted_factor_sq_norm]
  exact weighted_tail_mass ν

end M15.Jost522.Fredholm
