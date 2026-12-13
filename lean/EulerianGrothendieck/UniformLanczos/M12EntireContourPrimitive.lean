import UniformLanczos.M12ClosedPrimitiveTransport

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12EntireContourPrimitive

open UniformLanczos.M12ClosedPrimitiveTransport
/-- Use Mathlib's holomorphic primitive on a disk containing the
actual compact contour trace. No new primitive axiom is required. -/
theorem entire_contour_primitive (f : ℂ → ℂ) (γ : ℝ → ℂ)
    (hf : Differentiable ℂ f) (hγ : ContDiff ℝ 1 γ)
    (hclose : γ 0 = γ 1) :
    (∫ v in (0:ℝ)..1, f (γ v)*deriv γ v) = 0 := by
  obtain ⟨R,hR⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    hγ.continuous.continuousOn
  let U := Metric.ball (0:ℂ) (R+1)
  have hmem : MapsTo γ (Icc (0:ℝ) 1) U := by
    intro v hv
    change dist (γ v) 0 < R+1
    rw [dist_zero_right]
    linarith [hR v hv]
  have hd : DifferentiableOn ℂ f U := hf.differentiableOn
  obtain ⟨F,hF⟩ := hd.isExactOn_ball
  exact closed_primitive_transport f F γ U hγ hclose hmem hd.continuousOn hF

end UniformLanczos.M12EntireContourPrimitive
#print axioms UniformLanczos.M12EntireContourPrimitive.entire_contour_primitive
