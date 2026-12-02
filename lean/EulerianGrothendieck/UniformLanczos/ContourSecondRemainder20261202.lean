import UniformLanczos.ActualContourResolvent20261202

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContourResolvent20261202
namespace UniformLanczos.ContourSecondRemainder20261202

/-- Exact second-order resolvent remainder on the literal support. -/
theorem resolvent_second_identity (z w x : ℂ) (hz : z-x ≠ 0) (hw : w-x ≠ 0) :
    (w-x)⁻¹-(z-x)⁻¹+(w-z)*(z-x)⁻¹^2 =
      (w-z)^2*(z-x)⁻¹^2*(w-x)⁻¹ := by
  field_simp
  <;> ring

theorem contour_second_pointwise (z w : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : separated z δ) (hw : separated w δ) (x : supportInterval) :
    ‖contourResolvent w δ hδ hw x - contourResolvent z δ hδ hz x +
      (w-z)*(contourResolvent z δ hδ hz x)^2‖ ≤ ‖w-z‖^2*δ⁻¹^3 := by
  change ‖(w-((x:ℝ):ℂ))⁻¹-(z-((x:ℝ):ℂ))⁻¹+
    (w-z)*(z-((x:ℝ):ℂ))⁻¹^2‖ ≤ _
  rw [resolvent_second_identity z w _ (separated_ne z δ hδ hz x)
    (separated_ne w δ hδ hw x),norm_mul,norm_mul,norm_pow,norm_pow]
  have hZ : ‖(z-((x:ℝ):ℂ))⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le (hz x)) hδ).mpr (hz x)
  have hW : ‖(w-((x:ℝ):ℂ))⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le (hw x)) hδ).mpr (hw x)
  calc
    _ ≤ ‖w-z‖^2*δ⁻¹^2*δ⁻¹ := by gcongr
    _ = _ := by ring

end UniformLanczos.ContourSecondRemainder20261202
#print axioms UniformLanczos.ContourSecondRemainder20261202.resolvent_second_identity
#print axioms UniformLanczos.ContourSecondRemainder20261202.contour_second_pointwise
