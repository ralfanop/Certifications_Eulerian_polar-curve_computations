import UniformLanczos.ComplexFiniteFunctionalCalculus20261202
import UniformLanczos.ContourSecondRemainder20261202

noncomputable section
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexMultiplierEntries20261202
open UniformLanczos.ComplexFiniteFunctionalCalculus20261202
open UniformLanczos.ActualContourResolvent20261202
open UniformLanczos.ContourSecondRemainder20261202
open UniformLanczos.ComplexMultiplierAlgebra20261202
namespace UniformLanczos.ActualContourEntryRemainder20261202

theorem entry_sub (M : ℕ) [Fact (4≤M)] (f g : C(supportInterval,ℂ)) (i j : ℕ) :
    entry M (f-g) i j=entry M f i j-entry M g i j := by
  unfold entry
  rw [complex_multiplier_sub,ContinuousLinearMap.sub_apply,inner_sub_right]

set_option maxHeartbeats 2000000 in
theorem contour_entry_second_bound (M : ℕ) [Fact (4≤M)] (z w : ℂ)
    (δ : ℝ) (hδ : 0<δ) (hz : separated z δ) (hw : separated w δ) (i j : ℕ) :
    ‖entry M (contourResolvent w δ hδ hw) i j -
      entry M (contourResolvent z δ hδ hz) i j +
      (w-z)*entry M ((contourResolvent z δ hδ hz)^2) i j‖ ≤ ‖w-z‖^2*δ⁻¹^3 := by
  rw [← entry_sub,← entry_smul,← entry_add]
  apply (entry_bound M _ i j).trans
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  simpa only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.pow_apply] using contour_second_pointwise z w δ hδ hz hw x

end UniformLanczos.ActualContourEntryRemainder20261202
#print axioms UniformLanczos.ActualContourEntryRemainder20261202.entry_sub
#print axioms UniformLanczos.ActualContourEntryRemainder20261202.contour_entry_second_bound
