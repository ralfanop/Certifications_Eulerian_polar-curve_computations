import UniformLanczos.ComplexMultiplierAlgebra20261202
import UniformLanczos.ContourSecondRemainder20261202

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ActualContourResolvent20261202
open UniformLanczos.ComplexMultiplierAlgebra20261202
namespace UniformLanczos.ActualContourOperatorRemainder20261202

def R (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0<δ) (hz : separated z δ) :
    ComplexH M →L[ℂ] ComplexH M :=
  multiplierOperator M (contourResolvent z δ hδ hz)

theorem operator_lipschitz (M : ℕ) (z w : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hz : separated z δ) (hw : separated w δ) :
    ‖R M z δ hδ hz-R M w δ hδ hw‖ ≤ ‖z-w‖*δ⁻¹*δ⁻¹ := by
  unfold R
  rw [← complex_multiplier_sub]
  exact (multiplier_operator_norm M _).trans (contour_lipschitz z w δ hδ hz hw)

theorem operator_resolvent_identity (M : ℕ) (z w : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hz : separated z δ) (hw : separated w δ) :
    R M z δ hδ hz-R M w δ hδ hw =
      (w-z) • (R M z δ hδ hz*R M w δ hδ hw) := by
  unfold R
  rw [← complex_multiplier_sub,← complex_multiplier_mul,← complex_multiplier_smul]
  congr 1
  ext x
  change contourResolvent z δ hδ hz x-contourResolvent w δ hδ hw x =
    (w-z)*(contourResolvent z δ hδ hz x*contourResolvent w δ hδ hw x)
  rw [contour_difference]
  ring

end UniformLanczos.ActualContourOperatorRemainder20261202
#print axioms UniformLanczos.ActualContourOperatorRemainder20261202.operator_lipschitz
#print axioms UniformLanczos.ActualContourOperatorRemainder20261202.operator_resolvent_identity
