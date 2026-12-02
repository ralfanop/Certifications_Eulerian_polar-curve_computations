import UniformLanczos.ComplexCoordinateAlgebra20261202
import UniformLanczos.ActualContourOperatorRemainder20261202

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval)
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ActualContourResolvent20261202
open UniformLanczos.ActualContourOperatorRemainder20261202
open UniformLanczos.ComplexCoordinateAlgebra20261202
namespace UniformLanczos.ActualComplexJacobiInverse20261202

/-- The contour multiplier inverts the shifted literal coordinate
operator, rather than merely a formal scalar denominator. -/
theorem left_inverse (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0<δ) (hz : separated z δ) :
    (z • (1:ComplexH M →L[ℂ] ComplexH M)-J M)*R M z δ hδ hz=1 := by
  rw [← shift_operator]
  apply ContinuousLinearMap.ext
  intro v
  exact (contour_inverse M z δ hδ hz v).1

theorem right_inverse (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0<δ) (hz : separated z δ) :
    R M z δ hδ hz*(z • (1:ComplexH M →L[ℂ] ComplexH M)-J M)=1 := by
  rw [← shift_operator]
  apply ContinuousLinearMap.ext
  intro v
  exact (contour_inverse M z δ hδ hz v).2

theorem resolvent_bound (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0<δ) (hz : separated z δ) :
    ‖R M z δ hδ hz‖≤δ⁻¹ :=
  contour_operator_norm M z δ hδ hz

end UniformLanczos.ActualComplexJacobiInverse20261202
#print axioms UniformLanczos.ActualComplexJacobiInverse20261202.left_inverse
#print axioms UniformLanczos.ActualComplexJacobiInverse20261202.right_inverse
#print axioms UniformLanczos.ActualComplexJacobiInverse20261202.resolvent_bound
