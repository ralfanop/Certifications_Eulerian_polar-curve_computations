import UniformLanczos.M12AllOrderRealBasis
import UniformLanczos.M12AllOrderParity
import UniformLanczos.ActualWeightedHilbert20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family family_degree_monic family_orthogonal interior_nonroot)
open UniformLanczos.Theorem59
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderGram UniformLanczos.M12AllOrderNormalized UniformLanczos.M12AllOrderWeightedMeasure UniformLanczos.M12AllOrderRealBasis UniformLanczos.M12AllOrderParity
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure WeightedH coordinateVector coordinateOperator coordinate_ae coordinate_operator_norm)
open UniformLanczos.Rate514ConcreteBridge
local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc
namespace UniformLanczos.M12AllOrderRealJacobi

theorem coordinate_poly (M : ℕ) [Fact (0 < M)] (p : ℝ[X]) :
    coordinateOperator M (polyImage M p) = polyImage M (X*p) := by
  change coordinateVector M (polyImage M p) = polyImage M (X*p)
  apply MeasureTheory.Lp.ext
  filter_upwards [coordinate_ae M (polyImage M p),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) (p.toContinuousMapOn supportInterval),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) ((X*p).toContinuousMapOn supportInterval)]
    with x h₁ h₂ h₃
  change polyImage M p x = p.eval (x:ℝ) at h₂
  change polyImage M (X*p) x = (X*p).eval (x:ℝ) at h₃
  rw [h₁,h₂,h₃,Polynomial.eval_mul,Polynomial.eval_X]

/-- Conjugation by the actual complete orthonormal basis. -/
def spectralJacobi (M : ℕ) [Fact (0 < M)] :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  (actualHilbertBasis M).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((coordinateOperator M).comp
      (actualHilbertBasis M).repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem actual_intertwining (M : ℕ) [Fact (0 < M)] (v : WeightedH M) :
    spectralJacobi M ((actualHilbertBasis M).repr v) =
      (actualHilbertBasis M).repr (coordinateOperator M v) := by
  simp [spectralJacobi]

theorem actual_matrix_entry (M : ℕ) [h : Fact (0 < M)] (i j : ℕ) :
    spectralJacobi M (lp.single 2 j (1:ℝ)) i =
      momentFunctional M h.out (normalized M h.out i*(X*normalized M h.out j)) := by
  change (actualHilbertBasis M).repr
    (coordinateOperator M ((actualHilbertBasis M).repr.symm (lp.single 2 j (1:ℝ)))) i = _
  rw [actual_unitary_basis,HilbertBasis.repr_apply_apply,actual_basis_apply]
  unfold basisVector
  rw [coordinate_poly,poly_inner]

theorem actual_matrix_diagonal (M : ℕ) [h : Fact (0 < M)] (i : ℕ) :
    spectralJacobi M (lp.single 2 i (1:ℝ)) i = 0 := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out i*(X*normalized M h.out i) =
    X*normalized M h.out i*normalized M h.out i by ring]
  unfold normalized P
  exact actual_scaled_diagonal_zero M h.out i _

theorem actual_matrix_adjacent (M : ℕ) [h : Fact (0 < M)] (n : ℕ) :
    spectralJacobi M (lp.single 2 n (1:ℝ)) (n+1) = actualBond M ((n:ℤ)+1) := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out (n+1)*(X*normalized M h.out n) =
    X*normalized M h.out n*normalized M h.out (n+1) by ring]
  exact normalized_adjacent M h.out n

theorem actual_matrix_offband (M : ℕ) [h : Fact (0 < M)] (i j : ℕ) (hij : j+1 < i) :
    spectralJacobi M (lp.single 2 j (1:ℝ)) i = 0 := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out i*(X*normalized M h.out j) =
    X*normalized M h.out j*normalized M h.out i by ring]
  exact normalized_offband M h.out j i hij

end UniformLanczos.M12AllOrderRealJacobi
#print axioms UniformLanczos.M12AllOrderRealJacobi.coordinate_poly
#print axioms UniformLanczos.M12AllOrderRealJacobi.actual_intertwining
#print axioms UniformLanczos.M12AllOrderRealJacobi.actual_matrix_entry
#print axioms UniformLanczos.M12AllOrderRealJacobi.actual_matrix_diagonal
#print axioms UniformLanczos.M12AllOrderRealJacobi.actual_matrix_adjacent
#print axioms UniformLanczos.M12AllOrderRealJacobi.actual_matrix_offband
