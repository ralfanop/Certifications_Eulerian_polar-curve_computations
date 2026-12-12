import UniformLanczos.M12AllOrderComplexBasis
import UniformLanczos.M12AllOrderRealJacobi

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderRealBasis UniformLanczos.M12AllOrderRealJacobi UniformLanczos.M12AllOrderComplexBasis
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure WeightedH coordinateOperator)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH realEmbed complexCoordinate complex_coordinate_embed)
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12AllOrderComplexMatrix

theorem complex_matrix_real (M : ℕ) [Fact (0 < M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i =
      (spectralJacobi M (lp.single 2 j (1:ℝ)) i:ℂ) := by
  change (complexBasis M).repr (complexCoordinate M ((complexBasis M).repr.symm (lp.single 2 j (1:ℂ)))) i = _
  rw [HilbertBasis.repr_symm_single,complexBasis_apply]
  unfold complexBasisVector
  rw [complex_coordinate_embed]
  change complexUnitary M (realEmbed M (coordinateOperator M (basisVector M j))) i = _
  rw [complex_unitary_on_real]
  change _ = ((actualHilbertBasis M).repr (coordinateOperator M ((actualHilbertBasis M).repr.symm (lp.single 2 j (1:ℝ)))) i:ℂ)
  rw [actual_unitary_basis]

theorem complex_matrix_diagonal (M : ℕ) [Fact (0 < M)] (i : ℕ) :
    complexJacobi M (lp.single 2 i (1:ℂ)) i = 0 := by
  rw [complex_matrix_real,actual_matrix_diagonal]
  simp

theorem complex_matrix_adjacent (M : ℕ) [Fact (0 < M)] (n : ℕ) :
    complexJacobi M (lp.single 2 n (1:ℂ)) (n+1) = (actualBond M ((n:ℤ)+1):ℂ) := by
  rw [complex_matrix_real,actual_matrix_adjacent]

theorem complex_matrix_offband (M : ℕ) [Fact (0 < M)] (i j : ℕ) (h : j+1 < i) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i = 0 := by
  rw [complex_matrix_real,actual_matrix_offband M i j h]
  simp

theorem complex_matrix_symmetric (M : ℕ) [h : Fact (0 < M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i = complexJacobi M (lp.single 2 i (1:ℂ)) j := by
  rw [complex_matrix_real,complex_matrix_real,actual_matrix_entry,actual_matrix_entry]
  congr 1
  congr 1
  ring


/-- Every matrix column, including both off-band orientations and the boundary. -/
theorem complex_matrix_column (M : ℕ) [Fact (0 < M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i =
      (if i=j+1 then (actualBond M ((i:ℤ)):ℂ) else 0) +
      (if j=i+1 then (actualBond M ((j:ℤ)):ℂ) else 0) := by
  by_cases h1 : i=j+1
  · subst i
    rw [complex_matrix_adjacent]
    push_cast
    simp [show j ≠ j+1+1 by omega]
  by_cases h2 : j=i+1
  · subst j
    rw [complex_matrix_symmetric,complex_matrix_adjacent]
    push_cast
    simp [show ¬ (i = i+1+1) from by omega]
  rw [if_neg h1,if_neg h2,add_zero]
  rcases lt_trichotomy i j with h|h|h
  · rw [complex_matrix_symmetric]
    exact complex_matrix_offband M j i (by omega)
  · subst j
    exact complex_matrix_diagonal M i
  · exact complex_matrix_offband M i j (by omega)

end UniformLanczos.M12AllOrderComplexMatrix
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_real
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_diagonal
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_adjacent
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_offband
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_symmetric
#print axioms UniformLanczos.M12AllOrderComplexMatrix.complex_matrix_column
