import UniformLanczos.ActualPolynomialCalculus20261202

noncomputable section
open Polynomial MeasureTheory
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualPolynomialCalculus20261202
namespace UniformLanczos.ActualJacobiBandwidth20261202

theorem normalized_degree_bound (M : ℕ) (hM : 4 ≤ M) (j : ℕ) :
    (normalized M hM j).natDegree ≤ j := by
  unfold normalized P
  exact (Polynomial.natDegree_smul_le _ _).trans_eq (family_degree_monic _ j).1

theorem normalized_lower_degree_pair (M : ℕ) (hM : 4 ≤ M)
    (q : ℝ[X]) (i : ℕ) (hi : q.natDegree < i) :
    momentFunctional M hM (q*normalized M hM i)=0 := by
  unfold normalized P
  rw [mul_smul_comm,map_smul,lower_degree_orthogonal _ (moment_square_pos M hM) q i hi,smul_zero]

/-- Finite propagation for powers of the actual infinite Jacobi matrix. -/
theorem actual_power_upper_band (M : ℕ) [h : Fact (4 ≤ M)] (n i j : ℕ)
    (hij : n+j < i) :
    (((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i=0 := by
  rw [actual_power_entry]
  rw [mul_comm (normalized M h.out i)]
  apply normalized_lower_degree_pair M h.out
  have hd := Polynomial.natDegree_mul_le (p := (X:ℝ[X])^n)
    (q := normalized M h.out j)
  have hx : ((X:ℝ[X])^n).natDegree=n := by simp
  rw [hx] at hd
  exact lt_of_le_of_lt (hd.trans (Nat.add_le_add_left (normalized_degree_bound M h.out j) n)) hij

theorem actual_power_symmetric (M : ℕ) [Fact (4 ≤ M)] (n i j : ℕ) :
    (((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i =
      (((spectralJacobi M)^n) (lp.single 2 i (1:ℝ))) j := by
  rw [actual_power_entry,actual_power_entry]
  congr 1
  ring

theorem actual_power_lower_band (M : ℕ) [Fact (4 ≤ M)] (n i j : ℕ)
    (hij : n+i < j) :
    (((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i=0 := by
  rw [actual_power_symmetric]
  exact actual_power_upper_band M n j i hij

theorem actual_polynomial_band (M : ℕ) [h : Fact (4 ≤ M)] (f : ℝ[X])
    (i j : ℕ) (hij : f.natDegree+j < i) :
    polynomialOperator M f (lp.single 2 j (1:ℝ)) i=0 := by
  rw [actual_polynomial_entry,mul_comm (normalized M h.out i)]
  apply normalized_lower_degree_pair M h.out
  exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add_left (normalized_degree_bound M h.out j) f.natDegree)) hij

theorem jacobi_operator_norm (M : ℕ) [Fact (4 ≤ M)] :
    ‖spectralJacobi M‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  obtain ⟨w,rfl⟩ := (actualHilbertBasis M).repr.surjective v
  rw [actual_intertwining,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact coordinate_norm M w

end UniformLanczos.ActualJacobiBandwidth20261202
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.normalized_degree_bound
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.normalized_lower_degree_pair
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.actual_power_upper_band
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.actual_power_symmetric
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.actual_power_lower_band
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.actual_polynomial_band
#print axioms UniformLanczos.ActualJacobiBandwidth20261202.jacobi_operator_norm
