import UniformLanczos.ActualWeightedHilbert20261130
import UniformLanczos.ActualFreudAllOrders20261201
noncomputable section
open Polynomial MeasureTheory Finset
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
namespace UniformLanczos.ActualPolynomialCalculus20261202

abbrev SeqH := lp (fun _ : ℕ => ℝ) 2

theorem coordinate_power_poly (M : ℕ) [Fact (4≤M)] (n : ℕ) (p : ℝ[X]) :
    ((coordinateOperator M)^n) (polyImage M p) = polyImage M (X^n*p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,coordinate_poly,pow_succ',mul_assoc]

theorem jacobi_power_poly (M : ℕ) [Fact (4≤M)] (n : ℕ) (p : ℝ[X]) :
    ((spectralJacobi M)^n) ((actualHilbertBasis M).repr (polyImage M p)) =
      (actualHilbertBasis M).repr (polyImage M (X^n*p)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,actual_intertwining,coordinate_poly,pow_succ',mul_assoc]

theorem actual_power_entry (M : ℕ) [h : Fact (4≤M)] (n i j : ℕ) :
    (((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i =
      momentFunctional M h.out (normalized M h.out i*(X^n*normalized M h.out j)) := by
  have hj : lp.single 2 j (1:ℝ) =
      (actualHilbertBasis M).repr (polyImage M (normalized M h.out j)) := by
    apply (actualHilbertBasis M).repr.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply,actual_unitary_basis]
    rfl
  rw [hj,jacobi_power_poly,HilbertBasis.repr_apply_apply,actual_basis_apply]
  unfold basisVector
  rw [poly_inner]

/-- Finite polynomial functional calculus of the actual Jacobi operator. -/
def polynomialOperator (M : ℕ) [Fact (4≤M)] (f : ℝ[X]) : SeqH →L[ℝ] SeqH :=
  ∑ k ∈ f.support, f.coeff k • (spectralJacobi M)^k

theorem actual_polynomial_entry (M : ℕ) [h : Fact (4≤M)] (f : ℝ[X]) (i j : ℕ) :
    polynomialOperator M f (lp.single 2 j (1:ℝ)) i =
      momentFunctional M h.out (normalized M h.out i*(f*normalized M h.out j)) := by
  unfold polynomialOperator
  have he : f = ∑ k ∈ f.support, C (f.coeff k)*X^k :=
    (Polynomial.sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [he]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [actual_power_entry M]
  simp only [Finset.sum_mul,Finset.mul_sum,← Polynomial.smul_eq_C_mul,
    smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end UniformLanczos.ActualPolynomialCalculus20261202
#print axioms UniformLanczos.ActualPolynomialCalculus20261202.coordinate_power_poly
#print axioms UniformLanczos.ActualPolynomialCalculus20261202.jacobi_power_poly
#print axioms UniformLanczos.ActualPolynomialCalculus20261202.actual_power_entry
#print axioms UniformLanczos.ActualPolynomialCalculus20261202.actual_polynomial_entry
