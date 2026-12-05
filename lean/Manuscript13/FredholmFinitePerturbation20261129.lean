import Mathlib

/-! Finite-dimensional determinant identities needed for the arbitrary
finite-rank Fredholm limit. Sylvester's identity allows rectangular
factorizations and different finite representations. The perturbation
estimate below controls a triangular representative by its diagonal
mass; existence of an orthonormal triangularization and trace-norm
control for arbitrary operators must still be supplied. -/
open scoped BigOperators
namespace Manuscript13.FredholmFinitePerturbation20261129
noncomputable section

theorem finite_product_perturbation {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ s, (1+z i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖z i‖)-1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Real.exp_add]
    let p : ℂ := ∏ j ∈ s, (1+z j)
    let a : ℝ := Real.exp (∑ j ∈ s, ‖z j‖)
    change ‖(1+z i)*p-1‖ ≤ Real.exp ‖z i‖*a-1
    have hp : ‖p‖ ≤ a := by
      calc
        ‖p‖ = ‖(p-1)+1‖ := by congr 1 <;> ring
        _ ≤ ‖p-1‖+‖(1:ℂ)‖ := norm_add_le _ _
        _ ≤ a := by
          rw [norm_one]
          change ‖p-1‖ ≤ a-1 at ih
          linarith
    calc
      _ = ‖(p-1)+z i*p‖ := by congr 1 <;> ring
      _ ≤ ‖p-1‖+‖z i*p‖ := norm_add_le _ _
      _ ≤ a-1+‖z i‖*a := by
        rw [norm_mul]
        exact add_le_add ih (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      _ = (1+‖z i‖)*a-1 := by ring
      _ ≤ _ := by
        have ha : 0 ≤ a := (Real.exp_pos _).le
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ‖z i‖) ha
        linarith

theorem triangular_det_perturbation {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsUpperTriangular) :
    ‖(1+A).det-1‖ ≤ Real.exp (∑ i, ‖A i i‖)-1 := by
  have htri : (1+A).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    rw [Matrix.add_apply,Matrix.one_apply_ne hne,hA hij,add_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.add_apply,Matrix.one_apply_eq]
  exact finite_product_perturbation Finset.univ (fun i => A i i)

theorem rectangular_fredholm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m n ℂ) (V : Matrix n m ℂ) :
    (1+U*V).det = (1+V*U).det := Matrix.det_one_add_mul_comm U V

theorem finite_representation_independent {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (U : Matrix m n ℂ) (V : Matrix n m ℂ)
    (P : Matrix m k ℂ) (Q : Matrix k m ℂ) (h : U*V = P*Q) :
    (1+V*U).det = (1+Q*P).det := by
  rw [← rectangular_fredholm U V,h,rectangular_fredholm P Q]

theorem relative_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E R : Matrix ι ι ℂ) (h : (1+A)*R = 1) :
    (1+A)*(1+R*E) = 1+A+E := by
  rw [mul_add,mul_one,← mul_assoc,h,one_mul]

theorem relative_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E R : Matrix ι ι ℂ) (h : (1+A)*R = 1) :
    (1+A+E).det = (1+A).det * (1+R*E).det := by
  rw [← relative_factorization A E R h,Matrix.det_mul]

theorem relative_determinant_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E R : Matrix ι ι ℂ) (h : (1+A)*R = 1) :
    ‖(1+A+E).det-(1+A).det‖ = ‖(1+A).det‖*‖(1+R*E).det-1‖ := by
  rw [relative_determinant A E R h]
  rw [← mul_sub_one, norm_mul]

theorem relative_triangular_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A E R : Matrix ι ι ℂ) (h : (1+A)*R = 1)
    (ht : (R*E).IsUpperTriangular) :
    ‖(1+A+E).det-(1+A).det‖ ≤
      ‖(1+A).det‖*(Real.exp (∑ i, ‖(R*E) i i‖)-1) := by
  rw [relative_determinant_error A E R h]
  exact mul_le_mul_of_nonneg_left (triangular_det_perturbation (R*E) ht) (norm_nonneg _)

end
end Manuscript13.FredholmFinitePerturbation20261129
#print axioms Manuscript13.FredholmFinitePerturbation20261129.finite_product_perturbation
#print axioms Manuscript13.FredholmFinitePerturbation20261129.triangular_det_perturbation
#print axioms Manuscript13.FredholmFinitePerturbation20261129.rectangular_fredholm
#print axioms Manuscript13.FredholmFinitePerturbation20261129.finite_representation_independent
#print axioms Manuscript13.FredholmFinitePerturbation20261129.relative_factorization
#print axioms Manuscript13.FredholmFinitePerturbation20261129.relative_determinant
#print axioms Manuscript13.FredholmFinitePerturbation20261129.relative_determinant_error
#print axioms Manuscript13.FredholmFinitePerturbation20261129.relative_triangular_bound
