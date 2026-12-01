import GegenbauerFock.UltrasphericalSturmLiouvilleMonicDegree
import SpecialImaginaryPoint.M14ElementaryEquations
import GegenbauerFock.UltrasphericalSturmLiouvilleMonicPolynomialSpan
import GegenbauerFock.UltrasphericalSturmLiouvilleMonicRealOrthogonality

/-! M14.125 Eq. (124), first coefficient-level step on the EXISTING
monic Gegenbauer polynomials. This is not yet the L² recurrence.
The exact square of the printed Jacobi coefficient is derived from
the actual recursively defined polynomial coefficients. -/
noncomputable section
namespace Manuscript14.LegendreRecurrence
open Polynomial GegenbauerFock.Ultraspherical

theorem coeff_next_to_top (n : ℕ) :
    (sturmMonicEigenCandidate (1/2) (n+2)).coeff n =
      sturmMonicCoeff (1/2) (n+2) 1 := by
  unfold sturmMonicEigenCandidate
  simp only [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem 1 (by
    apply Finset.mem_range.mpr
    omega)]
  · have he : n = n+2-2*1 := by omega
    simp only [if_pos he, if_pos he.symm]
  · intro k hk hk1
    have hk' := Finset.mem_range.mp hk
    have hn : n ≠ n+2-2*k := by omega
    simp [hn]

theorem first_lower_coeff (n : ℕ) :
    sturmMonicCoeff (1/2) (n+1) 1 =
      -((n:ℝ)+1)*(n:ℝ)/(2*(2*(n:ℝ)+1)) := by
  unfold sturmMonicCoeff
  simp only [sturmMonicCoeff_zero]
  push_cast
  have hd : (2*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp [hd] <;> ring

theorem jacobi_square (n : ℕ) :
    (Manuscript14.ElementaryEquations.jacobiAlpha n)^2 =
      ((n:ℝ)+1)^2 / ((2*(n:ℝ)+1)*(2*(n:ℝ)+3)) := by
  unfold Manuscript14.ElementaryEquations.jacobiAlpha
  rw [div_pow, Real.sq_sqrt (by positivity)]

theorem actual_coefficient_difference (n : ℕ) :
    sturmMonicCoeff (1/2) (n+1) 1 -
      sturmMonicCoeff (1/2) (n+2) 1 =
        (Manuscript14.ElementaryEquations.jacobiAlpha n)^2 := by
  rw [first_lower_coeff n, show n+2 = (n+1)+1 by omega,
    first_lower_coeff (n+1), jacobi_square]
  push_cast
  have h1 : (2*(n:ℝ)+1) ≠ 0 := by positivity
  have h3 : (2*(n:ℝ)+3) ≠ 0 := by positivity
  field_simp [h1,h3] <;> ring

#print axioms Manuscript14.LegendreRecurrence.coeff_next_to_top
#print axioms Manuscript14.LegendreRecurrence.first_lower_coeff
#print axioms Manuscript14.LegendreRecurrence.jacobi_square
#print axioms Manuscript14.LegendreRecurrence.actual_coefficient_difference

/-- The monic polynomial has exactly the expected parity of its support. -/
theorem coeff_wrong_parity (lam : ℝ) (n m : ℕ)
    (h : m % 2 ≠ n % 2) :
    (sturmMonicEigenCandidate lam n).coeff m = 0 := by
  unfold sturmMonicEigenCandidate
  simp only [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hn : m ≠ n - 2*k := by omega
  simp [hn, Ne.symm hn]

/-- Degree-bounded span, not just the already certified unrestricted span. -/
def boundedSpan (lam : ℝ) (N : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {p | ∃ j : ℕ, j ≤ N ∧ p = sturmMonicEigenCandidate lam j}

theorem monomial_mem_boundedSpan (lam : ℝ) (N n : ℕ) (hn : n ≤ N) :
    (X : ℝ[X])^n ∈ boundedSpan lam N := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := boundedSpan lam N
    let q : ℝ[X] := sturmMonicEigenCandidate lam n - X^n
    have hG : sturmMonicEigenCandidate lam n ∈ S :=
      Submodule.subset_span ⟨n, hn, rfl⟩
    have hsmall (k : ℕ) (hk : k ∈ q.support) : k < n := by
      by_contra hnot
      have hle : n ≤ k := Nat.le_of_not_gt hnot
      have hz : q.coeff k = 0 := by
        rcases eq_or_lt_of_le hle with he | hgt
        · subst k
          simp [q, sturmMonicEigenCandidate_coeff_top]
        · simp [q, sturmMonicEigenCandidate_coeff_above lam n k hgt,
            coeff_X_pow, (ne_of_gt hgt)]
      exact (mem_support_iff.mp hk) hz
    have hq : q ∈ S := by
      rw [← sturmPolynomial_true_monomial_expansion q]
      exact Submodule.sum_mem S (fun k hk =>
        Submodule.smul_mem S _ (ih k (hsmall k hk) (Nat.le_trans (Nat.le_of_lt (hsmall k hk)) hn)))
    have he : (X : ℝ[X])^n = sturmMonicEigenCandidate lam n - q := by
      dsimp [q]
      abel
    rw [he]
    exact S.sub_mem hG hq

theorem polynomial_mem_boundedSpan (lam : ℝ) (N : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ N) : p ∈ boundedSpan lam N := by
  rw [← sturmPolynomial_true_monomial_expansion p]
  exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _
    (monomial_mem_boundedSpan lam N k ((le_natDegree_of_mem_supp k hk).trans hp)))

/-- Orthogonality against every polynomial of strictly smaller degree
in the actual weighted L², not an abstract scalar family. -/
theorem inner_high_mode_degree_bound (lam : ℝ) (hlam : 0 < lam)
    (m : ℕ) (p : ℝ[X]) (hp : p.natDegree < m) :
    inner ℝ (sturmRealPolynomialLp lam hlam (sturmMonicEigenCandidate lam m))
      (sturmRealPolynomialLp lam hlam p) = 0 := by
  let v := sturmRealPolynomialLp lam hlam (sturmMonicEigenCandidate lam m)
  let F : ℝ[X] →ₗ[ℝ] ℝ :=
    (innerSL ℝ v).toLinearMap.comp (sturmRealPolynomialLinear lam hlam)
  have hs : boundedSpan lam p.natDegree ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro q ⟨j,hj,rfl⟩
    apply LinearMap.mem_ker.mpr
    change inner ℝ v (sturmRealPolynomialLp lam hlam (sturmMonicEigenCandidate lam j)) = 0
    exact sturmMonicEigenCandidate_realL2_orthogonal lam hlam m j (by omega)
  have hk := hs (polynomial_mem_boundedSpan lam p.natDegree p le_rfl)
  exact LinearMap.mem_ker.mp hk

/-- Multiplication by the actual polynomial X is symmetric in the
true ultraspherical measure, by the existing Bochner-integral identity. -/
theorem multiply_X_inner_symm (lam : ℝ) (hlam : 0 < lam) (p q : ℝ[X]) :
    inner ℝ (sturmRealPolynomialLp lam hlam (X*p))
      (sturmRealPolynomialLp lam hlam q) =
    inner ℝ (sturmRealPolynomialLp lam hlam p)
      (sturmRealPolynomialLp lam hlam (X*q)) := by
  rw [sturmRealPolynomialLp_inner_eq_integral,
    sturmRealPolynomialLp_inner_eq_integral]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  simp only [eval_mul, eval_X]
  ring

/-- The actual multiplication matrix has no entries above the first
superdiagonal. The lower half follows by symmetry. -/
theorem multiplication_off_band (lam : ℝ) (hlam : 0 < lam)
    (n m : ℕ) (h : n+1 < m) :
    inner ℝ (sturmRealPolynomialLp lam hlam (sturmMonicEigenCandidate lam m))
      (sturmRealPolynomialLp lam hlam (X*sturmMonicEigenCandidate lam n)) = 0 := by
  apply inner_high_mode_degree_bound lam hlam
  have hd : (X*sturmMonicEigenCandidate lam n).natDegree ≤ n+1 := by
    calc
      _ ≤ (X : ℝ[X]).natDegree + (sturmMonicEigenCandidate lam n).natDegree :=
        natDegree_mul_le
      _ = n+1 := by simp [sturmMonicEigenCandidate_natDegree, Nat.add_comm]
  omega

theorem multiplication_off_band_below (lam : ℝ) (hlam : 0 < lam)
    (n m : ℕ) (h : m+1 < n) :
    inner ℝ (sturmRealPolynomialLp lam hlam (sturmMonicEigenCandidate lam m))
      (sturmRealPolynomialLp lam hlam (X*sturmMonicEigenCandidate lam n)) = 0 := by
  rw [← multiply_X_inner_symm]
  rw [real_inner_comm]
  exact multiplication_off_band lam hlam m n h

#print axioms Manuscript14.LegendreRecurrence.coeff_wrong_parity
#print axioms Manuscript14.LegendreRecurrence.monomial_mem_boundedSpan
#print axioms Manuscript14.LegendreRecurrence.polynomial_mem_boundedSpan
#print axioms Manuscript14.LegendreRecurrence.inner_high_mode_degree_bound
#print axioms Manuscript14.LegendreRecurrence.multiply_X_inner_symm
#print axioms Manuscript14.LegendreRecurrence.multiplication_off_band
#print axioms Manuscript14.LegendreRecurrence.multiplication_off_band_below

end Manuscript14.LegendreRecurrence
