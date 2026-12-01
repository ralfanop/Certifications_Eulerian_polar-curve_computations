import GegenbauerFock.UltrasphericalSturmLiouvilleMonicDegree
import SpecialImaginaryPoint.M14ElementaryEquations
import GegenbauerFock.UltrasphericalSturmLiouvilleMonicPolynomialSpan
import GegenbauerFock.UltrasphericalSturmLiouvilleMonicRealOrthogonality
import GegenbauerFock.UltrasphericalSturmLiouvilleMonicRealL2HilbertBasis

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


open MeasureTheory
open Manuscript14.ElementaryEquations
open scoped InnerProductSpace

abbrev P (n : ℕ) := sturmMonicEigenCandidate (1/2) n
abbrev L := sturmRealPolynomialLinear (1/2) (by norm_num)
abbrev v (n : ℕ) := sturmRealPolynomialLp (1/2) (by norm_num) (P n)
def beta (n : ℕ) : ℝ := (jacobiAlpha n)^2

theorem P_zero : P 0 = 1 := by
  simp [sturmMonicEigenCandidate,sturmMonicCoeff_zero]

theorem P_one : P 1 = X := by
  simp [sturmMonicEigenCandidate,sturmMonicCoeff_zero]

theorem P_two : P 2 = X^2-C (beta 0) := by
  ext i
  have h : beta 0=1/3 := by
    rw [beta,jacobi_square]
    norm_num
  rcases i with _|i
  · rw [h]
    norm_num [sturmMonicEigenCandidate,Finset.sum_range_succ,first_lower_coeff,
      sturmMonicCoeff_zero]
  · rcases i with _|i
    · simp [coeff_wrong_parity (1/2) 2 1 (by decide)]
    · rcases i with _|i
      · simp [sturmMonicEigenCandidate_coeff_top]
      · simp [sturmMonicEigenCandidate_coeff_above (1/2) 2 (i+3) (by omega),
          coeff_X_pow,show i+3≠2 by omega]

def residual (n : ℕ) : ℝ[X] := X*P (n+1)-P (n+2)-beta n • P n

/-- Leading, next-to-leading and third coefficients vanish identically
in the actual residual, from parity and the certified coefficient difference. -/
theorem residual_degree (n : ℕ) (hn : 0<n) : (residual n).natDegree < n := by
  have h : (residual n).natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hni : n ≤ i := by omega
    unfold residual
    rw [coeff_sub,coeff_sub,coeff_smul,smul_eq_mul]
    have hx : (X*P (n+1)).coeff i = (P (n+1)).coeff (i-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      simp [coeff_X_mul]
    rw [hx]
    rcases eq_or_lt_of_le hni with rfl|hgt
    · have hprev : (P (n+1)).coeff (n-1) = sturmMonicCoeff (1/2) (n+1) 1 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
        simpa [P, Nat.add_assoc] using coeff_next_to_top j
      rw [hprev,coeff_next_to_top,sturmMonicEigenCandidate_coeff_top,mul_one,beta,
        actual_coefficient_difference]
      ring
    · rcases eq_or_lt_of_le (show n+1 ≤ i by omega) with rfl|hgt'
      · rw [show n+1-1=n by omega,coeff_wrong_parity (1/2) (n+1) n (by omega),
          coeff_wrong_parity (1/2) (n+2) (n+1) (by omega),
          sturmMonicEigenCandidate_coeff_above (1/2) n _ (by omega)]
        ring
      · rcases eq_or_lt_of_le (show n+2 ≤ i by omega) with rfl|hgt''
        · rw [show n+2-1=n+1 by omega,sturmMonicEigenCandidate_coeff_top,
            sturmMonicEigenCandidate_coeff_top,
            sturmMonicEigenCandidate_coeff_above (1/2) n (n+2) (by omega)]
          ring
        · rw [sturmMonicEigenCandidate_coeff_above (1/2) (n+1) _ (by omega),
            sturmMonicEigenCandidate_coeff_above (1/2) (n+2) _ hgt'',
            sturmMonicEigenCandidate_coeff_above (1/2) n _ (by omega)]
          ring
  omega

theorem residual_orthogonal (n j : ℕ) (hj : j<n) :
    ⟪v j, L (residual n)⟫_ℝ = 0 := by
  unfold residual
  rw [map_sub,map_sub,map_smul,inner_sub_right,inner_sub_right,inner_smul_right]
  change ⟪v j,sturmRealPolynomialLp (1/2) (by norm_num) (X*P (n+1))⟫_ℝ-
      ⟪v j,v (n+2)⟫_ℝ-beta n*⟪v j,v n⟫_ℝ=0
  rw [multiplication_off_band_below (1/2) (by norm_num) (n+1) j (by omega),
    sturmMonicEigenCandidate_realL2_orthogonal (1/2) (by norm_num) j (n+2) (by omega),
    sturmMonicEigenCandidate_realL2_orthogonal (1/2) (by norm_num) j n (by omega)]
  ring

/-- Complete three-term recurrence on the actual monic polynomials. -/
theorem monic_recurrence (n : ℕ) : X*P (n+1)=P (n+2)+beta n • P n := by
  by_cases hn : n=0
  · subst n
    rw [P_zero,P_one,P_two]
    simp [smul_eq_C_mul,pow_two]
  · have hdeg := residual_degree n (Nat.pos_of_ne_zero hn)
    let F : ℝ[X] →ₗ[ℝ] ℝ := (innerSL ℝ (L (residual n))).toLinearMap.comp L
    have hspan : boundedSpan (1/2) (residual n).natDegree ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro q ⟨j,hj,rfl⟩
      apply LinearMap.mem_ker.mpr
      change ⟪L (residual n),v j⟫_ℝ = 0
      rw [real_inner_comm]
      exact residual_orthogonal n j (by omega)
    have hm := hspan (polynomial_mem_boundedSpan (1/2) (residual n).natDegree
      (residual n) le_rfl)
    have hzero : ⟪L (residual n),L (residual n)⟫_ℝ=0 := LinearMap.mem_ker.mp hm
    have hv := inner_self_eq_zero.mp hzero
    have hp : residual n=0 := by
      by_contra he
      exact sturmRealPolynomialLp_ne_zero (1/2) (by norm_num) _ he hv
    unfold residual at hp
    exact sub_eq_zero.mp (by linear_combination hp : X*P (n+1)-(P (n+2)+beta n • P n)=0)

theorem monic_L2_recurrence (n : ℕ) :
    L (X*P (n+1))=v (n+2)+beta n • v n := by
  rw [monic_recurrence,map_add,map_smul]
  rfl

theorem norm_square_ratio (n : ℕ) :
    ‖v (n+1)‖^2=beta n*‖v n‖^2 := by
  have hr : L (X*P n) = (if n=0 then v 1 else v (n+1)+beta (n-1) • v (n-1)) := by
    cases n with
    | zero =>
      simp only [P_zero,mul_one,if_pos rfl]
      change L X = L (P 1)
      rw [P_one]
    | succ n => simpa using monic_L2_recurrence n
  have h := multiply_X_inner_symm (1/2) (by norm_num) (P n) (P (n+1))
  change ⟪L (X*P n),v (n+1)⟫_ℝ=⟪v n,L (X*P (n+1))⟫_ℝ at h
  rw [hr,monic_L2_recurrence,inner_add_right,inner_smul_right,
    sturmMonicEigenCandidate_realL2_orthogonal (1/2) (by norm_num) n (n+2) (by omega),
    zero_add,real_inner_self_eq_norm_sq] at h
  split at h
  · next hn =>
    subst n
    simpa [real_inner_self_eq_norm_sq] using h
  · next hn =>
    rw [inner_add_left,inner_smul_left,
      sturmMonicEigenCandidate_realL2_orthogonal (1/2) (by norm_num) (n-1) (n+1) (by omega)] at h
    simpa [real_inner_self_eq_norm_sq] using h

theorem norm_ratio (n : ℕ) :
    ‖v (n+1)‖=jacobiAlpha n*‖v n‖ := by
  have h := norm_square_ratio n
  unfold beta at h
  have ha := eq125_jacobi_positive n
  have hv := sturmMonicEigenCandidate_realL2_norm_pos (1/2) (by norm_num) n
  have hv' := sturmMonicEigenCandidate_realL2_norm_pos (1/2) (by norm_num) (n+1)
  have he : ‖v (n+1)‖^2=(jacobiAlpha n*‖v n‖)^2 := by
    rw [mul_pow]
    exact h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by
    intro hneg
    linarith [mul_pos ha hv])

/-- Polynomial evaluation of the normalized three-term recurrence,
in the genuine complete real L² basis. -/
theorem normalized_L2_recurrence (n : ℕ) :
    (‖v (n+1)‖)⁻¹ • L (X*P (n+1)) =
      jacobiAlpha (n+1) • sturmMonicEigenCandidate_realL2_normalized (1/2) (by norm_num) (n+2) +
      jacobiAlpha n • sturmMonicEigenCandidate_realL2_normalized (1/2) (by norm_num) n := by
  have h0 := (sturmMonicEigenCandidate_realL2_norm_pos (1/2) (by norm_num) n).ne'
  have h1 := (sturmMonicEigenCandidate_realL2_norm_pos (1/2) (by norm_num) (n+1)).ne'
  have h2 := (sturmMonicEigenCandidate_realL2_norm_pos (1/2) (by norm_num) (n+2)).ne'
  have ha := (eq125_jacobi_positive n).ne'
  have ha' := (eq125_jacobi_positive (n+1)).ne'
  rw [monic_L2_recurrence,smul_add,smul_smul]
  change (‖v (n+1)‖)⁻¹ • v (n+2) + ((‖v (n+1)‖)⁻¹*beta n) • v n =
      jacobiAlpha (n+1) • ((‖v (n+2)‖)⁻¹ • v (n+2))+
      jacobiAlpha n • ((‖v n‖)⁻¹ • v n)
  rw [smul_smul,smul_smul]
  have he1 : (‖v (n+1)‖)⁻¹=jacobiAlpha (n+1)*(‖v (n+2)‖)⁻¹ := by
    rw [norm_ratio (n+1)]
    field_simp
  have he2 : (‖v (n+1)‖)⁻¹*beta n=jacobiAlpha n*(‖v n‖)⁻¹ := by
    rw [norm_ratio n,beta]
    field_simp
  rw [he2,he1]

#print axioms Manuscript14.LegendreRecurrence.P_zero
#print axioms Manuscript14.LegendreRecurrence.P_one
#print axioms Manuscript14.LegendreRecurrence.P_two
#print axioms Manuscript14.LegendreRecurrence.residual_degree
#print axioms Manuscript14.LegendreRecurrence.residual_orthogonal
#print axioms Manuscript14.LegendreRecurrence.monic_recurrence
#print axioms Manuscript14.LegendreRecurrence.monic_L2_recurrence
#print axioms Manuscript14.LegendreRecurrence.norm_square_ratio
#print axioms Manuscript14.LegendreRecurrence.norm_ratio
#print axioms Manuscript14.LegendreRecurrence.normalized_L2_recurrence
end Manuscript14.LegendreRecurrence
