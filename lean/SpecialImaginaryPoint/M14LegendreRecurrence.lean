import GegenbauerFock.UltrasphericalSturmLiouvilleMonicDegree
import SpecialImaginaryPoint.M14ElementaryEquations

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
end Manuscript14.LegendreRecurrence
