import UniformLanczos.LegendreDiagonalNorm20261202

noncomputable section
open Polynomial MeasureTheory Finset
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreOrthogonality20261202
open UniformLanczos.LegendreDiagonalNorm20261202
namespace UniformLanczos.LegendreUnitGram20261202

def unit (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2*(n:ℝ)+1)*(legendreReal n).eval x

theorem unit_gram (m n : ℕ) :
    (∫ x in (0:ℝ)..1,unit m x*unit n x) = if m=n then 1 else 0 := by
  unfold unit
  have he : (fun x : ℝ => (Real.sqrt (2*(m:ℝ)+1)*(legendreReal m).eval x)*
      (Real.sqrt (2*(n:ℝ)+1)*(legendreReal n).eval x)) =
      fun x => (Real.sqrt (2*(m:ℝ)+1)*Real.sqrt (2*(n:ℝ)+1))*
        ((legendreReal m).eval x*(legendreReal n).eval x) := by
    funext x
    ring
  rw [he,intervalIntegral.integral_const_mul]
  by_cases h : m=n
  · subst m
    rw [if_pos rfl,← pow_two]
    simp_rw [← pow_two ((legendreReal n).eval _)]
    rw [legendre_norm_sq,Real.sq_sqrt (by positivity)]
    field_simp
  · rw [if_neg h,legendre_off_diagonal m n h,mul_zero]

theorem finite_unit_parseval (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1,(∑ i ∈ s,a i*unit i x)^2) =
      ∑ i ∈ s,a i^2 := by
  have hc (i : ℕ) : Continuous (unit i) :=
    continuous_const.mul (legendreReal i).continuous
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.sum_eq_single i]
      · have he : (fun x : ℝ => a i*unit i x*(a i*unit i x)) =
            fun x => (a i*a i)*(unit i x*unit i x) := by funext x; ring
        rw [he,intervalIntegral.integral_const_mul,unit_gram,if_pos rfl,mul_one]
        ring
      · intro j hj hji
        have he : (fun x : ℝ => a i*unit i x*(a j*unit j x)) =
            fun x => (a i*a j)*(unit i x*unit j x) := by funext x; ring
        rw [he,intervalIntegral.integral_const_mul,unit_gram,if_neg hji.symm,mul_zero]
      · exact fun h => (h hi).elim
    · intro j hj
      exact ((continuous_const.mul (hc i)).mul (continuous_const.mul (hc j))).intervalIntegrable _ _
  · intro i hi
    exact (continuous_finset_sum _ fun j hj => (continuous_const.mul (hc i)).mul
      (continuous_const.mul (hc j))).intervalIntegrable _ _

end UniformLanczos.LegendreUnitGram20261202
#print axioms UniformLanczos.LegendreUnitGram20261202.unit_gram
#print axioms UniformLanczos.LegendreUnitGram20261202.finite_unit_parseval
