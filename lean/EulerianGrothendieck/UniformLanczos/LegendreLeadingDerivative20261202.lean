import UniformLanczos.LegendreOrthogonality20261202

noncomputable section
open Polynomial
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreOrthogonality20261202
namespace UniformLanczos.LegendreLeadingDerivative20261202

theorem leading_coefficient (n : ℕ) :
    (legendreReal n).coeff n = (-1:ℝ)^n*((n+n).choose n:ℝ) := by
  rw [legendreReal_coeff]
  simp

/-- The nth derivative of the degree-n shifted Legendre polynomial is
the exact constant fixed by its leading coefficient. -/
theorem derivative_top (n : ℕ) :
    (Polynomial.derivative^[n]) (legendreReal n) =
      C ((n.factorial:ℝ)*(-1:ℝ)^n*((n+n).choose n:ℝ)) := by
  ext k
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k=0
  · subst k
    rw [Polynomial.coeff_C,if_pos rfl,zero_add,Nat.descFactorial_self,leading_coefficient,nsmul_eq_mul]
    <;> ring
  · have hlt : (legendreReal n).natDegree < k+n := by
      have h := legendre_degree_le n
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,smul_zero,Polynomial.coeff_C,
      if_neg hk]

end UniformLanczos.LegendreLeadingDerivative20261202
#print axioms UniformLanczos.LegendreLeadingDerivative20261202.leading_coefficient
#print axioms UniformLanczos.LegendreLeadingDerivative20261202.derivative_top
