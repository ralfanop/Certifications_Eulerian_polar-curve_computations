import UniformLanczos.LegendreRodriguesBoundary20261202

noncomputable section
open Polynomial MeasureTheory
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreRodriguesReduction20261202
open UniformLanczos.LegendreRodriguesBoundary20261202
namespace UniformLanczos.LegendreOrthogonality20261202

theorem real_rodrigues (n : ℕ) :
    Polynomial.C (n.factorial:ℝ)*legendreReal n =
      (Polynomial.derivative^[n]) (rodrigues n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  simpa [legendreReal,rodrigues,← Polynomial.iterate_derivative_map,
    Polynomial.C_eq_natCast] using h

theorem legendre_degree_le (n : ℕ) : (legendreReal n).natDegree≤n := by
  unfold legendreReal
  exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_shiftedLegendre n)

/-- Orthogonality against every polynomial of lower degree on [0,1]. -/
theorem legendre_lower_degree_zero (p : ℝ[X]) (n : ℕ)
    (hp : p.natDegree<n) :
    (∫ x in (0:ℝ)..1,p.eval x*(legendreReal n).eval x)=0 := by
  have h := lower_degree_rodrigues_integral_zero p (rodrigues n) n hp
    (fun j hj => rodrigues_boundary n j hj)
  rw [← real_rodrigues] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_C] at h
  have he : (fun x : ℝ => p.eval x*((n.factorial:ℝ)*(legendreReal n).eval x)) =
      fun x => (n.factorial:ℝ)*(p.eval x*(legendreReal n).eval x) := by
    funext x
    ring
  rw [he,intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)

theorem legendre_off_diagonal (m n : ℕ) (hmn : m≠n) :
    (∫ x in (0:ℝ)..1,(legendreReal m).eval x*(legendreReal n).eval x)=0 := by
  by_cases h : m<n
  · exact legendre_lower_degree_zero (legendreReal m) n
      ((legendre_degree_le m).trans_lt h)
  · simp_rw [mul_comm ((legendreReal m).eval _)]
    exact legendre_lower_degree_zero (legendreReal n) m
      ((legendre_degree_le n).trans_lt (by omega))

end UniformLanczos.LegendreOrthogonality20261202
#print axioms UniformLanczos.LegendreOrthogonality20261202.real_rodrigues
#print axioms UniformLanczos.LegendreOrthogonality20261202.legendre_degree_le
#print axioms UniformLanczos.LegendreOrthogonality20261202.legendre_lower_degree_zero
#print axioms UniformLanczos.LegendreOrthogonality20261202.legendre_off_diagonal
