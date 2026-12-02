import UniformLanczos.ProfileResidualCoefficientCancellation
import UniformLanczos.ActualFreudTransfer20261201

noncomputable section
open Polynomial Finset Set
open UniformLanczos.ActualFreudTransfer20261201
open UniformLanczos.ProfileResidualCoefficientCancellation
namespace UniformLanczos.ActualProfilePolynomial20261202

/-- Literal finite coefficient profile in the small parameter h. -/
def profilePolynomial (b : ℕ → ℝ → ℝ) (t : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ range N, Polynomial.C (b j t)*Polynomial.X^j

theorem profile_coeff (b : ℕ → ℝ → ℝ) (t : ℝ) (N j : ℕ) :
    (profilePolynomial b t N).coeff j = if j<N then b j t else 0 := by
  classical
  unfold profilePolynomial
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j<N
  · rw [if_pos hj]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j≠i := by
      have := Finset.mem_range.mp hi
      omega
    simp [hne,Ne.symm hne]

theorem profile_eval (b : ℕ → ℝ → ℝ) (t h : ℝ) (N : ℕ) :
    (profilePolynomial b t N).eval h = ∑ j ∈ range N, b j t*h^j := by
  simp [profilePolynomial,Polynomial.eval_finset_sum]

theorem literal_profile_eval (b : ℕ → ℝ → ℝ) (M N : ℕ) (k : ℤ) :
    (profilePolynomial b ((k:ℝ)/(M:ℝ)) N).eval ((M:ℝ)⁻¹) =
      higherApprox b N M k := by
  rw [profile_eval]
  unfold higherApprox
  apply Finset.sum_congr rfl
  intro j hj
  simp only [inv_pow,div_eq_mul_inv]

/-- The actual leading profile is positive and strictly below the
limiting spectral edge for every positive proportional index. -/
theorem leading_profile_bounds {t : ℝ} (ht : 0 < t) :
    0 < UniformLanczos.Profile.ξ t/2 ∧ UniformLanczos.Profile.ξ t/2 < 1/4 := by
  have h := (UniformLanczos.Profile.ξ_spec ht).1
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Canonical reciprocal cancellation for the literal finite coefficient
profile, without imposing a factorization hypothesis. -/
theorem actual_profile_reciprocal_factor (b : ℕ → ℝ → ℝ) (t : ℝ) (N : ℕ)
    (hN : 0<N) (hbase : b 0 t = UniformLanczos.Profile.ξ t/2)
    (ht : 0<t) :
    ∃ R : ℝ[X], reciprocalPolynomial (profilePolynomial b t N) t N *
      profilePolynomial b t N-Polynomial.C t = Polynomial.X^N*R := by
  apply reciprocal_polynomial_factor
  rw [profile_coeff,if_pos hN,hbase]
  exact (leading_profile_bounds ht).1.ne'

end UniformLanczos.ActualProfilePolynomial20261202
#print axioms UniformLanczos.ActualProfilePolynomial20261202.profile_coeff
#print axioms UniformLanczos.ActualProfilePolynomial20261202.profile_eval
#print axioms UniformLanczos.ActualProfilePolynomial20261202.literal_profile_eval
#print axioms UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds
#print axioms UniformLanczos.ActualProfilePolynomial20261202.actual_profile_reciprocal_factor
