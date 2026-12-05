import UniformLanczos.ActualContourAffine20261205
import UniformLanczos.ActualProfilePolynomial20261202

noncomputable section
open Finset Polynomial Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.ActualProfilePolynomial20261202
open UniformLanczos.ProfileResidualCoefficientCancellation
namespace UniformLanczos.ActualProfileFreudCancellation20261205

/-- The literal finite spectral jet, at the same cutoff as the
profile polynomial in the manuscript. -/
def spectralPolynomial (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (α : ℝ) (N : ℕ) : ℝ[X] :=
  profilePolynomial (fun k a => actualG f γ (actualProfile f γ) a k) α N

theorem actual_product_coefficient (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (α : ℝ) (N j : ℕ) (hj : j < N) :
    (profilePolynomial (actualProfile f γ) α N * spectralPolynomial f γ α N).coeff j =
      ∑ k ∈ range (j+1), actualProfile f γ k α *
        actualG f γ (actualProfile f γ) α (j-k) := by
  unfold spectralPolynomial
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [profile_coeff, profile_coeff, if_pos (by omega), if_pos (by omega)]

/-- The constant coefficient is exactly alpha, not a leading
asymptotic equality. -/
theorem actual_product_zero (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (α : ℝ) (N : ℕ) (hα : 0 < α) (hN : 0 < N)
    (h0 : actualG f γ (actualProfile f γ) α 0 = quarterResponse (actualProfile f γ 0 α)) :
    (profilePolynomial (actualProfile f γ) α N * spectralPolynomial f γ α N).coeff 0 = α := by
  rw [actual_product_coefficient f γ α N 0 hN]
  simp only [zero_add, range_one, sum_singleton, Nat.sub_zero]
  rw [h0, quarter_response_mass]
  have hl : actualProfile f γ 0 α = leading α := by
    change profile (actualG f γ) 0 α = _
    rw [profile_zero]
  rw [hl]
  have he : 2*leading α = UniformLanczos.Profile.ξ α := by
    unfold leading
    ring
  rw [he]
  exact (UniformLanczos.Profile.ξ_spec hα).2

/-- Coefficient convolution at every positive order, expressed in
precisely the order used by the recursive cancellation theorem. -/
theorem actual_product_positive (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (α : ℝ) (N n : ℕ) (hn : n+1 < N)
    (hc : actualProfile f γ 0 α * actualG f γ (actualProfile f γ) α (n+1) +
      (∑ k ∈ range n, actualProfile f γ (k+1) α *
        actualG f γ (actualProfile f γ) α (n-k)) +
      actualProfile f γ (n+1) α * actualG f γ (actualProfile f γ) α 0 = 0) :
    (profilePolynomial (actualProfile f γ) α N * spectralPolynomial f γ α N).coeff (n+1) = 0 := by
  rw [actual_product_coefficient f γ α N (n+1) hn, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero]
  have he : (∑ k ∈ range n, actualProfile f γ (k+1) α *
      actualG f γ (actualProfile f γ) α (n+1-(k+1))) =
      ∑ k ∈ range n, actualProfile f γ (k+1) α *
      actualG f γ (actualProfile f γ) α (n-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n+1-(k+1) = n-k by omega]
  rw [he]
  linarith [hc]

theorem actual_product_factor (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (α : ℝ) (N : ℕ) (hα : 0 < α) (hN : 0 < N)
    (h0 : actualG f γ (actualProfile f γ) α 0 = quarterResponse (actualProfile f γ 0 α))
    (hc : ∀ n : ℕ, n+1 < N →
      actualProfile f γ 0 α * actualG f γ (actualProfile f γ) α (n+1) +
      (∑ k ∈ range n, actualProfile f γ (k+1) α *
        actualG f γ (actualProfile f γ) α (n-k)) +
      actualProfile f γ (n+1) α * actualG f γ (actualProfile f γ) α 0 = 0) :
    ∃ R : ℝ[X], profilePolynomial (actualProfile f γ) α N *
      spectralPolynomial f γ α N - Polynomial.C α = Polynomial.X^N*R := by
  apply factor_from_coefficients
  · exact actual_product_zero f γ α N hα hN h0
  · intro j hj hjN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact actual_product_positive f γ α N n hjN (hc n hjN)

end UniformLanczos.ActualProfileFreudCancellation20261205
#print axioms UniformLanczos.ActualProfileFreudCancellation20261205.actual_product_coefficient
#print axioms UniformLanczos.ActualProfileFreudCancellation20261205.actual_product_zero
#print axioms UniformLanczos.ActualProfileFreudCancellation20261205.actual_product_positive
#print axioms UniformLanczos.ActualProfileFreudCancellation20261205.actual_product_factor
