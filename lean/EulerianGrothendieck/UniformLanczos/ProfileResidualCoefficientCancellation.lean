import UniformLanczos.ApproximateProfileResidual
import Mathlib.Algebra.Polynomial.Div

noncomputable section
open Polynomial Finset Set
open UniformLanczos.ApproximateProfileResidual
namespace UniformLanczos.ProfileResidualCoefficientCancellation

/-- Cancellation of the low coefficients gives the exact polynomial
factorization; no analytic remainder bound is used. -/
theorem factor_from_coefficients (p q : ℝ[X]) (t : ℝ) (N : ℕ)
    (h0 : (p*q).coeff 0 = t)
    (hpos : ∀ j : ℕ, 0 < j → j < N → (p*q).coeff j = 0) :
    ∃ R : ℝ[X], p*q - Polynomial.C t = Polynomial.X^N*R := by
  apply (Polynomial.X_pow_dvd_iff).2
  intro j hj
  rw [Polynomial.coeff_sub]
  by_cases hz : j=0
  · subst j
    simp [h0]
  · rw [hpos j (by omega) hj, Polynomial.coeff_C]
    simp [hz]

/-- Uniform analytic bound for the polynomial part of the residual.
The bound on the actual spectral entry is a separate input, not assumed
in the coefficient cancellation above. -/
theorem compact_residual_from_coefficients (p q : ℝ[X]) (t A μ : ℝ)
    (N : ℕ) (F : ℝ → ℝ) (hA : 0 ≤ A) (hμ : 0 < μ)
    (h0 : (p*q).coeff 0 = t)
    (hpos : ∀ j : ℕ, 0 < j → j < N → (p*q).coeff j = 0)
    (hq : ∀ h ∈ Icc (0:ℝ) 1, μ ≤ q.eval h)
    (hF : ∀ h ∈ Icc (0:ℝ) 1, |F h-p.eval h| ≤ A*h^N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0:ℝ) 1,
      |F h-t/q.eval h| ≤ C*h^N := by
  obtain ⟨R,hR⟩ := factor_from_coefficients p q t N h0 hpos
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    R.continuous.continuousOn
  refine ⟨A+|D|/μ,by positivity,?_⟩
  intro h hh
  have hRh : |R.eval h| ≤ |D| := by
    have hb := hD h hh
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_abs_self D)
  exact residual_from_factorization p q R N t h (F h) A |D| μ
    hh.1 hA (abs_nonneg _) hμ hR (hq h hh) hRh (hF h hh)

/-- Explicit truncated reciprocal series using the constant coefficient
of the literal finite profile polynomial. -/
def reciprocalPolynomial (q : ℝ[X]) (t : ℝ) (N : ℕ) : ℝ[X] :=
  Polynomial.C (t*(q.coeff 0)⁻¹) *
    ∑ j ∈ range N, (1-Polynomial.C ((q.coeff 0)⁻¹)*q)^j

theorem geometric_polynomial_identity (u : ℝ[X]) (N : ℕ) :
    (1-u)*(∑ j ∈ range N,u^j) = 1-u^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

/-- Constructs the algebraic reciprocal cancellation at every order,
rather than postulating its existence. -/
theorem reciprocal_polynomial_factor (q : ℝ[X]) (t : ℝ) (N : ℕ)
    (hq : q.coeff 0 ≠ 0) :
    ∃ R : ℝ[X], reciprocalPolynomial q t N*q - Polynomial.C t =
      Polynomial.X^N*R := by
  let u : ℝ[X] := 1-Polynomial.C ((q.coeff 0)⁻¹)*q
  have hu : Polynomial.X^1 ∣ u := by
    apply (Polynomial.X_pow_dvd_iff).2
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simp [u, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hq]
  obtain ⟨v,hv⟩ := hu
  have hv' : u = Polynomial.X*v := by simpa only [pow_one] using hv
  have hprod : reciprocalPolynomial q t N*q =
      Polynomial.C t*((1-u)*(∑ j ∈ range N,u^j)) := by
    unfold reciprocalPolynomial
    rw [map_mul]
    unfold u
    ring
  refine ⟨-Polynomial.C t*v^N,?_⟩
  rw [hprod,geometric_polynomial_identity,hv',mul_pow]
  ring

end UniformLanczos.ProfileResidualCoefficientCancellation
#print axioms UniformLanczos.ProfileResidualCoefficientCancellation.factor_from_coefficients
#print axioms UniformLanczos.ProfileResidualCoefficientCancellation.compact_residual_from_coefficients
#print axioms UniformLanczos.ProfileResidualCoefficientCancellation.geometric_polynomial_identity
#print axioms UniformLanczos.ProfileResidualCoefficientCancellation.reciprocal_polynomial_factor
