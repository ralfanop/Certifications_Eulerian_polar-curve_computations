import EulerianCert.CentralSlope

/-! Manuscript 11, editorial revision 2026-11-30.
PDF SHA256 ec4045e793619082a34d06656ad65d671fb8911a4534bbc63a0673479f1cde1c
TeX SHA256 8ece54e87166492eaa560484e4f9bda2c17f97c9c53e743ae88a7bcc8d71dedf
The exact rewrites below transport the previously audited analytic estimates.
Eq. 113: only the changed RHS notation is checked here, not a new tail proof.
-/
noncomputable section
namespace EulerianCert.M11Editorial432
open Real

private theorem same_nonneg_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hp : (a - b) * (a + b) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h1 | h2 <;> linarith

theorem eq108 (D x : ℝ) (hD : 0 < D) :
    Combinatorics.G D x =
      1 / (√(π * D / 6) * Real.exp (6 * D * (x - 1/2)^2)) ∧
    1 / (√(π * D / 6) * Real.exp (6 * D * (x - 1/2)^2)) =
      1 / (√(π * D / 6) * Real.exp (6 * D * (x^2 - x + 1/4))) := by
  have hp := Real.pi_pos
  have hs : √(6 / (π * D)) * √(π * D / 6) = 1 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 / (π * D))]
    rw [show (6 / (π * D)) * (π * D / 6) = 1 by field_simp, Real.sqrt_one]
  have hrec : √(6 / (π * D)) = 1 / √(π * D / 6) :=
    (eq_div_iff (by positivity)).2 hs
  constructor
  · unfold Combinatorics.G
    rw [hrec, show -6 * D * (x - 1/2)^2 = -(6 * D * (x - 1/2)^2) by ring,
      Real.exp_neg]
    field_simp
  · rw [show (x - 1/2)^2 = x^2 - x + 1/4 by ring]

theorem eq110_prefactor (D : ℝ) :
    √(π * D / 216) = √(2 * π * D / 432) := by
  congr 1
  ring

theorem eq113_rhs (D δ : ℝ) :
    4 * π / Real.exp ((D-2)*δ^2/24) =
      4 * π / Real.exp ((D-2)*δ^2/24) ∧
    1 / (Real.exp 1) ^ (D ^ (1/5 : ℝ) / 25) =
      1 / Real.exp (D ^ (1/5 : ℝ) / 25) := by
  constructor
  · rfl
  · rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]

theorem arithmetic432 : (24 : ℝ)^3 / 32 = 432 := by norm_num

theorem eq116_prefactor (D : ℝ) (hD : 0 < D) :
    √π / 4 * ((24 / D) * √(24 / D)) =
      √(432 * (2 * π / D^3)) := by
  have hp := Real.pi_pos
  apply same_nonneg_square (by positivity) (by positivity)
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hp.le,
    Real.sq_sqrt (by positivity : 0 ≤ 24 / D),
    Real.sq_sqrt (by positivity : 0 ≤ 432 * (2 * π / D^3))]
  field_simp
  <;> ring

theorem eq116_literal (D : ℝ) (hD : 0 < D) (R : ℝ) :
    √π / 4 * (24 / D) ^ (3/2 : ℝ) * (1 - 3/D - 3/(4*D) + R) =
      √(432 * (2 * π / D^3)) * (1 - 3/D - 3/(4*D) + R) := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add (by positivity : 0 < 24 / D), Real.rpow_one,
    ← Real.sqrt_eq_rpow, eq116_prefactor D hD]

theorem eq117_old_new (D : ℝ) :
    √(216 / (π * D)) = √(432 / (2 * π * D)) := by
  congr 1
  by_cases hD : D = 0
  · simp [hD]
  · have hp : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    <;> ring

theorem eq117_literal (D : ℝ) (hD : 0 < D) (R : ℝ) :
    3 * √(8 / π) * √(3 / D) * (1 - 15/(4*D) + R) =
      √(432 / (2 * π * D)) * (1 - 15/(4*D) + R) := by
  have hp := Real.pi_pos
  have hs : 3 * √(8 / π) * √(3 / D) = √(432 / (2 * π * D)) := by
    apply same_nonneg_square (by positivity) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 / π),
      Real.sq_sqrt (by positivity : 0 ≤ 3 / D),
      Real.sq_sqrt (by positivity : 0 ≤ 432 / (2 * π * D))]
    field_simp
    <;> ring
  rw [hs]

theorem eq112_to_117 (D : ℝ) (hD : 0 < D) :
    D / (2 * π) * √(432 * (2 * π / D^3)) = √(432 / (2 * π * D)) := by
  have hp := Real.pi_pos
  apply same_nonneg_square (by positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 432 * (2 * π / D^3)),
    Real.sq_sqrt (by positivity : 0 ≤ 432 / (2 * π * D))]
  field_simp
  <;> ring

theorem reciprocal432 (D : ℝ) (hD : 0 < D) :
    1 / √(432 / (2 * π * D)) = √(2 * π * D / 432) := by
  have hp := Real.pi_pos
  apply same_nonneg_square (by positivity) (by positivity)
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 432 / (2 * π * D)),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * π * D / 432)]
  field_simp
  <;> ring

theorem correction432 (D : ℝ) : 1 - 3/D - 3/(4*D) = 1 - 15/(4*D) := by ring

theorem leading432 :
    √(108 : ℝ) * √(2 / π) = (√(432 : ℝ) / 2) * √(2 / π) := by
  have h : √(108 : ℝ) = √(432 : ℝ) / 2 := by
    apply same_nonneg_square (by positivity) (by positivity)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 108),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 432)]
    norm_num
  rw [h]

theorem crossing432 (D lam : ℝ) :
    (π / √(8 : ℝ)) * √(D / 27) = π * √(2 * D / 432) ∧
      216 * π * lam^2 - 15/2 = 432 * π * lam^2 / 2 - 15/2 := by
  constructor
  · have hp := Real.pi_pos
    by_cases hD : 0 ≤ D
    · apply same_nonneg_square (by positivity) (by positivity)
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),
        Real.sq_sqrt (by positivity : 0 ≤ D / 27), mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * D / 432)]
      ring
    · have hD' : D ≤ 0 := le_of_not_ge hD
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith : D / 27 ≤ 0),
        Real.sqrt_eq_zero_of_nonpos (by linarith : 2 * D / 432 ≤ 0)]
      ring
  · ring

-- The analytic conclusions, not only their coefficient identities.
theorem eq116_certified : ∃ K, ∀ D : ℕ, 2 ≤ D →
    |CentralSlope.ID D - √(432 * (2 * π / (D : ℝ)^3)) *
      (1 - 3/(D : ℝ) - 3/(4*(D : ℝ)))| ≤ K / ((D : ℝ)^3 * √(D : ℝ)) := by
  obtain ⟨K,hK⟩ := CentralSlope.ID_asymp
  refine ⟨K,fun D hD => ?_⟩
  have hp : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  rw [correction432, ← eq116_prefactor (D : ℝ) hp]
  exact hK D hD

theorem eq117_certified : ∃ K, ∀ j : ℕ, 1 ≤ j →
    |CentralSlope.slope j - √(432 / (2 * π * ((2*j+2 : ℕ) : ℝ))) *
      (1 - 15/(4*((2*j+2 : ℕ) : ℝ)))| ≤
        K / (((2*j+2 : ℕ) : ℝ)^2 * √((2*j+2 : ℕ) : ℝ)) := by
  simpa only [eq117_old_new] using CentralSlope.slope_asymp

theorem eq110_certified : ∃ K, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    |1 / CentralSlope.slope j - √(2*π*((2*j+2 : ℕ) : ℝ)/432) *
      (1 + 15/(4*((2*j+2 : ℕ) : ℝ)))| ≤
        K / (((2*j+2 : ℕ) : ℝ) * √((2*j+2 : ℕ) : ℝ)) := by
  simpa only [eq110_prefactor] using CentralSlope.inverse_slope_asymp

#print axioms eq108
#print axioms eq110_prefactor
#print axioms eq113_rhs
#print axioms arithmetic432
#print axioms eq116_literal
#print axioms eq117_literal
#print axioms eq112_to_117
#print axioms reciprocal432
#print axioms correction432
#print axioms leading432
#print axioms crossing432
#print axioms eq116_certified
#print axioms eq117_certified
#print axioms eq110_certified
end EulerianCert.M11Editorial432
