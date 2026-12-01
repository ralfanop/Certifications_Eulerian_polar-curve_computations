import UniformLanczos.ActualOrthogonalFamily20261129
import Mathlib

noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualParityMultiplication20261130

/-- Reflection of the literal Lebesgue integral. -/
theorem reflect_integral (f : ℝ → ℝ) :
    (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  simpa using (Measure.integral_comp_mul_left f (-1:ℝ))

/-- A reflection eigenpolynomial has the same reflection eigenvalue
under the actual even B-spline moment functional. -/
theorem actual_moment_reflection (M : ℕ) (hM : 4 ≤ M)
    (p : ℝ[X]) (a : ℝ) (hp : ∀ x : ℝ, p.eval (-x) = a * p.eval x) :
    momentFunctional M hM p = a * momentFunctional M hM p := by
  change (∫ x : ℝ, p.eval x * gM M x) =
    a * (∫ x : ℝ, p.eval x * gM M x)
  calc
    _ = ∫ x : ℝ, p.eval (-x) * gM M (-x) :=
      (reflect_integral (fun x : ℝ => p.eval x * gM M x)).symm
    _ = ∫ x : ℝ, a * (p.eval x * gM M x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change p.eval (-x) * gM M (-x) = a * (p.eval x * gM M x)
        rw [hp x, actual_gM_even (by omega : 2 ≤ M) x, mul_assoc])
    _ = _ := integral_const_mul _ _

/-- Parity is deduced from the actual recursive Gram–Schmidt formula,
rather than stipulated as an extra property of the polynomials. -/
theorem actual_family_parity (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    ∀ x : ℝ, (family (momentFunctional M hM) n).eval (-x) =
      (-1:ℝ)^n * (family (momentFunctional M hM) n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let L := momentFunctional M hM
    let c : Fin n → ℝ := fun i =>
      L (X^n * family L i.val) / L (family L i.val * family L i.val)
    have hf : family L n = X^n - ∑ i : Fin n, c i • family L i.val := by
      dsimp [c]
      rw [family]
    have hc (i : Fin n) : c i * (-1:ℝ)^i.val = (-1:ℝ)^n * c i := by
      have hnum : L (X^n * family L i.val) =
          ((-1:ℝ)^n * (-1:ℝ)^i.val) * L (X^n * family L i.val) := by
        apply actual_moment_reflection M hM
        intro x
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        rw [ih i.val i.isLt x]
        have hx : (-x)^n = (-1:ℝ)^n * x^n := by
          rw [← mul_pow, neg_one_mul]
        rw [hx]
        ring
      have hcoef : c i = ((-1:ℝ)^n * (-1:ℝ)^i.val) * c i := by
        have hh := congrArg (fun z : ℝ => z / L (family L i.val * family L i.val)) hnum
        dsimp only at hh
        rw [mul_div_assoc] at hh
        exact hh
      have hs : (-1:ℝ)^i.val * (-1:ℝ)^i.val = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        _ = (((-1:ℝ)^n * (-1:ℝ)^i.val) * c i) * (-1:ℝ)^i.val :=
          congrArg (fun z : ℝ => z * (-1:ℝ)^i.val) hcoef
        _ = ((-1:ℝ)^i.val * (-1:ℝ)^i.val) * ((-1:ℝ)^n * c i) := by ring
        _ = _ := by rw [hs, one_mul]
    intro x
    change (family L n).eval (-x) = (-1:ℝ)^n * (family L n).eval x
    rw [hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finset_sum, Polynomial.eval_smul, smul_eq_mul]
    have hx : (-x)^n = (-1:ℝ)^n * x^n := by
      rw [← mul_pow, neg_one_mul]
    have hsum : (∑ i : Fin n, c i * (family L i.val).eval (-x)) =
        (-1:ℝ)^n * ∑ i : Fin n, c i * (family L i.val).eval x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt x]
      calc
        _ = (c i * (-1:ℝ)^i.val) * (family L i.val).eval x := by ring
        _ = _ := by rw [hc i]; ring
    rw [hx, hsum]
    ring

/-- The diagonal entry of multiplication by the coordinate vanishes
for the literal monic orthogonal family at every degree. -/
theorem actual_diagonal_zero (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    momentFunctional M hM
      (X * family (momentFunctional M hM) n * family (momentFunctional M hM) n) = 0 := by
  let P := family (momentFunctional M hM) n
  have hp : ∀ x : ℝ, (X*P*P).eval (-x) = (-1:ℝ) * (X*P*P).eval x := by
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    have he : P.eval (-x) = (-1:ℝ)^n * P.eval x := actual_family_parity M hM n x
    rw [he]
    have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = -(((-1:ℝ)^n * (-1:ℝ)^n) * (x * P.eval x * P.eval x)) := by ring
      _ = _ := by rw [hs, one_mul]; ring
  have h := actual_moment_reflection M hM (X*P*P) (-1) hp
  change momentFunctional M hM (X*P*P) = 0
  linarith

/-- The normalization is arbitrary here, so the identity also holds for
the normalized orthogonal polynomials used in the Jacobi matrix. -/
theorem actual_scaled_diagonal_zero (M : ℕ) (hM : 4 ≤ M) (n : ℕ) (a : ℝ) :
    momentFunctional M hM
      (X * (a • family (momentFunctional M hM) n) *
        (a • family (momentFunctional M hM) n)) = 0 := by
  simp only [mul_smul_comm, smul_mul_assoc, map_smul]
  rw [actual_diagonal_zero M hM n]
  simp

/-- Literal multiplication bound on the polynomial core of the weighted
Hilbert space. Uses the actual support and nonnegativity of the density. -/
theorem actual_multiplication_square_bound (M : ℕ) (hM : 4 ≤ M) (p : ℝ[X]) :
    momentFunctional M hM ((X*p)*(X*p)) ≤
      (1/4:ℝ) * momentFunctional M hM (p*p) := by
  have h := integral_mono
    (eval_weight_integrable M hM ((X*p)*(X*p)))
    (eval_weight_integrable M hM ((1/4:ℝ) • (p*p)))
    (fun x : ℝ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul]
      by_cases hx : |x| ≤ (1/2:ℝ)
      · have hh := abs_le.mp hx
        have hx2 : x*x ≤ (1/4:ℝ) := by
          nlinarith [mul_nonneg (show 0 ≤ x+1/2 by linarith [hh.1])
            (show 0 ≤ 1/2-x by linarith [hh.2])]
        have hq : 0 ≤ p.eval x * p.eval x * gM M x :=
          mul_nonneg (mul_self_nonneg _) (actual_gM_nonneg M x)
        calc
          _ = (x*x) * (p.eval x * p.eval x * gM M x) := by ring
          _ ≤ (1/4:ℝ) * (p.eval x * p.eval x * gM M x) :=
            mul_le_mul_of_nonneg_right hx2 hq
          _ = _ := by ring
      · rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) (le_of_lt (lt_of_not_ge hx))]
        simp)
  change momentFunctional M hM ((X*p)*(X*p)) ≤
    momentFunctional M hM ((1/4:ℝ) • (p*p)) at h
  rw [map_smul, smul_eq_mul] at h
  exact h

end UniformLanczos.ActualParityMultiplication20261130
#print axioms UniformLanczos.ActualParityMultiplication20261130.reflect_integral
#print axioms UniformLanczos.ActualParityMultiplication20261130.actual_moment_reflection
#print axioms UniformLanczos.ActualParityMultiplication20261130.actual_family_parity
#print axioms UniformLanczos.ActualParityMultiplication20261130.actual_diagonal_zero
#print axioms UniformLanczos.ActualParityMultiplication20261130.actual_scaled_diagonal_zero
#print axioms UniformLanczos.ActualParityMultiplication20261130.actual_multiplication_square_bound
