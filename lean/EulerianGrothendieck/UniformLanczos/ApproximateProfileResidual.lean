import UniformLanczos.ActualFreudTransfer20261201
import Mathlib

noncomputable section
open Polynomial Finset
open UniformLanczos.ActualFreudTransfer20261201
namespace UniformLanczos.ApproximateProfileResidual

/-- Uniform coefficient bound for the literal finite profile in #905.
This establishes a quantitative control of the truncation, not a spectral
entry estimate. -/
theorem higherApprox_truncation (b : ℕ → ℝ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (k : ℤ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ q : ℕ, 0 < q → |b q ((k:ℝ)/(M:ℝ))| ≤ C) :
    |higherApprox b (N+1) M k - b 0 ((k:ℝ)/(M:ℝ))| ≤
      (N:ℝ)*C/(M:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  induction N with
  | zero => simp [higherApprox]
  | succ N ih =>
    have hpow : (M:ℝ) ≤ (M:ℝ)^(N+1) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ hm1 (show 1 ≤ N+1 by omega))
    have hterm : |b (N+1) ((k:ℝ)/(M:ℝ))/(M:ℝ)^(N+1)| ≤ C/(M:ℝ) := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (M:ℝ)^(N+1))]
      exact (div_le_div_of_nonneg_right (hb _ (by omega)) (by positivity)).trans
        (div_le_div_of_nonneg_left hC hm hpow)
    have he : higherApprox b (N+1+1) M k =
        higherApprox b (N+1) M k + b (N+1) ((k:ℝ)/(M:ℝ))/(M:ℝ)^(N+1) := by
      unfold higherApprox
      rw [Finset.sum_range_succ]
    rw [he,show higherApprox b (N+1) M k +
        b (N+1) ((k:ℝ)/(M:ℝ))/(M:ℝ)^(N+1) - b 0 ((k:ℝ)/(M:ℝ)) =
        (higherApprox b (N+1) M k - b 0 ((k:ℝ)/(M:ℝ))) +
        b (N+1) ((k:ℝ)/(M:ℝ))/(M:ℝ)^(N+1) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (N:ℝ)*C/(M:ℝ)+C/(M:ℝ) := add_le_add ih hterm
      _ = _ := by push_cast; ring

theorem higherApprox_positive (b : ℕ → ℝ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (k : ℤ) (N : ℕ) (C μ : ℝ) (hC : 0 ≤ C) (hμ : 0 < μ)
    (hb : ∀ q : ℕ, 0 < q → |b q ((k:ℝ)/(M:ℝ))| ≤ C)
    (hbase : 2*μ ≤ b 0 ((k:ℝ)/(M:ℝ)))
    (hscale : (N:ℝ)*C/(M:ℝ) ≤ μ) :
    μ ≤ higherApprox b (N+1) M k := by
  have h := abs_le.mp (higherApprox_truncation b M hM k N C hC hb)
  linarith

/-- Exact algebraic cancellation of the reciprocal profile residual.
The identity is an equality of formal polynomials before evaluation;
it is not a bound on the residual or a spectral-calculus premise. -/
theorem reciprocal_factorization (p q R : ℝ[X]) (N : ℕ) (t h : ℝ)
    (hfac : p*q - Polynomial.C t = Polynomial.X^N*R)
    (hq : q.eval h ≠ 0) :
    p.eval h - t/q.eval h = h^N*R.eval h/q.eval h := by
  have he := congrArg (Polynomial.eval h) hfac
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  apply (eq_div_iff hq).2
  calc
    _ = p.eval h*q.eval h-t := by field_simp [hq] <;> ring
    _ = _ := he

/-- Separates the formal coefficient cancellation from the analytic
spectral-entry remainder. In particular the latter is not established
by this algebraic theorem. -/
theorem residual_from_factorization (p q R : ℝ[X]) (N : ℕ)
    (t h F A D μ : ℝ) (hh : 0 ≤ h) (hA : 0 ≤ A) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hfac : p*q - Polynomial.C t = Polynomial.X^N*R)
    (hq : μ ≤ q.eval h) (hR : |R.eval h| ≤ D)
    (hF : |F-p.eval h| ≤ A*h^N) :
    |F-t/q.eval h| ≤ (A+D/μ)*h^N := by
  have hq0 : 0 < q.eval h := hμ.trans_le hq
  have he := reciprocal_factorization p q R N t h hfac hq0.ne'
  have hrec : |p.eval h-t/q.eval h| ≤ (D/μ)*h^N := by
    rw [he,abs_div,abs_mul,abs_of_nonneg (pow_nonneg hh _),abs_of_pos hq0]
    calc
      _ ≤ h^N*D/q.eval h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (pow_nonneg hh _)) hq0.le
      _ ≤ h^N*D/μ := div_le_div_of_nonneg_left (by positivity) hμ hq
      _ = _ := by ring
  rw [show F-t/q.eval h = (F-p.eval h)+(p.eval h-t/q.eval h) by ring]
  exact (abs_add_le _ _).trans (by linarith)

end UniformLanczos.ApproximateProfileResidual
#print axioms UniformLanczos.ApproximateProfileResidual.higherApprox_truncation
#print axioms UniformLanczos.ApproximateProfileResidual.higherApprox_positive
#print axioms UniformLanczos.ApproximateProfileResidual.reciprocal_factorization
#print axioms UniformLanczos.ApproximateProfileResidual.residual_from_factorization
