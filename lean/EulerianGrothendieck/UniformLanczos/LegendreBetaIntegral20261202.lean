import UniformLanczos.LegendreRodriguesReduction20261202

noncomputable section
open Polynomial MeasureTheory
open UniformLanczos.LegendreRodriguesReduction20261202
namespace UniformLanczos.LegendreBetaIntegral20261202

/-- Integration by parts for the integer-parameter beta integral. -/
theorem beta_step (m n : ℕ) :
    ((m:ℝ)+1)*(∫ x in (0:ℝ)..1,x^m*(1-x)^(n+1)) =
      ((n:ℝ)+1)*(∫ x in (0:ℝ)..1,x^(m+1)*(1-x)^n) := by
  have h := polynomial_parts ((1-X:ℝ[X])^(n+1)) (X^(m+1))
  simp only [Polynomial.derivative_pow,Polynomial.derivative_sub,Polynomial.derivative_one,
    Polynomial.derivative_X,zero_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_natCast,
    Polynomial.eval_neg,Polynomial.eval_zero,sub_self,zero_pow (Nat.succ_ne_zero _),
    zero_mul,mul_zero,sub_zero,one_pow,mul_one,Nat.add_sub_cancel] at h
  simp only [Polynomial.eval_C] at h
  push_cast at h
  have hleft : (fun x : ℝ => (1-x)^(n+1)*(((m:ℝ)+1)*x^m)) =
      fun x => ((m:ℝ)+1)*(x^m*(1-x)^(n+1)) := by
    funext x
    ring
  have hright : (fun x : ℝ => -(((n:ℝ)+1)*(1-x)^n)*x^(m+1)) =
      fun x => -((n:ℝ)+1)*(x^(m+1)*(1-x)^n) := by
    funext x
    ring
  have hr : (fun x : ℝ => ((n:ℝ)+1)*(1-x)^n * -1 * x^(m+1)) =
      fun x => -((n:ℝ)+1)*(x^(m+1)*(1-x)^n) := by funext x; ring
  rw [hleft,hr,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  linarith

theorem beta_integral (m n : ℕ) :
    (∫ x in (0:ℝ)..1,x^m*(1-x)^n) =
      (m.factorial:ℝ)*(n.factorial:ℝ)/((m+n+1).factorial:ℝ) := by
  induction n generalizing m with
  | zero =>
    simp [integral_pow,Nat.factorial_succ]
    field_simp
  | succ n ih =>
    have h := beta_step m n
    rw [ih (m+1)] at h
    rw [Nat.factorial_succ,show m+(n+1)+1=m+1+n+1 by omega]
    rw [Nat.factorial_succ m] at h
    push_cast at h ⊢
    have hm : 0 < (m:ℝ)+1 := by positivity
    have hd : 0 < ((m+1+n+1).factorial:ℝ) := by positivity
    apply (mul_left_cancel₀ hm.ne')
    rw [h]
    ring

end UniformLanczos.LegendreBetaIntegral20261202
#print axioms UniformLanczos.LegendreBetaIntegral20261202.beta_step
#print axioms UniformLanczos.LegendreBetaIntegral20261202.beta_integral
