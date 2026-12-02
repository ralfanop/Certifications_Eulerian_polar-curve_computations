import UniformLanczos.LegendreBetaIntegral20261202
import UniformLanczos.LegendreLeadingDerivative20261202

noncomputable section
open Polynomial MeasureTheory
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreOrthogonality20261202
open UniformLanczos.LegendreRodriguesBoundary20261202
open UniformLanczos.LegendreRodriguesReduction20261202
open UniformLanczos.LegendreLeadingDerivative20261202
open UniformLanczos.LegendreBetaIntegral20261202
namespace UniformLanczos.LegendreDiagonalNorm20261202

theorem binomial_factorial (n : ℕ) :
    ((n+n).choose n:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((n+n).factorial:ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=n+n) (k:=n) (by omega)
  rw [show n+n-n=n by omega] at h
  exact_mod_cast h

theorem legendre_norm_sq (n : ℕ) :
    (∫ x in (0:ℝ)..1,((legendreReal n).eval x)^2)=1/(2*(n:ℝ)+1) := by
  have h := repeated_parts (legendreReal n) (rodrigues n) n
    (fun j hj => rodrigues_boundary n j hj)
  rw [← real_rodrigues,derivative_top] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_C,rodrigues,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one] at h
  have he : (fun x : ℝ => (legendreReal n).eval x*((n.factorial:ℝ)*(legendreReal n).eval x)) =
      fun x => (n.factorial:ℝ)*((legendreReal n).eval x)^2 := by
    funext x
    ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,beta_integral] at h
  have hs : ((-1:ℝ)^n)^2=1 := by
    rw [← pow_mul,show n*2=2*n by omega,pow_mul]
    norm_num
  have hsign : (-1:ℝ)^n*(-1:ℝ)^n=1 := by rw [← pow_two,hs]
  have hf : (n.factorial:ℝ)≠0 := by positivity
  have hnf : ((n+n).factorial:ℝ)≠0 := by positivity
  have hn : 2*(n:ℝ)+1≠0 := by positivity
  rw [Nat.factorial_succ] at h
  push_cast at h
  have hb := binomial_factorial n
  have hr : (n.factorial:ℝ)*(1/(2*(n:ℝ)+1)) =
      (-1:ℝ)^n*((n.factorial:ℝ)*(-1:ℝ)^n*((n+n).choose n:ℝ)*
        ((n.factorial:ℝ)*(n.factorial:ℝ)/(((n:ℝ)+(n:ℝ)+1)*((n+n).factorial:ℝ)))) := by
    rw [show (-1:ℝ)^n*((n.factorial:ℝ)*(-1:ℝ)^n*((n+n).choose n:ℝ)*
        ((n.factorial:ℝ)*(n.factorial:ℝ)/(((n:ℝ)+(n:ℝ)+1)*((n+n).factorial:ℝ)))) =
        ((-1:ℝ)^n*(-1:ℝ)^n)*(n.factorial:ℝ)*
        (((n+n).choose n:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ))/
        (((n:ℝ)+(n:ℝ)+1)*((n+n).factorial:ℝ)) by ring]
    rw [hsign,one_mul,hb]
    field_simp
    <;> ring
  apply mul_left_cancel₀ hf
  rw [h]
  exact hr.symm
end UniformLanczos.LegendreDiagonalNorm20261202
#print axioms UniformLanczos.LegendreDiagonalNorm20261202.binomial_factorial
#print axioms UniformLanczos.LegendreDiagonalNorm20261202.legendre_norm_sq
