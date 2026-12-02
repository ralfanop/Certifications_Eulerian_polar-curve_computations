import UniformLanczos.LegendreExactGram20261202
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial MeasureTheory Set
namespace UniformLanczos.LegendreRodriguesReduction20261202

/-- Exact polynomial integration by parts on the unit interval. -/
theorem polynomial_parts (p q : ℝ[X]) :
    (∫ x in (0:ℝ)..1,p.eval x*q.derivative.eval x) =
      p.eval 1*q.eval 1-p.eval 0*q.eval 0-
        ∫ x in (0:ℝ)..1,p.derivative.eval x*q.eval x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 1)
    (fun x _ => p.hasDerivAt x) (fun x _ => q.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)
  exact h

theorem polynomial_parts_zero_boundary (p q : ℝ[X])
    (h0 : q.eval 0=0) (h1 : q.eval 1=0) :
    (∫ x in (0:ℝ)..1,p.eval x*q.derivative.eval x) =
      -(∫ x in (0:ℝ)..1,p.derivative.eval x*q.eval x) := by
  rw [polynomial_parts,h0,h1,mul_zero,mul_zero,sub_self,zero_sub]

/-- Repeated integration by parts with explicit endpoint vanishing
of the lower derivatives of the Rodrigues polynomial. -/
theorem repeated_parts (p q : ℝ[X]) (n : ℕ)
    (h : ∀ j<n, ((Polynomial.derivative^[j]) q).eval 0=0 ∧
      ((Polynomial.derivative^[j]) q).eval 1=0) :
    (∫ x in (0:ℝ)..1,p.eval x*((Polynomial.derivative^[n]) q).eval x) =
      (-1:ℝ)^n * ∫ x in (0:ℝ)..1,((Polynomial.derivative^[n]) p).eval x*q.eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hb := h n (by omega)
    rw [Function.iterate_succ_apply' Polynomial.derivative n q]
    rw [polynomial_parts_zero_boundary p _ hb.1 hb.2]
    rw [ih p.derivative (fun j hj => h j (by omega))]
    rw [Function.iterate_succ_apply,pow_succ]
    ring

theorem lower_degree_rodrigues_integral_zero (p q : ℝ[X]) (n : ℕ)
    (hp : p.natDegree<n)
    (h : ∀ j<n, ((Polynomial.derivative^[j]) q).eval 0=0 ∧
      ((Polynomial.derivative^[j]) q).eval 1=0) :
    (∫ x in (0:ℝ)..1,p.eval x*((Polynomial.derivative^[n]) q).eval x)=0 := by
  rw [repeated_parts p q n h,Polynomial.iterate_derivative_eq_zero hp]
  simp

end UniformLanczos.LegendreRodriguesReduction20261202
#print axioms UniformLanczos.LegendreRodriguesReduction20261202.polynomial_parts
#print axioms UniformLanczos.LegendreRodriguesReduction20261202.polynomial_parts_zero_boundary
#print axioms UniformLanczos.LegendreRodriguesReduction20261202.repeated_parts
#print axioms UniformLanczos.LegendreRodriguesReduction20261202.lower_degree_rodrigues_integral_zero
