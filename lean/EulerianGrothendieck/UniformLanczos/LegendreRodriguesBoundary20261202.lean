import UniformLanczos.LegendreRodriguesReduction20261202

noncomputable section
open Polynomial Finset MeasureTheory
namespace UniformLanczos.LegendreRodriguesBoundary20261202

def rodrigues (n : ℕ) : ℝ[X] := X^n*(1-X)^n

theorem derivative_root_zero (p : ℝ[X]) (n k : ℕ) (hk : k<n) :
    ((Polynomial.derivative^[k]) ((X:ℝ[X])^n*p)).eval 0=0 := by
  rw [Polynomial.iterate_derivative_mul,Polynomial.eval_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hpos : 0<n-(k-j) := by omega
  rw [Polynomial.eval_smul,Polynomial.eval_mul,
    Polynomial.iterate_derivative_X_pow_eq_C_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,zero_pow hpos.ne',mul_zero,
    zero_mul,smul_zero]

theorem rodrigues_at_zero (n k : ℕ) (hk : k<n) :
    ((Polynomial.derivative^[k]) (rodrigues n)).eval 0=0 :=
  derivative_root_zero ((1-X)^n) n k hk

theorem rodrigues_reflection (n : ℕ) :
    (rodrigues n).comp (1-X)=rodrigues n := by
  simp [rodrigues,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp]
  <;> ring

theorem rodrigues_at_one (n k : ℕ) (hk : k<n) :
    ((Polynomial.derivative^[k]) (rodrigues n)).eval 1=0 := by
  have h := Polynomial.iterate_derivative_comp_one_sub_X (rodrigues n) k
  rw [rodrigues_reflection] at h
  have he := congrArg (Polynomial.eval (0:ℝ)) h
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_neg,
    Polynomial.eval_one,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_X,sub_zero,
    rodrigues_at_zero n k hk] at he
  have hsign : (-1:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp he.symm).resolve_left hsign

theorem rodrigues_boundary (n k : ℕ) (hk : k<n) :
    ((Polynomial.derivative^[k]) (rodrigues n)).eval 0=0 ∧
    ((Polynomial.derivative^[k]) (rodrigues n)).eval 1=0 :=
  ⟨rodrigues_at_zero n k hk,rodrigues_at_one n k hk⟩

end UniformLanczos.LegendreRodriguesBoundary20261202
#print axioms UniformLanczos.LegendreRodriguesBoundary20261202.derivative_root_zero
#print axioms UniformLanczos.LegendreRodriguesBoundary20261202.rodrigues_at_zero
#print axioms UniformLanczos.LegendreRodriguesBoundary20261202.rodrigues_reflection
#print axioms UniformLanczos.LegendreRodriguesBoundary20261202.rodrigues_at_one
#print axioms UniformLanczos.LegendreRodriguesBoundary20261202.rodrigues_boundary
