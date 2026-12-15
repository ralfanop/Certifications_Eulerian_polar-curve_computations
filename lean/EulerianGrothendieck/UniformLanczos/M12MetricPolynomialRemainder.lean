import UniformLanczos.M12WalkAllDegreeMajorant
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricPolynomialRemainder

open UniformLanczos.M12WalkAllDegreeMajorant UniformLanczos.M12JetPolynomialDegree
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- The high-degree part of the literal polynomial is O(h^N),
uniformly in a proportional walk window. The number of possible
degrees is at most n Q + 1. -/
theorem walk_polynomial_remainder {n : ℕ} (w : Walk n 0) (b : Profiles)
    (a h C : ℝ) (Q N : ℕ) (hC : 1≤C) (hjet : metricJetConstant b a Q≤C)
    (hh : 0≤h) (hsmall : h*((n:ℝ)+1)≤1) :
    |(truncatedWalk b a 0 Q w).eval h -
      ∑ q ∈ range N, h^q*(truncatedWalk b a 0 Q w).coeff q| ≤
      ((n*Q+1:ℕ):ℝ)*(C*((Q:ℝ)+1))^n*(h*((n:ℝ)+1))^N := by
  let P := truncatedWalk b a 0 Q w
  let D := n*Q+1
  have hp : P.natDegree < D := by
    dsimp [P,D]
    exact Nat.lt_succ_of_le (truncated_walk_degree b a 0 Q w)
  have he := Polynomial.eval_eq_sum_range' hp h
  have hlow : (∑ q ∈ range N, h^q*P.coeff q) =
      ∑ q ∈ range D, if q<N then h^q*P.coeff q else 0 := by
    have h₁ : (∑ q ∈ range N, h^q*P.coeff q) =
      ∑ q ∈ (range N).filter (fun q => q<D), h^q*P.coeff q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqD : q<D
      · simp [hqD]
      · simp [hqD,Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt hqD))]
    rw [h₁,← Finset.sum_filter]
    congr 1
    ext q
    simp only [mem_filter,Finset.mem_range]
    tauto
  change |P.eval h - ∑ q ∈ range N,h^q*P.coeff q| ≤ _
  rw [he,hlow,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ range D, |P.coeff q*h^q-(if q<N then h^q*P.coeff q else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ range D, (C*((Q:ℝ)+1))^n*(h*((n:ℝ)+1))^N := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hqN : q<N
      · rw [if_pos hqN,mul_comm (P.coeff q),sub_self,abs_zero]
        positivity
      · rw [if_neg hqN,sub_zero,abs_mul,abs_pow,abs_of_nonneg hh]
        have hm := walk_all_degree_majorant w b a C Q q hC hjet
        change |P.coeff q| ≤ _ at hm
        calc
          _ ≤ ((C*((Q:ℝ)+1))^n*((n:ℝ)+1)^q)*h^q :=
            mul_le_mul_of_nonneg_right hm (pow_nonneg hh _)
          _ = (C*((Q:ℝ)+1))^n*(h*((n:ℝ)+1))^q := by
            simp only [mul_pow]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) hsmall (le_of_not_gt hqN)) (by positivity)
    _ = _ := by simp [D,Finset.sum_const,nsmul_eq_mul] <;> ring

end UniformLanczos.M12MetricPolynomialRemainder
#print axioms UniformLanczos.M12MetricPolynomialRemainder.walk_polynomial_remainder
