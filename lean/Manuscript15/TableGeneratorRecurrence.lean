import Manuscript15.TableGeneratorBernoulli
noncomputable section
open Finset
open Manuscript15.CentralSlopeGenerators
open Manuscript15.RationalTail42

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Manuscript15.TableGeneratorBridge

theorem qPoly_coeff (j r : ℕ) :
    (qPoly j).coeff r = if r≤2*j then qTab j r else 0 := by
  unfold qPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Nat.lt_succ_iff]

theorem p_zero : p 0 = 1 := by
  unfold p exponentialSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero]
  · simp
  · simp [exponentSeries]

/-- Check the recurrence on the sparse rational table itself; each coefficient is exact. -/
theorem q_rec (j : ℕ) (hj : j<29) :
    qPoly (j+1)*((j:Polynomial ℚ)+1) =
      ∑ k ∈ range (j+1), qPoly k *
        (Polynomial.monomial (j-k+2) (-lamTab (j-k+2)) *
          ((j-k:Polynomial ℚ)+1)) := by
  have hdegree : (qPoly (j+1)).natDegree ≤ 2*(j+1) := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    rw [qPoly_coeff,if_neg (by omega)]
  ext r
  simp only [Polynomial.finsetSum_coeff, ← Polynomial.C_eq_natCast, ← Polynomial.C_1,
    ← map_add, Polynomial.coeff_mul_C, ← Polynomial.C_mul_X_pow_eq_monomial,
    ← mul_assoc, mul_comm (Polynomial.C _) (Polynomial.X^_), mul_assoc,
    Polynomial.coeff_mul_X_pow', qPoly_coeff]
  by_cases hr : r≤2*(j+1)
  · interval_cases j <;> interval_cases r <;>
      norm_num [qTab, lamTab, Finset.sum_range_succ]
  · have hz : (qPoly (j+1)).coeff r=0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [qPoly_coeff] at hz
    rw [hz,zero_mul]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    split_ifs <;> try ring <;> omega

/-- Identify the actual exponential-series coefficients by uniqueness of its recurrence. -/
theorem p_table (j : ℕ) (hj : j<30) : p j = qPoly j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [p_zero]
      have h00 : qTab 0 0 = 1 := by rfl
      simp [qPoly, h00, ← Polynomial.C_mul_X_pow_eq_monomial]
    | succ j =>
      have hp := polynomial_recurrence j
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i k => p i*(Polynomial.monomial (k+2) (-lam (k+2))*((k:Polynomial ℚ)+1))) j] at hp
      have hs : (∑ k ∈ range (j+1), p k *
          (Polynomial.monomial (j-k+2) (-lam (j-k+2))*(((j-k : ℕ):Polynomial ℚ)+1))) =
          ∑ k ∈ range (j+1), qPoly k *
          (Polynomial.monomial (j-k+2) (-lamTab (j-k+2))*((j-k:Polynomial ℚ)+1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hkj : k ≤ j := by omega
        rw [Nat.cast_sub hkj, ih k (by omega) (by omega),
          lambdaTable (j-k+2) (by omega) (by omega)]
      rw [hs,← q_rec j (by omega)] at hp
      have hne : (j : Polynomial ℚ) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      exact mul_right_cancel₀ hne hp


end Manuscript15.TableGeneratorBridge
