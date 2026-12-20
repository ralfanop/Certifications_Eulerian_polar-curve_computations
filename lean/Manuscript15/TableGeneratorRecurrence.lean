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
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hz : PowerSeries.constantCoeff exponentSeries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [exponentSeries]
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := (exponentSeries : MvPowerSeries Unit (Polynomial ℚ))) hz
    (PowerSeries.exp (Polynomial ℚ))
  rw [PowerSeries.constantCoeff_exp, map_one] at h
  exact h

private def entry (j r : ℕ) : ℚ :=
  if r ≤ 2*j then qTab j r else 0

private def summandQ (j r k : ℕ) : ℚ :=
  (if j-k+2 ≤ r then entry k (r-(j-k+2)) else 0) *
    (-lamTab (j-k+2)) * ((j:ℚ) - k + 1)

-- Reduce only closed rational expressions. Avoid reduction of polynomial instances.
private def accum (j r : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => accum j r n + summandQ j r n

private lemma accum_eq (j r n : ℕ) :
    accum j r n = ∑ k ∈ range n, summandQ j r k := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih, Finset.sum_range_succ]

private lemma rows (j : ℕ) (hj : j < 29) :
    ∀ r : Fin (2*(j+1)+1),
      entry (j+1) r.val * ((j:ℚ)+1) = accum j r.val (j+1) := by
  interval_cases j <;> decide +kernel

private lemma term_coeff (j r k : ℕ) :
    (qPoly k * (Polynomial.monomial (j-k+2) (-lamTab (j-k+2)) *
      ((j-k:Polynomial ℚ)+1))).coeff r = summandQ j r k := by
  have hc : (j-k:Polynomial ℚ)+1 = Polynomial.C ((j:ℚ)-k+1) := by simp
  rw [hc, ← mul_assoc, Polynomial.coeff_mul_C,
    ← Polynomial.C_mul_X_pow_eq_monomial,
    mul_comm (Polynomial.C _) (Polynomial.X ^ _), ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', qPoly_coeff]
  rfl

/-- Check the recurrence on the sparse rational table itself; each coefficient is exact. -/
theorem q_rec (j : ℕ) (hj : j<29) :
    qPoly (j+1)*((j:Polynomial ℚ)+1) =
      ∑ k ∈ range (j+1), qPoly k *
        (Polynomial.monomial (j-k+2) (-lamTab (j-k+2)) *
          ((j-k:Polynomial ℚ)+1)) := by
  ext r
  have hc : (j:Polynomial ℚ)+1 = Polynomial.C ((j:ℚ)+1) := by simp
  rw [hc, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff]
  simp only [term_coeff]
  by_cases hr : r ≤ 2*(j+1)
  · have h := rows j hj ⟨r, by omega⟩
    rw [accum_eq] at h
    rw [qPoly_coeff]
    exact h
  · rw [qPoly_coeff, if_neg hr, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hkr : ¬ r-(j-k+2) ≤ 2*k := by omega
    simp [summandQ, entry, hkr]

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
