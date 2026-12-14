import UniformLanczos.M12MetricFiniteWindow
import UniformLanczos.M12OddDiagonalPowers
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open M12BilateralJacobi
open UniformLanczos.M12MetricFiniteWindow UniformLanczos.M12OddDiagonalPowers
open UniformLanczos.KreinMetric521Contract
namespace UniformLanczos.M12MetricEvenFiniteSum

/-- At the level of literal operator powers, changing the sign
of the exponential scale changes no diagonal term. -/
theorem diagonal_exp_term_sign (u : Bonds) (c : ℂ) (j : ℤ) (n : ℕ) :
    expTerm u (-c) j n=expTerm u c j n := by
  unfold expTerm
  rw [smul_pow,smul_pow]
  change (n.factorial:ℂ)⁻¹*((-c)^n*entry ((J u)^n) j j) =
      (n.factorial:ℂ)⁻¹*(c^n*entry ((J u)^n) j j)
  by_cases he : n%2=0
  · have h : Even n := ⟨n/2,by omega⟩
    rw [h.neg_pow]
  · obtain ⟨l,hl⟩ : ∃ l : ℕ, n=2*l+1 := ⟨n/2,by omega⟩
    rw [hl,odd_power_diagonal]
    simp

theorem diagonal_exp_term_odd (u : Bonds) (c : ℂ) (j : ℤ) (n : ℕ) :
    expTerm u c j (2*n+1)=0 := by
  unfold expTerm
  rw [smul_pow]
  change (((2*n+1).factorial:ℂ)⁻¹)*(c^(2*n+1)*entry ((J u)^(2*n+1)) j j)=0
  rw [odd_power_diagonal]
  simp

/-- Exact reindexing of finite truncations of the exponential to
even lengths, with the odd terms proved zero before reindexing. -/
theorem diagonal_even_finite_sum (u : Bonds) (c : ℂ) (j : ℤ) (L : ℕ) :
    (∑ n ∈ range (2*L), expTerm u c j n) =
      ∑ l ∈ range L, expTerm u c j (2*l) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2*(L+1)=2*L+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih,diagonal_exp_term_odd,add_zero]

theorem actual_metric_even_truncation (M : ℕ) (hM : 4≤M) (j L : ℕ) (t : ℝ) :
    metric M hM j t -
        ∑ l ∈ range L, expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) =
      ∑' n : ℕ, expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*L+n) := by
  have h := exp_entry_finite_remainder (bonds M hM) (((-(2*t):ℝ):ℂ)) (j:ℤ) (2*L)
  change metric M hM j t - _ = _ at h
  rw [Complex.ofReal_neg] at h
  simp_rw [diagonal_exp_term_sign] at h
  rw [diagonal_even_finite_sum] at h
  exact h

end UniformLanczos.M12MetricEvenFiniteSum
#print axioms UniformLanczos.M12MetricEvenFiniteSum.diagonal_exp_term_sign
#print axioms UniformLanczos.M12MetricEvenFiniteSum.diagonal_exp_term_odd
#print axioms UniformLanczos.M12MetricEvenFiniteSum.diagonal_even_finite_sum
#print axioms UniformLanczos.M12MetricEvenFiniteSum.actual_metric_even_truncation
