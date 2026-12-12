import UniformLanczos.M12ActualExponentialTail
import UniformLanczos.M12ActualPowerLocality

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.M12ActualExponentialTail UniformLanczos.M12ActualPowerLocality
namespace UniformLanczos.M12MetricFiniteWindow

def expTerm (u : Bonds) (c : ℂ) (j : ℤ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹*entry ((c • J u)^n) j j

/-- The literal exponential entry differs from its finite truncation
by precisely the shifted convergent tail. -/
theorem exp_entry_finite_remainder (u : Bonds) (c : ℂ) (j : ℤ) (L : ℕ) :
    entry (NormedSpace.exp ℂ (c • J u)) j j -
      ∑ n ∈ range L, expTerm u c j n =
      ∑' n : ℕ, expTerm u c j (L+n) := by
  have hs : HasSum (expTerm u c j) (entry (NormedSpace.exp ℂ (c • J u)) j j) :=
    actual_exp_entry_hasSum u c j j
  have h := hs.summable.sum_add_tsum_nat_add L
  rw [hs.tsum_eq] at h
  have he : (∑' n : ℕ, expTerm u c j (n+L)) =
      ∑' n : ℕ, expTerm u c j (L+n) := by
    apply tsum_congr
    intro n
    rw [Nat.add_comm]
  rw [← he]
  rw [← h]
  abel

/-- Equality on the finite bond window transfers every term of the
actual finite exponential sum, including its complex scale. -/
theorem exp_finite_window_equal (u v : Bonds) (c : ℂ) (j : ℤ) (L : ℕ)
    (h : ∀ m : ℤ, j - (L : ℤ) ≤ m → m ≤ j + (L : ℤ) + 1 → u.1 m = v.1 m) :
    (∑ n ∈ range L, expTerm u c j n) =
      ∑ n ∈ range L, expTerm v c j n := by
  apply Finset.sum_congr rfl
  intro n hn
  have he := diagonal_power_locality u v n L j (Nat.le_of_lt (mem_range.mp hn)) h
  unfold expTerm
  rw [smul_pow,smul_pow]
  change (n.factorial:ℂ)⁻¹*(c^n*entry ((J u)^n) j j) =
    (n.factorial:ℂ)⁻¹*(c^n*entry ((J v)^n) j j)
  rw [he]

/-- Quantitative locality of the full actual exponential: the error
of a window replacement is controlled by two genuine factorial tails. -/
theorem exponential_window_error (u v : Bonds) (c : ℂ) (j : ℤ) (L : ℕ)
    (h : ∀ m : ℤ, j - (L : ℤ) ≤ m → m ≤ j + (L : ℤ) + 1 → u.1 m = v.1 m) :
    ‖entry (NormedSpace.exp ℂ (c • J u)) j j -
      entry (NormedSpace.exp ℂ (c • J v)) j j‖ ≤
      2*((‖c‖^L/(L.factorial:ℝ))*(∑' n : ℕ, ‖c‖^n/(n.factorial:ℝ))) := by
  let A := (‖c‖^L/(L.factorial:ℝ))*(∑' n : ℕ, ‖c‖^n/(n.factorial:ℝ))
  have hnorm (w : Bonds) : Summable (fun n : ℕ => ‖expTerm w c j (L+n)‖) := by
    have hmajor (n : ℕ) := (actual_exp_term_bound w c j j (L+n)).trans
      (UniformLanczos.M12FollowupM3.shifted_factorial_majorant ‖c‖ (norm_nonneg _) L n)
    have hs := (Real.summable_pow_div_factorial ‖c‖).mul_left (‖c‖^L/(L.factorial:ℝ))
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hmajor hs
  have hbound (w : Bonds) : ‖∑' n : ℕ, expTerm w c j (L+n)‖≤A :=
    (norm_tsum_le_tsum_norm (hnorm w)).trans (actual_exp_entry_tail w c j j L)
  have hu := exp_entry_finite_remainder u c j L
  have hv := exp_entry_finite_remainder v c j L
  have hh := exp_finite_window_equal u v c j L h
  have he : entry (NormedSpace.exp ℂ (c • J u)) j j -
      entry (NormedSpace.exp ℂ (c • J v)) j j =
      (∑' n : ℕ, expTerm u c j (L+n)) -
        (∑' n : ℕ, expTerm v c j (L+n)) := by
    rw [← hu,← hv,hh]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hbound u,hbound v])

end UniformLanczos.M12MetricFiniteWindow
#print axioms UniformLanczos.M12MetricFiniteWindow.exp_entry_finite_remainder
#print axioms UniformLanczos.M12MetricFiniteWindow.exp_finite_window_equal
#print axioms UniformLanczos.M12MetricFiniteWindow.exponential_window_error
