import UniformLanczos.M12FollowupM3

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.M12FollowupM3
namespace UniformLanczos.M12FactorialPolynomialTail

/-- Shifted factorials dominate every fixed polynomial order. -/
theorem factorial_shift_lower (n N : ℕ) :
    (n.factorial:ℝ)*((n:ℝ)+1)^N ≤ ((n+N).factorial:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show n+(N+1)=n+N+1 by omega,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      calc
        _ ≤ ((n+N).factorial:ℝ)*((n:ℝ)+1) :=
          by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ _ := by
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          push_cast
          linarith [show (0:ℝ) ≤ (N:ℝ) by positivity]

theorem factorial_inverse_power (D : ℝ) (hD : 0≤D) (n N : ℕ) :
    D^(n+N)/((n+N).factorial:ℝ) ≤
      (D^N*(∑' k : ℕ, D^k/(k.factorial:ℝ)))/((n:ℝ)+1)^N := by
  let S := ∑' k : ℕ, D^k/(k.factorial:ℝ)
  have hs : D^n/(n.factorial:ℝ) ≤ S :=
    (Real.summable_pow_div_factorial D).le_tsum n (fun k _ => by positivity)
  have hd : (0:ℝ)<(n.factorial:ℝ)*((n:ℝ)+1)^N := by positivity
  calc
    _ ≤ D^(n+N)/((n.factorial:ℝ)*((n:ℝ)+1)^N) :=
      div_le_div_of_nonneg_left (by positivity) hd (factorial_shift_lower n N)
    _ = D^N*(D^n/(n.factorial:ℝ))/((n:ℝ)+1)^N := by rw [pow_add]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The certified compact factorial tail has arbitrary fixed inverse
polynomial decay, with constants uniform in the index and time windows. -/
theorem compact_walk_inverse_power_tail (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q N : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ n : ℕ,
      (∑' k : ℕ, |walkTerm b a t q (n+N+k)|) ≤ C/((n:ℝ)+1)^N := by
  obtain ⟨D,hD,h⟩ := compact_walk_tail_bound b S hS hpos q hb T hT
  let A := ∑' k : ℕ, D^k/(k.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  refine ⟨1+D^N*A^2,by positivity,?_⟩
  intro a ha t ht n
  calc
    _ ≤ (D^(n+N)/((n+N).factorial:ℝ))*A := h a ha t ht (n+N)
    _ ≤ (D^N*A/((n:ℝ)+1)^N)*A :=
      mul_le_mul_of_nonneg_right (factorial_inverse_power D hD n N) hA
    _ = D^N*A^2/((n:ℝ)+1)^N := by ring
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (by positivity); linarith

end UniformLanczos.M12FactorialPolynomialTail
#print axioms UniformLanczos.M12FactorialPolynomialTail.factorial_shift_lower
#print axioms UniformLanczos.M12FactorialPolynomialTail.factorial_inverse_power
#print axioms UniformLanczos.M12FactorialPolynomialTail.compact_walk_inverse_power_tail
