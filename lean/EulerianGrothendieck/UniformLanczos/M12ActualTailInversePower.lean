import UniformLanczos.M12FactorialPolynomialTail
import UniformLanczos.M12MetricFiniteWindow

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open M12BilateralJacobi
open UniformLanczos.M12ActualExponentialTail UniformLanczos.M12MetricFiniteWindow UniformLanczos.M12FactorialPolynomialTail UniformLanczos.M12FollowupM3
namespace UniformLanczos.M12ActualTailInversePower

/-- Uniform inverse-power decay for the tail of the actual
operator exponential, including all literal bond sequences. -/
theorem actual_tail_inverse_power (D : ℝ) (hD : 0≤D) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Bonds) (c : ℂ), ‖c‖≤D → ∀ (j k : ℤ) (n : ℕ),
      (∑' l : ℕ, ‖((n+N+l).factorial:ℂ)⁻¹*
        entry ((c • J u)^(n+N+l)) j k‖) ≤ C/((n:ℝ)+1)^N := by
  let A := ∑' l : ℕ, D^l/(l.factorial:ℝ)
  have hA : 0≤A := tsum_nonneg (fun _ => by positivity)
  refine ⟨1+D^N*A^2,by positivity,?_⟩
  intro u c hc j k n
  have h (l : ℕ) : ‖((n+N+l).factorial:ℂ)⁻¹*entry ((c • J u)^(n+N+l)) j k‖ ≤
      (D^(n+N)/((n+N).factorial:ℝ))*(D^l/(l.factorial:ℝ)) := by
    calc
      _ ≤ ‖c‖^(n+N+l)/((n+N+l).factorial:ℝ) := actual_exp_term_bound u c j k _
      _ ≤ D^(n+N+l)/((n+N+l).factorial:ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc _) (by positivity)
      _ ≤ _ := shifted_factorial_majorant D hD (n+N) l
  have hmaj := (Real.summable_pow_div_factorial D).mul_left (D^(n+N)/((n+N).factorial:ℝ))
  have hs := Summable.of_nonneg_of_le (fun l => norm_nonneg _) h hmaj
  calc
    _ ≤ ∑' l : ℕ, (D^(n+N)/((n+N).factorial:ℝ))*(D^l/(l.factorial:ℝ)) :=
      hs.tsum_le_tsum h hmaj
    _ = (D^(n+N)/((n+N).factorial:ℝ))*A := tsum_mul_left
    _ ≤ (D^N*A/((n:ℝ)+1)^N)*A :=
      mul_le_mul_of_nonneg_right (factorial_inverse_power D hD n N) hA
    _ = D^N*A^2/((n:ℝ)+1)^N := by ring
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (by positivity); linarith

theorem actual_tail_uniform_rate (D : ℝ) (hD : 0≤D) (N : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Bonds) (c : ℂ), ‖c‖≤D → ∀ (j k : ℤ) (n M : ℕ),
      0<M → δ*(M:ℝ)≤(n:ℝ)+1 →
      (∑' l : ℕ, ‖((n+N+l).factorial:ℂ)⁻¹*
        entry ((c • J u)^(n+N+l)) j k‖) ≤ C/(M:ℝ)^N := by
  obtain ⟨C,hC,h⟩ := actual_tail_inverse_power D hD N
  refine ⟨C/δ^N,by positivity,?_⟩
  intro u c hc j k n M hM hcut
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ C/((n:ℝ)+1)^N := h u c hc j k n
    _ ≤ C/(δ*(M:ℝ))^N :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hcut _)
    _ = _ := by rw [mul_pow]; ring

end UniformLanczos.M12ActualTailInversePower
#print axioms UniformLanczos.M12ActualTailInversePower.actual_tail_inverse_power
#print axioms UniformLanczos.M12ActualTailInversePower.actual_tail_uniform_rate
