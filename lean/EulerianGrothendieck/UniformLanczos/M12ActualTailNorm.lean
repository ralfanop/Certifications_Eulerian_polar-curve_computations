import UniformLanczos.M12ActualTailInversePower

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.M12ActualExponentialTail UniformLanczos.M12MetricFiniteWindow UniformLanczos.M12ActualTailInversePower
namespace UniformLanczos.M12ActualTailNorm

/-- Convert the absolute scalar tail to a norm estimate for
the complex entry of the actual bilateral exponential. -/
theorem actual_shifted_norm_summable (u : Bonds) (c : ℂ) (j : ℤ) (L : ℕ) :
    Summable (fun n : ℕ => ‖expTerm u c j (L+n)‖) := by
  have h (n : ℕ) := (actual_exp_term_bound u c j j (L+n)).trans
    (UniformLanczos.M12FollowupM3.shifted_factorial_majorant ‖c‖ (norm_nonneg _) L n)
  have hm := (Real.summable_pow_div_factorial ‖c‖).mul_left (‖c‖^L/(L.factorial:ℝ))
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hm

theorem actual_complex_tail_uniform_rate (D : ℝ) (hD : 0≤D) (P : ℕ)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Bonds) (c : ℂ), ‖c‖≤D → ∀ (j : ℤ) (n M : ℕ),
      0<M → δ*(M:ℝ)≤(n:ℝ)+1 →
      ‖∑' l : ℕ, expTerm u c j (n+P+l)‖ ≤ C/(M:ℝ)^P := by
  obtain ⟨C,hC,h⟩ := actual_tail_uniform_rate D hD P δ hδ
  refine ⟨C,hC,?_⟩
  intro u c hc j n M hM hcut
  exact (norm_tsum_le_tsum_norm (actual_shifted_norm_summable u c j (n+P))).trans
    (h u c hc j j n M hM hcut)

end UniformLanczos.M12ActualTailNorm
#print axioms UniformLanczos.M12ActualTailNorm.actual_shifted_norm_summable
#print axioms UniformLanczos.M12ActualTailNorm.actual_complex_tail_uniform_rate
