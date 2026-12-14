import UniformLanczos.M12FactorialPolynomialTail

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12FactorialPolynomialTail
namespace UniformLanczos.M12CompactWalkProportionalTail

/-- Translate the uniform shifted factorial estimate into the
manuscript's lattice order, using a proportional lower cutoff. -/
theorem compact_walk_proportional_tail (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ n M : ℕ,
      0<M → δ*(M:ℝ)≤(n:ℝ)+1 →
      (∑' k : ℕ, |walkTerm b a t q (n+P+k)|) ≤ C/(M:ℝ)^P := by
  obtain ⟨C,hC,h⟩ := compact_walk_inverse_power_tail b S hS hpos q P hb T hT
  refine ⟨C/δ^P,by positivity,?_⟩
  intro a ha t ht n M hM hcut
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ C/((n:ℝ)+1)^P := h a ha t ht n
    _ ≤ C/(δ*(M:ℝ))^P :=
      div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hcut _)
    _ = _ := by rw [mul_pow]; ring

end UniformLanczos.M12CompactWalkProportionalTail
#print axioms UniformLanczos.M12CompactWalkProportionalTail.compact_walk_proportional_tail
