import UniformLanczos.M12WalkSeriesTruncationRate

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12WalkSeriesTruncationRate
namespace UniformLanczos.M12MetricFiniteOrderTail

/-- A single constant controls the simultaneous finite sum of
all profile-order truncation errors, not just one chosen coefficient. -/
theorem finite_order_walk_tail_rate (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (N P : ℕ)
    (hb : ∀ k<N,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ n M : ℕ,
      0<M → δ*(M:ℝ)≤(n:ℝ)+1 →
      (∑ q∈range N, |(∑' l, walkTerm b a t q l) -
        ∑ l∈range (n+P), walkTerm b a t q l|/(M:ℝ)^q) ≤ C/(M:ℝ)^P := by
  induction N with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro a ha t ht n M hM hcut
    simp only [range_zero,sum_empty]
    positivity
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih (fun k hk => hb k (by omega))
    obtain ⟨D,hD,g⟩ := walk_series_uniform_rate b S hS hpos N P
      (fun k hk => hb k (by omega)) T hT δ hδ
    refine ⟨C+D,by positivity,?_⟩
    intro a ha t ht n M hM hcut
    rw [sum_range_succ,add_div]
    apply add_le_add (h a ha t ht n M hM hcut)
    have hm : (1:ℝ)≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
    have hp : 1≤(M:ℝ)^N := by
      simpa using pow_le_pow_right₀ hm (Nat.zero_le N)
    calc
      _ ≤ |(∑' l, walkTerm b a t N l) - ∑ l∈range (n+P), walkTerm b a t N l| :=
        div_le_self (abs_nonneg _) hp
      _ ≤ _ := g a ha t ht n M hM hcut

end UniformLanczos.M12MetricFiniteOrderTail
#print axioms UniformLanczos.M12MetricFiniteOrderTail.finite_order_walk_tail_rate
