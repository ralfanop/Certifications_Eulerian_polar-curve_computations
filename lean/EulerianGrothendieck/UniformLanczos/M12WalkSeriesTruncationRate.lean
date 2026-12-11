import UniformLanczos.M12CompactWalkProportionalTail

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12CompactWalkProportionalTail
namespace UniformLanczos.M12WalkSeriesTruncationRate

/-- The actual signed walk series minus its finite truncation
is the genuine shifted summable tail. -/
theorem walk_series_remainder (b : Profiles) (a t : ℝ) (q L : ℕ) :
    (∑' l, walkTerm b a t q l) - ∑ l∈range L, walkTerm b a t q l =
      ∑' l : ℕ, walkTerm b a t q (L+l) := by
  have h := (metric_walk_all_orders_summable b a t q).sum_add_tsum_nat_add L
  have he : (∑' l : ℕ, walkTerm b a t q (l+L)) =
      ∑' l : ℕ, walkTerm b a t q (L+l) := by
    apply tsum_congr
    intro l
    rw [Nat.add_comm]
  rw [← he,← h]
  abel

theorem walk_series_remainder_abs (b : Profiles) (a t : ℝ) (q L : ℕ) :
    |(∑' l, walkTerm b a t q l) - ∑ l∈range L, walkTerm b a t q l| ≤
      ∑' l : ℕ, |walkTerm b a t q (L+l)| := by
  rw [walk_series_remainder]
  have hs : Summable (fun l : ℕ => ‖walkTerm b a t q (L+l)‖) := by
    have h := (summable_nat_add_iff L).2 (metric_walk_all_orders_abs_summable b a t q)
    simpa only [Real.norm_eq_abs,Nat.add_comm] using h
  simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hs)

theorem walk_series_uniform_rate (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ n M : ℕ,
      0<M → δ*(M:ℝ)≤(n:ℝ)+1 →
      |(∑' l, walkTerm b a t q l) - ∑ l∈range (n+P), walkTerm b a t q l| ≤ C/(M:ℝ)^P := by
  obtain ⟨C,hC,h⟩ := compact_walk_proportional_tail b S hS hpos q P hb T hT δ hδ
  exact ⟨C,hC,fun a ha t ht n M hM hcut =>
    (walk_series_remainder_abs b a t q (n+P)).trans (h a ha t ht n M hM hcut)⟩

end UniformLanczos.M12WalkSeriesTruncationRate
#print axioms UniformLanczos.M12WalkSeriesTruncationRate.walk_series_remainder
#print axioms UniformLanczos.M12WalkSeriesTruncationRate.walk_series_remainder_abs
#print axioms UniformLanczos.M12WalkSeriesTruncationRate.walk_series_uniform_rate
