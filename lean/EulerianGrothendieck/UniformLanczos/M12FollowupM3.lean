import UniformLanczos.KreinMetric521Contract

noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
namespace UniformLanczos.M12FollowupM3

/-- Explicit shifted factorial estimate for the distant-walk tail.
The binomial divisibility result is imported, not reproved. -/
theorem shifted_factorial_majorant (D : ℝ) (hD : 0≤D) (L k : ℕ) :
    D^(L+k)/((L+k).factorial:ℝ) ≤
      (D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) := by
  have hn : L.factorial*k.factorial ≤ (L+k).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add L k)
  have hnr : (L.factorial:ℝ)*(k.factorial:ℝ) ≤ ((L+k).factorial:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (L.factorial:ℝ)*(k.factorial:ℝ) := by positivity
  rw [pow_add,div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) hpos hnr

/-- A single shifted majorant on the compact index and time window.
This bound controls the tail beginning at any proportional cutoff L. -/
theorem compact_shifted_walk_majorant (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ D : ℝ, 0≤D ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ L k : ℕ,
      |walkTerm b a t q (L+k)| ≤
        (D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) := by
  obtain ⟨D,hD,h⟩ := metric_compact_walk_majorant b S hS hpos q hb T hT
  refine ⟨D,hD,?_⟩
  intro a ha t ht L k
  exact (h a ha t ht (L+k)).trans (shifted_factorial_majorant D hD L k)

/-- The entire shifted tail is bounded by a single factorial factor
times the convergent exponential majorizing series. -/
theorem compact_walk_tail_bound (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S⊆Ioi 0) (q : ℕ)
    (hb : ∀ k≤q,AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ D : ℝ, 0≤D ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ L : ℕ,
      (∑' k : ℕ, |walkTerm b a t q (L+k)|) ≤
        (D^L/(L.factorial:ℝ))*(∑' k : ℕ, D^k/(k.factorial:ℝ)) := by
  obtain ⟨D,hD,h⟩ := compact_shifted_walk_majorant b S hS hpos q hb T hT
  refine ⟨D,hD,?_⟩
  intro a ha t ht L
  have hmaj := (Real.summable_pow_div_factorial D).mul_left (D^L/(L.factorial:ℝ))
  have hs := Summable.of_nonneg_of_le (fun k => abs_nonneg (walkTerm b a t q (L+k)))
    (h a ha t ht L) hmaj
  calc
    _ ≤ ∑' k : ℕ, (D^L/(L.factorial:ℝ))*(D^k/(k.factorial:ℝ)) :=
      hs.tsum_le_tsum (h a ha t ht L) hmaj
    _ = _ := tsum_mul_left

end UniformLanczos.M12FollowupM3
#print axioms UniformLanczos.M12FollowupM3.shifted_factorial_majorant
#print axioms UniformLanczos.M12FollowupM3.compact_shifted_walk_majorant
#print axioms UniformLanczos.M12FollowupM3.compact_walk_tail_bound
