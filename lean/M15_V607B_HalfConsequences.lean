import M15_V607B_HalfDeck

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Complex M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem half_deck_nonperiod (hn : 1 < n) {j : ℤ} (hj : j ≠ 0) :
    ¬ g.deckPeriod (1/2) j := fun hp => hj ((g.half_period_iff hn j).mp hp)

theorem half_distinct_center_sheets (hn : 1 < n) {j : ℤ} (hj : j ≠ 0) :
    ∃ ζ : ℂ, g.W (1/2) ζ ≠ 0 ∧ g.W (1/2) (deck j ζ) ≠ 0 ∧
      g.green (1/2) 0 0 ζ ≠ g.green (1/2) 0 0 (deck j ζ) := by
  by_contra! h
  exact g.half_deck_nonperiod hn hj ((g.deck_global_iff (1/2) j).mp h)

theorem half_distinct_scalar_Jost_sheets (hn : 1 < n) {j : ℤ} (hj : j ≠ 0) :
    ∃ ζ : ℂ, g.W (1/2) ζ ≠ 0 ∧ g.W (1/2) (deck j ζ) ≠ 0 ∧
      g.impedance (1/2) ζ ≠ g.impedance (1/2) (deck j ζ) ∧
      g.admittance (1/2) ζ ≠ g.admittance (1/2) (deck j ζ) := by
  obtain ⟨ζ,hz,hη,h⟩ := g.half_distinct_center_sheets hn hj
  obtain ⟨ha,hb⟩ := g.center_ne_of_W (1/2) hz
  obtain ⟨hA,hB⟩ := g.center_ne_of_W (1/2) hη
  have H : g.deckCross (1/2) j ζ ≠ 0 := fun he => h ((g.deck_center_equiv (1/2) j hz hη).mpr he)
  refine ⟨ζ,hz,hη,?_,?_⟩
  · intro he
    apply H
    exact sub_eq_zero.mpr ((projective_ratio_iff ha hA).mp he)
  · intro he
    apply H
    exact sub_eq_zero.mpr ((projective_admittance_iff hb hB).mp he)

theorem half_distinct_arbitrary_sheets (hn : 1 < n) {i j : ℤ} (hij : i ≠ j) :
    ∃ ζ : ℂ, g.W (1/2) (deck i ζ) ≠ 0 ∧ g.W (1/2) (deck j ζ) ≠ 0 ∧
      g.green (1/2) 0 0 (deck i ζ) ≠ g.green (1/2) 0 0 (deck j ζ) := by
  have hd : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  obtain ⟨ζ,hζ,hη,hne⟩ := g.half_distinct_center_sheets hn hd
  refine ⟨deck (-i) ζ,?_,?_,?_⟩
  · rwa [deck_add,neg_add_cancel,deck_zero]
  · rwa [deck_add,show -i+j=j-i by ring]
  · rwa [deck_add,neg_add_cancel,deck_zero,deck_add,show -i+j=j-i by ring]

theorem half_no_finite_sheet_period (hn : 1 < n) (N : ℕ) (hN : 0 < N) :
    ¬ (∀ ζ : ℂ, g.W (1/2) ζ ≠ 0 → g.W (1/2) (deck (N:ℤ) ζ) ≠ 0 →
        g.green (1/2) 0 0 ζ = g.green (1/2) 0 0 (deck (N:ℤ) ζ)) := by
  intro h
  exact g.half_deck_nonperiod hn (by exact_mod_cast hN.ne') ((g.deck_global_iff (1/2) N).mp h)

theorem higher_order_period_subgroup (hn : 1 < n) (c : ℂ) :
    g.deckPeriodSubgroup c = ⊥ := by
  by_cases hc : c = 1/2
  · subst c
    exact g.half_deck_period_subgroup hn
  · exact g.actual_deck_period_subgroup c hc

/-- Complete deck period classification for the normalized positive-order
Eulerian hierarchy, including the exactly free first-order case. -/
theorem normalized_period_subgroup_classification {n : ℕ} {B : ℝ}
    (g : LogGeometry (scale n) n B) (c : ℂ) :
    g.deckPeriodSubgroup c = if n=1 ∧ c=1/2 then ⊤ else ⊥ := by
  classical
  have hn := g.hn
  by_cases h : n=1 ∧ c=1/2
  · rw [if_pos h]
    obtain ⟨hn1,hc⟩ := h
    subst n
    subst c
    exact g.normalized_first_order_periods
  · rw [if_neg h]
    by_cases hc : c=1/2
    · subst c
      have hn1 : 1 < n := by
        by_contra! he
        have hn' : n=1 := by omega
        exact h ⟨hn',rfl⟩
      exact g.half_deck_period_subgroup hn1
    · exact g.actual_deck_period_subgroup c hc

end M15.Normalized.ComplexGeometry.LogGeometry
