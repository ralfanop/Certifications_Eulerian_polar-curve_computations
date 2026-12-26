import M15_V590T_DeckLimit

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem actual_period_iff (hc : c ≠ 1/2) (j : ℤ) :
    g.deckPeriod c j ↔ j=0 := by
  change j ∈ g.deckPeriodSubgroup c ↔ j=0
  rw [g.actual_deck_period_subgroup c hc,AddSubgroup.mem_bot]

theorem concrete_deck_cross_nonzero_eventually (hc : c ≠ 1/2) {j : ℤ} (hj : j ≠ 0) :
    ∀ᶠ x : ℝ in atTop, g.deckCross c j (g.movingZ x) ≠ 0 := by
  have h := g.concrete_deck_cross_limit c j
  have hn : -(4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I) ≠ 0 := by
    simpa [neg_mul] using neg_ne_zero.mpr (concrete_cubic_born_jump_ne g.hk g.hn hc hj)
  filter_upwards [h.eventually_ne hn] with x hx
  intro he
  apply hx
  rw [g.crossAt_real c j,show thresholdChart (1/g.generator.distance x)=g.movingZ x from rfl,he,mul_zero]

theorem distinct_center_sheets (hc : c ≠ 1/2) {j : ℤ} (hj : j ≠ 0) :
    ∃ ζ : ℂ, g.W c ζ ≠ 0 ∧ g.W c (deck j ζ) ≠ 0 ∧
      g.green c 0 0 ζ ≠ g.green c 0 0 (deck j ζ) := by
  by_contra! h
  exact g.actual_deck_nonperiod c hc hj ((g.deck_global_iff c j).mp h)

theorem distinct_scalar_Jost_sheets (hc : c ≠ 1/2) {j : ℤ} (hj : j ≠ 0) :
    ∃ ζ : ℂ, g.W c ζ ≠ 0 ∧ g.W c (deck j ζ) ≠ 0 ∧
      g.impedance c ζ ≠ g.impedance c (deck j ζ) ∧
      g.admittance c ζ ≠ g.admittance c (deck j ζ) := by
  obtain ⟨ζ,hz,hη,h⟩ := g.distinct_center_sheets c hc hj
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hz
  obtain ⟨hA,hB⟩ := g.center_ne_of_W c hη
  have H : g.deckCross c j ζ ≠ 0 := fun he => h ((g.deck_center_equiv c j hz hη).mpr he)
  refine ⟨ζ,hz,hη,?_,?_⟩
  · intro he
    apply H
    exact sub_eq_zero.mpr ((projective_ratio_iff ha hA).mp he)
  · intro he
    apply H
    exact sub_eq_zero.mpr ((projective_admittance_iff hb hB).mp he)

theorem no_finite_sheet_period (hc : c ≠ 1/2) (N : ℕ) (hN : 0 < N) :
    ¬ (∀ ζ : ℂ, g.W c ζ ≠ 0 → g.W c (deck (N:ℤ) ζ) ≠ 0 →
        g.green c 0 0 ζ = g.green c 0 0 (deck (N:ℤ) ζ)) := by
  intro h
  exact g.actual_deck_nonperiod c hc (by exact_mod_cast hN.ne') ((g.deck_global_iff c N).mp h)

theorem distinct_arbitrary_sheets (hc : c ≠ 1/2) {i j : ℤ} (hij : i ≠ j) :
    ∃ ζ : ℂ, g.W c (deck i ζ) ≠ 0 ∧ g.W c (deck j ζ) ≠ 0 ∧
      g.green c 0 0 (deck i ζ) ≠ g.green c 0 0 (deck j ζ) := by
  have hd : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  obtain ⟨ζ,hζ,hη,hne⟩ := g.distinct_center_sheets c hc hd
  refine ⟨deck (-i) ζ,?_,?_,?_⟩
  · rwa [deck_add,neg_add_cancel,deck_zero]
  · rwa [deck_add,show -i+j=j-i by ring]
  · rwa [deck_add,neg_add_cancel,deck_zero,deck_add,show -i+j=j-i by ring]

end M15.Normalized.ComplexGeometry.LogGeometry
