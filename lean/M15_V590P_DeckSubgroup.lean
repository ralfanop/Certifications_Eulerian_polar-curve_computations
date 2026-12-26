import M15_V590P_DeckCriterion

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def deckPeriod (j : ℤ) : Prop := ∀ ζ, g.deckCross c j ζ=0

theorem deckPeriod_zero : g.deckPeriod c 0 := by
  intro ζ
  simp [deckCross,deck_zero]

theorem deckPeriod_neg {j : ℤ} (h : g.deckPeriod c j) : g.deckPeriod c (-j) := by
  intro ζ
  have h' := h (deck (-j) ζ)
  rw [deckCross,deck_add,neg_add_cancel,deck_zero] at h'
  unfold deckCross
  linear_combination -h'

theorem deck_regular_triple (i j : ℤ) :
    ∃ ζ, g.W c ζ ≠ 0 ∧ g.W c (deck i ζ) ≠ 0 ∧ g.W c (deck (i+j) ζ) ≠ 0 := by
  obtain ⟨ζ,h0,h1⟩ := g.regular_deck_overlap c i
  have h' := g.deck_W_nonzero_germ c (i+j) ζ
  rw [Filter.not_eventually] at h'
  have h0' := (g.W_entire c ζ (mem_univ ζ)).continuousAt.eventually_ne h0
  have h1' := ((g.W_entire c (deck i ζ) (mem_univ _)).continuousAt.comp
      (deck_analytic i ζ (mem_univ ζ)).continuousAt).eventually_ne h1
  obtain ⟨η,h2,h01⟩ := (h'.and_eventually (h0'.and h1')).exists
  exact ⟨η,h01.1,h01.2,h2⟩

theorem deckPeriod_add {i j : ℤ} (hi : g.deckPeriod c i) (hj : g.deckPeriod c j) :
    g.deckPeriod c (i+j) := by
  obtain ⟨ζ,h0,h1,h2⟩ := g.deck_regular_triple c i j
  have h0' := (g.W_entire c ζ (mem_univ ζ)).continuousAt.eventually_ne h0
  have h1' := ((g.W_entire c (deck i ζ) (mem_univ _)).continuousAt.comp
      (deck_analytic i ζ (mem_univ ζ)).continuousAt).eventually_ne h1
  have h2' := ((g.W_entire c (deck (i+j) ζ) (mem_univ _)).continuousAt.comp
      (deck_analytic (i+j) ζ (mem_univ ζ)).continuousAt).eventually_ne h2
  apply g.deckCross_identity c (i+j) (ζ:=ζ)
  filter_upwards [h0',h1',h2'] with w hw hwi hwij
  have he := (g.deck_center_equiv c i hw hwi).mpr (hi w)
  have h' : g.W c (deck j (deck i w)) ≠ 0 := by rwa [deck_add]
  have hf := (g.deck_center_equiv c j hwi h').mpr (hj (deck i w))
  rw [deck_add] at hf
  exact (g.deck_center_equiv c (i+j) hw hwij).mp (he.trans hf)

def deckPeriodSubgroup : AddSubgroup ℤ where
  carrier := {j | g.deckPeriod c j}
  zero_mem' := g.deckPeriod_zero c
  add_mem' := g.deckPeriod_add c
  neg_mem' := g.deckPeriod_neg c

theorem deckPeriodSubgroup_exact (j : ℤ) :
    j ∈ g.deckPeriodSubgroup c ↔
      ∀ ζ : ℂ, g.W c ζ≠0 → g.W c (deck j ζ)≠0 →
        ∀ x y : ℝ, g.green c x y ζ=g.green c x y (deck j ζ) :=
  (g.deck_global_full c j).symm

theorem deckPeriodSubgroup_center (j : ℤ) :
    j ∈ g.deckPeriodSubgroup c ↔
      ∀ ζ : ℂ, g.W c ζ≠0 → g.W c (deck j ζ)≠0 →
        g.green c 0 0 ζ=g.green c 0 0 (deck j ζ) :=
  (g.deck_global_iff c j).symm

end M15.Normalized.ComplexGeometry.LogGeometry
