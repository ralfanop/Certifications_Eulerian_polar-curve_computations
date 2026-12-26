import M15_V590P_ProjectiveGreen

/-! Exact deck-transformation criterion for the continued resolvent.
It is not assumed that this criterion vanishes or fails for any
nontrivial deck shift. -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def deck (j : ℤ) (ζ : ℂ) := ζ+(j:ℂ)*(2*Real.pi*I)

theorem deck_exp (j : ℤ) (ζ : ℂ) : Complex.exp (deck j ζ)=Complex.exp ζ :=
  Complex.exp_eq_exp_iff_exists_int.mpr ⟨j,rfl⟩

theorem deck_zero (ζ : ℂ) : deck 0 ζ=ζ := by simp [deck]

theorem deck_add (i j : ℤ) (ζ : ℂ) : deck i (deck j ζ)=deck (j+i) ζ := by
  unfold deck
  push_cast
  ring

theorem deck_analytic (j : ℤ) : AnalyticOnNhd ℂ (deck j) univ :=
  analyticOnNhd_id.add analyticOnNhd_const

theorem deck_fiber_iff (ζ η : ℂ) :
    Complex.exp ζ=Complex.exp η ↔ ∃ j : ℤ, ζ=deck j η :=
  Complex.exp_eq_exp_iff_exists_int

def deckCross (j : ℤ) (ζ : ℂ) :=
  g.centerA c ζ*g.centerB c (deck j ζ)-g.centerA c (deck j ζ)*g.centerB c ζ

theorem deckCross_analytic (j : ℤ) : AnalyticOnNhd ℂ (g.deckCross c j) univ := by
  have ha := g.centerA_analytic c
  have hb := g.centerB_analytic c
  have hda := ha.comp (deck_analytic j) (mapsTo_univ _ _)
  have hdb := hb.comp (deck_analytic j) (mapsTo_univ _ _)
  exact (ha.mul hdb).sub (hda.mul hb)

theorem deck_regular_equiv (j : ℤ) {ζ : ℂ} (hz : g.W c ζ≠0) (hη : g.W c (deck j ζ)≠0) :
    (∀ x y : ℝ, g.green c x y ζ=g.green c x y (deck j ζ)) ↔ g.deckCross c j ζ=0 := by
  rw [g.projective_green_iff c (deck_exp j ζ).symm hz hη,deckCross,sub_eq_zero]

theorem deck_center_equiv (j : ℤ) {ζ : ℂ} (hz : g.W c ζ≠0) (hη : g.W c (deck j ζ)≠0) :
    g.green c 0 0 ζ=g.green c 0 0 (deck j ζ) ↔ g.deckCross c j ζ=0 := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hz
  obtain ⟨hA,hB⟩ := g.center_ne_of_W c hη
  rw [g.green_center c hz,g.green_center c hη,deckCross,sub_eq_zero]
  constructor
  · intro h
    have he : g.admittance c ζ=g.admittance c (deck j ζ) := by linear_combination -2*h
    exact (projective_admittance_iff hb hB).mp he
  · intro h
    unfold admittance; rw [(projective_admittance_iff hb hB).mpr h]

theorem deckCross_identity (j : ℤ) {ζ : ℂ} (h : ∀ᶠ w in 𝓝 ζ, g.deckCross c j w=0) :
    ∀ w, g.deckCross c j w=0 := by
  have he := (g.deckCross_analytic c j).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => (0:ℂ)) analyticOnNhd_const isPreconnected_univ (mem_univ ζ) h
  exact fun w => he (mem_univ w)

theorem deck_W_nonzero_germ (j : ℤ) (ζ : ℂ) :
    ¬ ∀ᶠ w in 𝓝 ζ, g.W c (deck j w)=0 := by
  intro h
  have hcont : ContinuousAt (deck (-j)) (deck j ζ) := (deck_analytic (-j) _ (mem_univ _)).continuousAt
  have h0 : deck (-j) (deck j ζ)=ζ := by rw [deck_add,add_neg_cancel,deck_zero]
  have hfilter := hcont.tendsto
  rw [h0] at hfilter
  apply g.W_no_zero_germ c (deck j ζ)
  filter_upwards [hfilter.eventually h] with w hw
  rwa [deck_add,neg_add_cancel,deck_zero] at hw

theorem regular_deck_overlap (j : ℤ) :
    ∃ ζ : ℂ, g.W c ζ≠0 ∧ g.W c (deck j ζ)≠0 := by
  have hn := g.W_no_zero_germ c 0
  rw [Filter.not_eventually] at hn
  obtain ⟨ζ,hζ⟩ := hn.exists
  have hcont := (g.W_entire c ζ (mem_univ ζ)).continuousAt.eventually_ne hζ
  have hd := g.deck_W_nonzero_germ c j ζ
  rw [Filter.not_eventually] at hd
  obtain ⟨w,hw,hw'⟩ := (hd.and_eventually hcont).exists
  exact ⟨w,hw',hw⟩

theorem deck_global_iff (j : ℤ) :
    (∀ ζ : ℂ, g.W c ζ≠0 → g.W c (deck j ζ)≠0 →
      g.green c 0 0 ζ=g.green c 0 0 (deck j ζ)) ↔
    ∀ ζ : ℂ, g.deckCross c j ζ=0 := by
  constructor
  · intro h
    obtain ⟨ζ,hz,hη⟩ := g.regular_deck_overlap c j
    have h1 := (g.W_entire c ζ (mem_univ ζ)).continuousAt.eventually_ne hz
    have h2 := ((g.W_entire c (deck j ζ) (mem_univ _)).continuousAt.comp
      (deck_analytic j ζ (mem_univ ζ)).continuousAt).eventually_ne hη
    apply g.deckCross_identity c j (ζ:=ζ)
    filter_upwards [h1,h2] with w hw hw'
    exact (g.deck_center_equiv c j hw hw').mp (h w hw hw')
  · intro h ζ hz hη
    exact (g.deck_center_equiv c j hz hη).mpr (h ζ)

theorem deck_global_full (j : ℤ) :
    (∀ ζ : ℂ, g.W c ζ≠0 → g.W c (deck j ζ)≠0 →
      ∀ x y : ℝ, g.green c x y ζ=g.green c x y (deck j ζ)) ↔
    ∀ ζ : ℂ, g.deckCross c j ζ=0 := by
  constructor
  · intro h
    exact (g.deck_global_iff c j).mp (fun ζ hz hη => h ζ hz hη 0 0)
  · intro h ζ hz hη
    exact (g.deck_regular_equiv c j hz hη).mpr (h ζ)

end M15.Normalized.ComplexGeometry.LogGeometry
