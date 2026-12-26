import M15_V590S_BornJump

/-! The deck cross determinant is conserved by the concrete global
Eulerian Schrödinger system. The period obstruction can therefore be
checked at the moving far matching point, rather than requiring an
all-orders expansion at the center first. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.CentralODE M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def crossAt (j : ℤ) (ζ z : ℂ) : ℂ :=
  (g.state c ζ z).1*(g.state c (deck j ζ) z).2 -
    (g.state c (deck j ζ) z).1*(g.state c ζ z).2

theorem state_spatial_deriv (ζ : ℂ) {z : ℂ} (hz : z ∈ globalStrip B) :
    HasDerivAt (g.state c ζ) (centralA k n c (Complex.exp ζ) z (g.state c ζ z)) z :=
  (g.chart c ζ).data.rightState_deriv (Metric.mem_ball_self (g.chart c ζ).rpos) hz

theorem crossAt_deriv (j : ℤ) (ζ : ℂ) {z : ℂ} (hz : z ∈ globalStrip B) :
    HasDerivAt (g.crossAt c j ζ) 0 z := by
  have h₁ := g.state_spatial_deriv c ζ hz
  have h₂ := g.state_spatial_deriv c (deck j ζ) hz
  rw [deck_exp] at h₂
  convert ((deriv_fst h₁).mul (deriv_snd h₂)).sub ((deriv_fst h₂).mul (deriv_snd h₁)) using 1
  simp only [centralA_apply]
  ring

theorem crossAt_zero (j : ℤ) (ζ : ℂ) : g.crossAt c j ζ 0 = g.deckCross c j ζ := by
  simp [crossAt,deckCross,centerA,centerB,rightProper,rightMom,g.generator.U_zero]

theorem crossAt_const (j : ℤ) (ζ : ℂ) {z : ℂ} (hz : z ∈ globalStrip B) :
    g.crossAt c j ζ z = g.deckCross c j ζ := by
  rw [← g.crossAt_zero c j ζ]
  exact (globalStrip_open B).eqOn_of_deriv_eq (globalStrip_preconnected B)
    (f:=g.crossAt c j ζ) (g:=fun _ => g.crossAt c j ζ 0)
    (fun w hw => (g.crossAt_deriv c j ζ hw).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun w hw => by rw [(g.crossAt_deriv c j ζ hw).deriv,deriv_const])
    (by simpa using globalStrip_real g.Bpos 0) rfl hz

theorem crossAt_real (j : ℤ) (ζ : ℂ) (x : ℝ) :
    g.crossAt c j ζ x = g.deckCross c j ζ :=
  g.crossAt_const c j ζ (globalStrip_real g.Bpos x)

theorem nonperiod_of_far_cross_limit (j : ℤ) (L : ℂ) (hL : L ≠ 0)
    (X : ℝ → ℝ) (ζ : ℝ → ℂ) (scale : ℝ → ℂ)
    (hlim : Tendsto (fun x => scale x*g.crossAt c j (ζ x) (X x)) atTop (𝓝 L)) :
    ¬ g.deckPeriod c j := by
  intro h
  have hz : (fun x => scale x*g.crossAt c j (ζ x) (X x)) = fun _ => 0 := by
    funext x
    rw [g.crossAt_real c j (ζ x) (X x),h, mul_zero]
  rw [hz] at hlim
  exact hL (tendsto_nhds_unique hlim tendsto_const_nhds)

theorem period_subgroup_of_far_cross (h : ∀ j : ℤ, j ≠ 0 →
    Tendsto (fun x : ℝ => ((g.generator.distance x:ℂ)^3)*
      g.crossAt c j (thresholdChart (1/g.generator.distance x)) x)
       atTop (𝓝 (-(4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I)))) (hc : c ≠ 1/2) :
    g.deckPeriodSubgroup c = ⊥ := by
  ext j
  change g.deckPeriod c j ↔ j ∈ (⊥ : AddSubgroup ℤ)
  rw [AddSubgroup.mem_bot]
  constructor
  · intro hp
    by_contra hj
    exact g.nonperiod_of_far_cross_limit c j _ (by simpa [neg_mul] using neg_ne_zero.mpr (concrete_cubic_born_jump_ne g.hk g.hn hc hj))
      id (fun x => thresholdChart (1/g.generator.distance x))
        (fun x => (g.generator.distance x:ℂ)^3) (h j hj) hp
  · rintro rfl
    exact g.deckPeriod_zero c

end M15.Normalized.ComplexGeometry.LogGeometry
