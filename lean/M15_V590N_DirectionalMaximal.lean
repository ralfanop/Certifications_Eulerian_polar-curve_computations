import M15_V590N_SectorCharts

noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry

def eventuallyProjected (k : ℝ) (n : ℕ) (y : ℝ) : Set ℂ :=
  {q | ∀ᶠ x : ℝ in atTop, 0 ≤ (q*Jplus k n (shifted y x)).im}

theorem rotatedHalf_eventuallyProjected {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {y : ℝ} :
    rotatedHalf k n y ⊆ eventuallyProjected k n y := by
  intro q hq
  obtain ⟨R,_,hR⟩ := shifted_J_projected_positive hk hn y hq
  exact eventually_atTop.mpr ⟨R,hR⟩

theorem negative_projected_eventually {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {y : ℝ} {q : ℂ}
    (hq : (q*phase k n y).im < 0) :
    ∀ᶠ x : ℝ in atTop, (q*Jplus k n (shifted y x)).im < 0 := by
  have ht := (Jplus_shift_ratio hk hn y).const_mul q
  have hp := Complex.continuous_im.continuousAt.tendsto.comp ht
  have hhalf : (q*phase k n y).im < (q*phase k n y).im/2 := by linarith
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hp.eventually_lt tendsto_const_nhds hhalf)
  obtain ⟨T,hT,htail⟩ := strip_regular_right_estimates hk hn |y|
  refine eventually_atTop.mpr ⟨max S T,fun x hx => ?_⟩
  have hxT := (le_max_right S T).trans hx
  have hxS := (le_max_left S T).trans hx
  have houter : (x:ℂ) ∈ outer k n :=
    lt_of_lt_of_le (by norm_num) (htail x (by simpa using hxT) (by simp)).2.1
  have hj := Jplus_real k hk.le n (hT.trans_le hxT) houter
  have hh := hS x hxS
  change (q*(Jplus k n (shifted y x)/Jplus k n x)).im < (q*phase k n y).im/2 at hh
  rw [hj,← mul_div_assoc,Complex.div_ofReal_im] at hh
  have hd := (scaledGenerator k hk.le n).D_pos x
  exact ((div_lt_iff₀ hd).mp hh).trans (mul_neg_of_neg_of_pos (by linarith) hd)

theorem projected_nonnegative_phase {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {y : ℝ} {q : ℂ}
    (hq : q ∈ eventuallyProjected k n y) : 0 ≤ (q*phase k n y).im := by
  by_contra! h
  have hh := (negative_projected_eventually hk hn h).and hq
  obtain ⟨x,hx⟩ := hh.exists
  exact (not_lt_of_ge hx.2) hx.1

/-- The largest open region admitting eventual nonnegative projected
Jacobian for this fixed contour is precisely its rotated half-plane.
This is a contour admissibility statement, not a claim of a natural
boundary for analytic continuation on all possible contours. -/
theorem maximal_open_projection_region {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    interior (eventuallyProjected k n y) = rotatedHalf k n y := by
  apply subset_antisymm
  · intro q hq
    have h0 := projected_nonnegative_phase hk hn (interior_subset hq)
    by_contra! hnq
    change ¬ 0 < (q*phase k n y).im at hnq
    have hz : (q*phase k n y).im=0 := le_antisymm (le_of_not_gt hnq) h0
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
    let w := q-(ε/2:ℝ)*I*(phase k n y)⁻¹
    have hdist : dist w q < ε := by
      rw [dist_eq_norm,show w-q = -((ε/2:ℝ)*I*(phase k n y)⁻¹) by dsimp [w]; ring,
        norm_neg,norm_mul,norm_mul,norm_inv,phase_norm,inv_one,mul_one,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    have hw := projected_nonnegative_phase hk hn (interior_subset (hs (mem_ball.mpr hdist)))
    have he : w*phase k n y=q*phase k n y-(ε/2:ℝ)*I := by
      unfold w
      field_simp [phase_ne]; ring
    rw [he,Complex.sub_im,hz,Complex.mul_im] at hw
    simp at hw
    linarith
  · exact interior_maximal (rotatedHalf_eventuallyProjected hk hn) (rotatedHalf_open k n y)

end M15.Normalized.ComplexGeometry
