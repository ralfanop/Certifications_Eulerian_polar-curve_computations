import M15_V590O_OperatorPhysical

/-! The entire logarithmic cover is reached, not merely one fixed sector. -/
noncomputable section
open Set Complex Metric
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm

theorem log_cover_surjects (q : ℂ) (hq : q ≠ 0) :
    ∃ ζ : ℂ, Complex.exp ζ = q :=
  ⟨Complex.log q, Complex.exp_log hq⟩

theorem log_cover_excludes_zero (ζ : ℂ) : Complex.exp ζ ≠ 0 :=
  Complex.exp_ne_zero ζ

theorem complete_log_geometry {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, Nonempty (LogGeometry k n B) := by
  obtain ⟨B,hB,hr⟩ := global_regular_strip hk hn
  exact ⟨B,⟨⟨hk,hn,hB,hr⟩⟩⟩

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem full_log_weighted_disk (c : ℂ) (M : ℝ) :
    ∃ e : g.GrowthRegion c, e.U = ball 0 M ∧ 0 < e.exponent ∧
      MeromorphicOn e.weightedResolvent (ball 0 M) := by
  obtain ⟨e,he,_⟩ := g.growthRegion_exists c M
  exact ⟨e,he,e.exponent_pos,he ▸ e.weightedResolvent_meromorphic⟩

theorem full_log_weighted_neighborhood (c ζ : ℂ) :
    ∃ e : g.GrowthRegion c, ζ ∈ e.U ∧ 0 < e.exponent ∧
      MeromorphicOn e.weightedResolvent e.U := by
  obtain ⟨e,he,_⟩ := g.growthRegion_exists c (‖ζ‖+1)
  refine ⟨e,?_,e.exponent_pos,e.weightedResolvent_meromorphic⟩
  rw [he,mem_ball,dist_zero_right]
  linarith

end LogGeometry
end M15.Normalized.ComplexGeometry
