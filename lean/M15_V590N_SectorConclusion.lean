import M15_V590N_SectorNonvanishing
import M15_V590N_DirectionalMaximal

noncomputable section
set_option maxHeartbeats 950000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.ClosedForm

namespace ShiftGeometry
variable {k : ℝ} {n : ℕ} {B y : ℝ} (g : ShiftGeometry k n B y) (c : ℂ)

theorem weighted_physical (hy : 0 ≤ y) (hy' : y < bridgeUpper k n) (hc : c.im=0)
    {M : ℝ} {q : ℂ} (hq : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M)
    (hqi : q ∈ upperHalf) (hqr : 0 < q.re) :
    let d := g.chart c q hq.1
    let e := g.localGrowth c M q hq
    let H := g.exponent_eq c d e (g.localGrowth_spec c M q hq).2
    let hz := positive_freq_squared_im_ne hqi hqr
    d.data.W q ≠ 0 ∧
      g.weighted c M q = (H ▸ e.compressedPhysicalDomain hz) := by
  dsimp only
  let d := g.chart c q hq.1
  let e := g.localGrowth c M q hq
  have hs := g.localGrowth_spec c M q hq
  have hy0 : 0 ≤ d.data.y := by rw [d.at_shift]; exact hy
  have hyT : d.data.y < bridgeUpper k n := by rw [d.at_shift]; exact hy'
  have hW := d.data.W_upper_ne_domain hc hy0 hyT (e.subD hs.1) hqi hqr
  refine ⟨hW,?_⟩
  rw [g.weighted_chart c M d e hs.2 hs.1 hq]
  unfold localOperator
  rw [e.agree_full_Hilbert_domain hc hy0 hyT hs.1 hqi hqr.le (positive_freq_squared_im_ne hqi hqr) hW]

theorem closed_domain (q : ℂ) (hq : q ∈ rotatedHalf k n y) :
    let d := (g.chart c q hq).data
    IsClosed (d.physicalH.graph : Set (HC×HC)) ∧
      Dense (d.physicalH.domain : Set HC) ∧ (d.physicalH.domain : Set HC) = SobolevH2C ∧
      (c.im=0 → IsSelfAdjoint d.physicalH) := by
  dsimp only
  let d := (g.chart c q hq).data
  exact ⟨d.physicalH_closed,d.physicalH_dense,d.physicalH_domain,d.physicalH_selfadjoint⟩

end ShiftGeometry

theorem concrete_rotated_sector {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ B y : ℝ, ∃ g : ShiftGeometry k n B y,
      0 < y ∧ y < bridgeUpper k n ∧
      (∀ p : ℝ, 0 < p → (p:ℂ) ∈ rotatedHalf k n y) ∧
      (∃ q ∈ rotatedHalf k n y, 0 < q.re ∧ q.im < 0) ∧
      interior (eventuallyProjected k n y) = rotatedHalf k n y ∧
      (∀ M : ℝ, 0 < g.exponent c M ∧
        MeromorphicOn (g.weighted c M) (ShiftGeometry.spectralRegion (k:=k) (n:=n) (y:=y) M)) ∧
      (∀ q ∈ rotatedHalf k n y, ¬ ∀ᶠ w in 𝓝 q, g.W c w=0) := by
  obtain ⟨B,hB,hreg⟩ := global_regular_strip hk hn
  let T := min B (bridgeUpper k n)
  have hT : 0 < T := lt_min hB ((bridge_bounds hk hn).1.trans (bridge_bounds hk hn).2)
  let y := T/2
  have hy : 0 < y := by dsimp [y]; positivity
  have hyB : |y| < B := by rw [abs_of_pos hy]; exact (show y < T by dsimp [y]; linarith).trans_le (min_le_left _ _)
  have hyT : y < bridgeUpper k n := (show y < T by dsimp [y]; linarith).trans_le (min_le_right _ _)
  let g : ShiftGeometry k n B y := ⟨hk,hn,hB,hreg,hyB⟩
  have hθ := bridge_phase_bounds hk hn (show y ∈ Icc 0 (bridgeUpper k n) from ⟨hy.le,hyT.le⟩)
  refine ⟨B,y,g,hy,hyT,fun p hp => phase_positive_real hp (by positivity) (by linarith [Real.pi_pos,hθ.2]),?_,
    maximal_open_projection_region hk hn y,fun M => ⟨g.exponent_pos c M,g.weighted_meromorphic c M⟩,
    fun q hq => g.no_zero_germ c hy.le hyT hq⟩
  obtain ⟨q,hqr,hqi,hphase⟩ := phase_contains_lower hk hn hy (by linarith [Real.pi_pos,hθ.2])
  exact ⟨q,hphase,hqr,hqi⟩

end M15.Normalized.ComplexGeometry
