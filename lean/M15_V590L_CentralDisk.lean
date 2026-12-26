import M15_V590L_Nonvanishing

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

theorem central_disk_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ a b B ε : ℝ, 0 < ε ∧ ∃ d : CentralData k n c a b B (Metric.ball (p:ℂ) ε),
      0 < d.y ∧ d.y < bridgeUpper k n := by
  obtain ⟨B,hB,hreg⟩ := global_regular_strip hk hn
  let T := min B (bridgeUpper k n)
  have hT : 0 < T := lt_min hB ((bridge_bounds hk hn).1.trans (bridge_bounds hk hn).2)
  let a := T/4
  let b := 3*T/4
  have hab : a < b := by dsimp [a,b]; linarith
  have hphase (y : ℝ) (hy : y ∈ Icc a b) : 0 < ((p:ℂ)*phase k n y).im := by
    have hy0 : 0 < y := (show 0 < a by dsimp [a]; positivity).trans_le hy.1
    have hyT : y ≤ bridgeUpper k n := hy.2.trans ((show b ≤ T by dsimp [b]; linarith).trans (min_le_right _ _))
    have hh := bridge_phase_bounds hk hn ⟨hy0.le,hyT⟩
    exact phase_positive_real hp (by positivity) (by linarith [Real.pi_pos,hh.2])
  obtain ⟨ε,hε,⟨d⟩⟩ := spectral_disk_exists hk hn c hab hphase
  let y := T/2
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hyB : |y| < B := by rw [abs_of_pos hy0]; exact (show y < T by dsimp [y]; linarith).trans_le (min_le_left _ _)
  refine ⟨a,b,B,ε,hε,⟨d,hB,hreg,y,by dsimp [a,y]; linarith,by dsimp [b,y]; linarith,hyB⟩,hy0,?_⟩
  exact (show y < T by dsimp [y]; linarith).trans_le (min_le_right _ _)

namespace CentralData
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B p ε : ℝ}
variable (d : CentralData k n c a b B (Metric.ball (p:ℂ) ε))

theorem W_upper_agrees (hy0 : 0 ≤ d.y) (hyT : d.y < bridgeUpper k n) {q : ℂ}
    (hq : q ∈ Metric.ball (p:ℂ) ε) (hqi : q ∈ upperHalf) (hqr : 0 ≤ q.re) :
    d.W q = frequencyWronskian d.generator.scatteringProfile 1 c q := by
  have hT := (bridge_bounds d.band.hk d.band.hn).1.trans (bridge_bounds d.band.hk d.band.hn).2
  have hp (v : ℝ) (hv : v ∈ Icc 0 (bridgeUpper k n)) : 0 < (q*phase k n v).im := by
    have hh := bridge_phase_bounds d.band.hk d.band.hn hv
    exact phase_positive_quadrant hqi hqr hh.1 hh.2
  rw [frequencyWronskian_agrees _ _ _ _ hqi 0,wronskian_identity]
  exact d.W_physical (w:=openWave q hqi) hq hy0 hT hyT hp

theorem W_disk_no_zero_germ (hp : 0 < p) (hε : 0 < ε) (hy0 : 0 ≤ d.y)
    (hyT : d.y < bridgeUpper k n) {q : ℂ} (hq : q ∈ Metric.ball (p:ℂ) ε) :
    ¬ ∀ᶠ w in 𝓝 q, d.W w = 0 := by
  let w := (p:ℂ)+(ε/2:ℝ)*I
  have hw : w ∈ Metric.ball (p:ℂ) ε := by
    rw [Metric.mem_ball,dist_eq_norm,show w-(p:ℂ)=(ε/2:ℝ)*I by dsimp [w]; ring,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hwU : w ∈ upperHalf := by simpa [upperHalf,w,Complex.add_im,Complex.mul_im] using div_pos hε (by norm_num : (0:ℝ)<2)
  have hwR : 0 < w.re := by simpa [w,Complex.add_re,Complex.mul_re] using hp
  have he : ∀ᶠ u in 𝓝 w, d.W u = frequencyWronskian d.generator.scatteringProfile 1 c u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw,upperHalf_open.mem_nhds hwU,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwR] with u hu huU huR
    exact d.W_upper_agrees hy0 hyT hu huU (le_of_lt huR)
  exact d.W_no_zero_germ (convex_ball _ _).isPreconnected hw hwU he hq

end CentralData
end M15.Normalized.ComplexGeometry
