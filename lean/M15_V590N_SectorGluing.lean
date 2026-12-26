import M15_V590N_SectorCharts

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.CentralODE M15.SpatialContinuation

structure ShiftGeometry (k : ℝ) (n : ℕ) (B y : ℝ) where
  hk : 0 < k
  hn : 0 < n
  Bpos : 0 < B
  reg : globalStrip B ⊆ regular k n
  inside : |y| < B

namespace ShiftGeometry
variable {k : ℝ} {n : ℕ} {B y : ℝ} (g : ShiftGeometry k n B y) (c : ℂ)

def chart (q : ℂ) (hq : q ∈ rotatedHalf k n y) :=
  Classical.choice (shiftChart_exists g.hk g.hn c g.Bpos g.reg g.inside hq)

def W (q : ℂ) : ℂ := by
  classical
  exact if h : q ∈ rotatedHalf k n y then (g.chart c q h).data.W q else 0

def right (q : ℂ) (x : ℝ) : ℂ := by
  classical
  exact if h : q ∈ rotatedHalf k n y then (g.chart c q h).data.rightProper q x else 0

def left (q : ℂ) (x : ℝ) : ℂ := g.right c q (-x)

def green (x z : ℝ) (q : ℂ) : ℂ :=
  -(g.left c q (min x z)*g.right c q (max x z))/g.W c q

theorem W_chart {p q : ℂ} (d : ShiftChart k n c B y p) (hq : q ∈ rotatedHalf k n y) (hd : q ∈ ball p d.r) :
    g.W c q = d.data.W q := by
  rw [W,dif_pos hq]
  exact (g.chart c q hq).W_agrees d (mem_ball_self (g.chart c q hq).rpos) hd

theorem right_chart {p q : ℂ} (d : ShiftChart k n c B y p) (hq : q ∈ rotatedHalf k n y)
    (hd : q ∈ ball p d.r) (x : ℝ) : g.right c q x = d.data.rightProper q x := by
  rw [right,dif_pos hq]
  exact (g.chart c q hq).right_agrees d (mem_ball_self (g.chart c q hq).rpos) hd x

theorem left_chart {p q : ℂ} (d : ShiftChart k n c B y p) (hq : q ∈ rotatedHalf k n y)
    (hd : q ∈ ball p d.r) (x : ℝ) : g.left c q x = d.data.leftProper q x := by
  rw [left,d.data.leftProper_reflect,g.right_chart c d hq hd]

theorem green_chart {p q : ℂ} (d : ShiftChart k n c B y p) (hq : q ∈ rotatedHalf k n y)
    (hd : q ∈ ball p d.r) (x z : ℝ) : g.green c x z q = d.data.green x z q := by
  rw [green,CentralData.green,CentralData.numerator,g.left_chart c d hq hd,
    g.right_chart c d hq hd,g.W_chart c d hq hd]

theorem W_analytic : AnalyticOnNhd ℂ (g.W c) (rotatedHalf k n y) := by
  intro q hq
  let d := g.chart c q hq
  have hd : q ∈ ball q d.r := mem_ball_self d.rpos
  apply (d.data.W_analytic q hd).congr
  filter_upwards [(rotatedHalf_open k n y).mem_nhds hq,isOpen_ball.mem_nhds hd] with w hw hwd
  exact (g.W_chart c d hw hwd).symm

theorem right_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun q => g.right c q x) (rotatedHalf k n y) := by
  intro q hq
  let d := g.chart c q hq
  have hd : q ∈ ball q d.r := mem_ball_self d.rpos
  apply (d.data.rightProper_analytic x q hd).congr
  filter_upwards [(rotatedHalf_open k n y).mem_nhds hq,isOpen_ball.mem_nhds hd] with w hw hwd
  exact (g.right_chart c d hw hwd x).symm

theorem green_meromorphic (x z : ℝ) : MeromorphicOn (g.green c x z) (rotatedHalf k n y) :=
  (((g.right_analytic c (-min x z)).mul (g.right_analytic c (max x z))).neg).meromorphicOn.div
    (g.W_analytic c).meromorphicOn

theorem physical_overlap {q : ℂ} (hq : q ∈ rotatedHalf k n y) (hqi : q ∈ upperHalf) (hqr : 0 ≤ q.re)
    (hy : 0 ≤ y) (hy' : y < bridgeUpper k n) :
    g.W c q = frequencyWronskian (scaledGenerator k g.hk.le n).scatteringProfile 1 c q ∧
    ∀ x : ℝ, g.right c q x = rightJost (openWave q hqi)
      (scaledGenerator k g.hk.le n).scatteringProfile 1 c x := by
  let d := g.chart c q hq
  have hd : q ∈ ball q d.r := mem_ball_self d.rpos
  have hy0 : 0 ≤ d.data.y := by rw [d.at_shift]; exact hy
  have hyT : d.data.y < bridgeUpper k n := by rw [d.at_shift]; exact hy'
  have hT := (bridge_bounds g.hk g.hn).1.trans (bridge_bounds g.hk g.hn).2
  have hp (v : ℝ) (hv : v ∈ Icc 0 (bridgeUpper k n)) : 0 < (q*phase k n v).im := by
    have H := bridge_phase_bounds g.hk g.hn hv
    exact phase_positive_quadrant hqi hqr H.1 H.2
  constructor
  · rw [g.W_chart c d hq hd]
    rw [frequencyWronskian_agrees _ _ _ _ hqi 0,wronskian_identity]
    exact d.data.W_physical (w:=openWave q hqi) hd hy0 hT hyT hp
  · intro x
    rw [g.right_chart c d hq hd]
    exact congrFun (d.data.rightProper_matches (w:=openWave q hqi) hd hy0 hT hyT hp) x

theorem no_zero_germ (hy : 0 ≤ y) (hy' : y < bridgeUpper k n) {q : ℂ}
    (hq : q ∈ rotatedHalf k n y) : ¬ ∀ᶠ w in 𝓝 q, g.W c w=0 := by
  intro h
  have hg := (g.W_analytic c).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => (0:ℂ)) analyticOnNhd_const (rotatedHalf_convex k n y).isPreconnected hq h
  let p : ℂ := 1+I
  have hpU : p ∈ upperHalf := by simp [p,upperHalf]
  have hpR : 0 < p.re := by simp [p]
  have H := bridge_phase_bounds g.hk g.hn (show y ∈ Icc 0 (bridgeUpper k n) from ⟨hy,hy'.le⟩)
  have hp : p ∈ rotatedHalf k n y := phase_positive_quadrant hpU hpR.le H.1 H.2
  apply frequencyW_no_zero_germ (scaledGenerator k g.hk.le n).scatteringProfile c hpU
  filter_upwards [(rotatedHalf_open k n y).mem_nhds hp,upperHalf_open.mem_nhds hpU,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpR] with w hw hwU hwR
  exact (g.physical_overlap c hw hwU hwR.le hy hy').1.symm.trans (hg hw)

theorem poles_mode (hy : 0 ≤ y) (hy' : y < bridgeUpper k n) {q : ℂ} (hq : q ∈ rotatedHalf k n y)
    (hz : g.W c q=0) : ∃ x : ℝ, ∃ m : ℕ, localPole (g.green c x x) q m := by
  let d := g.chart c q hq
  have hd : q ∈ ball q d.r := mem_ball_self d.rpos
  have hg : d.data.W q = 0 := (g.W_chart c d hq hd).symm.trans hz
  have hn : ¬ ∀ᶠ w in 𝓝 q, d.data.W w=0 := by
    intro h
    apply g.no_zero_germ c hy hy' hq
    filter_upwards [h,(rotatedHalf_open k n y).mem_nhds hq,isOpen_ball.mem_nhds hd] with w hw hwR hwd
    exact (g.W_chart c d hwR hwd).trans hw
  obtain ⟨x,m,hm⟩ := d.data.green_mode_pole hd hn ((d.data.W_mode_iff hd).mp hg)
  refine ⟨x,m,?_⟩
  -- see localPole definition below; punctured neighbourhood agreement suffices
  unfold localPole at *
  obtain ⟨hmpos,F,hF,hF0,hEq⟩ := hm
  refine ⟨hmpos,F,hF,hF0,?_⟩
  filter_upwards [hEq,nhdsWithin_le_nhds ((rotatedHalf_open k n y).mem_nhds hq),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hd)] with w hw hwR hwd
  rw [g.green_chart c d hwR hwd]
  exact hw

end ShiftGeometry
end M15.Normalized.ComplexGeometry
