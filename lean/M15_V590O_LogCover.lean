import M15_V590O_FarTransport

noncomputable section
set_option maxHeartbeats 950000
open Set Complex Topology Filter Metric
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE

def logShift (k : ℝ) (n : ℕ) (ζ : ℂ) : ℝ :=
  (Real.pi/2-ζ.im)/(2*(n:ℝ)*k)

theorem logShift_cont (k : ℝ) (n : ℕ) : Continuous (logShift k n) :=
  (continuous_const.sub Complex.continuous_im).div_const _

theorem logShift_angle {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (ζ : ℂ) :
    ζ.im + 2*(n:ℝ)*k*logShift k n ζ = Real.pi/2 := by
  unfold logShift
  have h : 2*(n:ℝ)*k ≠ 0 := by positivity
  field_simp
  ring

theorem logShift_projected {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (ζ : ℂ) :
    (Complex.exp ζ*phase k n (logShift k n ζ)).im = Real.exp ζ.re := by
  rw [phase,← Complex.exp_add,Complex.exp_im]
  have he : (ζ+2*(n:ℂ)*(k:ℂ)*(logShift k n ζ:ℂ)*I).re = ζ.re := by
    simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
  have hi : (ζ+2*(n:ℂ)*(k:ℂ)*(logShift k n ζ:ℂ)*I).im = Real.pi/2 := by
    simpa [Complex.add_im,Complex.mul_re,Complex.mul_im] using logShift_angle hk hn ζ
  rw [he,hi,Real.sin_pi_div_two,mul_one]

theorem logShift_mem {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (ζ : ℂ) :
    Complex.exp ζ ∈ rotatedHalf k n (logShift k n ζ) := by
  change 0 < (Complex.exp ζ*phase k n (logShift k n ζ)).im
  rw [logShift_projected hk hn]
  exact Real.exp_pos _

structure LogGeometry (k : ℝ) (n : ℕ) (B : ℝ) where
  hk : 0 < k
  hn : 0 < n
  Bpos : 0 < B
  reg : globalStrip B ⊆ regular k n

structure LogChart (k : ℝ) (n : ℕ) (c : ℂ) (B : ℝ) (ζ : ℂ) where
  r : ℝ
  rpos : 0 < r
  data : FarChart k n c B (ball (Complex.exp ζ) r)
  shift_eq : data.y = logShift k n ζ

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)
include g

theorem chart_exists (ζ : ℂ) : Nonempty (LogChart k n c B ζ) := by
  obtain ⟨a,b,ha,hb,hp⟩ := band_at_shift (logShift_mem g.hk g.hn ζ)
  obtain ⟨r,hr,⟨d⟩⟩ := spectral_disk_exists g.hk g.hn c (ha.trans hb) hp
  exact ⟨⟨r,hr,⟨a,b,d,logShift k n ζ,ha,hb,g.Bpos,g.reg⟩,rfl⟩⟩

def chart (ζ : ℂ) : LogChart k n c B ζ := Classical.choice (g.chart_exists c ζ)

def state (ζ z : ℂ) : State := (g.chart c ζ).data.rightState (Complex.exp ζ) z

theorem state_chart {ζ w z : ℂ} (d : LogChart k n c B ζ)
    (h : Complex.exp w ∈ ball (Complex.exp ζ) d.r)
    (hy : logShift k n w ∈ Ioo d.data.a d.data.b) (hz : z ∈ globalStrip B) :
    g.state c w z = d.data.rightState (Complex.exp w) z := by
  let e := g.chart c w
  have ha : e.data.a < logShift k n w := by rw [← e.shift_eq]; exact e.data.ya
  have hb : logShift k n w < e.data.b := by rw [← e.shift_eq]; exact e.data.yb
  exact e.data.rightState_agrees d.data (mem_ball_self e.rpos) h hz ⟨ha,hb⟩ hy

theorem state_analytic {z : ℂ} (hz : z ∈ globalStrip B) :
    AnalyticOnNhd ℂ (fun ζ => g.state c ζ z) univ := by
  intro ζ _
  let d := g.chart c ζ
  have he : Complex.exp ζ ∈ ball (Complex.exp ζ) d.r := mem_ball_self d.rpos
  have hy : logShift k n ζ ∈ Ioo d.data.a d.data.b := by rw [← d.shift_eq]; exact ⟨d.data.ya,d.data.yb⟩
  have h := (d.data.rightState_spectral hz _ he).comp (analyticAt_id.cexp)
  apply h.congr
  filter_upwards [(Complex.continuous_exp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds he)),
    ((logShift_cont k n).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy))] with w hw hwy
  exact (g.state_chart c d hw hwy hz).symm

theorem state_chart_general {w z : ℂ} {E : Set ℂ} (d : FarChart k n c B E)
    (hq : Complex.exp w ∈ E) (hy : logShift k n w ∈ Ioo d.a d.b) (hz : z ∈ globalStrip B) :
    g.state c w z = d.rightState (Complex.exp w) z := by
  let e := g.chart c w
  have ha : e.data.a < logShift k n w := by rw [← e.shift_eq]; exact e.data.ya
  have hb : logShift k n w < e.data.b := by rw [← e.shift_eq]; exact e.data.yb
  exact e.data.rightState_agrees d (mem_ball_self e.rpos) hq hz ⟨ha,hb⟩ hy

end LogGeometry
end M15.Normalized.ComplexGeometry
