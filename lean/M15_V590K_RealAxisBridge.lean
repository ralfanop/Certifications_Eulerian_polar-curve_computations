import M15_V590K_SpectralOverlap

/-! A genuine spectral neighbourhood crossing the positive real axis.
On its upper overlap the deformed outgoing wave is the analytic spatial
continuation of the physical wave. On its lower part it remains the
exact holomorphic Volterra solution. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry

theorem phase_components (k : ℝ) (n : ℕ) (y : ℝ) :
    (phase k n y).re = Real.cos (2*(n:ℝ)*k*y) ∧
    (phase k n y).im = Real.sin (2*(n:ℝ)*k*y) := by
  unfold phase
  rw [Complex.exp_re,Complex.exp_im]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_positive_quadrant {k : ℝ} {n : ℕ} {q : ℂ} {y : ℝ}
    (hq : 0 < q.im) (hqr : 0 ≤ q.re) (hy : 0 ≤ 2*(n:ℝ)*k*y)
    (hy' : 2*(n:ℝ)*k*y < Real.pi/2) : 0 < (q*phase k n y).im := by
  rw [Complex.mul_im,(phase_components k n y).1,(phase_components k n y).2]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo (show 2*(n:ℝ)*k*y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hy'⟩)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hqr hsin) (mul_pos hq hcos)

theorem phase_positive_real {k : ℝ} {n : ℕ} {p y : ℝ} (hp : 0 < p)
    (hy : 0 < 2*(n:ℝ)*k*y) (hy' : 2*(n:ℝ)*k*y < Real.pi) :
    0 < ((p:ℂ)*phase k n y).im := by
  rw [Complex.mul_im,(phase_components k n y).2]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact mul_pos hp (Real.sin_pos_of_pos_of_lt_pi hy hy')

theorem disk_has_upper_lower {p ε : ℝ} (hε : 0 < ε) :
    ∃ qp ∈ Metric.ball (p:ℂ) ε, ∃ qm ∈ Metric.ball (p:ℂ) ε,
      0 < qp.im ∧ qm.im < 0 := by
  refine ⟨(p:ℂ)+(ε/2:ℝ)*I,?_,(p:ℂ)-(ε/2:ℝ)*I,?_,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,show (p:ℂ)+(ε/2:ℝ)*I-(p:ℂ) = (ε/2:ℝ)*I by ring,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  · rw [Metric.mem_ball,dist_eq_norm,show (p:ℂ)-(ε/2:ℝ)*I-(p:ℂ) = -((ε/2:ℝ)*I) by ring,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  · simp [Complex.add_im,Complex.mul_im]; linarith
  · simp [Complex.sub_im,Complex.mul_im]; linarith

def bridgeLower (k : ℝ) (n : ℕ) := Real.pi/(8*(2*(n:ℝ)*k))
def bridgeUpper (k : ℝ) (n : ℕ) := Real.pi/(4*(2*(n:ℝ)*k))

theorem bridge_bounds {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    0 < bridgeLower k n ∧ bridgeLower k n < bridgeUpper k n := by
  have hs : 0 < 2*(n:ℝ)*k := by positivity
  unfold bridgeLower bridgeUpper
  constructor
  · positivity
  · exact (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)).mpr (by linarith)

theorem bridge_phase_bounds {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : y ∈ Icc 0 (bridgeUpper k n)) :
    0 ≤ 2*(n:ℝ)*k*y ∧ 2*(n:ℝ)*k*y < Real.pi/2 := by
  have hs : 0 < 2*(n:ℝ)*k := by positivity
  have hb : y ≤ (Real.pi/4)/(2*(n:ℝ)*k) := by
    convert hy.2 using 1; unfold bridgeUpper; ring
  have H := (le_div_iff₀ hs).mp hb
  exact ⟨mul_nonneg hs.le hy.1,by linarith [Real.pi_pos]⟩

theorem positive_real_bridge {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ ε > 0, Nonempty (UniformBand k n c (bridgeLower k n) (bridgeUpper k n)
      (Metric.ball (p:ℂ) ε)) := by
  have hb := bridge_bounds hk hn
  apply spectral_disk_exists hk hn c hb.2
  intro y hy
  have hy0 := hb.1.trans_le hy.1
  have hs : 0 < 2*(n:ℝ)*k := by positivity
  have H := bridge_phase_bounds hk hn ⟨hy0.le,hy.2⟩
  exact phase_positive_real hp (mul_pos hs hy0) (by linarith [Real.pi_pos,H.2])

namespace UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {p ε : ℝ}
variable (d : UniformBand k n c (bridgeLower k n) (bridgeUpper k n) (Metric.ball (p:ℂ) ε))

theorem real_axis_physical_identification {w : UpperWave} (hw : w.q ∈ Metric.ball (p:ℂ) ε)
    (hqi : 0 < w.q.im) (hqr : 0 ≤ w.q.re)
    {y : ℝ} (hy : bridgeLower k n < y) (hy' : y < bridgeUpper k n) :
    ∃ A < 0, ∃ e : BandData k n c w.q A (bridgeUpper k n),
      (∀ x > e.R, e.wave (x:ℂ) = rightJost w
        (scaledGenerator k d.hk.le n).scatteringProfile 1 c ((scaledGenerator k d.hk.le n).distance x)) ∧
      ∀ x, d.R < x → e.R < x → d.wave (shifted y x) w.q = e.wave (shifted y x) := by
  have hb := bridge_bounds d.hk d.hn
  apply d.matches_physical_through_band hw hy hy' hy' (hb.1.trans hy).le (hb.1.trans hb.2)
  intro v hv
  have h := bridge_phase_bounds d.hk d.hn hv
  exact phase_positive_quadrant hqi hqr h.1 h.2

end UniformBand
end M15.Normalized.ComplexGeometry
