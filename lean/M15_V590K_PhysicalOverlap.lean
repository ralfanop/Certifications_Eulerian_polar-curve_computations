import M15_V590K_HolomorphicODE

/-! Explicit nonzero deformations with a physical overlap. The strict
projected-phase condition is required along the entire intervening
interval, not merely at its endpoints. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry
open M15.GeneralContour

theorem phase_zero (k : ℝ) (n : ℕ) : phase k n 0 = 1 := by simp [phase]

theorem physical_overlap_interval (k : ℝ) (n : ℕ) {q : ℂ} (hq : 0 < q.im) :
    ∃ δ > 0, ∀ y ∈ Icc (-δ) δ, 0 < (q*phase k n y).im := by
  have hc : Continuous (fun y : ℝ => (q*phase k n y).im) :=
    Complex.continuous_im.comp (continuous_const.mul (phase_cont k n))
  have ho : IsOpen {y : ℝ | 0 < (q*phase k n y).im} := hc.isOpen_preimage _ isOpen_Ioi
  have h0 : (0:ℝ) ∈ {y : ℝ | 0 < (q*phase k n y).im} := by simpa [phase_zero] using hq
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨ε/2,by positivity,fun y hy => hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr hy).trans_lt (by linarith)

theorem nonzero_physical_overlap {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (w : UpperWave) (hq : 0 < w.q.im) :
    ∃ δ > 0, Nonempty (BandData k n c w.q (-δ) δ) := by
  obtain ⟨δ,hδ,h⟩ := physical_overlap_interval k n hq
  exact ⟨δ,hδ,bandData_exists hk hn c (by linarith) h⟩

theorem concrete_holomorphic_overlap {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (w : UpperWave) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hp : ∀ y ∈ Icc a b, 0 < (w.q*phase k n y).im) :
    ∃ d : BandData k n c w.q a b,
      AnalyticOnNhd ℂ d.wave d.domain ∧ AnalyticOnNhd ℂ d.momentum d.domain ∧
      (∀ x > d.R, d.wave (x:ℂ) = rightJost w
        (scaledGenerator k hk.le n).scatteringProfile 1 c ((scaledGenerator k hk.le n).distance x) ∧
        d.momentum (x:ℂ) = deriv (rightJost w (scaledGenerator k hk.le n).scatteringProfile 1 c)
          ((scaledGenerator k hk.le n).distance x)) ∧
      (∀ y, a < y → y < b → ∀ e : RayData k n c y w.q, ∀ x, d.R < x → e.R < x →
        d.wave (shifted y x) = e.jost x ∧ d.momentum (shifted y x) = e.spatialMomentum x) := by
  obtain ⟨d⟩ := bandData_exists hk hn c (ha.trans hb) hp
  exact ⟨d,d.wave_analytic,d.momentum_analytic,
    fun x hx => ⟨d.wave_physical_agrees ha hb hx,d.momentum_physical_agrees ha hb hx⟩,
    fun y hy hy' e x hx he => ⟨d.wave_ray_agrees y hy hy' e hx he.le,d.momentum_ray_agrees y hy hy' e hx he⟩⟩

namespace BandData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {a b A B : ℝ}
variable (d : BandData k n c q a b) (e : BandData k n c q A B)

theorem wave_overlap {z : ℂ} (hd : z ∈ d.domain) (he : z ∈ e.domain) :
    d.wave z = e.wave z := by
  let r := (max d.R e.R+z.re)/2
  have hmax : max d.R e.R < z.re := max_lt hd.1 he.1
  have hr : max d.R e.R < r := by dsimp [r]; linarith
  have hrx : r < z.re := by dsimp [r]; linarith
  let f := d.bandRay z.im hd.2.1 hd.2.2 r ((le_max_left _ _).trans_lt hr)
  have hz : shifted z.im z.re = z := Complex.re_add_im z
  rw [← hz]
  exact (d.wave_ray_agrees z.im hd.2.1 hd.2.2 f hd.1 hrx.le).trans
    (e.wave_ray_agrees z.im he.2.1 he.2.2 f he.1 hrx.le).symm

theorem momentum_overlap {z : ℂ} (hd : z ∈ d.domain) (he : z ∈ e.domain) :
    d.momentum z = e.momentum z := by
  let r := (max d.R e.R+z.re)/2
  have hmax : max d.R e.R < z.re := max_lt hd.1 he.1
  have hr : max d.R e.R < r := by dsimp [r]; linarith
  have hrx : r < z.re := by dsimp [r]; linarith
  let f := d.bandRay z.im hd.2.1 hd.2.2 r ((le_max_left _ _).trans_lt hr)
  have hz : shifted z.im z.re = z := Complex.re_add_im z
  rw [← hz]
  exact (d.momentum_ray_agrees z.im hd.2.1 hd.2.2 f hd.1 hrx).trans
    (e.momentum_ray_agrees z.im he.2.1 he.2.2 f he.1 hrx).symm

end BandData
end M15.Normalized.ComplexGeometry
