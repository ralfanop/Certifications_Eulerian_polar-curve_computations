import M15_V590K_SpectralBand

/-! Local frequency domains, including ones crossing the real axis on
a nonzero distorted spatial band, and exact matching to the physical
upper-half-plane solution on the common domain. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

theorem spectral_disk_margin {k : ℝ} {n : ℕ} {a b : ℝ} (hab : a ≤ b) {q0 : ℂ}
    (hp : ∀ y ∈ Icc a b, 0 < (q0*phase k n y).im) :
    ∃ ε > 0, ∃ m > 0, ∃ M > 0, ∃ δ > 0,
      (∀ q ∈ Metric.ball q0 ε, m ≤ ‖q‖ ∧ ‖q‖ ≤ M) ∧
      ∀ q ∈ Metric.ball q0 ε, ∀ y ∈ Icc a b, δ ≤ (q*phase k n y).im := by
  obtain ⟨δ,hδ,hp'⟩ := phase_margin hab hp
  have hq0 : q0 ≠ 0 := by intro h; have H := hp a ⟨le_rfl,hab⟩; simp [h] at H
  have hn0 : 0 < ‖q0‖ := norm_pos_iff.mpr hq0
  let ε := min (‖q0‖/2) (δ/2)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε,he,‖q0‖/2,by positivity,‖q0‖+ε,by positivity,δ/2,by positivity,?_,?_⟩
  · intro q hq
    have h : ‖q-q0‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm] using hq
    have h' := norm_sub_norm_le q0 q
    rw [norm_sub_rev] at h'
    have h'' := norm_sub_norm_le q q0
    have he' : ε ≤ ‖q0‖/2 := min_le_left _ _
    constructor <;> linarith
  · intro q hq y hy
    have h : ‖q-q0‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm] using hq
    have hm : ‖(q-q0)*phase k n y‖ = ‖q-q0‖ := by rw [norm_mul,phase_norm,mul_one]
    have hi := (neg_le_abs ((q-q0)*phase k n y).im).trans (Complex.abs_im_le_norm _)
    rw [hm] at hi
    have he' : ε ≤ δ/2 := min_le_right _ _
    rw [show q*phase k n y = q0*phase k n y+(q-q0)*phase k n y by ring,Complex.add_im]
    linarith [hp' y hy]

theorem spectral_disk_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {a b : ℝ} (hab : a < b) {q0 : ℂ}
    (hp : ∀ y ∈ Icc a b, 0 < (q0*phase k n y).im) :
    ∃ ε > 0, Nonempty (UniformBand k n c a b (Metric.ball q0 ε)) := by
  obtain ⟨ε,hε,m,hm,M,hM,δ,hδ,hb,hp⟩ := spectral_disk_margin hab.le hp
  exact ⟨ε,hε,uniformBand_exists hk hn c hab Metric.isOpen_ball (Metric.mem_ball_self hε)
    hm hM hδ (fun q hq => (hb q hq).1) (fun q hq => (hb q hq).2) hp⟩

theorem phase_interval_extend_left {k : ℝ} {n : ℕ} {q : ℂ} {b : ℝ} (hb : 0 < b)
    (hp : ∀ y ∈ Icc 0 b, 0 < (q*phase k n y).im) :
    ∃ a < 0, ∀ y ∈ Icc a b, 0 < (q*phase k n y).im := by
  have hq : 0 < q.im := by simpa [phase_zero] using hp 0 ⟨le_rfl,hb.le⟩
  obtain ⟨δ,hδ,h⟩ := physical_overlap_interval k n hq
  refine ⟨-δ,by linarith,fun y hy => ?_⟩
  by_cases hy0 : 0 ≤ y
  · exact hp y ⟨hy0,hy.2⟩
  · exact h y ⟨hy.1,by linarith⟩

namespace UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b : ℝ} {D : Set ℂ}
variable (d : UniformBand k n c a b D)

theorem matches_physical_through_band {w : UpperWave} (hw : w.q ∈ D)
    {y : ℝ} (hy : a < y) (hy' : y < b) {B : ℝ} (hyB : y < B) (hy0 : 0 ≤ y) (hB : 0 < B)
    (hp : ∀ v ∈ Icc 0 B, 0 < (w.q*phase k n v).im) :
    ∃ A < 0, ∃ e : BandData k n c w.q A B,
      (∀ x > e.R, e.wave (x:ℂ) = rightJost w
        (scaledGenerator k d.hk.le n).scatteringProfile 1 c ((scaledGenerator k d.hk.le n).distance x)) ∧
      ∀ x, d.R < x → e.R < x → d.wave (shifted y x) w.q = e.wave (shifted y x) := by
  obtain ⟨A,hA,hp'⟩ := phase_interval_extend_left hB hp
  obtain ⟨e⟩ := bandData_exists d.hk d.hn c (hA.trans hB) hp'
  refine ⟨A,hA,e,fun x hx => e.wave_physical_agrees hA hB hx,fun x hdx hex => ?_⟩
  rw [d.wave_exact hw]
  exact (d.band w.q hw).wave_overlap e
    ((d.band w.q hw).shifted_domain hdx hy hy')
    (e.shifted_domain hex (hA.trans_le hy0) hyB)

end UniformBand
end M15.Normalized.ComplexGeometry
