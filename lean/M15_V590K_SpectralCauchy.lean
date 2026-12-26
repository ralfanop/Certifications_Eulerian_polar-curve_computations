import M15_V590K_SpectralMomentum

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry.UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b : ℝ} {D : Set ℂ}
variable (d : UniformBand k n c a b D)

theorem cauchy_matches_physical {w : UpperWave} (hw : w.q ∈ D)
    {y : ℝ} (hy : a < y) (hy' : y < b) {B : ℝ} (hyB : y < B) (hy0 : 0 ≤ y) (hB : 0 < B)
    (hp : ∀ v ∈ Icc 0 B, 0 < (w.q*phase k n v).im) :
    ∃ A < 0, ∃ e : BandData k n c w.q A B,
      (∀ x > e.R, e.wave (x:ℂ) = rightJost w
        (scaledGenerator k d.hk.le n).scatteringProfile 1 c ((scaledGenerator k d.hk.le n).distance x) ∧
        e.momentum (x:ℂ) = deriv (rightJost w (scaledGenerator k d.hk.le n).scatteringProfile 1 c)
          ((scaledGenerator k d.hk.le n).distance x)) ∧
      ∀ x, d.R < x → e.R < x →
        d.wave (shifted y x) w.q = e.wave (shifted y x) ∧
        d.momentum (shifted y x) w.q = e.momentum (shifted y x) := by
  obtain ⟨A,hA,hp'⟩ := phase_interval_extend_left hB hp
  obtain ⟨e⟩ := bandData_exists d.hk d.hn c (hA.trans hB) hp'
  refine ⟨A,hA,e,fun x hx => ⟨e.wave_physical_agrees hA hB hx,e.momentum_physical_agrees hA hB hx⟩,?_⟩
  intro x hdx hex
  have hd := (d.band w.q hw).shifted_domain hdx hy hy'
  have he := e.shifted_domain hex (hA.trans_le hy0) hyB
  rw [d.wave_exact hw,d.momentum_exact hd hw]
  exact ⟨(d.band w.q hw).wave_overlap e hd he,(d.band w.q hw).momentum_overlap e hd he⟩

def leftWave (z q : ℂ) : ℂ := d.wave (-z) q
def leftMomentum (z q : ℂ) : ℂ := -d.momentum (-z) q

theorem leftWave_analytic {z : ℂ} (hz : -z ∈ d.spatial) :
    AnalyticOnNhd ℂ (d.leftWave z) D := d.wave_analytic hz

theorem leftMomentum_analytic {z : ℂ} (hz : -z ∈ d.spatial) :
    AnalyticOnNhd ℂ (d.leftMomentum z) D := fun q hq => (d.momentum_analytic hz q hq).neg

theorem leftWave_exact {q : ℂ} (hq : q ∈ D) (z : ℂ) :
    d.leftWave z q = (d.band q hq).leftWave z := d.wave_exact hq (-z)

theorem leftMomentum_exact {q : ℂ} {z : ℂ} (hq : q ∈ D) (hz : -z ∈ d.spatial) :
    d.leftMomentum z q = (d.band q hq).leftMomentum z :=
  congrArg Neg.neg (d.momentum_exact hz hq)

end M15.Normalized.ComplexGeometry.UniformBand
