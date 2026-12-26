import M15_V590O_FarSystem

noncomputable section
set_option maxHeartbeats 1100000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

structure FarChart (k : ℝ) (n : ℕ) (c : ℂ) (B : ℝ) (D : Set ℂ) where
  a : ℝ
  b : ℝ
  band : UniformBand k n c a b D
  y : ℝ
  ya : a < y
  yb : y < b
  Bpos : 0 < B
  reg : globalStrip B ⊆ regular k n

namespace FarChart
variable {k : ℝ} {n : ℕ} {c : ℂ} {B : ℝ} {D : Set ℂ}
variable (d : FarChart k n c B D)

def far := d.band.farSystem d.y d.ya d.yb
def farState (q z : ℂ) := d.far.solution q z
def realSeed : ℂ := ((d.band.R+1:ℝ):ℂ)

theorem realSeed_far : d.realSeed ∈ d.band.farDomain :=
  d.band.far_real (by linarith)

theorem realSeed_central : d.realSeed ∈ globalStrip B :=
  globalStrip_real d.Bpos _

theorem farState_spectral {z : ℂ} (hz : z ∈ d.band.farDomain) :
    AnalyticOnNhd ℂ (fun q => d.farState q z) D := d.far.solution_spectral_analytic hz

theorem farState_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ d.band.farDomain) :
    HasDerivAt (d.farState q) (farA k n c q z (d.farState q z)) z :=
  d.far.solution_deriv hq hz

theorem farState_match {q z : ℂ} (hq : q ∈ D) (hz : z ∈ d.band.spatial) :
    d.farState q z = (d.band.wave z q,d.band.momentum z q) := by
  let e := d.band.band q hq
  have hs : d.band.seed d.y ∈ e.domain := d.band.seed_spatial d.ya d.yb
  have h0 : d.farState q (d.band.seed d.y) = e.cauchy (d.band.seed d.y) := by
    rw [farState,show d.band.seed d.y = d.far.anchor from rfl,d.far.solution_anchor hq]
    change (d.band.wave (d.band.seed d.y) q,d.band.momentum (d.band.seed d.y) q) =
      (e.wave (d.band.seed d.y),e.momentum (d.band.seed d.y))
    rw [d.band.wave_exact hq,d.band.momentum_exact hs hq]
  have ha := (d.far.A_continuous hq).mono d.band.spatial_in_far
  have he := initial_unique (halfStrip_convex d.band.R d.a d.b) hs hz ha
    (fun x hx => d.farState_deriv hq (d.band.spatial_in_far hx))
    (fun x hx => by change HasDerivAt e.cauchy (farA k n c q x (e.cauchy x)) x; rw [farA_apply]; exact (e.wave_deriv hx).prodMk (e.momentum_deriv hx)) h0
  rw [he,BandData.cauchy,← d.band.wave_exact hq,← d.band.momentum_exact hz hq]

def central : System :=
  centralSystem k n c d.Bpos d.reg d.band.openD d.realSeed_central
    (d.farState_spectral d.realSeed_far)

def rightState (q z : ℂ) := d.central.solution q z

theorem rightState_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.rightState q) (centralA k n c q z (d.rightState q z)) z :=
  d.central.solution_deriv hq hz

theorem rightState_spectral {z : ℂ} (hz : z ∈ globalStrip B) :
    AnalyticOnNhd ℂ (fun q => d.rightState q z) D :=
  d.central.solution_spectral_analytic hz

theorem far_central_coeff {q z : ℂ} (hz : z ∈ globalStrip B ∩ d.band.farDomain) :
    farA k n c q z = centralA k n c q z := by
  apply farA_eq_central
  symm
  exact globalJ_tail k d.band.hk.le n d.Bpos d.reg d.band.Rpos d.band.Bpos
    (fun w hw => (d.band.reg w hw).2) hz.1 hz.2.1 (abs_lt.mpr hz.2.2)

theorem rightState_far {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B ∩ d.band.farDomain) :
    d.rightState q z = d.farState q z := by
  have h0 : d.rightState q d.realSeed = d.farState q d.realSeed :=
    d.central.solution_anchor hq
  exact initial_unique ((globalStrip_convex B).inter d.band.far_convex)
    ⟨d.realSeed_central,d.realSeed_far⟩ hz
    ((d.central.A_continuous hq).mono inter_subset_left)
    (fun w hw => d.rightState_deriv hq hw.1)
    (fun w hw => by change HasDerivAt (d.farState q) (centralA k n c q w (d.farState q w)) w; rw [← d.far_central_coeff hw]; exact d.farState_deriv hq hw.2) h0

theorem rightState_agrees {E : Set ℂ} (e : FarChart k n c B E) {q z : ℂ} (hq : q ∈ D)
    (he : q ∈ E) (hz : z ∈ globalStrip B) {v : ℝ}
    (hv : d.a < v ∧ v < d.b) (hv' : e.a < v ∧ v < e.b) :
    d.rightState q z = e.rightState q z := by
  let X := max d.band.R e.band.R+1
  have hx : d.band.R < X := by dsimp [X]; linarith [le_max_left d.band.R e.band.R]
  have hxe : e.band.R < X := by dsimp [X]; linarith [le_max_right d.band.R e.band.R]
  let s := shifted v X
  have hs : s ∈ d.band.spatial := by
    change d.band.R < s.re ∧ d.a < s.im ∧ s.im < d.b
    simp [s,shifted,hx,hv.1,hv.2]
  have hse : s ∈ e.band.spatial := by
    change e.band.R < s.re ∧ e.a < s.im ∧ s.im < e.b
    simp [s,shifted,hxe,hv'.1,hv'.2]
  have h0 : d.farState q s = e.farState q s := by
    rw [d.farState_match hq hs,e.farState_match he hse,d.band.wave_exact hq,e.band.wave_exact he,
      d.band.momentum_exact hs hq,e.band.momentum_exact hse he]
    exact Prod.ext ((d.band.band q hq).wave_overlap (e.band.band q he) hs hse)
      ((d.band.band q hq).momentum_overlap (e.band.band q he) hs hse)
  have hFar := initial_unique (d.band.far_convex.inter e.band.far_convex)
    ⟨d.band.spatial_in_far hs,e.band.spatial_in_far hse⟩
    ⟨d.band.far_real hx,e.band.far_real hxe⟩
    ((d.far.A_continuous hq).mono inter_subset_left)
    (fun w hw => d.farState_deriv hq hw.1) (fun w hw => e.farState_deriv he hw.2) h0
  have hX : (X:ℂ) ∈ globalStrip B := globalStrip_real d.Bpos _
  have h1 : d.rightState q X = e.rightState q X := by
    rw [d.rightState_far hq ⟨hX,d.band.far_real hx⟩,
      e.rightState_far he ⟨hX,e.band.far_real hxe⟩]
    exact hFar
  exact initial_unique (globalStrip_convex B) hX hz (d.central.A_continuous hq)
    (fun w hw => d.rightState_deriv hq hw) (fun w hw => e.rightState_deriv he hw) h1

end FarChart
end M15.Normalized.ComplexGeometry
