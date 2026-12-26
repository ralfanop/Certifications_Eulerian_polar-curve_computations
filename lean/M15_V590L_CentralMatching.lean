import M15_V590L_EulerianSystem

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

namespace BandData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {a b : ℝ}
variable (e : BandData k n c q a b)

theorem globalJ_eq {B : ℝ} (hB : 0 < B) (hreg : globalStrip B ⊆ regular k n)
    {z : ℂ} (hz : z ∈ globalStrip B) (he : z ∈ e.domain) :
    globalJ k n z = Jplus k n z :=
  globalJ_tail k e.hk.le n hB hreg e.Rpos e.Bpos (fun w hw => (e.reg w hw).2)
    hz he.1 (abs_lt.mpr ⟨e.alo.trans he.2.1,he.2.2.trans e.bhi⟩)

def cauchy (z : ℂ) : State := (e.wave z,e.momentum z)

theorem cauchy_deriv {B : ℝ} (hB : 0 < B) (hreg : globalStrip B ⊆ regular k n)
    {z : ℂ} (hz : z ∈ globalStrip B ∩ e.domain) :
    HasDerivAt e.cauchy (centralA k n c q z (e.cauchy z)) z := by
  rw [centralA_apply,e.globalJ_eq hB hreg hz.1 hz.2]
  exact (e.wave_deriv hz.2).prodMk (e.momentum_deriv hz.2)

end BandData

structure CentralData (k : ℝ) (n : ℕ) (c : ℂ) (a b B : ℝ) (D : Set ℂ) where
  band : UniformBand k n c a b D
  Bpos : 0 < B
  regularity : globalStrip B ⊆ regular k n
  y : ℝ
  ya : a < y
  yb : y < b
  yB : |y| < B

namespace CentralData
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def seed : ℂ := shifted d.y (d.band.R+1)

theorem seed_global : d.seed ∈ globalStrip B := by
  simpa [seed,shifted,globalStrip] using d.yB

theorem seed_band : d.seed ∈ d.band.spatial := by
  change d.band.R < d.seed.re ∧ a < d.seed.im ∧ d.seed.im < b
  simp [seed,shifted,d.ya,d.yb]

def initial (q : ℂ) : State := (d.band.wave d.seed q,d.band.momentum d.seed q)

theorem initial_analytic : AnalyticOnNhd ℂ d.initial D :=
  (d.band.wave_analytic d.seed_band).prod (d.band.momentum_analytic d.seed_band)

def system : System :=
  centralSystem k n c d.Bpos d.regularity d.band.openD d.seed_global d.initial_analytic

def right (q z : ℂ) : State := d.system.solution q z

theorem right_spatial {q : ℂ} (hq : q ∈ D) :
    AnalyticOnNhd ℂ (d.right q) (globalStrip B) := d.system.solution_spatial_analytic hq

theorem right_spectral {z : ℂ} (hz : z ∈ globalStrip B) :
    AnalyticOnNhd ℂ (fun q => d.right q z) D := d.system.solution_spectral_analytic hz

theorem right_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.right q) (centralA k n c q z (d.right q z)) z :=
  d.system.solution_deriv hq hz

theorem right_seed {q : ℂ} (hq : q ∈ D) : d.right q d.seed = d.initial q :=
  d.system.solution_anchor hq

theorem right_match {q z : ℂ} (hq : q ∈ D)
    (hz : z ∈ globalStrip B ∩ d.band.spatial) :
    d.right q z = (d.band.wave z q,d.band.momentum z q) := by
  let e := d.band.band q hq
  have hs : d.seed ∈ globalStrip B ∩ e.domain := ⟨d.seed_global,d.seed_band⟩
  have hZ : z ∈ globalStrip B ∩ e.domain := hz
  have hA := (d.system.A_continuous hq).mono (show globalStrip B ∩ e.domain ⊆ globalStrip B from inter_subset_left)
  have h0 : d.right q d.seed = e.cauchy d.seed := by
    rw [d.right_seed hq,initial,d.band.wave_exact hq,d.band.momentum_exact d.seed_band hq]
    rfl
  have he := initial_unique ((globalStrip_convex B).inter (halfStrip_convex e.R a b))
    hs hZ hA (fun w hw => d.right_deriv hq hw.1) (fun _ hw => e.cauchy_deriv d.Bpos d.regularity hw) h0
  rw [he,BandData.cauchy,← d.band.wave_exact hq,← d.band.momentum_exact hz.2 hq]

def left (q z : ℂ) : State := ((d.right q (-z)).1,-(d.right q (-z)).2)

theorem neg_global {z : ℂ} (hz : z ∈ globalStrip B) : -z ∈ globalStrip B := by
  simpa [globalStrip] using hz

theorem left_spectral {z : ℂ} (hz : z ∈ globalStrip B) :
    AnalyticOnNhd ℂ (fun q => d.left q z) D := by
  intro q hq
  have h := d.right_spectral (neg_global hz) q hq
  exact (analytic_fst h).prod (analytic_snd h).neg

theorem left_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.left q) (centralA k n c q z (d.left q z)) z := by
  have h := (d.right_deriv hq (neg_global hz)).scomp z (hasDerivAt_neg z)
  have h1 := deriv_fst h
  have h2 := (deriv_snd h).neg
  convert h1.prodMk h2 using 1
  simp [centralA_apply,left,globalJ_even k n d.Bpos d.regularity hz,P_even,smul_eq_mul,
    Function.comp_def]

theorem left_spatial {q : ℂ} (hq : q ∈ D) :
    AnalyticOnNhd ℂ (d.left q) (globalStrip B) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn (globalStrip_open B)]
  exact fun _ hz => (d.left_deriv hq hz).differentiableAt.differentiableWithinAt

theorem left_match {q z : ℂ} (hq : q ∈ D)
    (hz : z ∈ globalStrip B) (ht : -z ∈ d.band.spatial) :
    d.left q z = (d.band.leftWave z q,d.band.leftMomentum z q) := by
  rw [left,d.right_match hq ⟨neg_global hz,ht⟩]
  rfl

theorem right_matches_real_tail {w : UpperWave} (hw : w.q ∈ D)
    (hy0 : 0 ≤ d.y) {T : ℝ} (hT : 0 < T) (hyT : d.y < T)
    (hp : ∀ v ∈ Icc 0 T, 0 < (w.q*phase k n v).im) :
    ∃ X : ℝ, ∀ x > X, d.right w.q x =
      (rightJost w (scaledGenerator k d.band.hk.le n).scatteringProfile 1 c
        ((scaledGenerator k d.band.hk.le n).distance x),
      deriv (rightJost w (scaledGenerator k d.band.hk.le n).scatteringProfile 1 c)
        ((scaledGenerator k d.band.hk.le n).distance x)) := by
  obtain ⟨A,hA,e,he,hm⟩ := d.band.cauchy_matches_physical hw d.ya d.yb hyT hy0 hT hp
  refine ⟨max d.band.R e.R,?_⟩
  intro x hx
  have hdx := (le_max_left _ _).trans_lt hx
  have hex := (le_max_right _ _).trans_lt hx
  have hs : shifted d.y x ∈ globalStrip B := by simpa [shifted,globalStrip] using d.yB
  have hsd : shifted d.y x ∈ d.band.spatial := (d.band.band w.q hw).shifted_domain hdx d.ya d.yb
  have hse : shifted d.y x ∈ e.domain := e.shifted_domain hex (hA.trans_le hy0) hyT
  have hxe : (x:ℂ) ∈ e.domain := by simpa [shifted] using e.shifted_domain hex hA hT
  have h0 : d.right w.q (shifted d.y x) = e.cauchy (shifted d.y x) := by
    rw [d.right_match hw ⟨hs,hsd⟩,BandData.cauchy,(hm x hdx hex).1,(hm x hdx hex).2]
  have hA' := (d.system.A_continuous hw).mono (show globalStrip B ∩ e.domain ⊆ globalStrip B from inter_subset_left)
  have h := initial_unique ((globalStrip_convex B).inter (halfStrip_convex e.R A T))
    ⟨hs,hse⟩ ⟨globalStrip_real d.Bpos x,hxe⟩ hA'
    (fun _ hz => d.right_deriv hw hz.1) (fun _ hz => e.cauchy_deriv d.Bpos d.regularity hz) h0
  rw [h,BandData.cauchy,(he x hex).1,(he x hex).2]

end CentralData
end M15.Normalized.ComplexGeometry
