import M15_V590K_SpectralProjection

/-! A common spatial cutoff for an open frequency domain, with a uniform
bound on the exact Eulerian kernel. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

structure UniformBand (k : ℝ) (n : ℕ) (c : ℂ) (a b : ℝ) (D : Set ℂ) where
  hk : 0 < k
  hn : 0 < n
  q0 : ℂ
  q0mem : q0 ∈ D
  openD : IsOpen D
  m : ℝ
  mpos : 0 < m
  lower : ∀ q ∈ D, m ≤ ‖q‖
  R : ℝ
  Rpos : 0 < R
  B : ℝ
  Bpos : 0 < B
  alo : -B < a
  bhi : b < B
  C : ℝ
  Cnonneg : 0 ≤ C
  reg : ∀ z ∈ stripEnd R B, z ∈ regular k n ∧ z ∈ outer k n
  mass : ∀ z ∈ stripEnd R B, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6
  proj : ∀ q ∈ D, ∀ x ≥ R, ∀ y ∈ Icc a b, 0 ≤ (q*Jplus k n (shifted y x)).im
  small : (∫ t in Ioi (0:ℝ), decayMajor R (C/m) t) < 1

theorem uniformBand_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {a b : ℝ} (hab : a < b) {D : Set ℂ} (ho : IsOpen D) {q0 : ℂ} (hq0 : q0 ∈ D)
    {m M δ : ℝ} (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ)
    (hl : ∀ q ∈ D, m ≤ ‖q‖) (hu : ∀ q ∈ D, ‖q‖ ≤ M)
    (hp : ∀ q ∈ D, ∀ y ∈ Icc a b, δ ≤ (q*phase k n y).im) :
    Nonempty (UniformBand k n c a b D) := by
  let B := max |a| |b|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : -B < a := by
    have h := le_max_left |a| |b|
    dsimp [B]; linarith [neg_abs_le a]
  have hb : b < B := by
    have h := le_max_right |a| |b|
    dsimp [B]; linarith [le_abs_self b]
  obtain ⟨R,C,hR,hC,hw⟩ := strip_weighted_tail hk hn B c
  obtain ⟨S,hS,hs⟩ := uniform_projected_spectral_band hk hn hB.le ha.le hb.le hab.le hM hδ hu hp
  obtain ⟨T,hT,ht⟩ := decayMajor_small (C:=C/m) (by positivity)
  let A := max (max R S) T
  have hAR : R ≤ A := (le_max_left R S).trans (le_max_left _ _)
  have hAS : S ≤ A := (le_max_right R S).trans (le_max_left _ _)
  refine ⟨⟨hk,hn,q0,hq0,ho,m,hm,hl,A,hR.trans_le hAR,B,hB,ha,hb,C,hC,?_,?_,?_,?_⟩⟩
  · intro z hz
    have h := hw z (hAR.trans hz.1) hz.2
    exact ⟨h.1,h.2.1⟩
  · intro z hz
    exact (hw z (hAR.trans hz.1) hz.2).2.2
  · exact fun q hq x hx y hy => hs q hq x (hAS.trans hx) y hy
  · exact ht A (le_max_right _ _)

namespace UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b : ℝ} {D : Set ℂ}
variable (d : UniformBand k n c a b D)

theorem q_ne (d : UniformBand k n c a b D) {q : ℂ} (hq : q ∈ D) : q ≠ 0 := norm_pos_iff.mp (d.mpos.trans_le (d.lower q hq))

theorem coeff_le {q : ℂ} (hq : q ∈ D) : d.C/‖q‖ ≤ d.C/d.m :=
  div_le_div_of_nonneg_left d.Cnonneg d.mpos (d.lower q hq)

def band (q : ℂ) (hq : q ∈ D) : BandData k n c q a b where
  hk := d.hk
  hn := d.hn
  hq := d.q_ne hq
  R := d.R
  Rpos := d.Rpos
  B := d.B
  Bpos := d.Bpos
  alo := d.alo
  bhi := d.bhi
  C := d.C
  Cnonneg := d.Cnonneg
  reg := d.reg
  mass := d.mass
  proj := d.proj q hq
  small := by
    have h := d.small
    rw [decayMajor_integral d.Rpos] at h ⊢
    exact (div_le_div_of_nonneg_right (d.coeff_le hq) (mul_nonneg (by norm_num) (pow_nonneg d.Rpos.le _))).trans_lt h

def spatial : Set ℂ := halfStrip d.R a b
def coord : ℂ → ℂ := complexDistance k d.hk.le n d.R

def family (q : ℂ) : TailKernel := by
  classical
  exact
  if hq : q ∈ D then (d.band q hq).tailKernel else (d.band d.q0 d.q0mem).tailKernel

theorem family_eq {q : ℂ} (hq : q ∈ D) : d.family q = (d.band q hq).tailKernel := by
  classical
  simp [family,hq]

def expression (z : ℂ) (t : ℝ) (q : ℂ) : ℂ :=
  (I/(2*q))*(1-Complex.exp (2*I*q*(d.coord (z+(t:ℂ))-d.coord z)))*
    (P k n c (z+(t:ℂ))*Jplus k n (z+(t:ℂ)))

theorem expression_exact {q : ℂ} (hq : q ∈ D) (z : ℂ) (t : ℝ) :
    (d.family q).ker z t = d.expression z t q := by
  rw [d.family_eq hq]
  rfl

theorem expression_analytic (z : ℂ) (t : ℝ) : AnalyticOnNhd ℂ (d.expression z t) D := by
  intro q hq
  have hq0 : (2:ℂ)*q ≠ 0 := mul_ne_zero (by norm_num) (d.q_ne hq)
  have hden : AnalyticAt ℂ (fun w : ℂ => 2*w) q := analyticAt_const.mul analyticAt_id
  have h1 := (analyticAt_const (v:=I)).div hden hq0
  have h2 : AnalyticAt ℂ (fun w : ℂ => 2*I*w*(d.coord (z+(t:ℂ))-d.coord z)) q :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact (h1.mul (analyticAt_const.sub h2.cexp)).mul analyticAt_const

def spectralFamily : SpectralFamily where
  spectral := D
  spectral_open := d.openD
  spatial := d.spatial
  family := d.family
  domains := fun q hq => by rw [d.family_eq hq]; rfl
  major := decayMajor d.R (d.C/d.m)
  major_integrable := decayMajor_integrable d.Rpos
  major_nonneg := fun t _ => div_nonneg (div_nonneg d.Cnonneg d.mpos.le) (by positivity)
  small := d.small
  bound := fun q hq t ht z hz => by
    rw [d.family_eq hq]
    exact ((d.band q hq).ker_bound hz ht).trans (div_le_div_of_nonneg_right (d.coeff_le hq) (by positivity))
  analytic := fun t _ z _ q hq => (d.expression_analytic z t q hq).congr (by
    filter_upwards [d.openD.mem_nhds hq] with w hw
    exact (d.expression_exact hw z t).symm)

def wave (z q : ℂ) : ℂ := Complex.exp (I*q*d.coord z)*(d.family q).solution z

theorem wave_analytic {z : ℂ} (hz : z ∈ d.spatial) : AnalyticOnNhd ℂ (d.wave z) D := by
  intro q hq
  have h : AnalyticAt ℂ (fun w : ℂ => I*w*d.coord z) q :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact h.cexp.mul (d.spectralFamily.solution_analytic hz q hq)

theorem wave_exact {q : ℂ} (hq : q ∈ D) (z : ℂ) :
    d.wave z q = (d.band q hq).wave z := by rw [wave,d.family_eq hq]; rfl

end UniformBand
end M15.Normalized.ComplexGeometry
