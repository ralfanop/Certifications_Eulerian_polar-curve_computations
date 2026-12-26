import M15_V590N_SectorThresholdAudit

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE

def farA (k : ℝ) (n : ℕ) (c q z : ℂ) : State →L[ℂ] State :=
    Jplus k n z • sndL.smulRight ((1:ℂ),(0:ℂ)) +
    (Jplus k n z * (P k n c z-q^2)) • fstL.smulRight ((0:ℂ),(1:ℂ))

theorem farA_apply (k : ℝ) (n : ℕ) (c q z : ℂ) (v : State) :
    farA k n c q z v = (Jplus k n z*v.2,Jplus k n z*(P k n c z-q^2)*v.1) := by
  apply Prod.ext <;> simp [farA,fstL,sndL,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm]

theorem farA_eq_central (k : ℝ) (n : ℕ) (c q z : ℂ)
    (h : Jplus k n z = globalJ k n z) : farA k n c q z = centralA k n c q z := by
  rw [farA,centralA,h]

namespace UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b : ℝ} {D : Set ℂ}
variable (d : UniformBand k n c a b D)

def farDomain := halfStrip d.R (-d.B) d.B

theorem far_open : IsOpen d.farDomain := halfStrip_open _ _ _
theorem far_convex : Convex ℝ d.farDomain := halfStrip_convex _ _ _

theorem far_regular {z : ℂ} (hz : z ∈ d.farDomain) : z ∈ regular k n ∧ z ∈ outer k n :=
  d.reg z ⟨hz.1.le,(abs_lt.mpr hz.2).le⟩

theorem spatial_in_far : d.spatial ⊆ d.farDomain :=
  fun _ hz => ⟨hz.1,d.alo.trans hz.2.1,hz.2.2.trans d.bhi⟩

theorem far_real {x : ℝ} (hx : d.R < x) : (x:ℂ) ∈ d.farDomain := by
  exact ⟨by simpa using hx,by simpa using neg_lt_zero.mpr d.Bpos,by simpa using d.Bpos⟩

theorem farA_joint :
    ContinuousOn (fun p : ℂ × ℂ => farA k n c p.1 p.2) (D ×ˢ d.farDomain) := by
  have hj : ContinuousOn (Jplus k n) d.farDomain :=
    (show AnalyticOnNhd ℂ (Jplus k n) d.farDomain from fun z hz => Jplus_analytic k n (d.far_regular hz).2).continuousOn
  have hp : ContinuousOn (P k n c) d.farDomain :=
    (show AnalyticOnNhd ℂ (P k n c) d.farDomain from fun z hz => P_analytic k n c (d.far_regular hz).1).continuousOn
  have hmap : MapsTo Prod.snd (D ×ˢ d.farDomain) d.farDomain := fun _ hp => hp.2
  have j := hj.comp continuous_snd.continuousOn hmap
  have p := hp.comp continuous_snd.continuousOn hmap
  exact (j.smul continuousOn_const).add ((j.mul (p.sub (continuous_fst.pow 2).continuousOn)).smul continuousOn_const)

theorem farA_spatial (q : ℂ) {f : ℂ → State} (hf : AnalyticOnNhd ℂ f d.farDomain) :
    AnalyticOnNhd ℂ (fun z => farA k n c q z (f z)) d.farDomain := by
  intro z hz
  have hj := Jplus_analytic k n (d.far_regular hz).2
  have hp := P_analytic k n c (d.far_regular hz).1
  simp only [farA_apply]
  exact (hj.mul (analytic_snd (hf z hz))).prod ((hj.mul (hp.sub analyticAt_const)).mul (analytic_fst (hf z hz)))

theorem farA_spectral (z : ℂ) {f : ℂ → State} (hf : AnalyticOnNhd ℂ f D) :
    AnalyticOnNhd ℂ (fun q => farA k n c q z (f q)) D := by
  intro q hq
  simp only [farA_apply]
  exact (analyticAt_const.mul (analytic_snd (hf q hq))).prod
    ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))).mul (analytic_fst (hf q hq)))

def seed (y : ℝ) : ℂ := shifted y (d.R+1)

theorem seed_spatial {y : ℝ} (hy : a < y) (hy' : y < b) :
    d.seed y ∈ d.spatial := by
  change d.R < (d.seed y).re ∧ a < (d.seed y).im ∧ (d.seed y).im < b
  simp [seed,shifted,hy,hy']

def seedData (y : ℝ) (q : ℂ) : State :=
  (d.wave (d.seed y) q,d.momentum (d.seed y) q)

def farSystem (y : ℝ) (hy : a < y) (hy' : y < b) : System where
  spatial := d.farDomain
  spatial_open := d.far_open
  spatial_convex := d.far_convex
  spectral := D
  spectral_open := d.openD
  anchor := d.seed y
  anchor_mem := d.spatial_in_far (d.seed_spatial hy hy')
  initial := d.seedData y
  initial_analytic := (d.wave_analytic (d.seed_spatial hy hy')).prod (d.momentum_analytic (d.seed_spatial hy hy'))
  A := farA k n c
  joint_cont := d.farA_joint
  spatial_apply := fun q _ _ hf => d.farA_spatial q hf
  spectral_apply := fun z _ _ hf => farA_spectral (k:=k) (n:=n) (c:=c) z hf

end UniformBand
end M15.Normalized.ComplexGeometry
