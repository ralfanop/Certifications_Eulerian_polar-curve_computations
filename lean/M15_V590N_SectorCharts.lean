import M15_V590M_WeightedConclusion

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.CentralODE M15.SpatialContinuation

def rotatedHalf (k : ℝ) (n : ℕ) (y : ℝ) : Set ℂ := {q | 0 < (q*phase k n y).im}

theorem rotatedHalf_open (k : ℝ) (n : ℕ) (y : ℝ) : IsOpen (rotatedHalf k n y) :=
  (Complex.continuous_im.comp (continuous_id.mul continuous_const)).isOpen_preimage _ isOpen_Ioi

theorem rotatedHalf_convex (k : ℝ) (n : ℕ) (y : ℝ) : Convex ℝ (rotatedHalf k n y) := by
  intro q hq r hr s t hs ht hst
  change 0 < (q*phase k n y).im at hq
  change 0 < (r*phase k n y).im at hr
  change 0 < ((s • q+t • r)*phase k n y).im
  rw [Complex.real_smul,Complex.real_smul,add_mul,mul_assoc,mul_assoc,Complex.add_im,Complex.mul_im,Complex.mul_im]
  simp only [Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rcases eq_or_lt_of_le hs with h|h
  · have ht' : t=1 := by linarith
    rw [← h,ht',zero_mul,one_mul,zero_add]
    exact hr
  · exact add_pos_of_pos_of_nonneg (mul_pos h hq) (mul_nonneg ht hr.le)

theorem rotatedHalf_nonzero {k : ℝ} {n : ℕ} {y : ℝ} {q : ℂ} (hq : q ∈ rotatedHalf k n y) : q ≠ 0 := by
  intro h
  subst q
  simp [rotatedHalf] at hq

theorem band_at_shift {k : ℝ} {n : ℕ} {y : ℝ} {q : ℂ} (hq : q ∈ rotatedHalf k n y) :
    ∃ a b : ℝ, a < y ∧ y < b ∧ ∀ v ∈ Icc a b, 0 < (q*phase k n v).im := by
  have hc : Continuous (fun v : ℝ => (q*phase k n v).im) :=
    Complex.continuous_im.comp (continuous_const.mul (phase_cont k n))
  have ho : IsOpen {v : ℝ | 0 < (q*phase k n v).im} := hc.isOpen_preimage _ isOpen_Ioi
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho y hq
  refine ⟨y-ε/2,y+ε/2,by linarith,by linarith,fun v hv => hs ?_⟩
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

structure ShiftChart (k : ℝ) (n : ℕ) (c : ℂ) (B y : ℝ) (q : ℂ) where
  a : ℝ
  b : ℝ
  r : ℝ
  rpos : 0 < r
  data : CentralData k n c a b B (ball q r)
  at_shift : data.y = y

theorem shiftChart_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {B y : ℝ} (hB : 0 < B) (hreg : globalStrip B ⊆ regular k n) (hy : |y| < B)
    {q : ℂ} (hq : q ∈ rotatedHalf k n y) : Nonempty (ShiftChart k n c B y q) := by
  obtain ⟨a,b,ha,hb,hp⟩ := band_at_shift hq
  obtain ⟨r,hr,⟨d⟩⟩ := spectral_disk_exists hk hn c (ha.trans hb) hp
  exact ⟨⟨a,b,r,hr,⟨d,hB,hreg,y,ha,hb,hy⟩,rfl⟩⟩

namespace ShiftChart
variable {k : ℝ} {n : ℕ} {c : ℂ} {B y p r : ℝ} -- p and r are not used
variable {q₁ q₂ : ℂ} (d : ShiftChart k n c B y q₁) (e : ShiftChart k n c B y q₂)

theorem state_agrees {q z : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r)
    (hz : z ∈ globalStrip B) : d.data.right q z = e.data.right q z := by
  let R := max d.data.band.R e.data.band.R+1
  let s := shifted y R
  have hs : s ∈ globalStrip B := by
    have hy := d.data.yB
    rw [d.at_shift] at hy
    simpa [s,shifted,globalStrip] using hy
  have hds : s ∈ d.data.band.spatial := by
    change d.data.band.R < s.re ∧ d.a < s.im ∧ s.im < d.b
    have hR : d.data.band.R < R := by dsimp [R]; linarith [le_max_left d.data.band.R e.data.band.R]
    have hy1 := d.data.ya
    have hy2 := d.data.yb
    rw [d.at_shift] at hy1 hy2
    simp [s,shifted_re,shifted_im,hR,hy1,hy2]
  have hes : s ∈ e.data.band.spatial := by
    change e.data.band.R < s.re ∧ e.a < s.im ∧ s.im < e.b
    have hR : e.data.band.R < R := by dsimp [R]; linarith [le_max_right d.data.band.R e.data.band.R]
    have hy1 := e.data.ya
    have hy2 := e.data.yb
    rw [e.at_shift] at hy1 hy2
    simp [s,shifted_re,shifted_im,hR,hy1,hy2]
  have h0 : d.data.right q s = e.data.right q s := by
    rw [d.data.right_match hd ⟨hs,hds⟩,e.data.right_match he ⟨hs,hes⟩,
      d.data.band.wave_exact hd,e.data.band.wave_exact he,
      d.data.band.momentum_exact hds hd,e.data.band.momentum_exact hes he]
    exact Prod.ext ((d.data.band.band q hd).wave_overlap (e.data.band.band q he) hds hes)
      ((d.data.band.band q hd).momentum_overlap (e.data.band.band q he) hds hes)
  exact initial_unique (globalStrip_convex B) hs hz (d.data.system.A_continuous hd)
    (fun t ht => d.data.right_deriv hd ht) (fun t ht => e.data.right_deriv he ht) h0

theorem right_agrees {q : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r) (x : ℝ) :
    d.data.rightProper q x = e.data.rightProper q x := by
  have hg : d.data.generator = e.data.generator := rfl
  rw [CentralData.rightProper,CentralData.rightProper,← hg]
  exact congrArg Prod.fst (d.state_agrees e hd he (globalStrip_real d.data.Bpos _))

theorem mom_agrees {q : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r) (x : ℝ) :
    d.data.rightMom q x = e.data.rightMom q x := by
  have hg : d.data.generator = e.data.generator := rfl
  rw [CentralData.rightMom,CentralData.rightMom,← hg]
  exact congrArg Prod.snd (d.state_agrees e hd he (globalStrip_real d.data.Bpos _))

theorem left_agrees {q : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r) (x : ℝ) :
    d.data.leftProper q x = e.data.leftProper q x := by
  rw [d.data.leftProper_reflect,e.data.leftProper_reflect,d.right_agrees e hd he]

theorem W_agrees {q : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r) :
    d.data.W q = e.data.W q := by
  rw [← d.data.W_proper hd 0,← e.data.W_proper he 0]
  unfold realWronskian
  rw [
    (d.data.leftProper_deriv hd 0).deriv,(e.data.leftProper_deriv he 0).deriv,
    (d.data.rightProper_deriv hd 0).deriv,(e.data.rightProper_deriv he 0).deriv,
    d.data.leftMom_reflect,e.data.leftMom_reflect,d.right_agrees e hd he,
    d.mom_agrees e hd he,d.mom_agrees e hd he,d.left_agrees e hd he]

theorem green_agrees {q : ℂ} (hd : q ∈ ball q₁ d.r) (he : q ∈ ball q₂ e.r) (x z : ℝ) :
    d.data.green x z q = e.data.green x z q := by
  rw [CentralData.green,CentralData.green,CentralData.numerator,CentralData.numerator,
    d.left_agrees e hd he,d.right_agrees e hd he,d.W_agrees e hd he]

end ShiftChart
end M15.Normalized.ComplexGeometry
