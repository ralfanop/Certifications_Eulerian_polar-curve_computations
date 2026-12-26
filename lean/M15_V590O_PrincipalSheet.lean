import M15_V590O_LogPhysical

noncomputable section
set_option maxHeartbeats 1050000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

theorem exp_phase_im (k : ℝ) (n : ℕ) (ζ : ℂ) (y : ℝ) :
    (Complex.exp ζ*phase k n y).im = Real.exp ζ.re*Real.sin (ζ.im+2*(n:ℝ)*k*y) := by
  rw [phase,← Complex.exp_add,Complex.exp_im]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

def principalUpper : Set ℂ := {ζ | 0 < ζ.im ∧ ζ.im < Real.pi}

theorem exp_principal_upper {ζ : ℂ} (hζ : ζ ∈ principalUpper) : Complex.exp ζ ∈ upperHalf := by
  change 0 < (Complex.exp ζ).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2)

theorem principal_band {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : ζ ∈ principalUpper) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ a < logShift k n ζ ∧ logShift k n ζ < b ∧
      ∀ v ∈ Icc a b, 0 < (Complex.exp ζ*phase k n v).im := by
  let K : ℝ := 2*(n:ℝ)*k
  have hK : 0 < K := by dsimp [K]; positivity
  let a := (-ζ.im/2)/K
  let b := ((Real.pi-ζ.im)/2)/K
  have ha : K*a = -ζ.im/2 := by dsimp [a]; field_simp; ring
  have hb : K*b = (Real.pi-ζ.im)/2 := by dsimp [b]; field_simp; ring
  have hy := logShift_angle hk hn ζ
  change ζ.im + K*logShift k n ζ = Real.pi/2 at hy
  refine ⟨a,b,?_,?_,?_,?_,fun v hv => ?_⟩
  · exact (mul_lt_mul_left hK).mp (by rw [ha,mul_zero]; linarith [hz.1])
  · exact (mul_lt_mul_left hK).mp (by rw [hb,mul_zero]; linarith [hz.2])
  · apply (mul_lt_mul_left hK).mp; rw [ha]; linarith [hz.2]
  · apply (mul_lt_mul_left hK).mp; rw [hb]; linarith [hz.1]
  · rw [exp_phase_im]
    apply mul_pos (Real.exp_pos _)
    apply Real.sin_pos_of_pos_of_lt_pi
    · have h := mul_le_mul_of_nonneg_left hv.1 hK.le
      rw [ha] at h; change 0 < ζ.im+K*v; linarith [hz.1]
    · have h := mul_le_mul_of_nonneg_left hv.2 hK.le
      rw [hb] at h; change ζ.im+K*v < Real.pi; linarith [hz.2]

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem principal_physical {ζ : ℂ} (hz : ζ ∈ principalUpper) :
    g.W c ζ = frequencyWronskian g.generator.scatteringProfile 1 c (Complex.exp ζ) ∧
    ∀ x : ℝ, g.rightProper c ζ x = rightJost (openWave (Complex.exp ζ) (exp_principal_upper hz))
      g.generator.scatteringProfile 1 c x := by
  obtain ⟨a,b,ha,hb,hya,hyb,hband⟩ := principal_band g.hk g.hn hz
  obtain ⟨r,hr,⟨d⟩⟩ := spectral_disk_exists g.hk g.hn c (ha.trans hb) hband
  let f : FarChart k n c B (ball (Complex.exp ζ) r) :=
    ⟨a,b,d,logShift k n ζ,hya,hyb,g.Bpos,g.reg⟩
  let e := f.zeroCentral ha hb
  have hq := exp_principal_upper hz
  have hqD : Complex.exp ζ ∈ ball (Complex.exp ζ) r := mem_ball_self hr
  obtain ⟨T,hT,hp⟩ := physical_overlap_interval k n hq
  have hproj (v : ℝ) (hv : v ∈ Icc 0 T) : 0 < (Complex.exp ζ*phase k n v).im :=
    hp v ⟨(by linarith [hv.1]),hv.2⟩
  have hstate (z : ℂ) (h : z ∈ globalStrip B) :
      g.state c ζ z = e.right (Complex.exp ζ) z := by
    rw [g.state_chart_general c f hqD ⟨hya,hyb⟩ h,f.agrees_zeroCentral ha hb hqD h]
  have hW : g.W c ζ=e.W (Complex.exp ζ) := by
    unfold W CentralData.W CentralData.globalW CentralData.left
    simp only [neg_zero]
    rw [hstate 0 (by simpa using globalStrip_real g.Bpos 0)]
    ring
  constructor
  · rw [hW,frequencyWronskian_agrees _ _ _ _ hq 0,wronskian_identity]
    exact e.W_physical (w:=openWave (Complex.exp ζ) hq) hqD le_rfl hT hT hproj
  · intro x
    unfold rightProper
    rw [hstate _ (globalStrip_real g.Bpos _)]
    exact congrFun (e.rightProper_matches (w:=openWave (Complex.exp ζ) hq) hqD le_rfl hT hT hproj) x

theorem principal_green {ζ : ℂ} (hz : ζ ∈ principalUpper) (x y : ℝ) :
    g.green c x y ζ =
      -(leftJost (openWave (Complex.exp ζ) (exp_principal_upper hz)) g.generator.scatteringProfile 1 c (min x y)*
        rightJost (openWave (Complex.exp ζ) (exp_principal_upper hz)) g.generator.scatteringProfile 1 c (max x y))/
      (2*I*(Complex.exp ζ)*determinant (openWave (Complex.exp ζ) (exp_principal_upper hz)) g.generator.scatteringProfile 1 c) := by
  unfold green numerator leftProper
  rw [(g.principal_physical c hz).1,(g.principal_physical c hz).2,(g.principal_physical c hz).2,
      frequencyWronskian_agrees _ _ _ _ (exp_principal_upper hz) 0,wronskian_identity]
  rfl

theorem W_no_zero_germ (ζ : ℂ) : ¬ ∀ᶠ w in 𝓝 ζ, g.W c w = 0 := by
  intro h
  have hz := (g.W_entire c).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => (0:ℂ)) analyticOnNhd_const isPreconnected_univ (mem_univ ζ) h
  obtain ⟨q,hq,hd⟩ := frequencyDet_nonzero_somewhere g.generator.scatteringProfile.measure _
    (Parametric.couplingWeight_cont g.generator.scatteringProfile 1 c) _
    (Parametric.couplingWeight_norm g.generator.scatteringProfile 1 c)
  have hqn : q ≠ 0 := upperHalf_nonzero hq
  let w := Complex.log q
  have harg : w ∈ principalUpper := by
    change 0 < (Complex.log q).im ∧ (Complex.log q).im < Real.pi
    rw [Complex.log_im]
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hq.le) (fun he => (ne_of_gt hq) (Complex.arg_eq_zero_iff.mp he.symm).2),Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hq))⟩
  have he : Complex.exp w=q := Complex.exp_log hqn
  have hw := (g.principal_physical c harg).1
  rw [he] at hw
  have hzero := hz (mem_univ w)
  rw [hw] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hqn) hd) hzero

end LogGeometry
end M15.Normalized.ComplexGeometry
