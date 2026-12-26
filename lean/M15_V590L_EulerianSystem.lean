import M15_V590L_Uniqueness

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Topology
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE

def centralA (k : ℝ) (n : ℕ) (c q z : ℂ) : State →L[ℂ] State :=
    globalJ k n z • sndL.smulRight ((1:ℂ),(0:ℂ)) +
    (globalJ k n z * (P k n c z-q^2)) • fstL.smulRight ((0:ℂ),(1:ℂ))

theorem centralA_apply (k : ℝ) (n : ℕ) (c q z : ℂ) (v : State) :
    centralA k n c q z v = (globalJ k n z*v.2,globalJ k n z*(P k n c z-q^2)*v.1) := by
  apply Prod.ext <;> simp [centralA,fstL,sndL,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm]

theorem centralA_joint (k : ℝ) (n : ℕ) (c : ℂ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) (D : Set ℂ) :
    ContinuousOn (fun p : ℂ × ℂ => centralA k n c p.1 p.2) (D ×ˢ globalStrip B) := by
  have hj := (globalJ_analytic k n hB hreg).continuousOn.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (D ×ˢ globalStrip B) (globalStrip B) from fun _ hp => hp.2)
  have hp := (global_potential_holomorphic k n c hreg).continuousOn.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (D ×ˢ globalStrip B) (globalStrip B) from fun _ hp => hp.2)
  exact (hj.smul continuousOn_const).add ((hj.mul (hp.sub (continuous_fst.pow 2).continuousOn)).smul continuousOn_const)

theorem centralA_spatial (k : ℝ) (n : ℕ) (c q : ℂ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) {f : ℂ → State}
    (hf : AnalyticOnNhd ℂ f (globalStrip B)) :
    AnalyticOnNhd ℂ (fun z => centralA k n c q z (f z)) (globalStrip B) := by
  intro z hz
  have hj := globalJ_analytic k n hB hreg z hz
  have hp := P_analytic k n c (hreg hz)
  simp only [centralA_apply]
  exact (hj.mul (analytic_snd (hf z hz))).prod
    ((hj.mul (hp.sub analyticAt_const)).mul (analytic_fst (hf z hz)))

theorem centralA_spectral (k : ℝ) (n : ℕ) (c z : ℂ) {D : Set ℂ} {f : ℂ → State}
    (hf : AnalyticOnNhd ℂ f D) :
    AnalyticOnNhd ℂ (fun q => centralA k n c q z (f q)) D := by
  intro q hq
  simp only [centralA_apply]
  exact (analyticAt_const.mul (analytic_snd (hf q hq))).prod
    ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))).mul (analytic_fst (hf q hq)))

def centralSystem (k : ℝ) (n : ℕ) (c : ℂ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) {D : Set ℂ} (ho : IsOpen D)
    {seed : ℂ} (hs : seed ∈ globalStrip B) {init : ℂ → State}
    (hi : AnalyticOnNhd ℂ init D) : System where
  spatial := globalStrip B
  spatial_open := globalStrip_open B
  spatial_convex := globalStrip_convex B
  spectral := D
  spectral_open := ho
  anchor := seed
  anchor_mem := hs
  initial := init
  initial_analytic := hi
  A := centralA k n c
  joint_cont := centralA_joint k n c hB hreg D
  spatial_apply := fun q _ _ hf => centralA_spatial k n c q hB hreg hf
  spectral_apply := fun z _ _ hf => centralA_spectral k n c z hf

theorem globalJ_tail (k : ℝ) (hk : 0 ≤ k) (n : ℕ) {B R T : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) (hR : 0 < R) (hT : 0 < T)
    (hout : ∀ z ∈ stripEnd R T, z ∈ outer k n) {z : ℂ}
    (hz : z ∈ globalStrip B) (hx : R < z.re) (hy : |z.im| < T) :
    globalJ k n z = Jplus k n z := by
  let U := halfStrip R (-(min B T)) (min B T)
  have hm : 0 < min B T := lt_min hB hT
  have hdom (w : ℂ) (hw : w ∈ U) : w ∈ globalStrip B ∧ w ∈ outer k n := by
    have h' : |w.im| < min B T := abs_lt.mpr hw.2
    exact ⟨h'.trans_le (min_le_left _ _),hout w ⟨hw.1.le,h'.le.trans (min_le_right _ _)⟩⟩
  let f := fun w => globalJ k n w/Jplus k n w
  have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt f 0 w := by
    obtain ⟨hg,ho⟩ := hdom w hw
    have hn := Jplus_ne k n ho (hreg hg)
    have hj : deriv (Jplus k n) w = jacLogDerivative k n w*Jplus k n w := by
      calc
        _ = H1 k n w*H2 k n w/Jplus k n w := by
          apply (eq_div_iff hn).mpr
          rw [mul_comm]
          exact Jplus_deriv_identity k n ho
        _ = _ := by rw [jacLogDerivative,← Jplus_sq k n ho]; field_simp; ring
    apply (((globalJ_deriv k n hB hreg hg).div (Jplus_analytic k n ho).differentiableAt.hasDerivAt hn)).congr_deriv
    rw [hj]; ring
  let x : ℝ := R+1
  have hX : (x:ℂ) ∈ U := by exact ⟨by simp [x],by simpa using neg_lt_zero.mpr hm,by simpa using hm⟩
  have hsame : f x = 1 := by
    unfold f
    rw [globalJ_real k n hB hreg,Jplus_real k hk n (by dsimp [x]; linarith) (hdom _ hX).2,J_real]
    apply div_self
    exact_mod_cast (show Real.sqrt (1+hp k n x ^ 2) ≠ 0 from ne_of_gt (Real.sqrt_pos.2 (by positivity)))
  have hZ : z ∈ U := ⟨hx,abs_lt.mp (lt_min hz hy)⟩
  have he := (halfStrip_open R (-(min B T)) (min B T)).eqOn_of_deriv_eq
    (halfStrip_convex R (-(min B T)) (min B T)).isPreconnected
    (f:=f) (g:=fun _ : ℂ => (1:ℂ))
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun w hw => by rw [(hd w hw).deriv,deriv_const]) hX hsame hZ
  exact (div_eq_iff (Jplus_ne k n (hdom z hZ).2 (hreg hz))).mp he |>.trans (one_mul _)

end M15.Normalized.ComplexGeometry
