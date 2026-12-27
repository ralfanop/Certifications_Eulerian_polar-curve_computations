import M15_V607H_LogExtractionAudit
import M15_V607C_UniformTransport

/-! Forward transport in the free frame on the growing matching interval.
The variable s=t/(1+t) absorbs the integrable perturbation and yields a
constant independent of the matching radius. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

theorem uniform_free_transport_forward {d C : ℝ} (hd : 0<d) (hC : 0≤C)
    {V f p : ℝ→ℂ}
    (hV : ∀ t≥0, ‖V t‖≤C/(1+t)^4)
    (hf : ∀ t, HasDerivAt f (p t) t)
    (hp : ∀ t, HasDerivAt p ((V t+((1/d:ℝ):ℂ)^2)*f t) t) :
    ‖freeFrame (1/d) d (f d) (p d)‖ ≤ Real.exp (C*(Real.cosh 1)^2)*‖(f 0,p 0)‖ := by
  let r := 1/d
  let b := 1-1/(1+d)
  let K := C*(Real.cosh 1)^2
  let z := fun t => freeFrame r t (f t) (p t)
  let w := fun t => (-freeS r t*V t*f t, freeC r t*V t*f t)
  let F := fun s : ℝ => z ((1-s)⁻¹-1)
  let D := fun s : ℝ => ((1-s)⁻¹)^2 • w ((1-s)⁻¹-1)
  have hr : 0<r := by dsimp [r]; positivity
  have hb : 0≤b := by
    dsimp [b]
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0<1+d)).mpr (by linarith))
  have hb1 : b<1 := by dsimp [b]; linarith [one_div_pos.mpr (show 0<1+d by linarith)]
  have hz (t : ℝ) : HasDerivAt z (w t) t := freeFrame_deriv hr.ne' t (hf t) (hp t)
  have hD (s : ℝ) (hs : s<1) : HasDerivAt F (D s) s := by
    have he : 1-s≠0 := by linarith
    have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).inv he).sub_const 1
    have h' := (hz ((1-s)⁻¹-1)).scomp s h
    convert h' using 1
    simp [D,div_eq_mul_inv,inv_pow]
  have hbound (s : ℝ) (hs : s∈Icc 0 b) : ‖D s‖≤K*‖F s‖ := by
    have hs0 : 0<1-s := by linarith [hs.2,hb1]
    have ht : 0≤(1-s)⁻¹-1 := by
      rw [sub_nonneg,← one_div]
      exact (le_div_iff₀ hs0).mpr (by linarith [hs.1])
    have hs' : 1/(1+d)≤1-s := by dsimp [b] at hs; linarith [hs.2]
    have ht' : (1-s)⁻¹-1≤d := by
      have hh := (div_le_iff₀ (by linarith : 0<1+d)).mp hs'
      have hh' : (1-s)⁻¹≤1+d := by
        rw [← one_div]; exact (div_le_iff₀ hs0).mpr (by simpa [mul_comm] using hh)
      linarith
    have hrt : r*((1-s)⁻¹-1)≤1 := by
      dsimp [r]; rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one hd).mpr ht'
    have H := freeFrame_deriv_bound hr ht hrt hC
      (f:=f ((1-s)⁻¹-1)) (p:=p ((1-s)⁻¹-1)) (hV _ ht)
    dsimp only [D,F,K,z,w]
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((1-s)⁻¹)^2*(C*(Real.cosh 1)^2/(1+((1-s)⁻¹-1))^2*
        ‖freeFrame r ((1-s)⁻¹-1) (f ((1-s)⁻¹-1)) (p ((1-s)⁻¹-1))‖) :=
          mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := by rw [show 1+((1-s)⁻¹-1)=(1-s)⁻¹ by ring]; field_simp [hs0.ne']; ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a:=0) (b:=b) (δ:=‖F 0‖) (K:=K) (ε:=0)
    (fun s hs => (hD s (hs.2.trans_lt hb1)).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (hs.2.trans hb1)).hasDerivWithinAt)
    le_rfl (fun s hs => by simpa using hbound s ⟨hs.1,hs.2.le⟩) b ⟨hb,le_rfl⟩
  rw [gronwallBound_ε0] at h
  have hF0 : F 0=(f 0,p 0) := by simp [F,z,freeFrame_at_zero]
  have hFb : F b=freeFrame r d (f d) (p d) := by
    have he : (1-b)⁻¹-1=d := by dsimp [b]; rw [show 1-(1-1/(1+d))=1/(1+d) by ring,one_div,inv_inv]; ring
    simp only [F,z,he]
  rw [hF0,hFb,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by dsimp [K]; positivity) hb1.le)) (norm_nonneg _))

theorem uniform_forward_position {d C : ℝ} (hd : 0<d) (hC : 0≤C)
    {V f p : ℝ→ℂ}
    (hV : ∀ t≥0, ‖V t‖≤C/(1+t)^4)
    (hf : ∀ t, HasDerivAt f (p t) t)
    (hp : ∀ t, HasDerivAt p ((V t+((1/d:ℝ):ℂ)^2)*f t) t) :
    ‖f d‖ ≤ (Real.cosh 1*Real.exp (C*(Real.cosh 1)^2))*(1+d)*‖(f 0,p 0)‖ := by
  have h := uniform_free_transport_forward hd hC hV hf hp
  have hh := freeFrame_f_bound (one_div_pos.mpr hd) hd.le (show (1/d)*d≤1 by field_simp) (f d) (p d)
  exact hh.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

end M15.Threshold
