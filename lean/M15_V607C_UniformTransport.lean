import M15_V607C_FreeFrame

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open Set Filter Topology Complex
namespace M15.Threshold

theorem freeFrame_deriv_bound {r t C : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hrt : r*t ≤ 1)
    (hC : 0 ≤ C) {V f p : ℂ} (hV : ‖V‖ ≤ C/(1+t)^4) :
    ‖(-freeS r t*V*f,freeC r t*V*f)‖ ≤
      (C*(Real.cosh 1)^2/(1+t)^2)*‖freeFrame r t f p‖ := by
  let M := Real.cosh 1
  have hM : 0 ≤ M := (Real.cosh_pos _).le
  have hb : ‖freeS r t‖ ≤ M*(1+t) := (freeS_norm hr ht hrt).trans (by dsimp [M]; nlinarith)
  have hc : ‖freeC r t‖ ≤ M*(1+t) := (freeC_norm hr.le ht hrt).trans (by dsimp [M]; nlinarith)
  have hf := freeFrame_f_bound hr ht hrt f p
  have h : M*(1+t)*(C/(1+t)^4)*(M*(1+t)*‖freeFrame r t f p‖) =
      (C*M^2/(1+t)^2)*‖freeFrame r t f p‖ := by
    field_simp [show 1+t ≠ 0 by linarith]
    <;> ring
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_mul,norm_mul,norm_neg,← h]
    exact mul_le_mul (mul_le_mul hb hV (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)
  · rw [norm_mul,norm_mul,← h]
    exact mul_le_mul (mul_le_mul hc hV (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)

/-- Uniform backwards transport in the free hyperbolic frame on the
whole growing interval, with no exponential loss in its length. -/
theorem uniform_free_transport {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    {V f p : ℝ → ℂ}
    (hV : ∀ t ≥ 0, ‖V t‖ ≤ C/(1+t)^4)
    (hf : ∀ t, HasDerivAt f (p t) t)
    (hp : ∀ t, HasDerivAt p ((V t+((1/d:ℝ):ℂ)^2)*f t) t) :
    ‖(f 0,p 0)‖ ≤ Real.exp (C*(Real.cosh 1)^2)*‖freeFrame (1/d) d (f d) (p d)‖ := by
  let r := 1/d
  let a := 1/(1+d)
  let K := C*(Real.cosh 1)^2
  let z := fun t => freeFrame r t (f t) (p t)
  let w := fun t => (-freeS r t*V t*f t,freeC r t*V t*f t)
  let F := fun s : ℝ => z (s⁻¹-1)
  let D := fun s : ℝ => (-(s⁻¹)^2:ℝ) • w (s⁻¹-1)
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hz (t : ℝ) : HasDerivAt z (w t) t := freeFrame_deriv hr.ne' t (hf t) (hp t)
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt F (D s) s := by
    have h := (hasDerivAt_inv hs.ne').sub_const 1
    have h' := (hz (s⁻¹-1)).scomp s h
    convert h' using 1
    simp [D,div_eq_mul_inv,inv_pow]
  have hbound (s : ℝ) (hs : s ∈ Icc a 1) : ‖D s‖ ≤ K*‖F s‖ := by
    have hs0 := ha.trans_le hs.1
    have ht : 0 ≤ s⁻¹-1 := by
      rw [sub_nonneg,← one_div]
      exact (le_div_iff₀ hs0).mpr (by simpa using hs.2)
    have ht' : s⁻¹-1 ≤ d := by
      have h := (div_le_iff₀ (by linarith : 0 < 1+d)).mp (show 1/(1+d) ≤ s from hs.1)
      have h' : s⁻¹ ≤ 1+d := by rw [← one_div]; exact (div_le_iff₀ hs0).mpr (by simpa [mul_comm] using h)
      linarith
    have hrt : r*(s⁻¹-1) ≤ 1 := by
      dsimp [r]
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_one hd).mpr ht'
    have hb := freeFrame_deriv_bound hr ht hrt hC (f:=f (s⁻¹-1)) (p:=p (s⁻¹-1)) (hV _ ht : ‖V (s⁻¹-1)‖ ≤ C/(1+(s⁻¹-1))^4)
    dsimp only [D,F,K,z,w]
    rw [norm_smul,Real.norm_of_nonpos (neg_nonpos.mpr (sq_nonneg (s⁻¹:ℝ))),neg_neg]
    calc
      _ ≤ (s⁻¹)^2*(C*(Real.cosh 1)^2/(1+(s⁻¹-1))^2*‖freeFrame r (s⁻¹-1) (f (s⁻¹-1)) (p (s⁻¹-1))‖) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by rw [show 1+(s⁻¹-1)=s⁻¹ by ring]; field_simp [hs0.ne']; ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a:=a) (b:=1) (δ:=‖F a‖) (K:=K) (ε:=0)
    (fun s hs => (hD s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (ha.trans_le hs.1)).hasDerivWithinAt)
    le_rfl (fun s hs => by simpa using hbound s ⟨hs.1,hs.2.le⟩) 1 ⟨ha1,le_rfl⟩
  rw [gronwallBound_ε0] at h
  have hF1 : F 1 = (f 0,p 0) := by simp [F,z,freeFrame_at_zero]
  have hFa : F a = freeFrame r d (f d) (p d) := by
    have he : a⁻¹-1=d := by dsimp [a]; rw [one_div,inv_inv]; ring
    simp only [F,z,he]
  rw [hF1,hFa] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [K]; nlinarith [mul_nonneg hC (sq_nonneg (Real.cosh 1)),mul_nonneg ha.le (mul_nonneg hC (sq_nonneg (Real.cosh 1)))])) (norm_nonneg _))

theorem freeFrame_matching_bound {d : ℝ} (hd : 1 ≤ d) (f p : ℂ) :
    ‖freeFrame (1/d) d f p‖ ≤ Real.cosh 1*(‖f‖+d*‖p‖) := by
  have hd0 : 0 < d := by linarith
  have hr : 0 < 1/d := by positivity
  have hrd : 1/d*d ≤ 1 := by field_simp
  have hC := freeC_norm hr.le hd0.le hrd
  have hS := freeS_norm hr hd0.le hrd
  have hM := (Real.cosh_pos 1).le
  have hS' : ‖-((1/d:ℝ):ℂ)^2*freeS (1/d) d‖ ≤ Real.cosh 1 := by
    rw [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply (mul_le_mul_of_nonneg_left hS (by positivity)).trans
    have h : (1/d)^2*(Real.cosh 1*d)=Real.cosh 1/d := by field_simp; ring
    rw [h]
    exact (div_le_iff₀ hd0).mpr (by nlinarith)
  apply norm_prod_le_iff.mpr
  constructor
  · dsimp [freeFrame]
    calc
      _ ≤ ‖freeC (1/d) d‖*‖f‖+‖freeS (1/d) d‖*‖p‖ := by simpa only [norm_mul] using norm_sub_le (freeC (1/d) d*f) (freeS (1/d) d*p)
      _ ≤ Real.cosh 1*‖f‖+(Real.cosh 1*d)*‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
      _ = _ := by ring
  · dsimp [freeFrame]
    calc
      _ ≤ ‖-((1/d:ℝ):ℂ)^2*freeS (1/d) d‖*‖f‖+‖freeC (1/d) d‖*‖p‖ := by exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ Real.cosh 1*‖f‖+(Real.cosh 1*d)*‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hS' (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hC.trans (by nlinarith)) (norm_nonneg _))
      _ = _ := by ring

end M15.Threshold
