import M15_V590K_JointAsymptotics

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem joint_F_normalized {k : ℝ} (hk : 0 < k) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => F k n (shifted p.2 p.1)/(F k n p.1*shiftExp k p.2^n)) (tailFilter B) (𝓝 1) := by
  have hs := joint_sinh_normalized hk B
  have hz := joint_shift_over_real hB
  have h := hz.mul ((hs.div hz one_ne_zero).pow n)
  simp only [div_one,one_pow,mul_one] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  have hxpos := hR.trans_le hp.1
  have hx0 : (p.1:ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hz0 : shifted p.2 p.1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [shifted_re,Complex.zero_re] at hh
    linarith
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs0 : Complex.sinh ((k:ℂ)*(p.1:ℂ)) ≠ 0 := by
    have hh := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1
    intro he; rw [he,norm_zero] at hh; norm_num at hh
  change (shifted p.2 p.1/(p.1:ℂ)) *
    ((Complex.sinh ((k:ℂ)*shifted p.2 p.1) /
      (Complex.sinh ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2))/(shifted p.2 p.1/(p.1:ℂ)))^n = _
  unfold F
  rw [sinhc_formula (mul_ne_zero hk0 hz0),sinhc_formula (mul_ne_zero hk0 hx0)]
  have he : (Complex.sinh ((k:ℂ)*shifted p.2 p.1) /
      (Complex.sinh ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2))/(shifted p.2 p.1/(p.1:ℂ)) =
      (Complex.sinh ((k:ℂ)*shifted p.2 p.1)/((k:ℂ)*shifted p.2 p.1))/
        ((Complex.sinh ((k:ℂ)*(p.1:ℂ))/((k:ℂ)*(p.1:ℂ)))*shiftExp k p.2) := by
    field_simp [hx0,hz0,hk0,hs0,shiftExp_ne] <;> ring
  rw [he,div_pow,mul_pow]
  field_simp [hx0,hk0,hs0,shiftExp_ne]
  <;> ring

theorem joint_H1_normalized {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => H1 k n (shifted p.2 p.1)/(H1 k n p.1*phase k n p.2)) (tailFilter B) (𝓝 1) := by
  have hN : (n:ℂ)*(k:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  have h0 := shifted_L_limit hk n 0
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero] at h0
  have h00 := h0.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  have hh := ((joint_F_normalized hk n hB).pow 2).mul ((joint_L_limit hk n B).div h00 hN)
  simp only [one_pow,div_self hN,one_mul] at hh
  apply hh.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  have hxpos := hR.trans_le hp.1
  have hx0 : (p.1:ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hz0 : shifted p.2 p.1 ≠ 0 := by
    intro he; have h := congrArg Complex.re he
    rw [shifted_re,Complex.zero_re] at h; linarith
  have hs (z : ℂ) (hz : R ≤ z.re) (hy : |z.im| ≤ B) :
      Complex.sinh ((k:ℂ)*z) ≠ 0 := by
    have h := (hreg z hz hy).1
    intro he; rw [he,norm_zero] at h; norm_num at h
  rw [H1_eq_log hk.ne' n hz0 (hs _ (by simpa [shifted_re] using hp.1) (by simpa [shifted_im] using hp.2)),
      H1_eq_log hk.ne' n hx0 (hs _ (by simpa using hp.1) (by simpa using hB))]
  change (F k n (shifted p.2 p.1)/(F k n p.1*shiftExp k p.2^n))^2 *
    (L k n (shifted p.2 p.1)/L k n p.1) = _
  have hphase : phase k n p.2 = (shiftExp k p.2^n)^2 := by
    unfold phase shiftExp
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hphase,div_pow,div_mul_div_comm,mul_pow]
  congr 1
  ring

theorem joint_H1_inv {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (H1 k n (shifted p.2 p.1))⁻¹) (tailFilter B) (𝓝 0) := by
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  have hA : 0 < (n:ℝ)*k/2 := by positivity
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (1/((n:ℝ)*k/2))
  simp only [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (ht.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B})))
  filter_upwards [tail_eventually B (max R 1)] with p hp
  have hxR := (le_max_left R 1).trans hp.1
  have hx1 := (le_max_right R 1).trans hp.1
  have hz := hreg (shifted p.2 p.1) (by simpa [shifted_re] using hxR) (by simpa [shifted_im] using hp.2)
  have hZ : p.1 ≤ ‖shifted p.2 p.1‖ := by
    simpa only [shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans (Complex.abs_re_le_norm _)
  have hf := hZ.trans hz.2.2.1
  have hF1 : 1 ≤ ‖F k n (shifted p.2 p.1)‖ := hx1.trans hf
  have hs0 : Complex.sinh ((k:ℂ)*shifted p.2 p.1) ≠ 0 := by
    have hh := hz.2.2.2.2.1
    intro he; rw [he,norm_zero] at hh; norm_num at hh
  have hzz : shifted p.2 p.1 ≠ 0 := by
    intro hh; have h := congrArg Complex.re hh
    rw [shifted_re,Complex.zero_re] at h; linarith
  rw [norm_inv,H1_eq_log hk.ne' n hzz hs0,norm_mul,norm_pow]
  have hl : (n:ℝ)*k/2 ≤ ‖L k n (shifted p.2 p.1)‖ := hz.2.2.2.2.2.1
  have hbound : ((n:ℝ)*k/2)*p.1 ≤ ‖F k n (shifted p.2 p.1)‖^2 * ‖L k n (shifted p.2 p.1)‖ := by
    calc
      _ ≤ ‖F k n (shifted p.2 p.1)‖ * ((n:ℝ)*k/2) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf hA.le
      _ ≤ ‖F k n (shifted p.2 p.1)‖^2 * ‖L k n (shifted p.2 p.1)‖ :=
        mul_le_mul (by nlinarith) hl hA.le (by positivity)
  change _ ≤ (1/((n:ℝ)*k/2))*p.1⁻¹
  rw [one_div,← mul_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hbound) (by positivity)).mpr hbound

theorem joint_J_factor {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => T k n (shifted p.2 p.1)^(1/2:ℂ)) (tailFilter B) (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℂ))).add ((joint_H1_inv hk hn B).pow 2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at ht
  have hh := ht.cpow (tendsto_const_nhds (x:=(1/2:ℂ))) (by simp : (1:ℂ) ∈ slitPlane)
  simpa [T] using hh

theorem joint_J_normalized {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => Jplus k n (shifted p.2 p.1)/(Jplus k n p.1*phase k n p.2)) (tailFilter B) (𝓝 1) := by
  have h0 := Jplus_shift_factor hk hn 0
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero] at h0
  have h00 := h0.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  have h := (joint_H1_normalized hk hn hB).mul ((joint_J_factor hk hn B).div h00 one_ne_zero)
  simp only [div_one,mul_one] at h
  apply h.congr'
  filter_upwards [] with p
  change (H1 k n (shifted p.2 p.1)/(H1 k n p.1*phase k n p.2)) *
    (T k n (shifted p.2 p.1)^(1/2:ℂ)/T k n p.1^(1/2:ℂ)) = _
  unfold Jplus
  rw [div_mul_div_comm]
  congr 1
  ring

theorem uniform_J_direction {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ‖Jplus k n (shifted y x)/(Jplus k n x*phase k n y)-1‖ < ε := by
  have ht := joint_J_normalized hk hn hB
  have he : ∀ᶠ p in tailFilter B, Jplus k n (shifted p.2 p.1)/(Jplus k n p.1*phase k n p.2) ∈ Metric.ball 1 ε := ht (Metric.ball_mem_nhds (1:ℂ) hε)
  exact tail_eventually_uniform (he.mono fun p hp => by simpa [Metric.mem_ball,dist_eq_norm] using hp)

end M15.Normalized.ComplexGeometry
