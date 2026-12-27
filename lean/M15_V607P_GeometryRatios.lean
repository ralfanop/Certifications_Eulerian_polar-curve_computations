import M15_V607P_SheetGeometryGerm

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

theorem phase_eq_shiftExp_pow (k : ℝ) (n : ℕ) (y : ℝ) :
    phase k n y=(shiftExp k y^n)^2 := by
  unfold phase shiftExp
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem stripFlat_F_square_ratio {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => (F k n (shifted p.2 p.1)/(F k n p.1))^2/(phase k n p.2)-
      (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)) := by
  have ht := (stripFlat_F_ratio hk hn hB).power_difference
    (joint_F_normalized hk n hB)
    (by simpa using ((joint_shift_over_real hB).inv₀ one_ne_zero).pow (n-1)) 2
  apply ht.congr
  filter_upwards [] with p
  rw [phase_eq_shiftExp_pow,← pow_mul]
  simp only [div_pow,div_eq_mul_inv,mul_pow,mul_inv_rev]
  ring

theorem stripFlat_H_ratio {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => H k n (shifted p.2 p.1)/(H k n p.1*phase k n p.2)-
      (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)) := by
  let z := fun p : ℝ×ℝ => shifted p.2 p.1
  let f := fun p : ℝ×ℝ => (F k n (z p)/F k n p.1)^2/phase k n p.2
  let f0 := fun p : ℝ×ℝ => (z p/(p.1:ℂ))⁻¹^((n-1)*2)
  let h := fun p : ℝ×ℝ => H k n (z p)/F k n (z p)^2
  let h0 := fun p : ℝ×ℝ => H k n p.1/F k n p.1^2
  have hf : StripFlat B (fun p => f p-f0 p) := stripFlat_F_square_ratio hk hn hB
  have hft : Tendsto f0 (tailFilter B) (𝓝 1) := by
    simpa [f0,z] using ((joint_shift_over_real hB).inv₀ one_ne_zero).pow ((n-1)*2)
  have hh : StripFlat B (fun p => h p-1/2) := stripFlat_HF hk hn hB
  have hh0 : StripFlat B (fun p => h0 p-1/2) := by
    simpa [h0,shifted] using (stripFlat_HF hk hn (B:=0) le_rfl).realAxis hB
  have hht : Tendsto h (tailFilter B) (𝓝 (1/2)) := joint_H_over_F2 hk hn B
  have hh0t : Tendsto h0 (tailFilter B) (𝓝 (1/2)) := by
    have H := hh0.tendsto.add_const (1/2:ℂ)
    simpa [h0] using H
  have hratio := hh.div_difference hh0 tendsto_const_nhds hh0t tendsto_const_nhds
    (by norm_num : (1/2:ℂ)≠0) (by norm_num : (1/2:ℂ)≠0)
  norm_num only [div_self (by norm_num : (1/2:ℂ)≠0)] at hratio
  have hrt := hht.div hh0t (by norm_num : (1/2:ℂ)≠0)
  have hprod := product_difference hf hratio hft hrt
  apply hprod.congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  have hz := hreg (z p) (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hx := hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)
  have hFz : F k n (z p)≠0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le
    ((by simpa [z,shifted_re] using (le_abs_self (z p).re).trans (Complex.abs_re_le_norm (z p)) : p.1≤‖z p‖).trans hz.2.2.1))
  have hFx : F k n p.1≠0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le
    ((by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le hp.1)] : p.1≤‖(p.1:ℂ)‖).trans hx.2.2.1))
  change f p*(h p/h0 p)-f0 p*1=H k n (z p)/(H k n p.1*phase k n p.2)-f0 p
  rw [mul_one]
  congr 1
  unfold f h h0
  field_simp [hx.1.1,hFx,hFz,show phase k n p.2≠0 from Complex.exp_ne_zero _] <;> ring

theorem stripFlat_distance_ratio {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => continuedDistance k hk.le n p.1 p.2 /
      (((scaledGenerator k hk.le n).distance p.1:ℂ)*phase k n p.2)-
      (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)) := by
  let d := fun p : ℝ×ℝ => continuedDistance k hk.le n p.1 p.2/H k n (shifted p.2 p.1)
  let d0 := fun p : ℝ×ℝ => ((scaledGenerator k hk.le n).distance p.1:ℂ)/H k n p.1
  let f := fun p : ℝ×ℝ => H k n (shifted p.2 p.1)/(H k n p.1*phase k n p.2)
  let f0 := fun p : ℝ×ℝ => (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)
  have hd : StripFlat B (fun p => d p-1) := stripFlat_distance_over_H hk hn hB
  have hd0 : StripFlat B (fun p => d0 p-1) := by
    simpa [d0,continuedDistance_real,shifted] using
      (stripFlat_distance_over_H hk hn (B:=0) le_rfl).realAxis hB
  have hf : StripFlat B (fun p => f p-f0 p) := stripFlat_H_ratio hk hn hB
  have hdt := (joint_distance_over_H hk hn B)
  have hd0t := (real_distance_over_H hk hn).comp (tailFilter_fst B)
  have hft := joint_H_normalized hk hn hB
  have hf0t : Tendsto f0 (tailFilter B) (𝓝 1) := by
    simpa [f0] using ((joint_shift_over_real hB).inv₀ one_ne_zero).pow ((n-1)*2)
  have h := product_difference hf hd hf0t hdt
  have h' := h.div_difference hd0 (by simpa using hf0t) hd0t tendsto_const_nhds one_ne_zero one_ne_zero
  apply h'.congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  have hz := (hreg (shifted p.2 p.1) (by simpa [shifted_re] using hp.1) (by simpa [shifted_im] using hp.2)).1.1
  have hx := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1.1
  have hD : ((scaledGenerator k hk.le n).distance p.1:ℂ)≠0 := by
    exact_mod_cast (ne_of_gt ((hR.trans_le hp.1).trans_le ((scaledGenerator k hk.le n).distance_ge (hR.trans_le hp.1).le)))
  unfold f d d0 f0
  field_simp [hz,hx,hD,show phase k n p.2≠0 from Complex.exp_ne_zero _] <;> ring

theorem stripFlat_H1_inv {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => (H1 k n (shifted p.2 p.1))⁻¹) := by
  have ha : (n:ℂ)*(k:ℂ)≠0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  apply (((stripFlat_F_inv hk hn hB).pow_succ 1).mul_limit
    ((joint_L_limit hk n B).inv₀ ha)).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz : z≠0 := by
    intro h; have hh := congrArg Complex.re h
    rw [shifted_re,zero_re] at hh; linarith [hp.1]
  have hs := norm_pos_iff.mp (zero_lt_one.trans_le
    (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).2.2.2.2.1)
  rw [H1_eq_log hk.ne' n hz hs,mul_inv,inv_pow]

theorem stripFlat_J_factor {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => T k n (shifted p.2 p.1)^(1/2:ℂ)-1) := by
  have ht := (joint_J_factor hk hn B).add_const (1:ℂ)
  norm_num at ht
  apply (((stripFlat_H1_inv hk hn hB).pow_succ 1).mul_limit
    (ht.inv₀ (by norm_num))).congr
  filter_upwards [ht.eventually_ne (by norm_num : (2:ℂ)≠0)] with p hp
  let z := shifted p.2 p.1
  let w := T k n z^(1/2:ℂ)
  change w+1≠0 at hp
  have hw : w^2=T k n z := by
    unfold w
    rw [← Complex.cpow_nat_mul]
    norm_num
  change (H1 k n z)⁻¹^2*(w+1)⁻¹=w-1
  rw [← div_eq_mul_inv,div_eq_iff hp]
  rw [show (w-1)*(w+1)=w^2-1 by ring,hw,T]
  ring

end M15.Normalized.ComplexGeometry
