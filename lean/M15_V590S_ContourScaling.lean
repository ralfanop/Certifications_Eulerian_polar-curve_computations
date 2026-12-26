import M15_V590S_ProperTail

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem tailFilter_fst (B : ℝ) : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (tailFilter B) atTop :=
  tendsto_fst

theorem joint_H_normalized {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => H k n (shifted p.2 p.1)/(H k n p.1*phase k n p.2))
      (tailFilter B) (𝓝 1) := by
  have h₀ := (joint_H_over_F2 hk hn 0).comp
    (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) from
      tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
  simp only [Function.comp_def,shifted,Complex.ofReal_zero,zero_mul,add_zero] at h₀
  have h₁ := h₀.comp (tailFilter_fst B)
  have h := ((joint_F_normalized hk n hB).pow 2).mul
    ((joint_H_over_F2 hk hn B).div h₁ (by norm_num))
  simp only [one_pow,div_self (show (1/2:ℂ) ≠ 0 by norm_num),one_mul] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz := hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hx := hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)
  have hFz : F k n z ≠ 0 := by
    apply norm_pos_iff.mp
    have he : 0 < ‖z‖ := (hR.trans_le hp.1).trans_le
      (by simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z))
    exact he.trans_le hz.2.2.1
  have hFx : F k n p.1 ≠ 0 := by
    apply norm_pos_iff.mp
    have he : 0 < ‖(p.1:ℂ)‖ := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le hp.1)] using hR.trans_le hp.1
    exact he.trans_le hx.2.2.1
  have hphase : phase k n p.2 = (shiftExp k p.2^n)^2 := by
    unfold phase shiftExp
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  change (F k n z/(F k n p.1*shiftExp k p.2^n))^2*
    ((H k n z/F k n z^2)/(H k n p.1/F k n p.1^2)) =
      H k n z/(H k n p.1*phase k n p.2)
  rw [hphase]
  field_simp [hFx,hFz,hx.1.1,shiftExp_ne] <;> ring

theorem real_distance_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => ((scaledGenerator k hk.le n).distance x:ℂ)/H k n x) atTop (𝓝 1) := by
  have h := (joint_distance_over_H hk hn 0).comp
    (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) from
      tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
  simpa [Function.comp_def,continuedDistance_real,shifted] using h

theorem joint_distance_normalized {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => continuedDistance k hk.le n p.1 p.2 /
      (((scaledGenerator k hk.le n).distance p.1:ℂ)*phase k n p.2)) (tailFilter B) (𝓝 1) := by
  have h := ((joint_distance_over_H hk hn B).mul (joint_H_normalized hk hn hB)).div
    ((real_distance_over_H hk hn).comp (tailFilter_fst B)) one_ne_zero
  simp only [one_mul,div_one] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  let d := (scaledGenerator k hk.le n).distance p.1
  have hD : (d:ℂ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 from ne_of_gt ((hR.trans_le hp.1).trans_le
      ((scaledGenerator k hk.le n).distance_ge (hR.trans_le hp.1).le)))
  have hz := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1.1
  have hx := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1.1
  have hph : phase k n p.2 ≠ 0 := Complex.exp_ne_zero _
  change (continuedDistance k hk.le n p.1 p.2/H k n z*
    (H k n z/(H k n p.1*phase k n p.2)))/((d:ℂ)/H k n p.1) =
    continuedDistance k hk.le n p.1 p.2/((d:ℂ)*phase k n p.2)
  field_simp [hD,hz,hx,hph] <;> ring

theorem joint_J_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => Jplus k n (shifted p.2 p.1)/H k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 (2*(n:ℂ)*(k:ℂ))) := by
  have h := (joint_H1_over_H hk hn B).mul (joint_J_factor hk hn B)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [] with p
  unfold Jplus
  ring

theorem joint_J_scaled {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => Jplus k n (shifted p.2 p.1) /
      (((scaledGenerator k hk.le n).distance p.1:ℂ)*phase k n p.2))
      (tailFilter B) (𝓝 (2*(n:ℂ)*(k:ℂ))) := by
  have h := ((joint_J_over_H hk hn B).mul (joint_H_normalized hk hn hB)).div
    ((real_distance_over_H hk hn).comp (tailFilter_fst B)) one_ne_zero
  simp only [mul_one,div_one] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  let d := (scaledGenerator k hk.le n).distance p.1
  have hD : (d:ℂ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 from ne_of_gt ((hR.trans_le hp.1).trans_le
      ((scaledGenerator k hk.le n).distance_ge (hR.trans_le hp.1).le)))
  have hz := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1.1
  have hx := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1.1
  have hph : phase k n p.2 ≠ 0 := Complex.exp_ne_zero _
  change (Jplus k n z/H k n z*(H k n z/(H k n p.1*phase k n p.2)))/((d:ℂ)/H k n p.1) =
    Jplus k n z/((d:ℂ)*phase k n p.2)
  field_simp [hD,hz,hx,hph] <;> ring

theorem joint_scaled_weight {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (c : ℂ) :
    Tendsto (fun p : ℝ × ℝ => (((scaledGenerator k hk.le n).distance p.1:ℂ)^3 *
      (phase k n p.2)^3)*(P k n c (shifted p.2 p.1)*Jplus k n (shifted p.2 p.1)))
      (tailFilter B) (𝓝 (inverseFourth k n c*(2*(n:ℂ)*(k:ℂ)))) := by
  have h := ((joint_proper4_P hk hn B c).mul (joint_J_scaled hk hn hB)).div
    ((joint_distance_normalized hk hn hB).pow 4) (by norm_num)
  simp only [one_pow,div_one] at h
  apply h.congr'
  have hnz := (joint_distance_normalized hk hn hB).eventually_ne one_ne_zero
  filter_upwards [hnz,tail_eventually B 1] with p hp hp1
  let z := shifted p.2 p.1
  let d := (scaledGenerator k hk.le n).distance p.1
  let w := continuedDistance k hk.le n p.1 p.2
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast
    (show d ≠ 0 from ne_of_gt ((zero_lt_one.trans_le hp1.1).trans_le
      ((scaledGenerator k hk.le n).distance_ge (by linarith : 0 ≤ p.1))))
  have hph : phase k n p.2 ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := (div_ne_zero_iff.mp hp).1
  change (w^4*P k n c z*(Jplus k n z/((d:ℂ)*phase k n p.2)))/
    (w/((d:ℂ)*phase k n p.2))^4 = ((d:ℂ)^3*(phase k n p.2)^3)*(P k n c z*Jplus k n z)
  field_simp [hd,hw,hph] <;> ring

end M15.Normalized.ComplexGeometry
