import M15_V590K_UniformDirection
import M15_V590I_DistanceError
import M15_V590R_LogPeriodCriterion

/-! The actual inverse-fourth coefficient, uniformly on every bounded
strip of the complex generator. This uses the entire Eulerian profile,
not a replacement by a pure inverse-fourth model. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem joint_sinh_inv {k : ℝ} (hk : 0 < k) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (Complex.sinh ((k:ℂ)*shifted p.2 p.1))⁻¹)
      (tailFilter B) (𝓝 0) := by
  have h₁ := joint_exp_neg hk B
  have h₂ := joint_exp_neg (show 0 < 2*k by positivity) B
  push_cast at h₂
  have h := (h₁.const_mul (2:ℂ)).div
    ((tendsto_const_nhds (x:=(1:ℂ))).sub h₂) (by norm_num)
  simp only [mul_zero,sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards [] with p
  let z := shifted p.2 p.1
  have he : Complex.exp ((k:ℂ)*z)*Complex.exp (-(k:ℂ)*z)=1 := by
    rw [← Complex.exp_add,show (k:ℂ)*z+-(k:ℂ)*z=0 by ring,Complex.exp_zero]
  have he₂ : Complex.exp (-((2:ℂ)*(k:ℂ))*z)=Complex.exp (-(k:ℂ)*z)^2 := by
    rw [pow_two,← Complex.exp_add]; congr 1; ring
  change 2*Complex.exp (-(k:ℂ)*z)/(1-Complex.exp (-(2*(k:ℂ))*z)) =
    (Complex.sinh ((k:ℂ)*z))⁻¹
  rw [he₂,Complex.sinh]
  have he' : 1-Complex.exp (-(k:ℂ)*z)^2 =
      (Complex.exp ((k:ℂ)*z)-Complex.exp (-(k:ℂ)*z))*Complex.exp (-(k:ℂ)*z) := by
    rw [sub_mul,he,pow_two]
  rw [he',div_eq_mul_inv,mul_inv_rev]
  rw [show (2*Complex.exp (-(k:ℂ)*z))*((Complex.exp (-(k:ℂ)*z))⁻¹*
      (Complex.exp ((k:ℂ)*z)-Complex.exp (-(k:ℂ)*z))⁻¹) =
      2*(Complex.exp ((k:ℂ)*z)-Complex.exp (-(k:ℂ)*z))⁻¹ by
        rw [mul_assoc,← mul_assoc (Complex.exp (-(k:ℂ)*z)),mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]]
  rw [neg_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]

theorem joint_L1_limit {k : ℝ} (hk : 0 < k) (n : ℕ) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => L1 k n (shifted p.2 p.1)) (tailFilter B) (𝓝 0) := by
  have h := (((joint_inv_shift B).pow 2).const_mul ((n:ℂ)-1)).sub
    (((joint_sinh_inv hk B).pow 2).const_mul ((n:ℂ)*(k:ℂ)^2))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_self] at h
  apply h.congr'
  filter_upwards [] with p
  simp only [L1,div_eq_mul_inv,inv_pow]

theorem joint_F_inv {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (F k n (shifted p.2 p.1))⁻¹) (tailFilter B) (𝓝 0) := by
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B})))
  filter_upwards [tail_eventually B R] with p hp
  have hF := (h (shifted p.2 p.1) (by simpa [shifted_re] using hp.1)
    (by simpa [shifted_im] using hp.2)).2.2.1
  have hZ : p.1 ≤ ‖shifted p.2 p.1‖ := by
    simpa [shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans
      (Complex.abs_re_le_norm _)
  rw [norm_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le (hR.trans_le hp.1) (hZ.trans hF))
    (hR.trans_le hp.1)).mpr (hZ.trans hF)

theorem joint_H_over_F2 {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H k n (shifted p.2 p.1)/F k n (shifted p.2 p.1)^2)
      (tailFilter B) (𝓝 (1/2:ℂ)) := by
  have hh := ((joint_F_inv hk hn B).pow 2).add (tendsto_const_nhds (x:=(1/2:ℂ)))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
  apply hh.congr'
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  have hF := (h (shifted p.2 p.1) (by simpa [shifted_re] using hp.1)
    (by simpa [shifted_im] using hp.2)).2.2.1
  have hZ : p.1 ≤ ‖shifted p.2 p.1‖ := by
    simpa [shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans
      (Complex.abs_re_le_norm _)
  have hnz : F k n (shifted p.2 p.1) ≠ 0 := norm_pos_iff.mp
    ((hR.trans_le hp.1).trans_le (hZ.trans hF))
  rw [H_eq_F]
  field_simp [hnz] <;> ring <;> simp

theorem joint_S_over_H1sq {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => S k n (shifted p.2 p.1)/H1 k n (shifted p.2 p.1)^2)
      (tailFilter B) (𝓝 1) := by
  have hh := ((joint_H1_inv hk hn B).pow 2).add (tendsto_const_nhds (x:=(1:ℂ)))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
  apply hh.congr'
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  have hnz : H1 k n (shifted p.2 p.1) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (h _ (by simpa [shifted_re] using hp.1)
      (by simpa [shifted_im] using hp.2)).2.1)
  rw [S]
  field_simp [hnz]

theorem joint_H1_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H1 k n (shifted p.2 p.1)/H k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 (2*(n:ℂ)*(k:ℂ))) := by
  have hh := (joint_L_limit hk n B).div (joint_H_over_F2 hk hn B) (by norm_num)
  rw [show (n:ℂ)*(k:ℂ)/(1/2)=2*(n:ℂ)*(k:ℂ) by ring] at hh
  apply hh.congr'
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hZ : p.1 ≤ ‖z‖ := by
    simpa [z,shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans
      (Complex.abs_re_le_norm _)
  have hz : z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le hZ)
  have h' := h z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hs : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h'.2.2.2.2.1)
  change L k n z/(H k n z/F k n z^2)=H1 k n z/H k n z
  rw [H1_eq_log hk.ne' n hz hs,div_div_eq_mul_div,mul_comm]

theorem joint_H2_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H2 k n (shifted p.2 p.1)/H k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 ((2*(n:ℂ)*(k:ℂ))^2)) := by
  have hh := ((((joint_L_limit hk n B).pow 2).const_mul (2:ℂ)).add (joint_L1_limit hk n B)).div
    (joint_H_over_F2 hk hn B) (by norm_num)
  rw [show (2*((n:ℂ)*(k:ℂ))^2+0)/(1/2)=(2*(n:ℂ)*(k:ℂ))^2 by ring] at hh
  apply hh.congr'
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hZ : p.1 ≤ ‖z‖ := by
    simpa [z,shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans
      (Complex.abs_re_le_norm _)
  have hz : z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le hZ)
  have h' := h z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hs : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h'.2.2.2.2.1)
  change (2*L k n z^2+L1 k n z)/(H k n z/F k n z^2)=H2 k n z/H k n z
  rw [H2_eq_log hk.ne' n hz hs,div_div_eq_mul_div,mul_comm]

theorem joint_S_over_Hsq {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => S k n (shifted p.2 p.1)/H k n (shifted p.2 p.1)^2)
      (tailFilter B) (𝓝 ((2*(n:ℂ)*(k:ℂ))^2)) := by
  have h := (joint_S_over_H1sq hk hn B).mul ((joint_H1_over_H hk hn B).pow 2)
  simp only [one_mul] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have h' := hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hnz : H1 k n z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h'.2.1)
  change S k n z/H1 k n z^2*(H1 k n z/H k n z)^2=S k n z/H k n z^2
  rw [div_pow]
  field_simp [hnz,h'.1.1]

def inverseFourth (k : ℝ) (n : ℕ) (c : ℂ) : ℂ :=
  (1-2*c)/(2*(n:ℂ)*(k:ℂ))^2

theorem joint_radius4_V {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H k n (shifted p.2 p.1)^4*V k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 ((2*(n:ℂ)*(k:ℂ))^2)⁻¹) := by
  have hne : (2*(n:ℂ)*(k:ℂ))^2 ≠ 0 := by
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) (by exact_mod_cast hk.ne'))
  have h := (joint_H2_over_H hk hn B).div ((joint_S_over_Hsq hk hn B).pow 2) (pow_ne_zero _ hne)
  rw [show (2*(n:ℂ)*(k:ℂ))^2 / ((2*(n:ℂ)*(k:ℂ))^2)^2 = ((2*(n:ℂ)*(k:ℂ))^2)⁻¹ by field_simp [hne] <;> ring] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hr := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  change H2 k n z/H k n z/(S k n z/H k n z^2)^2=H k n z^4*V k n z
  unfold V
  field_simp [hr.1,hr.2] <;> ring

theorem joint_radius4_K {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H k n (shifted p.2 p.1)^4*K k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 ((2*(n:ℂ)*(k:ℂ))^2)⁻¹) := by
  have hne : (2*(n:ℂ)*(k:ℂ))^2 ≠ 0 := by
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) (by exact_mod_cast hk.ne'))
  have h := (joint_S_over_Hsq hk hn B).inv₀ hne
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hr := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  change (S k n z/H k n z^2)⁻¹=H k n z^4*K k n z
  unfold K
  field_simp [hr.1,hr.2] <;> ring

theorem joint_radius4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    Tendsto (fun p : ℝ × ℝ => H k n (shifted p.2 p.1)^4*P k n c (shifted p.2 p.1))
      (tailFilter B) (𝓝 (inverseFourth k n c)) := by
  have v := joint_radius4_V hk hn B
  have w := ((v.const_mul (4:ℂ)).sub ((joint_radius4_K hk hn B).const_mul (2:ℂ))).const_mul c
  have h := v.sub w
  convert h using 1
  · ext p
    simp only [P,W]
    ring
  · unfold inverseFourth
    ring

theorem inverseFourth_ne_iff {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    inverseFourth k n c ≠ 0 ↔ c ≠ 1/2 := by
  unfold inverseFourth
  have hne : (2*(n:ℂ)*(k:ℂ))^2 ≠ 0 := by
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) (by exact_mod_cast hk.ne'))
  rw [div_ne_zero_iff]
  constructor
  · rintro ⟨h,_⟩ he
    apply h
    rw [he]
    ring
  · intro h
    refine ⟨?_,hne⟩
    intro he
    apply h
    linear_combination -he/2

end M15.Normalized.ComplexGeometry
