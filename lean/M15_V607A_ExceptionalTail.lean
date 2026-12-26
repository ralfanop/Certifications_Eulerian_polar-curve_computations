import M15_V590T_MonodromyAudit
import M15_V590Q_FreeLaurent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem half_coupled_potential (k : ℝ) (n : ℕ) (z : ℂ) :
    P k n (1/2) z = K k n z - V k n z := by
  unfold P W
  ring

theorem half_coupled_numerator {k : ℝ} {n : ℕ} {z : ℂ}
    (hz : z ∈ regular k n) :
    P k n (1/2) z = (S k n z-H k n z*H2 k n z)/(H k n z^2*S k n z^2) := by
  rw [half_coupled_potential]
  unfold K V
  field_simp [hz.1,hz.2]; ring

theorem first_order_F {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    F k 1 z = Complex.sinh ((k:ℂ)*z)/(k:ℂ) := by
  by_cases hz : z=0
  · simp [hz,F]
  · have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    rw [F,pow_one,sinhc_formula (mul_ne_zero hkc hz)]
    field_simp [hkc,hz]; ring

theorem first_order_H {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    H k 1 z = 1 + Complex.sinh ((k:ℂ)*z)^2/(2*(k:ℂ)^2) := by
  rw [H_eq_F,first_order_F hk]
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp [hkc]; ring

theorem first_order_H1 {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    H1 k 1 z = Complex.sinh ((k:ℂ)*z)*Complex.cosh ((k:ℂ)*z)/(k:ℂ) := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hd : HasDerivAt (fun w : ℂ => (k:ℂ)*w) (k:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (k:ℂ)
  have h := ((hd.csinh.pow 2).div_const (2*(k:ℂ)^2)).const_add (1:ℂ)
  rw [H1,funext (first_order_H hk),h.deriv]
  field_simp [hkc]; ring

theorem first_order_H2 {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    H2 k 1 z = 1+4*(k:ℂ)^2*(H k 1 z-1) := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hd : HasDerivAt (fun w : ℂ => (k:ℂ)*w) (k:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (k:ℂ)
  have h := (hd.csinh.mul hd.ccosh).div_const (k:ℂ)
  rw [H2,funext (first_order_H1 hk),h.deriv,first_order_H hk]
  field_simp [hkc]
  have he : Complex.cosh ((k:ℂ)*z)^2 = 1+Complex.sinh ((k:ℂ)*z)^2 := by
    linear_combination Complex.cosh_sq_sub_sinh_sq ((k:ℂ)*z)
  ring_nf
  rw [he]
  ring

theorem first_order_H1_sq {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    H1 k 1 z^2=2*(H k 1 z-1)+4*(k:ℂ)^2*(H k 1 z-1)^2 := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  rw [first_order_H1 hk,first_order_H hk]
  field_simp [hkc]
  have he : Complex.cosh ((k:ℂ)*z)^2 = 1+Complex.sinh ((k:ℂ)*z)^2 := by
    linear_combination Complex.cosh_sq_sub_sinh_sq ((k:ℂ)*z)
  ring_nf
  rw [he]
  ring

theorem first_order_half_numerator {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    S k 1 z-H k 1 z*H2 k 1 z =
    (1-4*(k:ℂ)^2)*(H k 1 z-1) := by
  rw [S,first_order_H1_sq hk,first_order_H2 hk]
  ring

theorem first_order_half_potential {k : ℝ} (hk : k ≠ 0) {z : ℂ}
    (hz : z ∈ regular k 1) :
    P k 1 (1/2) z =
      (1-4*(k:ℂ)^2)*(H k 1 z-1)/(H k 1 z^2*S k 1 z^2) := by
  rw [half_coupled_numerator hz,first_order_half_numerator hk]

theorem first_order_half_potential_nonzero {k : ℝ} (hk : 0 < k)
    (hneq : k ≠ 1/2) {z : ℂ} (hz : z ∈ regular k 1) (hH : H k 1 z ≠ 1) :
    P k 1 (1/2) z ≠ 0 := by
  rw [first_order_half_potential hk.ne' hz]
  apply div_ne_zero
  · apply mul_ne_zero _ (sub_ne_zero.mpr hH)
    intro h
    have hreal : 1-4*k^2=0 := by exact_mod_cast h
    have : k=1/2 := by nlinarith [sq_nonneg (k-1/2)]
    exact hneq this
  · exact mul_ne_zero (pow_ne_zero _ hz.1) (pow_ne_zero _ hz.2)

theorem first_order_half_radius5_limit {k : ℝ} (hk : 0 < k) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => H k 1 (shifted p.2 p.1)^5*P k 1 (1/2) (shifted p.2 p.1))
      (tailFilter B) (𝓝 ((1-4*(k:ℂ)^2)/(2*(k:ℂ))^4)) := by
  have hden : (2*(k:ℂ))^2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne'))
  have hs := joint_S_over_Hsq hk (by decide : 0 < (1:ℕ)) B
  simp only [Nat.cast_one,mul_one] at hs
  have hH : Tendsto (fun p : ℝ × ℝ => (H k 1 (shifted p.2 p.1))⁻¹) (tailFilter B) (𝓝 0) := by
    have hf := (joint_F_inv hk (by decide : 0 < (1:ℕ)) B).pow 2
    have hh := hf.div (joint_H_over_F2 hk (by decide : 0 < (1:ℕ)) B) (by norm_num)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hh
    apply hh.congr'
    obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk (by decide : 0 < (1:ℕ)) B
    filter_upwards [tail_eventually B R] with p hp
    let z := shifted p.2 p.1
    have hr := hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
    have hZ : p.1 ≤ ‖z‖ := by
      simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have hf0 : F k 1 z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le (hZ.trans hr.2.2.1))
    change ((F k 1 z)⁻¹)^2 / (H k 1 z/F k 1 z^2) = (H k 1 z)⁻¹
    field_simp [hf0,hr.1.1]
  have h := (((tendsto_const_nhds (x:=(1:ℂ))).sub hH).const_mul (1-4*(k:ℂ)^2)).div
    (hs.pow 2) (pow_ne_zero _ hden)
  simp only [sub_zero,mul_one] at h
  rw [show ((2*(k:ℂ))^2)^2=(2*(k:ℂ))^4 by ring] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk (by decide : 0 < (1:ℕ)) B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz := (hreg z (by simpa [z,shifted_re] using hp.1)
    (by simpa [z,shifted_im] using hp.2)).1
  change (1-4*(k:ℂ)^2)*(1-(H k 1 z)⁻¹)/(S k 1 z/H k 1 z^2)^2=_
  rw [first_order_half_potential hk.ne' hz]
  field_simp [hz.1,hz.2]
 ; ring

theorem first_order_normalized_scale : scale 1 = 1/2 := by
  norm_num [scale]

theorem first_order_normalized_free (z : ℂ) : normalizedP 1 (1/2) z=0 := by
  rw [normalizedP, first_order_normalized_scale]
  exact ellis_P_half z

theorem half_coupled_log_numerator {k : ℝ} (hk : k ≠ 0) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    S k n z-H k n z*H2 k n z =
    1-F k n z^2*(2*L k n z^2+L1 k n z)-F k n z^4*L1 k n z/2 := by
  rw [S,H1_eq_log hk n hz hs,H2_eq_log hk n hz hs,H_eq_F]
  ring

theorem joint_shift_exp_neg {k : ℝ} (hk : 0 < k) {B : ℝ} (_hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1*Complex.exp (-(k:ℂ)*shifted p.2 p.1))
      (tailFilter B) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun x : ℝ => x*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hh := (h.const_mul (2:ℝ)).comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  simp only [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [tail_eventually B (max B 1)] with p hp
  rw [norm_mul,Complex.norm_exp]
  have hRe : (-(k:ℂ)*shifted p.2 p.1).re = -k*p.1 := by simp [Complex.mul_re,shifted_re,shifted_im]
  rw [hRe]
  have hx : 0 ≤ p.1 := (zero_le_one.trans (le_max_right B 1)).trans hp.1
  have hnorm := Complex.norm_le_abs_re_add_abs_im (shifted p.2 p.1)
  rw [shifted_re,shifted_im,abs_of_nonneg hx] at hnorm
  have hB' : B ≤ p.1 := (le_max_left B 1).trans hp.1
  have he : ‖shifted p.2 p.1‖ ≤ 2*p.1 := by linarith [hp.2]
  simpa [Function.comp_def,mul_assoc] using mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

theorem joint_shift_sinh_inv {k : ℝ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1 / Complex.sinh ((k:ℂ)*shifted p.2 p.1)) (tailFilter B) (𝓝 0) := by
  have h := ((joint_shift_exp_neg hk hB).const_mul (2:ℂ)).div
    ((tendsto_const_nhds (x:=(1:ℂ))).sub (joint_exp_neg (show 0 < 2*k by positivity) B))
    (by norm_num)
  push_cast at h
  simp only [mul_zero,sub_zero,zero_div] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hs := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hs)
  have he : Complex.exp (-(2*(k:ℂ))*z) = Complex.exp (-(k:ℂ)*z)^2 := by
    rw [pow_two,← Complex.exp_add]
    congr 1
    ring
  have he' : (1-Complex.exp (-(k:ℂ)*z)^2) = 2*Complex.sinh ((k:ℂ)*z)*Complex.exp (-(k:ℂ)*z) := by
    rw [Complex.sinh,← neg_mul]
    have hv : Complex.exp ((k:ℂ)*z)*Complex.exp (-(k:ℂ)*z)=1 := by
      rw [← Complex.exp_add,show (k:ℂ)*z+ -(k:ℂ)*z=0 by ring,Complex.exp_zero]
    linear_combination -hv
  change 2*(z*Complex.exp (-(k:ℂ)*z))/(1-Complex.exp (-(2*(k:ℂ))*z))=z/Complex.sinh ((k:ℂ)*z)
  rw [he,he']
  field_simp [hs0,Complex.exp_ne_zero _]
  ring

theorem joint_shift_over_F {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1 / F k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 0) := by
  have h := ((joint_shift_sinh_inv hk hB).const_mul (k:ℂ)).pow n
  simp only [mul_zero,zero_pow hn.ne'] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [z,shifted_re] at h
    linarith
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hs)
  change ((k:ℂ)*(z/Complex.sinh ((k:ℂ)*z)))^n=z/F k n z
  rw [F,sinhc_formula (mul_ne_zero hk0 hz),div_mul_eq_div_div,div_self hz,one_div,← inv_pow,inv_div,← mul_div_assoc]

theorem joint_shift2_L1 {k : ℝ} (hk : 0 < k) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1^2*L1 k n (shifted p.2 p.1))
      (tailFilter B) (𝓝 ((n:ℂ)-1)) := by
  have h := (tendsto_const_nhds (x:=(n:ℂ)-1)).sub (((joint_shift_sinh_inv hk hB).pow 2).const_mul ((n:ℂ)*(k:ℂ)^2))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [z,shifted_re] at h
    linarith
  have hs := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hs)
  change (n:ℂ)-1-(n:ℂ)*(k:ℂ)^2*(z/Complex.sinh ((k:ℂ)*z))^2=z^2*L1 k n z
  unfold L1
  field_simp [hz,hs0]
  ring

/-- At the exceptional coupling, the first surviving inverse-fourth
tail is reduced by two powers of the generator coordinate. -/
theorem half_radius4_shift2_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1^2*H k n (shifted p.2 p.1)^4*
      P k n (1/2) (shifted p.2 p.1)) (tailFilter B)
      (𝓝 (-2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4)) := by
  have hF := joint_F_inv hk hn B
  have hZF := joint_shift_over_F hk hn hB
  have hLF := ((joint_L_limit hk n B).pow 2).const_mul (2:ℂ) |>.add (joint_L1_limit hk n B)
  simp only [add_zero] at hLF
  have hZ2F := hZF.pow 2
  have hN := (((hZ2F.mul (hF.pow 2)).sub (hZ2F.mul hLF)).sub
    ((joint_shift2_L1 hk n hB).div_const (2:ℂ)))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,zero_sub] at hN
  have hD := ((joint_H_over_F2 hk hn B).pow 2).mul ((joint_S_over_Hsq hk hn B).pow 2)
  have hA : (2*(n:ℂ)*(k:ℂ)) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) (by exact_mod_cast hk.ne')
  have h := hN.div hD (mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ hA)))
  rw [show -(((n:ℂ)-1)/2)/((1/2:ℂ)^2*((2*(n:ℂ)*(k:ℂ))^2)^2)=
    -2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4 by field_simp [hA]; ring] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hr := hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hZ : p.1 ≤ ‖z‖ := by simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hz : z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le hZ)
  have hf : F k n z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le (hZ.trans hr.2.2.1))
  have hs : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr.2.2.2.2.1)
  change (((z/F k n z)^2*(F k n z)⁻¹^2-(z/F k n z)^2*(2*L k n z^2+L1 k n z))-
      z^2*L1 k n z/2)/((H k n z/F k n z^2)^2*(S k n z/H k n z^2)^2)=
    z^2*H k n z^4*P k n (1/2) z
  rw [half_coupled_numerator hr.1,half_coupled_log_numerator hk.ne' n hz hs]
  have hD' : (H k n z/F k n z^2)^2*(S k n z/H k n z^2)^2 =
      S k n z^2/(F k n z^4*H k n z^2) := by
    rw [div_pow,div_pow]
    field_simp [hf,hr.1.1]
    ring
  have hN' : (z/F k n z)^2*(F k n z)⁻¹^2-(z/F k n z)^2*(2*L k n z^2+L1 k n z)-
      z^2*L1 k n z/2 =
      z^2*(1-F k n z^2*(2*L k n z^2+L1 k n z)-F k n z^4*L1 k n z/2)/(F k n z^4) := by
    rw [div_pow,inv_pow,← one_div]
    field_simp [hf]
    ring
  rw [hD',hN',div_div_eq_mul_div]
  field_simp [hf,hr.1.1,hr.1.2]
  ring

theorem half_radius4_shift2_coefficient_ne {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 < n) :
    -2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4 ≠ 0 := by
  apply div_ne_zero
  · apply mul_ne_zero (by norm_num)
    intro h
    have h' : (n:ℂ)=1 := sub_eq_zero.mp h
    norm_cast at h'
    omega
  · exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast (show n ≠ 0 by omega))) (by exact_mod_cast hk.ne'))

theorem half_coupled_nonzero_tail {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 < n) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ × ℝ in tailFilter B, P k n (1/2) (shifted p.2 p.1) ≠ 0 := by
  have h := (half_radius4_shift2_limit hk (show 0 < n by omega) hB).eventually_ne
    (half_radius4_shift2_coefficient_ne hk hn)
  filter_upwards [h] with p hp
  intro he
  exact hp (by rw [he,mul_zero])


namespace LogGeometry
theorem normalized_first_order_periods {B : ℝ} (g : LogGeometry (scale 1) 1 B) :
    g.deckPeriodSubgroup (1/2) = ⊤ := by
  have h := first_order_normalized_scale
  revert g
  rw [h]
  intro g
  exact g.ellis_deck_subgroup
end LogGeometry

end M15.Normalized.ComplexGeometry
