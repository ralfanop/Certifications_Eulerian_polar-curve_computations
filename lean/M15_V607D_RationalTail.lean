import M15_V607D_FlatScale

noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem stripFlat_sinh_inv {k : ℝ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => (Complex.sinh ((k:ℂ)*shifted p.2 p.1))⁻¹) := by
  have he := stripFlat_exp (show 0 < 2*k by positivity) hB
  push_cast at he
  have ht := ((tendsto_const_nhds (x:=(1:ℂ))).sub he.tendsto).inv₀ (by norm_num)
  have hf := (stripFlat_exp hk hB).const_mul 2 |>.mul_limit ht
  apply hf.congr
  filter_upwards [] with p
  let z := shifted p.2 p.1
  have he' : Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp (-(k:ℂ)*z) := by rw [← Complex.exp_add]; congr 1; ring
  have hs : Complex.sinh ((k:ℂ)*z) =
      Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z))/2 := by
    rw [Complex.sinh,mul_sub,mul_one,he',neg_mul]
  change 2*Complex.exp (-(k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z))⁻¹ = _
  rw [hs,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_inv_rev]
  have hinv : (Complex.exp ((k:ℂ)*z))⁻¹=Complex.exp (-(k:ℂ)*z) := by
    rw [← Complex.exp_neg,neg_mul]
  rw [hinv]
  ring

theorem stripFlat_F_inv {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => (F k n (shifted p.2 p.1))⁻¹) := by
  have hf := (stripFlat_sinh_inv hk hB).const_mul (k:ℂ)
  have hn' : n = (n-1)+1 := by omega
  have hp : StripFlat B (fun p => ((k:ℂ)*(Complex.sinh ((k:ℂ)*shifted p.2 p.1))⁻¹)^n) := by
    rw [hn']
    exact hf.pow_succ _
  apply (hp.shift (n-1)).congr
  filter_upwards [tail_eventually B 1] with p hp
  let z := shifted p.2 p.1
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z,shifted_re] at this; linarith [hp.1]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  change z^(n-1)*((k:ℂ)*(Complex.sinh ((k:ℂ)*z))⁻¹)^n=(F k n z)⁻¹
  rw [F,sinhc_formula (mul_ne_zero hk' hz),mul_inv_rev,← inv_pow,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow,mul_pow,mul_pow]
  have hzpow : z^n=z^(n-1)*z := by rw [← pow_succ, ← hn']
  rw [hzpow]
  have he : z*z⁻¹=1 := mul_inv_cancel₀ hz
  linear_combination - (z^(n-1)*(k:ℂ)^n*(Complex.sinh ((k:ℂ)*z))⁻¹^n) * he

def ellGerm (k : ℝ) (n : ℕ) (u : ℂ) : ℂ := (n:ℂ)*(k:ℂ)-((n:ℂ)-1)*u

theorem germ_L_limit (k : ℝ) (n : ℕ) (B : ℝ) :
    Tendsto (fun p => ellGerm k n (shifted p.2 p.1)⁻¹) (tailFilter B) (𝓝 ((n:ℂ)*(k:ℂ))) := by
  simpa [ellGerm] using tendsto_const_nhds.sub ((joint_inv_shift B).const_mul ((n:ℂ)-1))

theorem stripFlat_L {k : ℝ} (hk : 0 < k) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => L k n (shifted p.2 p.1)-ellGerm k n (shifted p.2 p.1)⁻¹) := by
  apply (((stripFlat_exp hk hB).mul_limit (joint_sinh_inv hk B)).const_mul ((n:ℂ)*(k:ℂ))).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk (n:=1) (by decide) B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hs : Complex.sinh ((k:ℂ)*z) ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans_le (hreg z (by simpa [z,shifted_re] using hp.1)
      (by simpa [z,shifted_im] using hp.2)).2.2.2.2.1)
  change (n:ℂ)*(k:ℂ)*(Complex.exp (-(k:ℂ)*z)*(Complex.sinh ((k:ℂ)*z))⁻¹) = _
  change _ = L k n z-ellGerm k n z⁻¹
  rw [show -(k:ℂ)*z = -((k:ℂ)*z) by ring]
  have hc := cosh_sub_sinh ((k:ℂ)*z)
  unfold L ellGerm
  field_simp [hs]
  <;> linear_combination -((n:ℂ)*(k:ℂ))*hc

theorem stripFlat_L1 {k : ℝ} (hk : 0 < k) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => L1 k n (shifted p.2 p.1)-((n:ℂ)-1)*((shifted p.2 p.1)⁻¹)^2) := by
  have hf := ((stripFlat_sinh_inv hk hB).pow_succ 1).const_mul (-(n:ℂ)*(k:ℂ)^2)
  apply hf.congr
  filter_upwards [] with p
  simp only [L1,div_eq_mul_inv,inv_pow]
  ring

theorem stripFlat_HF {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => H k n (shifted p.2 p.1)/F k n (shifted p.2 p.1)^2-1/2) := by
  apply ((stripFlat_F_inv hk hn hB).pow_succ 1).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hZ : p.1 ≤ ‖z‖ := by
    simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hf : F k n z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le
    (hZ.trans (hreg z (by simpa [z,shifted_re] using hp.1)
      (by simpa [z,shifted_im] using hp.2)).2.2.1))
  change (F k n z)⁻¹ ^ (1+1) = H k n z/F k n z^2-1/2
  rw [H_eq_F]
  field_simp [hf]
  <;> ring

def potentialGerm (k : ℝ) (n : ℕ) (c u : ℂ) : ℂ :=
    (1-2*c)/(4*ellGerm k n u^2) +
      (1-4*c)*((n:ℂ)-1)*u^2/(8*ellGerm k n u^4)

theorem potentialGerm_zero {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    potentialGerm k n c 0 = inverseFourth k n c := by
  unfold potentialGerm ellGerm inverseFourth
  have ha : (n:ℂ)*(k:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero]
  field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne',show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne']
  <;> ring
  <;> simp

theorem potentialGerm_analytic {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    AnalyticAt ℂ (potentialGerm k n c) 0 := by
  have he : ellGerm k n 0 ≠ 0 := by
    simp [ellGerm,show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne',show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne']
  have hL : AnalyticAt ℂ (ellGerm k n) 0 := by unfold ellGerm; fun_prop
  unfold potentialGerm
  exact (analyticAt_const.div (analyticAt_const.mul (hL.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ he))).add
    (((analyticAt_const.mul (analyticAt_id.pow 2))).div
      (analyticAt_const.mul (hL.pow 4)) (mul_ne_zero (by norm_num) (pow_ne_zero _ he)))

end M15.Normalized.ComplexGeometry
