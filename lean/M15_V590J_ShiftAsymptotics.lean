import M15_V590I_GlobalStrip

/-! Exact complex asymptotic direction of the Eulerian proper-distance
Jacobian on horizontally displaced generator rays. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem tendsto_inv_shift (y : ℝ) :
    Tendsto (fun x : ℝ => (shifted y x)⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [norm_inv]
  have hb : x ≤ ‖shifted y x‖ := by
    simpa only [shifted_re] using (le_abs_self (shifted y x).re).trans (Complex.abs_re_le_norm (shifted y x))
  exact (inv_le_inv₀ (hx.trans_le hb) hx).mpr hb

theorem tendsto_exp_shift_neg {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Tendsto (fun x : ℝ => Complex.exp (-(k:ℂ)*shifted y x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id))
  convert h using 1
  funext x
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,shifted_re,shifted_im]

theorem shifted_ratio_aux (y : ℝ) :
    Tendsto (fun x : ℝ => shifted y x / (x:ℂ)) atTop (𝓝 1) := by
  have h := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul ((y:ℂ)*I)
  have hh := tendsto_const_nhds (x:= (1:ℂ)) |>.add h
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  change 1+(y:ℂ)*I*((x⁻¹:ℝ):ℂ)=_
  unfold shifted
  push_cast
  field_simp [hx0]

theorem shifted_sinh_ratio {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Tendsto (fun x : ℝ => Complex.sinh ((k:ℂ)*shifted y x)/Complex.sinh ((k:ℂ)*(x:ℂ))) atTop
      (𝓝 (Complex.exp ((k:ℂ)*(y:ℂ)*I))) := by
  have h1 := tendsto_exp_shift_neg (show 0 < 2*k by positivity) y
  have h2 := tendsto_exp_shift_neg (show 0 < 2*k by positivity) 0
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero] at h2
  push_cast at h1 h2
  have h := ((tendsto_const_nhds (x:= (1:ℂ))).sub h1).div
      ((tendsto_const_nhds (x:= (1:ℂ))).sub h2) (by norm_num)
  simp only [sub_zero,div_one] at h
  have ht := h.const_mul (Complex.exp ((k:ℂ)*(y:ℂ)*I))
  rw [mul_one] at ht
  apply ht.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk |y|
  filter_upwards [eventually_ge_atTop R] with x hx
  have hsr : Complex.sinh ((k:ℂ)*(x:ℂ)) ≠ 0 := by
    have hr := (hreg (x:ℂ) (by simpa using hx) (by simp)).1
    intro hh; rw [hh,norm_zero] at hr; norm_num at hr
  have hden : 1-Complex.exp (-(2*(k:ℂ))*(x:ℂ)) ≠ 0 := by
    have hh := Complex.exp_ne_zero ((k:ℂ)*(x:ℂ))
    intro he
    have hprod : Complex.exp ((k:ℂ)*(x:ℂ)) * Complex.exp (-(2*(k:ℂ))*(x:ℂ)) =
      Complex.exp (-((k:ℂ)*(x:ℂ))) := by rw [← Complex.exp_add]; ring_nf
    rw [sub_eq_zero.mp he |>.symm, mul_one] at hprod
    apply hsr
    rw [Complex.sinh,hprod,sub_self,zero_div]
  have he (z : ℂ) : Complex.sinh ((k:ℂ)*z) =
      Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z))/2 := by
    unfold Complex.sinh
    have hprod : Complex.exp ((k:ℂ)*z) * Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp (-((k:ℂ)*z)) := by rw [← Complex.exp_add]; ring_nf
    rw [mul_sub,mul_one,hprod]
  rw [he (shifted y x),he (x:ℂ)]
  have hex : Complex.exp ((k:ℂ)*shifted y x)=
      Complex.exp ((k:ℂ)*(x:ℂ))*Complex.exp ((k:ℂ)*(y:ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold shifted; ring
  rw [hex]
  change Complex.exp ((k:ℂ)*(y:ℂ)*I) * ((1-Complex.exp (-(2*(k:ℂ))*shifted y x))/(1-Complex.exp (-(2*(k:ℂ))*(x:ℂ)))) = _
  set a := Complex.exp ((k:ℂ)*(y:ℂ)*I)
  set b := Complex.exp (-(2*(k:ℂ))*shifted y x)
  set c := Complex.exp (-(2*(k:ℂ))*(x:ℂ))
  change 1-c ≠ 0 at hden
  set d := Complex.exp ((k:ℂ)*(x:ℂ))
  have hd : d ≠ 0 := Complex.exp_ne_zero _
  field_simp [hden,hd]
  ring

theorem shifted_F_ratio {k : ℝ} (hk : 0 < k) (n : ℕ) (y : ℝ) :
    Tendsto (fun x : ℝ => F k n (shifted y x)/F k n x) atTop
      (𝓝 (Complex.exp ((k:ℂ)*(y:ℂ)*I)^n)) := by
  have hs := shifted_sinh_ratio hk y
  have hz := shifted_ratio_aux y
  have ht := hz.mul ((hs.div hz one_ne_zero).pow n)
  simp only [div_one,one_mul] at ht
  apply ht.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk |y|
  filter_upwards [eventually_ge_atTop R] with x hx
  have hxpos := hR.trans_le hx
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hz0 : shifted y x ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    rw [shifted_re,Complex.zero_re] at this
    linarith
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs0 : Complex.sinh ((k:ℂ)*(x:ℂ)) ≠ 0 := by
    have hh := (hreg (x:ℂ) (by simpa using hx) (by simp)).1
    intro he; rw [he,norm_zero] at hh; norm_num at hh
  unfold F
  rw [sinhc_formula (mul_ne_zero hk0 hz0),sinhc_formula (mul_ne_zero hk0 hx0)]
  change (shifted y x/(x:ℂ))*((Complex.sinh ((k:ℂ)*shifted y x)/Complex.sinh ((k:ℂ)*(x:ℂ)))/(shifted y x/(x:ℂ)))^n = _
  have he : (Complex.sinh ((k:ℂ)*shifted y x)/Complex.sinh ((k:ℂ)*(x:ℂ)))/(shifted y x/(x:ℂ)) =
      (Complex.sinh ((k:ℂ)*shifted y x)/((k:ℂ)*shifted y x))/
        (Complex.sinh ((k:ℂ)*(x:ℂ))/((k:ℂ)*(x:ℂ))) := by
    field_simp [hx0,hz0,hk0,hs0] <;> ring
  rw [he,div_pow]
  field_simp [hx0,hk0,hs0]
  <;> ring

theorem shifted_cosh_ratio {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Tendsto (fun x : ℝ => Complex.cosh ((k:ℂ)*shifted y x)/Complex.sinh ((k:ℂ)*shifted y x)) atTop (𝓝 1) := by
  have he := tendsto_exp_shift_neg (show 0 < 2*k by positivity) y
  push_cast at he
  have ht := ((tendsto_const_nhds (x:=(1:ℂ))).add he).div
    ((tendsto_const_nhds (x:=(1:ℂ))).sub he) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [] with x
  let z := shifted y x
  change (1+Complex.exp (-(2*(k:ℂ))*z))/(1-Complex.exp (-(2*(k:ℂ))*z)) =
    Complex.cosh ((k:ℂ)*z)/Complex.sinh ((k:ℂ)*z)
  have hprod : Complex.exp ((k:ℂ)*z) * Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp (-((k:ℂ)*z)) := by rw [← Complex.exp_add]; ring_nf
  unfold Complex.cosh Complex.sinh
  rw [← hprod]
  have h₁ : Complex.exp ((k:ℂ)*z)+Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z) = Complex.exp ((k:ℂ)*z)*(1+Complex.exp (-(2*(k:ℂ))*z)) := by ring
  have h₂ : Complex.exp ((k:ℂ)*z)-Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z) = Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z)) := by ring
  rw [h₁,h₂]
  -- after factoring the nonzero exponential, the identity holds even when sinh is zero
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem shifted_L_limit {k : ℝ} (hk : 0 < k) (n : ℕ) (y : ℝ) :
    Tendsto (fun x : ℝ => L k n (shifted y x)) atTop (𝓝 ((n:ℂ)*(k:ℂ))) := by
  have h1 := (tendsto_inv_shift y).const_mul (1-(n:ℂ))
  have h2 := (shifted_cosh_ratio hk y).const_mul ((n:ℂ)*(k:ℂ))
  have ht := h1.add h2
  simp only [mul_zero,mul_one,zero_add] at ht
  apply ht.congr'
  filter_upwards [] with x
  simp only [L,div_eq_mul_inv]
  ring

theorem shifted_H1_ratio {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Tendsto (fun x : ℝ => H1 k n (shifted y x)/H1 k n x) atTop
      (𝓝 ((Complex.exp ((k:ℂ)*(y:ℂ)*I)^n)^2)) := by
  have hN : (n:ℂ)*(k:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  have h0 := shifted_L_limit hk n 0
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero] at h0
  have ht := ((shifted_F_ratio hk n y).pow 2).mul ((shifted_L_limit hk n y).div h0 hN)
  rw [div_self hN,mul_one] at ht
  apply ht.congr'
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk |y|
  filter_upwards [eventually_ge_atTop R] with x hx
  have hxpos := hR.trans_le hx
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hz0 : shifted y x ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    rw [shifted_re,Complex.zero_re] at this
    linarith
  have hs (z : ℂ) (hz : R ≤ z.re) (hy : |z.im| ≤ |y|) :
      Complex.sinh ((k:ℂ)*z) ≠ 0 := by
    have hh := (hreg z hz hy).1
    intro he; rw [he,norm_zero] at hh; norm_num at hh
  rw [H1_eq_log hk.ne' n hz0 (hs _ (by simpa [shifted_re] using hx) (by simp [shifted_im])),
      H1_eq_log hk.ne' n hx0 (hs _ (by simpa using hx) (by simp))]
  change (F k n (shifted y x)/F k n x)^2*
    (L k n (shifted y x)/L k n x) = _
  rw [div_pow,div_mul_div_comm]

theorem H1_inv_shift_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Tendsto (fun x : ℝ => (H1 k n (shifted y x))⁻¹) atTop (𝓝 0) := by
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn |y|
  have hA : 0 < (n:ℝ)*k/2 := by positivity
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (1/((n:ℝ)*k/2))
  simp only [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (max R 1)] with x hx
  have hxR := (le_max_left R 1).trans hx
  have hx1 := (le_max_right R 1).trans hx
  have hz := hreg (shifted y x) (by simpa [shifted_re] using hxR) (by simp [shifted_im])
  have hZ : x ≤ ‖shifted y x‖ := by
    simpa only [shifted_re] using (le_abs_self (shifted y x).re).trans (Complex.abs_re_le_norm (shifted y x))
  have hf := hZ.trans hz.2.2.1
  have hF1 : 1 ≤ ‖F k n (shifted y x)‖ := hx1.trans hf
  have hs0 : Complex.sinh ((k:ℂ)*shifted y x) ≠ 0 := by
    have hh := hz.2.2.2.2.1
    intro he; rw [he,norm_zero] at hh; norm_num at hh
  have hzz : shifted y x ≠ 0 := by
    intro hh; have h := congrArg Complex.re hh
    rw [shifted_re,Complex.zero_re] at h; linarith
  rw [norm_inv,H1_eq_log hk.ne' n hzz hs0,norm_mul,norm_pow]
  have hl : (n:ℝ)*k/2 ≤ ‖L k n (shifted y x)‖ := hz.2.2.2.2.2.1
  have hbound : ((n:ℝ)*k/2)*x ≤ ‖F k n (shifted y x)‖^2 * ‖L k n (shifted y x)‖ := by
    calc
      _ ≤ ‖F k n (shifted y x)‖ * ((n:ℝ)*k/2) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf hA.le
      _ ≤ ‖F k n (shifted y x)‖^2 * ‖L k n (shifted y x)‖ :=
        mul_le_mul (by nlinarith) hl hA.le (by positivity)
  rw [one_div,← mul_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hbound) (by positivity)).mpr hbound

theorem Jplus_shift_factor {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Tendsto (fun x : ℝ => T k n (shifted y x)^(1/2:ℂ)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℂ))).add ((H1_inv_shift_limit hk hn y).pow 2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at ht
  have hh := ht.cpow (tendsto_const_nhds (x:=(1/2:ℂ))) (by simp : (1:ℂ) ∈ slitPlane)
  simpa [T] using hh

theorem Jplus_shift_ratio {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Tendsto (fun x : ℝ => Jplus k n (shifted y x)/Jplus k n x) atTop
      (𝓝 (Complex.exp ((2*(n:ℂ)*(k:ℂ))*(y:ℂ)*I))) := by
  have ht := Jplus_shift_factor hk hn (0:ℝ)
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero] at ht
  have hh := (shifted_H1_ratio hk hn y).mul ((Jplus_shift_factor hk hn y).div ht one_ne_zero)
  simp only [div_one,mul_one] at hh
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul] at hh
  push_cast at hh
  convert hh using 1
  · funext x
    change Jplus k n (shifted y x)/Jplus k n x =
      (H1 k n (shifted y x)/H1 k n x) * (T k n (shifted y x)^(1/2:ℂ)/T k n x^(1/2:ℂ))
    unfold Jplus
    rw [div_mul_div_comm]
  · congr 2
    ring

end M15.Normalized.ComplexGeometry
