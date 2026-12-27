import M15_V607P_GeometryRatios

noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

theorem stripFlat_jacobian_ratio {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => Jplus k n (shifted p.2 p.1)/
        (Jplus k n p.1*phase k n p.2)-
      (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)*
        (ellGerm k n (shifted p.2 p.1)⁻¹/ellGerm k n (p.1:ℂ)⁻¹)) := by
  let z := fun p : ℝ×ℝ => shifted p.2 p.1
  let f := fun p : ℝ×ℝ => (F k n (z p)/F k n p.1)^2/phase k n p.2
  let f0 := fun p : ℝ×ℝ => (z p/(p.1:ℂ))⁻¹^((n-1)*2)
  let a := (n:ℂ)*(k:ℂ)
  let l := fun p : ℝ×ℝ => L k n (z p)
  let l0 := fun p : ℝ×ℝ => ellGerm k n (z p)⁻¹
  let h := fun p : ℝ×ℝ => L k n p.1
  let h0 := fun p : ℝ×ℝ => ellGerm k n (p.1:ℂ)⁻¹
  let w := fun p : ℝ×ℝ => T k n (z p)^(1/2:ℂ)
  let w0 := fun p : ℝ×ℝ => T k n p.1^(1/2:ℂ)
  have ha : a≠0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  have hf : StripFlat B (fun p => f p-f0 p) := stripFlat_F_square_ratio hk hn hB
  have hf0t : Tendsto f0 (tailFilter B) (𝓝 1) := by
    simpa [f0,z] using ((joint_shift_over_real hB).inv₀ one_ne_zero).pow ((n-1)*2)
  have hl : StripFlat B (fun p => l p-l0 p) := stripFlat_L hk n hB
  have hh : StripFlat B (fun p => h p-h0 p) := by
    simpa [h,h0,shifted] using (stripFlat_L hk n (B:=0) le_rfl).realAxis hB
  have hlt : Tendsto l (tailFilter B) (𝓝 a) := joint_L_limit hk n B
  have hl0t : Tendsto l0 (tailFilter B) (𝓝 a) := germ_L_limit k n B
  have hht : Tendsto h (tailFilter B) (𝓝 a) := by
    have H := (joint_L_limit hk n 0).comp
      (show Tendsto (fun p : ℝ×ℝ => (p.1,(0:ℝ))) (tailFilter B) (tailFilter 0) from
        (tailFilter_fst B).prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
    simpa [h,shifted,Function.comp_def] using H
  have hh0t : Tendsto h0 (tailFilter B) (𝓝 a) := by
    have H := (germ_L_limit k n 0).comp
      (show Tendsto (fun p : ℝ×ℝ => (p.1,(0:ℝ))) (tailFilter B) (tailFilter 0) from
        (tailFilter_fst B).prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
    simpa [h0,shifted,Function.comp_def] using H
  have hw : StripFlat B (fun p => w p-1) := stripFlat_J_factor hk hn hB
  have hw0 : StripFlat B (fun p => w0 p-1) := by
    simpa [w0,shifted] using (stripFlat_J_factor hk hn (B:=0) le_rfl).realAxis hB
  have hwt : Tendsto w (tailFilter B) (𝓝 1) := joint_J_factor hk hn B
  have hw0t : Tendsto w0 (tailFilter B) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hw0.tendsto.add_const (1:ℂ)
  have hL := hl.div_difference hh hl0t hht hh0t ha ha
  have hW := hw.div_difference hw0 tendsto_const_nhds hw0t tendsto_const_nhds one_ne_zero one_ne_zero
  have hFL := product_difference hf hL hf0t (hlt.div hht ha)
  have hFLW := product_difference hFL hW (hf0t.mul (hl0t.div hh0t ha)) (hwt.div hw0t one_ne_zero)
  apply hFLW.congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R,hw0t.eventually_ne one_ne_zero] with p hp hwp
  have hz := hreg (z p) (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)
  have hx := hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)
  have hz0 : z p≠0 := by
    intro he
    have H := congrArg Complex.re he
    simp [z,shifted_re] at H
    linarith [hp.1]
  have hx0 : (p.1:ℂ)≠0 := by exact_mod_cast (show p.1≠0 by linarith [hp.1])
  have hFz : F k n (z p)≠0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le
    ((by simpa [z,shifted_re] using (le_abs_self (z p).re).trans (Complex.abs_re_le_norm (z p)) : p.1≤‖z p‖).trans hz.2.2.1))
  have hFx : F k n p.1≠0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le
    ((by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le hp.1)] : p.1≤‖(p.1:ℂ)‖).trans hx.2.2.1))
  have hLx : L k n p.1≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(n:ℝ)*k/2) hx.2.2.2.2.2.1)
  have hs0 : Complex.sinh ((k:ℂ)*(p.1:ℂ))≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hx.2.2.2.2.1)
  have hsz : Complex.sinh ((k:ℂ)*z p)≠0 := norm_pos_iff.mp (zero_lt_one.trans_le hz.2.2.2.2.1)
  change f p*(l p/h p)*(w p/w0 p)-f0 p*(l0 p/h0 p)*(1/1)=_
  rw [Jplus,Jplus,← show z p=shifted p.2 p.1 by rfl,H1_eq_log hk.ne' n hz0 hsz,H1_eq_log hk.ne' n hx0 hs0]
  simp only [div_self one_ne_zero,mul_one]
  change (F k n (z p)/F k n p.1)^2/phase k n p.2*(L k n (z p)/L k n p.1)*(w p/w0 p)-
    (z p/(p.1:ℂ))⁻¹^((n-1)*2)*(ellGerm k n (z p)⁻¹/ellGerm k n (p.1:ℂ)⁻¹)=_
  rw [show z p=shifted p.2 p.1 by rfl]
  change _ = F k n (shifted p.2 p.1)^2*L k n (shifted p.2 p.1)*w p/
    (F k n p.1^2*L k n p.1*w0 p*phase k n p.2)-_
  congr 1
  field_simp [hFx,hLx,hwp,show phase k n p.2≠0 from Complex.exp_ne_zero _] <;> ring_nf <;> simp

theorem distanceRatioGerm_analytic (n : ℕ) (y : ℝ) :
    AnalyticAt ℝ (distanceRatioGerm n y) 0 := by
  have h : AnalyticAt ℝ (fun u : ℝ => 1+(y:ℂ)*I*(u:ℂ)) 0 :=
    analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _))
  exact (h.pow _).inv (by simp)

theorem jacobianRatioGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (y : ℝ) :
    AnalyticAt ℝ (jacobianRatioGerm k n y) 0 := by
  have h : AnalyticAt ℝ (fun u : ℝ => (u:ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have hu : AnalyticAt ℝ (fun u : ℝ => (u:ℂ)/(1+(y:ℂ)*I*(u:ℂ))) 0 :=
    h.div (analyticAt_const.add (analyticAt_const.mul h)) (by simp)
  have he : ellGerm k n (0:ℂ)≠0 := by
    simp [ellGerm,show (n:ℂ)≠0 by exact_mod_cast hn.ne',show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  unfold jacobianRatioGerm ellGerm
  apply (distanceRatioGerm_analytic n y).mul
  apply (analyticAt_const.sub (analyticAt_const.mul hu)).div (analyticAt_const.sub (analyticAt_const.mul h))
  simpa [ellGerm] using he

theorem distanceRatioGerm_zero (n : ℕ) (y : ℝ) : distanceRatioGerm n y 0=1 := by
  simp [distanceRatioGerm]

theorem jacobianRatioGerm_zero {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (y : ℝ) :
    jacobianRatioGerm k n y 0=1 := by
  have ha : (n:ℂ)*(k:ℂ)≠0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  simp [jacobianRatioGerm,distanceRatioGerm,ellGerm,ha]

end M15.Normalized.ComplexGeometry
