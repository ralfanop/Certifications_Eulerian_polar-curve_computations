import M15_V607P_AbsoluteGeometryLog

/-! The physical, rescaled source is not the bare proper-distance potential:
the fourth power of the relative coordinate and the Jacobian must be included. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open StripFlat M15.Threshold

def sheetSourceRatioGerm (k : ℝ) (n : ℕ) (c : ℂ) (y u : ℝ) : ℂ :=
  shiftedPotentialGerm k n c y u*jacobianRatioGerm k n y u/(distanceRatioGerm n y u)^4

theorem sheetSourceRatioGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    AnalyticAt ℝ (sheetSourceRatioGerm k n c y) 0 :=
  ((shiftedPotentialGerm_analytic hk hn c y).mul (jacobianRatioGerm_analytic hk hn y)).div
    ((distanceRatioGerm_analytic n y).pow 4) (by simp [distanceRatioGerm_zero])

theorem sheetSourceRatioGerm_zero {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    sheetSourceRatioGerm k n c y 0=inverseFourth k n c := by
  simp [sheetSourceRatioGerm,shiftedPotentialGerm,jacobianRatioGerm_zero hk hn,distanceRatioGerm_zero,
    potentialGerm_zero hk hn]

def relativeSource {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y x : ℝ) : ℂ :=
  ((scaledGenerator k hk.le n).distance x:ℂ)^4*(P k n c (shifted y x)*relativeJacobian hk n y x)

theorem stripFlat_normalized_source {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {B : ℝ} (hB : 0≤B) (c : ℂ) :
    StripFlat B (fun p =>
      (continuedDistance k hk.le n p.1 p.2^4*P k n c (shifted p.2 p.1))*
        (Jplus k n (shifted p.2 p.1)/(Jplus k n p.1*phase k n p.2))/
        (continuedDistance k hk.le n p.1 p.2/
          (((scaledGenerator k hk.le n).distance p.1:ℂ)*phase k n p.2))^4 -
      potentialGerm k n c (shifted p.2 p.1)⁻¹*
        ((shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)*
          (ellGerm k n (shifted p.2 p.1)⁻¹/ellGerm k n (p.1:ℂ)⁻¹))/
        ((shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2))^4) := by
  have hP := stripFlat_proper4_P hk hn hB c
  have hJ := stripFlat_jacobian_ratio hk hn hB
  have hD := stripFlat_distance_ratio hk hn hB
  have hpt := (potentialGerm_analytic hk hn c).continuousAt.tendsto.comp (joint_inv_shift B)
  have hdt := joint_distance_normalized hk hn hB
  have hdt0 := ((joint_shift_over_real hB).inv₀ one_ne_zero).pow ((n-1)*2)
  simp only [inv_one,one_pow] at hdt0
  have hjt := joint_J_normalized hk hn hB
  have hjt0 : Tendsto (fun p : ℝ×ℝ => (shifted p.2 p.1/(p.1:ℂ))⁻¹^((n-1)*2)*
      (ellGerm k n (shifted p.2 p.1)⁻¹/ellGerm k n (p.1:ℂ)⁻¹)) (tailFilter B) (𝓝 1) := by
    have ha : (n:ℂ)*(k:ℂ)≠0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
    have hr := (germ_L_limit k n 0).comp
      (show Tendsto (fun p : ℝ×ℝ => (p.1,(0:ℝ))) (tailFilter B) (tailFilter 0) from
        (tailFilter_fst B).prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
    simp only [Function.comp_def,shifted,ofReal_zero,zero_mul,add_zero] at hr
    simpa only [div_self ha,mul_one] using hdt0.mul ((germ_L_limit k n B).div hr ha)
  have h := product_difference hP hJ hpt hjt
  exact h.div_difference (hD.power_difference hdt hdt0 4) (hpt.mul hjt0) (hdt.pow 4) (hdt0.pow 4)
    (pow_ne_zero _ one_ne_zero) (pow_ne_zero _ one_ne_zero)

theorem relativeSource_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖relativeSource hk n c y x-sheetSourceRatioGerm k n c y x⁻¹‖)
      atTop (𝓝 0) := by
  apply ((stripFlat_normalized_source hk hn (abs_nonneg y) c).fixed_norm (le_refl |y|) N).congr'
  obtain ⟨R,hR,hr⟩ := strip_regular_right_estimates hk hn |y|
  let g := scaledGenerator k hk.le n
  have hD := joint_distance_normalized hk hn (abs_nonneg y)
  have hD' := (hD.comp (tailFilter_fixed y)).eventually_ne one_ne_zero
  filter_upwards [eventually_ge_atTop R,hD'] with x hx hd
  have hx0 := hR.trans_le hx
  have houter : (x:ℂ)∈outer k n := lt_of_lt_of_le (by norm_num)
    (hr x (by simpa using hx) (by simp)).2.1
  have he : ((x⁻¹:ℝ):ℂ)/(1+(y:ℂ)*I*(x⁻¹:ℝ))=(shifted y x)⁻¹ := by
    rw [← shift_div_eq y hx0,ofReal_inv,div_eq_mul_inv,inv_div]
    have hne : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
    rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  have hd0 : continuedDistance k hk.le n x y≠0 := by
    intro H
    apply hd
    simp [Function.comp_def,H]
  have hdpos : (g.distance x:ℂ)≠0 := by exact_mod_cast (hx0.trans_le (g.distance_ge hx0.le)).ne'
  have hdJ : (g.D x:ℂ)≠0 := by exact_mod_cast (g.D_pos x).ne'
  have hpot : shiftedPotentialGerm k n c y x⁻¹=potentialGerm k n c (shifted y x)⁻¹ :=
    shiftedPotentialGerm_inverse k n c y hx0
  push_cast at he
  simp only [Function.comp_def,hy,mul_one,Jplus_real k hk.le n hx0 houter,relativeSource,
    relativeJacobian,sheetSourceRatioGerm,jacobianRatioGerm,distanceRatioGerm,hpot,he,ofReal_inv,
    shift_div_eq y hx0,inv_pow]
  congr 2
  congr 1
  change continuedDistance k hk.le n x y^4*P k n c (shifted y x)*
    (Jplus k n (shifted y x)/(g.D x:ℂ))/(continuedDistance k hk.le n x y/(g.distance x:ℂ))^4=
    (g.distance x:ℂ)^4*(P k n c (shifted y x)*(Jplus k n (shifted y x)/(g.D x:ℂ)))
  field_simp [hd0,hdpos,hdJ] <;> ring

theorem relativeSource_log_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) :
    ∃! Q : ℕ→ℂ[X], (∀ m, (Q m).natDegree≤m) ∧
      HasLogLayers (actualLogProfile hk n (relativeSource hk n c y)) Q := by
  obtain ⟨p,_,h⟩ := actualLogProfile_layers hk hn (sheetSourceRatioGerm_analytic hk hn c y)
    (relativeSource_flat hk hn c hy)
  exact ⟨twoLogPolynomial p,⟨twoLogPolynomial_degree p,h⟩,fun Q hQ => logLayers_unique hQ.2 h⟩

end M15.Normalized.ComplexGeometry
