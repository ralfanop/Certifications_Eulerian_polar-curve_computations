import M15_V607B_HalfScale

noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry

theorem half_ray_weight_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : phase k n y=1) :
    Tendsto (fun t : ℝ => (t:ℂ)^2*(((scaledGenerator k hk.le n).distance t:ℂ)^4*
      (P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/((scaledGenerator k hk.le n).D t:ℂ)))
      atTop (𝓝 (halfBeta k n)) := by
  have h := (joint_half_scaled_weight hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,one_pow,mul_one] at h
  have hd := Complex.continuous_ofReal.continuousAt.tendsto.comp (real_J_over_distance hk hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hd
  have hz : (2*(n:ℂ)*(k:ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) (by exact_mod_cast hk.ne')
  have hh := h.div hd hz
  rw [mul_div_cancel_right₀ _ hz] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  let g := scaledGenerator k hk.le n
  change ((t:ℂ)^2*((g.distance t:ℂ)^3*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))))/
    ((g.D t:ℂ)/(g.distance t:ℂ)) = _
  rw [div_div_eq_mul_div]
  ring

/-- On a ray at fixed rescaled proper distance, the shift of the real
generator coordinate stays bounded. This makes the exceptional
inverse-square generator factor uniform at each fixed ray parameter. -/
theorem rayScaledPoint_shift_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ∀ s ≥ 1,
      rayScaledPoint (scaledGenerator k hk.le n) x s - x ≤ (s-1)/((n:ℝ)*k) := by
  let g := scaledGenerator k hk.le n
  let a : ℝ := (n:ℝ)*k
  have ha : 0 < a := by dsimp [a]; positivity
  have h := tendsto_const_nhds.eventually_lt (real_J_over_distance hk hn)
    (show a < 2*(n:ℝ)*k by rw [show 2*(n:ℝ)*k=2*a by dsimp [a]; ring]; linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx s hs => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hx)
  have hd : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  let t := rayScaledPoint g x s
  have ht : x ≤ t := rayScaledPoint_ge g hx0.le hs
  let f := fun u : ℝ => g.distance u - a*g.distance x*u
  have hder (u : ℝ) : HasDerivAt f (g.D u - a*g.distance x) u := by
    simpa [f] using (g.distance_deriv u).sub ((hasDerivAt_id u).const_mul (a*g.distance x))
  have hmono : MonotoneOn f (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x)
    · exact (continuous_iff_continuousAt.mpr (fun u => (hder u).continuousAt)).continuousOn
    · exact fun u _ => (hder u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hder u).deriv]
      have hxu : x ≤ u := interior_subset hu
      have hdu := g.distance_strictMono.monotone hxu
      have hu0 : 0 < g.distance u := hd.trans_le hdu
      have hquot := (lt_div_iff₀ hu0).mp (hR u (((le_max_left R 1).trans hx).trans hxu))
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hdu ha.le).trans hquot.le)
  have hh := hmono (show x ∈ Ici x from mem_Ici.mpr le_rfl) (show t ∈ Ici x from ht) ht
  have hdt : g.distance t = g.distance x*s := g.distance_U _
  dsimp [f] at hh
  rw [hdt] at hh
  change t-x ≤ (s-1)/a
  apply (le_div_iff₀ ha).mpr
  apply (le_of_mul_le_mul_left (a:=g.distance x) ?_ hd)
  nlinarith

theorem rayScaledPoint_ratio_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun x : ℝ => (x:ℂ)/(rayScaledPoint (scaledGenerator k hk.le n) x s:ℂ)) atTop (𝓝 1) := by
  let g := scaledGenerator k hk.le n
  let C := (s-1)/((n:ℝ)*k)
  have hC : 0 ≤ C := div_nonneg (sub_nonneg.mpr hs) (by positivity)
  obtain ⟨R,hR,hbound⟩ := rayScaledPoint_shift_bound hk hn
  have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (rayScaledPoint_atTop g hs)).const_mul C
  simp only [mul_zero] at h
  have hh : Tendsto (fun x : ℝ => (x:ℂ)/(rayScaledPoint g x s:ℂ)-1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_ge_atTop R] with x hx
    let t := rayScaledPoint g x s
    have hx0 := hR.trans_le hx
    have ht := rayScaledPoint_ge g hx0.le hs
    have ht0 := hx0.trans_le ht
    have htne : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have he : (x:ℂ)/(t:ℂ)-1 = ((x-t)/t:ℝ) := by push_cast; field_simp [htne]
    change ‖(x:ℂ)/(t:ℂ)-1‖ ≤ C*t⁻¹
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos ht0,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub]
    exact (div_le_div_of_nonneg_right (hbound x hx s hs) ht0.le).trans_eq (div_eq_mul_inv _ _)
  simpa only [sub_add_cancel,zero_add] using hh.add_const (1:ℂ)

def halfRayScaledIntegrand (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y x s : ℝ) : ℂ :=
  (x:ℂ)^2 * rayScaledIntegrand k hk n (1/2) y x s

theorem halfRayScaledIntegrand_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : phase k n y=1) {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun x => halfRayScaledIntegrand k hk.le n y x s) atTop
      (𝓝 (halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) := by
  let g := scaledGenerator k hk.le n
  have ht := rayScaledPoint_atTop g hs
  have hw := (half_ray_weight_limit hk hn hy).comp ht
  have h := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at h
  have h' := (((h.comp ht).mul_const (s:ℂ)).const_mul (-2:ℂ)).cexp
  simp only [one_mul] at h'
  have hh := (((rayScaledPoint_ratio_limit hk hn hs).pow 2).mul (hw.div_const ((s:ℂ)^4))).mul h'
  simp only [one_pow,one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  let t := rayScaledPoint g x s
  have hdt : g.distance t = g.distance x*s := g.distance_U _
  have hp : 0 < g.distance x := (zero_lt_one.trans_le hx).trans_le (g.distance_ge (by linarith))
  have hD : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  change ((x:ℂ)/(t:ℂ))^2*((t:ℂ)^2*((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ))/(s:ℂ)^4)*
    Complex.exp (-2*(continuedDistance k hk.le n t y/(g.distance t:ℂ)*(s:ℂ))) = _
  have he : -2*(continuedDistance k hk.le n t y/(g.distance t:ℂ)*(s:ℂ)) =
      -2*continuedDistance k hk.le n t y/(g.distance x:ℂ) := by
    rw [hdt]
    push_cast
    rw [← div_div,div_mul_cancel₀ _ hs0,← mul_div_assoc]
  rw [he]
  have ht0 : 0 < t := (zero_lt_one.trans_le hx).trans_le (rayScaledPoint_ge g (by linarith) hs)
  have htne : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  unfold halfRayScaledIntegrand rayScaledIntegrand
  dsimp only
  change _ = (x:ℂ)^2*(((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)/(s:ℂ)^4)*Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ)))
  have hc : ((x:ℂ)/(t:ℂ))^2*(t:ℂ)^2=(x:ℂ)^2 := by
    rw [← mul_pow,div_mul_cancel₀ _ htne]
  linear_combination (((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)/(s:ℂ)^4)*Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ))) * hc


theorem halfRayScaledIntegrand_uniform {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ s ≥ 1,
      ‖halfRayScaledIntegrand k hk.le n y x s‖ ≤ C/s^4 := by
  let g := scaledGenerator k hk.le n
  have hw := (half_ray_weight_limit hk hn hy).norm.eventually_lt_const
    (by linarith : ‖halfBeta k n‖ < ‖halfBeta k n‖+1)
  have h := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  have hpos := tendsto_const_nhds.eventually_lt hh (by norm_num : (1/2:ℝ)<(1:ℂ).re)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hw.and hpos)
  let C := ‖halfBeta k n‖+1
  refine ⟨max R 1,C,zero_lt_one.trans_le (le_max_right _ _),by dsimp [C]; positivity,fun x hx s hs => ?_⟩
  have hx1 := (le_max_right R 1).trans hx
  let t := rayScaledPoint g x s
  have ht := rayScaledPoint_ge g (by linarith : 0 ≤ x) hs
  have hdt : g.distance t = g.distance x*s := g.distance_U _
  have hp : 0 < g.distance x := (zero_lt_one.trans_le hx1).trans_le (g.distance_ge (by linarith))
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have htR := ((le_max_left R 1).trans hx).trans ht
  have hbound := hR t htR
  have hre : 0 ≤ (continuedDistance k hk.le n t y/(g.distance x:ℂ)).re := by
    have hb := hbound.2
    change 1/2 < (continuedDistance k hk.le n t y/(g.distance t:ℂ)).re at hb
    rw [Complex.div_ofReal_re] at hb ⊢
    have hp' : 0 < g.distance t := by rw [hdt]; positivity
    apply div_nonneg _ hp.le
    linarith [(lt_div_iff₀ hp').mp hb]
  have hexp : ‖Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp,mul_div_assoc,Complex.mul_re]
    rw [Complex.div_ofReal_re] at hre
    norm_num <;> linarith
  change ‖(x:ℂ)^2*((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)/(s:ℂ)^4*
    Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ)))‖ ≤ _
  let W := (g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)
  have ht0 : 0 ≤ t := (by linarith : 0 ≤ x).trans ht
  have hW : ‖(x:ℂ)^2*W‖ ≤ C := by
    calc
      _ ≤ ‖(t:ℂ)^2*W‖ := by
        rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ x),Real.norm_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
      _ ≤ C := hbound.1.le
  change ‖(x:ℂ)^2*(W/(s:ℂ)^4*Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ)))‖ ≤ _
  rw [show (x:ℂ)^2*(W/(s:ℂ)^4*Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ))) =
    ((x:ℂ)^2*W)/(s:ℂ)^4*Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ)) by ring]
  rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le]
  have h' := div_le_div_of_nonneg_right hW (show 0 ≤ s^4 by positivity)
  exact (mul_le_mul h' hexp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)


theorem halfRayScaled_integral_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : phase k n y=1) :
    Tendsto (fun x => ∫ s in Ioi (1:ℝ), halfRayScaledIntegrand k hk.le n y x s) atTop
      (𝓝 (∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) := by
  obtain ⟨R,hR,hcont⟩ := rayScaledIntegrand_continuousOn hk hn (1/2) y
  obtain ⟨T,C,hT,hC,hb⟩ := halfRayScaledIntegrand_uniform hk hn hy
  apply tendsto_integral_filter_of_dominated_convergence (fun s => C/s^4)
  · filter_upwards [eventually_ge_atTop R] with x hx
    exact (continuousOn_const.mul (hcont x hx)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop T] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hb x hx s hs.le
  · have h := (integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) (zero_lt_one)).const_mul C
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.rpow_neg (zero_lt_one.trans hs).le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact halfRayScaledIntegrand_limit hk hn hy hs.le


end M15.Normalized.ComplexGeometry
