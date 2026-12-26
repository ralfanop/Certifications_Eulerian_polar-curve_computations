import M15_V590S_RayBornError

/-! Rescale each horizontal ray using the real proper distance as
integration variable. The limiting Born integrands coincide on all
integer deck turns, because their asymptotic phase is one. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry

theorem phase_turnShift {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    phase k n (turnShift k n j) = 1 := by
  unfold phase turnShift
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [show 2*(n:ℂ)*(k:ℂ)*(-(j:ℂ)*(2*(Real.pi:ℂ))/(2*(n:ℂ)*(k:ℂ)))*I =
    (-j:ℤ)*(2*(Real.pi:ℂ)*I) by push_cast; field_simp [hk0,hn0]; ring]
  rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem ray_weight_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    Tendsto (fun t : ℝ => ((scaledGenerator k hk.le n).distance t:ℂ)^4*
      (P k n c (shifted y t)*Jplus k n (shifted y t))/((scaledGenerator k hk.le n).D t:ℂ))
      atTop (𝓝 (inverseFourth k n c)) := by
  have h := (joint_scaled_weight hk hn (abs_nonneg y) c).comp (tailFilter_fixed y)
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
  have hp : 0 < g.distance t := (zero_lt_one.trans_le ht).trans_le (g.distance_ge (by linarith))
  have hr : (g.distance t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hD : (g.D t:ℂ) ≠ 0 := by exact_mod_cast (g.D_pos t).ne'
  change ((g.distance t:ℂ)^3*(P k n c (shifted y t)*Jplus k n (shifted y t)))/
    ((g.D t:ℂ)/(g.distance t:ℂ)) = _
  rw [div_div_eq_mul_div]
  ring

def rayScaledPoint (g : Generator) (x s : ℝ) : ℝ := g.U (g.distance x*s)

theorem rayScaledPoint_ge (g : Generator) {x s : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) :
    x ≤ rayScaledPoint g x s := by
  unfold rayScaledPoint
  calc
    x = g.U (g.distance x) := (g.U_distance x).symm
    _ ≤ _ := g.U_strictMono.monotone (le_mul_of_one_le_right (hx.trans (g.distance_ge hx)) hs)

theorem rayScaledPoint_atTop (g : Generator) {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun x => rayScaledPoint g x s) atTop atTop := by
  apply tendsto_atTop_mono' _ (f₁:=fun x : ℝ => x) _ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact rayScaledPoint_ge g hx hs

def rayScaledIntegrand (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (c : ℂ) (y x s : ℝ) : ℂ :=
  let g := scaledGenerator k hk n
  let t := rayScaledPoint g x s
  (g.distance t:ℂ)^4*(P k n c (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ) /
    (s:ℂ)^4 * Complex.exp (-2*continuedDistance k hk n t y/(g.distance x:ℂ))

theorem rayScaledIntegrand_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun x => rayScaledIntegrand k hk.le n c y x s) atTop
      (𝓝 (inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) := by
  let g := scaledGenerator k hk.le n
  have ht := rayScaledPoint_atTop g hs
  have hw := (ray_weight_limit hk hn c hy).comp ht
  have h := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at h
  have h' := (((h.comp ht).mul_const (s:ℂ)).const_mul (-2:ℂ)).cexp
  simp only [one_mul] at h'
  have hh := (hw.div_const ((s:ℂ)^4)).mul h'
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  let t := rayScaledPoint g x s
  have hdt : g.distance t = g.distance x*s := g.distance_U _
  have hp : 0 < g.distance x := (zero_lt_one.trans_le hx).trans_le (g.distance_ge (by linarith))
  have hD : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  change (g.distance t:ℂ)^4*(P k n c (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)/(s:ℂ)^4*
    Complex.exp (-2*(continuedDistance k hk.le n t y/(g.distance t:ℂ)*(s:ℂ))) = _
  have he : -2*(continuedDistance k hk.le n t y/(g.distance t:ℂ)*(s:ℂ)) =
      -2*continuedDistance k hk.le n t y/(g.distance x:ℂ) := by
    rw [hdt]
    push_cast
    rw [← div_div,div_mul_cancel₀ _ hs0,← mul_div_assoc]
  rw [he]
  rfl

theorem turnRay_integrands_same_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (j : ℤ) {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun x => rayScaledIntegrand k hk.le n c (turnShift k n j) x s-
      rayScaledIntegrand k hk.le n c 0 x s) atTop (𝓝 0) := by
  have hh := (rayScaledIntegrand_limit hk hn c (phase_turnShift hk hn j) hs).sub
    (rayScaledIntegrand_limit hk hn c (by simp [phase] : phase k n 0=1) hs)
  simpa only [sub_self] using hh

end M15.Normalized.ComplexGeometry

namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem rayScaledIntegrand_uniform {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ s ≥ 1,
      ‖rayScaledIntegrand k hk.le n c y x s‖ ≤ C/s^4 := by
  let g := scaledGenerator k hk.le n
  have hw := (ray_weight_limit hk hn c hy).norm.eventually_lt_const
    (by linarith : ‖inverseFourth k n c‖ < ‖inverseFourth k n c‖+1)
  have h := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  have hpos := tendsto_const_nhds.eventually_lt hh (by norm_num : (1/2:ℝ)<(1:ℂ).re)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hw.and hpos)
  let C := ‖inverseFourth k n c‖+1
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
  change ‖(g.distance t:ℂ)^4*(P k n c (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)/(s:ℂ)^4*
    Complex.exp (-2*continuedDistance k hk.le n t y/(g.distance x:ℂ))‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le]
  have h' := div_le_div_of_nonneg_right hbound.1.le (show 0 ≤ s^4 by positivity)
  exact (mul_le_mul h' hexp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem rayScaledIntegrand_continuousOn {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ContinuousOn (rayScaledIntegrand k hk.le n c y x) (Ioi 1) := by
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn |y|
  let g := scaledGenerator k hk.le n
  refine ⟨R,hR,fun x hx => ?_⟩
  have hx0 := hR.trans_le hx
  have ht (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) : R ≤ rayScaledPoint g x s :=
    hx.trans (rayScaledPoint_ge g hx0.le hs.le)
  have htcont : Continuous (rayScaledPoint g x) := g.U_cont.comp (continuous_const.mul continuous_id)
  have hscont : Continuous (fun s : ℝ => shifted y (rayScaledPoint g x s)) :=
    (shifted_cont y).comp htcont
  have hreg' (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) :=
    hreg (shifted y (rayScaledPoint g x s)) (by simpa [shifted_re] using ht s hs) (by simp [shifted_im])
  have hp : ContinuousOn (fun s : ℝ => P k n c (shifted y (rayScaledPoint g x s))) (Ioi 1) :=
    (show ContinuousOn (P k n c) (regular k n) from fun z hz => (P_analytic k n c hz).continuousAt.continuousWithinAt).comp
      hscont.continuousOn (fun s hs => (hreg' s hs).1)
  have hj : ContinuousOn (fun s : ℝ => Jplus k n (shifted y (rayScaledPoint g x s))) (Ioi 1) :=
    (show ContinuousOn (Jplus k n) (outer k n) from fun z hz => (Jplus_analytic k n hz).continuousAt.continuousWithinAt).comp
      hscont.continuousOn (fun s hs => lt_of_lt_of_le (by norm_num) (hreg' s hs).2.1)
  have hout : ∀ z ∈ stripEnd R |y|, z ∈ outer k n :=
    fun z hz => lt_of_lt_of_le (by norm_num) (hreg z hz.1 hz.2).2.1
  have hd : ContinuousOn (fun s : ℝ => continuedDistance k hk.le n (rayScaledPoint g x s) y) (Ioi 1) := by
    apply ContinuousOn.congr (f:=fun s => rayDistance k hk.le n y R (rayScaledPoint g x s))
    · exact ((rayDistance_cont k hk.le n y R (fun u hu => hout _ ⟨by simpa [shifted_re] using hu,by simp [shifted_im]⟩)).comp htcont).continuousOn
    · intro s hs
      exact (rayDistance_exact k hk.le n y R |y| hR hout le_rfl (ht s hs)).symm
  have hd' := (Complex.continuous_ofReal.comp (g.distance_cont.comp htcont)).pow 4
  have hJ' := Complex.continuous_ofReal.comp (g.D_cont.comp htcont)
  have hg : ContinuousOn (fun s : ℝ => (g.distance (rayScaledPoint g x s):ℂ)^4*
      (P k n c (shifted y (rayScaledPoint g x s))*Jplus k n (shifted y (rayScaledPoint g x s)))/
      (g.D (rayScaledPoint g x s):ℂ)/(s:ℂ)^4) (Ioi 1) := by
    apply ContinuousOn.div ((hd'.continuousOn.mul (hp.mul hj)).div hJ'.continuousOn
      (fun s _ => by change (g.D (rayScaledPoint g x s):ℂ) ≠ 0; exact_mod_cast (g.D_pos (rayScaledPoint g x s)).ne'))
      ((Complex.continuous_ofReal.pow 4).continuousOn)
    intro s hs
    exact pow_ne_zero _ (by exact_mod_cast (show s ≠ 0 by linarith [mem_Ioi.mp hs]))
  exact hg.mul (((continuousOn_const.mul hd).div_const _).cexp)

theorem rayScaled_integral_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    Tendsto (fun x => ∫ s in Ioi (1:ℝ), rayScaledIntegrand k hk.le n c y x s) atTop
      (𝓝 (∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) := by
  obtain ⟨R,hR,hcont⟩ := rayScaledIntegrand_continuousOn hk hn c y
  obtain ⟨T,C,hT,hC,hb⟩ := rayScaledIntegrand_uniform hk hn c hy
  apply tendsto_integral_filter_of_dominated_convergence (fun s => C/s^4)
  · filter_upwards [eventually_ge_atTop R] with x hx
    exact (hcont x hx).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop T] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hb x hx s hs.le
  · have h := (integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) (zero_lt_one)).const_mul C
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.rpow_neg (zero_lt_one.trans hs).le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact rayScaledIntegrand_limit hk hn c hy hs.le

theorem turn_ray_scaled_integrals_cancel {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (j : ℤ) :
    Tendsto (fun x => (∫ s in Ioi (1:ℝ), rayScaledIntegrand k hk.le n c (turnShift k n j) x s)-
      ∫ s in Ioi (1:ℝ), rayScaledIntegrand k hk.le n c 0 x s) atTop (𝓝 0) := by
  have h := (rayScaled_integral_limit hk hn c (phase_turnShift hk hn j)).sub
    (rayScaled_integral_limit hk hn c (by simp [phase] : phase k n 0=1))
  simpa only [sub_self] using h

end M15.Normalized.ComplexGeometry
