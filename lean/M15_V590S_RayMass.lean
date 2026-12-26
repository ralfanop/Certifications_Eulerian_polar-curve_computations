import M15_V590S_ContourScaling

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

theorem real_J_over_distance {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => (scaledGenerator k hk.le n).D x/(scaledGenerator k hk.le n).distance x)
      atTop (𝓝 (2*(n:ℝ)*k)) := by
  have h := (joint_J_scaled hk hn (B:=0) le_rfl).comp
    (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) from
      tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))
  simp only [Function.comp_def,shifted,Complex.ofReal_zero,zero_mul,add_zero,phase,Complex.exp_zero,mul_one] at h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  norm_num [Complex.mul_re,Complex.mul_im] at hh
  apply hh.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn 0
  filter_upwards [eventually_ge_atTop R] with x hx
  have hO : (x:ℂ) ∈ outer k n := lt_of_lt_of_le (by norm_num) (hreg _ (by simpa using hx) (by simp)).2.1
  have hJ := Jplus_real k hk.le n (hR.trans_le hx) hO
  change (Jplus k n x / ((scaledGenerator k hk.le n).distance x:ℂ)).re = _
  rw [hJ,← Complex.ofReal_div,Complex.ofReal_re]

theorem real_distance_atTop {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Tendsto (scaledGenerator k hk.le n).distance atTop atTop := by
  apply tendsto_atTop_mono' _ (f₁:=fun x : ℝ => x) _ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact (scaledGenerator k hk.le n).distance_ge hx

theorem tail_weight_le_derivative {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ‖P k n c (shifted y x)*Jplus k n (shifted y x)‖ ≤
      C*(scaledGenerator k hk.le n).D x/(scaledGenerator k hk.le n).distance x^4 := by
  let g := scaledGenerator k hk.le n
  let A := (n:ℝ)*k
  have hA : 0 < A := by dsimp [A]; positivity
  have h := (joint_scaled_weight hk hn hB c).norm.eventually_lt_const
    (show ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖ < ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1 by linarith)
  obtain ⟨R,hR⟩ := tail_eventually_uniform h
  have hD := (tendsto_const_nhds.eventually_lt (real_J_over_distance hk hn)
    (show A < 2*(n:ℝ)*k by dsimp [A] at hA ⊢; linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hD
  let M := ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨max (max R T) 1,M/A,zero_lt_one.trans_le (le_max_right _ _),by positivity,fun x hx y hy => ?_⟩
  have hxR := (le_max_left R T).trans ((le_max_left _ _).trans hx)
  have hxT := (le_max_right R T).trans ((le_max_left _ _).trans hx)
  have hx1 := (le_max_right (max R T) 1).trans hx
  have hd : 0 < g.distance x := (zero_lt_one.trans_le hx1).trans_le (g.distance_ge (by linarith))
  have hh := hR x hxR y hy
  change ‖(g.distance x:ℂ)^3*phase k n y^3*(P k n c (shifted y x)*Jplus k n (shifted y x))‖ < M at hh
  rw [norm_mul,norm_mul,norm_pow,norm_pow,phase_norm,one_pow,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hd.le] at hh
  have hd' : A*g.distance x ≤ g.D x := ((lt_div_iff₀ hd).mp (hT x hxT)).le
  have hbound : ‖P k n c (shifted y x)*Jplus k n (shifted y x)‖ ≤ M/g.distance x^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  apply hbound.trans
  change M/g.distance x^3 ≤ M/A*g.D x/g.distance x^4
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right hd' (show 0 ≤ M/A*g.distance x^3 by positivity)
  convert hm using 1
  · field_simp [hA.ne']; ring
  · ring

theorem tail_distance_density_integral {k : ℝ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => (scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^4) (Ioi x) ∧
    (∫ t in Ioi x, (scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^4) =
      1/(3*(scaledGenerator k hk.le n).distance x^3) := by
  let g := scaledGenerator k hk.le n
  let F := fun t => -1/(3*g.distance t^3)
  have hd (t : ℝ) (ht : x ≤ t) : 0 < g.distance t :=
    (hx.trans_le ht).trans_le (g.distance_ge (hx.trans_le ht).le)
  have hder (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt F (g.D t/g.distance t^4) t := by
    have hh := (hasDerivAt_const t (-1:ℝ)).div (((g.distance_deriv t).pow 3).const_mul 3)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (hd t ht).ne'))
    apply hh.congr_deriv
    field_simp [(hd t ht).ne'] <;> ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop hk n)
    have h' := (h.pow 3).const_mul (-1/3:ℝ)
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop x] with t ht
    change (-1/3:ℝ)*(g.distance t)⁻¹^3=F t
    unfold F
    rw [inv_pow]
    ring
  have hp (t : ℝ) (_ : t ∈ Ioi x) : 0 ≤ g.D t/g.distance t^4 :=
    div_nonneg (g.D_pos t).le (by positivity)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hp hlim
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hder hp hlim
  refine ⟨hi,?_⟩
  change (∫ t in Ioi x, g.D t/g.distance t^4) = _
  rw [he]
  unfold F
  ring

theorem tail_mass_actual {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      IntegrableOn (fun t => ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖) (Ioi x) ∧
      (∫ t in Ioi x, ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖) ≤
        C/(3*(scaledGenerator k hk.le n).distance x^3) := by
  obtain ⟨R,C,hR,hC,hb⟩ := tail_weight_le_derivative hk hn c hB
  obtain ⟨T,hT,hr⟩ := strip_regular_right_estimates hk hn B
  refine ⟨max R T,C,hR.trans_le (le_max_left _ _),hC,fun x hx y hy => ?_⟩
  have hxR := (le_max_left R T).trans hx
  have hxT := (le_max_right R T).trans hx
  have hi := tail_distance_density_integral hk n (hR.trans_le hxR)
  have hc : ContinuousOn (fun t : ℝ => ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖) (Ioi x) := by
    apply ContinuousOn.norm
    have hshift := (shifted_cont y).continuousOn (s:=Ioi x)
    have hreg (t : ℝ) (ht : t ∈ Ioi x) := hr (shifted y t)
      (by simpa [shifted_re] using hxT.trans (le_of_lt ht)) (by simpa [shifted_im] using hy)
    exact ((show ContinuousOn (P k n c) (regular k n) from fun z hz => (P_analytic k n c hz).continuousAt.continuousWithinAt).comp
      hshift (fun t ht => (hreg t ht).1)).mul
      ((show ContinuousOn (Jplus k n) (outer k n) from fun z hz => (Jplus_analytic k n hz).continuousAt.continuousWithinAt).comp
      hshift (fun t ht => lt_of_lt_of_le (by norm_num) (hreg t ht).2.1))
  have hmajor := hi.1.const_mul C
  have hle : ∀ᵐ t ∂volume.restrict (Ioi x), ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖ ≤
      C*((scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_div_assoc]
    exact hb t (hxR.trans (le_of_lt ht)) y hy
  have hint := hmajor.mono' (hc.aestronglyMeasurable measurableSet_Ioi) (by
    filter_upwards [hle] with t ht
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ht)
  refine ⟨hint,?_⟩
  calc
    _ ≤ _ := integral_mono_ae hint hmajor hle
    _ = _ := by rw [MeasureTheory.integral_const_mul,hi.2]; ring

end M15.Normalized.ComplexGeometry
