import M15_V590S_ContourScaling

/-! Scaled Born contour integral for the actual Eulerian potential.
The matching radius tends to infinity with Laplace frequency equal to
the reciprocal proper distance. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

def arcKernel (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (c : ℂ) (x y : ℝ) : ℂ :=
    I*((scaledGenerator k hk n).distance x:ℂ)^3*
      (P k n c (shifted y x)*Jplus k n (shifted y x))*
      Complex.exp (-2*continuedDistance k hk n x y/((scaledGenerator k hk n).distance x:ℂ))

def arcLimit (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) : ℂ :=
    I*(inverseFourth k n c*(2*(n:ℂ)*(k:ℂ)))/(phase k n y)^3*
      Complex.exp (-2*phase k n y)

theorem tailFilter_fixed (y : ℝ) : Tendsto (fun x : ℝ => (x,y)) atTop (tailFilter |y|) :=
  tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp))

theorem arcKernel_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (y : ℝ) :
    Tendsto (fun x => arcKernel k hk.le n c x y) atTop (𝓝 (arcLimit k n c y)) := by
  have h₁ := (joint_scaled_weight hk hn (B:=|y|) (abs_nonneg y) c).comp (tailFilter_fixed y)
  have h₂ := (joint_distance_normalized hk hn (B:=|y|) (abs_nonneg y)).comp (tailFilter_fixed y)
  have hp : phase k n y ≠ 0 := Complex.exp_ne_zero _
  have hf := ((h₂.mul_const (phase k n y)).const_mul (-2:ℂ)).cexp
  simp only [one_mul] at hf
  have h := ((h₁.const_mul I).div_const ((phase k n y)^3)).mul hf
  -- The parentheses in div_const are explicit below to avoid precedence ambiguity.
  change Tendsto _ _ (𝓝 (arcLimit k n c y)) at h
  apply h.congr'
  filter_upwards [] with x
  unfold arcKernel
  simp only [Function.comp_def]
  have he : -2*(continuedDistance k hk.le n x y /
      (((scaledGenerator k hk.le n).distance x:ℂ)*phase k n y)*phase k n y) =
      -2*continuedDistance k hk.le n x y/((scaledGenerator k hk.le n).distance x:ℂ) := by
    rw [← div_div,div_mul_cancel₀ _ hp,← mul_div_assoc]
  rw [he]
  congr 1
  field_simp [hp] <;> ring

theorem uniform_arcKernel_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ‖arcKernel k hk.le n c x y‖ ≤ (‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4 := by
  have h₁ := (joint_scaled_weight hk hn hB c).norm
  have h₂ := (joint_distance_normalized hk hn hB).norm
  have hu₁ := h₁.eventually_lt_const (by linarith : ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖ < ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1)
  have hu₂ := h₂.eventually_lt_const (by norm_num : ‖(1:ℂ)‖ < 2)
  obtain ⟨R,hR⟩ := tail_eventually_uniform (hu₁.and hu₂)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx y hy => ?_⟩
  have h := hR x ((le_max_left _ _).trans hx) y hy
  have hp : phase k n y ≠ 0 := Complex.exp_ne_zero _
  let d := (scaledGenerator k hk.le n).distance x
  let w := continuedDistance k hk.le n x y
  let U := P k n c (shifted y x)*Jplus k n (shifted y x)
  have hd : 0 < d := (zero_lt_one.trans_le ((le_max_right _ _).trans hx)).trans_le
    ((scaledGenerator k hk.le n).distance_ge (by linarith [le_max_right R (1:ℝ)]))
  have hnorm₁ : ‖(d:ℂ)^3*U‖ ≤ ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1 := by
    apply le_of_lt
    have h' := h.1
    change ‖((d:ℂ)^3*(phase k n y)^3)*U‖ < _ at h'
    rwa [norm_mul,norm_mul,norm_pow (phase k n y),phase_norm,one_pow,mul_one,← norm_mul] at h'
  have hnorm₂ : ‖w/(d:ℂ)‖ ≤ 2 := by
    have h' := h.2
    change ‖w/((d:ℂ)*phase k n y)‖ < 2 at h'
    rw [norm_div,norm_mul,phase_norm,mul_one] at h'
    rw [norm_div]
    exact h'.le
  have hexp : ‖Complex.exp (-2*w/(d:ℂ))‖ ≤ Real.exp 4 := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    calc
      _ ≤ ‖-2*w/(d:ℂ)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = 2*‖w/(d:ℂ)‖ := by rw [mul_div_assoc,norm_mul]; norm_num
      _ ≤ _ := by linarith
  change ‖I*(d:ℂ)^3*U*Complex.exp (-2*w/(d:ℂ))‖ ≤ _
  rw [mul_assoc I,norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_mul hnorm₁ hexp (norm_nonneg _) (by positivity)

theorem arcKernel_continuousOn {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {B : ℝ} :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ContinuousOn (arcKernel k hk.le n c x) (Icc (-B) B) := by
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  refine ⟨R,hR,fun x hx => ?_⟩
  have hreg (y : ℝ) (hy : y ∈ Icc (-B) B) :=
    h (shifted y x) (by simpa [shifted_re] using hx) (by simpa [shifted_im,abs_le] using hy)
  have hshift : Continuous (fun y : ℝ => shifted y x) := by unfold shifted; fun_prop
  have hp : ContinuousOn (fun y => P k n c (shifted y x)) (Icc (-B) B) :=
    (show ContinuousOn (P k n c) (regular k n) from fun z hz => (P_analytic k n c hz).continuousAt.continuousWithinAt).comp
      hshift.continuousOn (fun y hy => (hreg y hy).1)
  have hJ : ContinuousOn (fun y => Jplus k n (shifted y x)) (Icc (-B) B) :=
    (show ContinuousOn (Jplus k n) (outer k n) from fun z hz => (Jplus_analytic k n hz).continuousAt.continuousWithinAt).comp
      hshift.continuousOn (fun y hy => lt_of_lt_of_le (by norm_num) (hreg y hy).2.1)
  have hD : ContinuousOn (fun y => continuedDistance k hk.le n x y) (Icc (-B) B) := by
    by_cases hB : 0 ≤ B
    · have hi : IntervalIntegrable (fun t => Jplus k n (shifted t x)) volume (-B) B :=
        hJ.intervalIntegrable_of_Icc (by linarith)
      have hint : IntegrableOn (fun t => Jplus k n (shifted t x)) [[-B,B]] volume := by
        rw [uIcc_of_le (by linarith : -B ≤ B)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -B ≤ B)).mp hi
      have hh := intervalIntegral.continuousOn_primitive_interval hint
      rw [uIcc_of_le (by linarith : -B ≤ B)] at hh
      -- shift the lower endpoint of the primitive to zero
      have he : ∀ y ∈ Icc (-B) B, continuedDistance k hk.le n x y =
          ((scaledGenerator k hk.le n).distance x:ℂ)+I*((∫ t in -B..y, Jplus k n (shifted t x))-
            (∫ t in -B..(0:ℝ), Jplus k n (shifted t x))) := by
        intro y hy
        have h0 := intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (by rw [uIcc_of_le (by linarith : -B ≤ (0:ℝ)),uIcc_of_le (by linarith : -B ≤ B)]; exact fun t ht => ⟨ht.1,ht.2.trans hB⟩))
          (hJ.intervalIntegrable_of_Icc (by linarith : -B ≤ B) |>.mono_set (by
            rw [uIcc,uIcc_of_le (by linarith : -B ≤ B)]
            exact fun t ht => ⟨(le_min (by linarith) hy.1).trans ht.1,ht.2.trans (max_le hB hy.2)⟩))
        unfold continuedDistance
        rw [← h0]
        ring
      apply ContinuousOn.congr _ he
      exact continuousOn_const.add (continuousOn_const.mul (hh.sub continuousOn_const))
    · intro y hy
      exfalso
      linarith [hy.1,hy.2]
  unfold arcKernel
  exact (continuousOn_const.mul (hp.mul hJ)).mul ((((continuousOn_const.mul hD).div_const _)).cexp)

end M15.Normalized.ComplexGeometry
