import M15_V607B_HalfScale

noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral M15.Threshold
open scoped Interval
namespace M15.Normalized.ComplexGeometry

def halfArcKernel (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (x y : ℝ) : ℂ :=
  (x:ℂ)^2 * arcKernel k hk n (1/2) x y

def halfArcLimit (k : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  I*(halfBeta k n*(2*(n:ℂ)*(k:ℂ)))/(phase k n y)^3 * Complex.exp (-2*phase k n y)

theorem halfArcKernel_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Tendsto (fun x => halfArcKernel k hk.le n x y) atTop (𝓝 (halfArcLimit k n y)) := by
  have h₁ := (joint_half_scaled_weight hk hn (B:=|y|) (abs_nonneg y)).comp (tailFilter_fixed y)
  have h₂ := (joint_distance_normalized hk hn (B:=|y|) (abs_nonneg y)).comp (tailFilter_fixed y)
  have hp : phase k n y ≠ 0 := Complex.exp_ne_zero _
  have hf := ((h₂.mul_const (phase k n y)).const_mul (-2:ℂ)).cexp
  simp only [one_mul] at hf
  have h := ((h₁.const_mul I).div_const ((phase k n y)^3)).mul hf
  -- The parentheses in div_const are explicit below to avoid precedence ambiguity.
  change Tendsto _ _ (𝓝 (halfArcLimit k n y)) at h
  apply h.congr'
  filter_upwards [] with x
  unfold halfArcKernel arcKernel
  simp only [Function.comp_def]
  have he : -2*(continuedDistance k hk.le n x y /
      (((scaledGenerator k hk.le n).distance x:ℂ)*phase k n y)*phase k n y) =
      -2*continuedDistance k hk.le n x y/((scaledGenerator k hk.le n).distance x:ℂ) := by
    rw [← div_div,div_mul_cancel₀ _ hp,← mul_div_assoc]
  rw [he]
  field_simp [hp] <;> ring

theorem uniform_halfArcKernel_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ‖halfArcKernel k hk.le n x y‖ ≤ (‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4 := by
  have h₁ := (joint_half_scaled_weight hk hn hB).norm
  have h₂ := (joint_distance_normalized hk hn hB).norm
  have hu₁ := h₁.eventually_lt_const (by linarith : ‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖ < ‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖+1)
  have hu₂ := h₂.eventually_lt_const (by norm_num : ‖(1:ℂ)‖ < 2)
  obtain ⟨R,hR⟩ := tail_eventually_uniform (hu₁.and hu₂)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx y hy => ?_⟩
  have h := hR x ((le_max_left _ _).trans hx) y hy
  have hp : phase k n y ≠ 0 := Complex.exp_ne_zero _
  let d := (scaledGenerator k hk.le n).distance x
  let w := continuedDistance k hk.le n x y
  let U := P k n (1/2) (shifted y x)*Jplus k n (shifted y x)
  have hd : 0 < d := (zero_lt_one.trans_le ((le_max_right _ _).trans hx)).trans_le
    ((scaledGenerator k hk.le n).distance_ge (by linarith [le_max_right R (1:ℝ)]))
  have hnorm₁ : ‖(x:ℂ)^2*((d:ℂ)^3*U)‖ ≤ ‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖+1 := by
    apply le_of_lt
    have h' := h.1
    change ‖(x:ℂ)^2*(((d:ℂ)^3*(phase k n y)^3)*U)‖ < _ at h'
    simpa only [norm_mul,norm_pow (phase k n y),phase_norm,one_pow,mul_one] using h'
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
  change ‖(x:ℂ)^2*(I*(d:ℂ)^3*U*Complex.exp (-2*w/(d:ℂ)))‖ ≤ _
  rw [show (x:ℂ)^2*(I*(d:ℂ)^3*U*Complex.exp (-2*w/(d:ℂ))) =
    I*((x:ℂ)^2*((d:ℂ)^3*U))*Complex.exp (-2*w/(d:ℂ)) by ring,
    norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_mul hnorm₁ hexp (norm_nonneg _) (by positivity)


theorem halfArcKernel_continuousOn {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ContinuousOn (halfArcKernel k hk.le n x) (Icc (-B) B) := by
  obtain ⟨R,hR,h⟩ := arcKernel_continuousOn (n:=n) hk hn (1/2) (B:=B)
  exact ⟨R,hR,fun x hx => continuousOn_const.mul (h x hx)⟩

theorem halfArcKernel_integral_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    Tendsto (fun x => ∫ y in a..b, halfArcKernel k hk.le n x y) atTop
      (𝓝 (∫ y in a..b, halfArcLimit k n y)) := by
  let B := max |a| |b|
  have hB : 0 ≤ B := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨R,hR,hcont⟩ := halfArcKernel_continuousOn (n:=n) hk hn (B:=B)
  obtain ⟨T,hT,hbound⟩ := uniform_halfArcKernel_bound hk hn hB
  let C := (‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4
  have hc (u v : ℝ) (h₁ : -B ≤ u) (h₂ : v ≤ B) :
      Tendsto (fun x => ∫ y in Ioc u v, halfArcKernel k hk.le n x y) atTop
        (𝓝 (∫ y in Ioc u v, halfArcLimit k n y)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [eventually_ge_atTop R] with x hx
      exact ((hcont x hx).mono (fun y hy => ⟨h₁.trans hy.1.le,hy.2.trans h₂⟩)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [eventually_ge_atTop T] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hbound x hx y (abs_le.mpr ⟨h₁.trans hy.1.le,hy.2.trans h₂⟩)
    · exact integrable_const _
    · exact ae_of_all _ fun y => halfArcKernel_limit hk hn y
  have ha : |a| ≤ B := le_max_left _ _
  have hb : |b| ≤ B := le_max_right _ _
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact (hc a b ha'.1 hb'.2).sub (hc b a hb'.1 ha'.2)

theorem halfArcLimit_eq_loop (k : ℝ) (n : ℕ) (y : ℝ) :
    halfArcLimit k n y = (2*(n:ℂ)*(k:ℂ))*loopIntegrand (halfBeta k n) (2*(n:ℝ)*k*y) := by
  have hph : phase k n y = Complex.exp (((2*(n:ℝ)*k*y:ℝ):ℂ)*I) := by
    unfold phase
    push_cast
    ring
  unfold halfArcLimit loopIntegrand
  rw [← hph]
  have hnz : phase k n y ≠ 0 := Complex.exp_ne_zero _
  field_simp [hnz] <;> ring

theorem halfArcLimit_turn {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    (∫ y in (0:ℝ)..turnShift k n j, halfArcLimit k n y) =
      (4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I) := by
  let aL : ℝ := 2*(n:ℝ)*k
  have haL : 0 < aL := by dsimp [aL]; positivity
  have h := intervalIntegral.integral_comp_mul_left (a:=0) (b:=turnShift k n j)
    (f:=loopIntegrand (halfBeta k n)) haL.ne'
  have he : aL*turnShift k n j = ((-j:ℤ):ℝ)*(2*Real.pi) := by
    unfold turnShift
    push_cast
    change aL*(-(j:ℝ)*(2*Real.pi)/aL)=_
    field_simp [haL.ne'] <;> ring
  have hcast : (aL:ℂ) = 2*(n:ℂ)*(k:ℂ) := by unfold aL; push_cast; ring
  simp only [mul_zero] at h
  rw [he,arbitrary_winding_cubic_residue] at h
  simp_rw [halfArcLimit_eq_loop,← hcast]
  change (∫ x in (0:ℝ)..turnShift k n j, (aL:ℂ)*loopIntegrand (halfBeta k n) (aL*x))=_
  rw [intervalIntegral.integral_const_mul,h,Complex.real_smul]
  push_cast
  have hz : (aL:ℂ) ≠ 0 := by exact_mod_cast haL.ne'
  field_simp [hz]
  <;> ring

/-- The normalized cubic Born jump is computed for every actual
Eulerian deformation turn, not merely for an exact power-tail model. -/
theorem half_concrete_born_jump {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Tendsto (fun x => ∫ y in (0:ℝ)..turnShift k n j, halfArcKernel k hk.le n x y)
      atTop (𝓝 ((4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I))) := by
  rw [← halfArcLimit_turn hk hn j]
  exact halfArcKernel_integral_limit hk hn 0 _

theorem half_arc_nonlinear_error_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (a : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ x ≥ R,
      ∀ (S : ℝ → ℂ) (ε : ℝ), 0 ≤ ε →
        ContinuousOn S [[(0:ℝ),a]] → (∀ y ∈ [[(0:ℝ),a]], ‖S y-1‖ ≤ ε) →
        ‖(∫ y in (0:ℝ)..a, halfArcKernel k hk.le n x y*S y)-
          (∫ y in (0:ℝ)..a, halfArcKernel k hk.le n x y)‖ ≤ |a| * C * ε := by
  let B := |a|
  obtain ⟨R,hR,hcont⟩ := halfArcKernel_continuousOn hk hn (B:=B)
  obtain ⟨T,hT,hbound⟩ := uniform_halfArcKernel_bound hk hn (abs_nonneg a)
  let C := (‖halfBeta k n*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨max R T,C,hR.trans_le (le_max_left _ _),hC,fun x hx S ε hε hS hεS => ?_⟩
  have hxR := (le_max_left R T).trans hx
  have hxT := (le_max_right R T).trans hx
  have hinc : [[(0:ℝ),a]] ⊆ Icc (-B) B := by
    intro y hy
    rw [uIcc] at hy
    have hB₀ : 0 ≤ B := abs_nonneg _
    have ha : -B ≤ a ∧ a ≤ B := abs_le.mp le_rfl
    exact ⟨(le_min (by linarith) ha.1).trans hy.1,hy.2.trans (max_le hB₀ ha.2)⟩
  have hK := (hcont x hxR).mono hinc
  rw [← intervalIntegral.integral_sub (hK.mul hS).intervalIntegrable hK.intervalIntegrable]
  have he : (fun y => halfArcKernel k hk.le n x y*S y-halfArcKernel k hk.le n x y) =
      fun y => halfArcKernel k hk.le n x y*(S y-1) := by funext y; ring
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=a)
    (f:=fun y => halfArcKernel k hk.le n x y*(S y-1)) (C:=C*ε)
    (fun y hy => by
      rw [norm_mul]
      have hy' := uIoc_subset_uIcc hy
      exact mul_le_mul (hbound x hxT y (abs_le.mpr (hinc hy'))) (hεS y hy')
        (norm_nonneg _) hC)
  convert h using 1 <;> ring

theorem half_nonlinear_arc_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (j : ℤ) (S : ℝ → ℝ → ℂ) (ε : ℝ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hS : ∀ᶠ x in atTop, 0 ≤ ε x ∧ ContinuousOn (S x) [[(0:ℝ),turnShift k n j]] ∧
      ∀ y ∈ [[(0:ℝ),turnShift k n j]], ‖S x y-1‖ ≤ ε x) :
    Tendsto (fun x => ∫ y in (0:ℝ)..turnShift k n j, halfArcKernel k hk.le n x y*S x y)
      atTop (𝓝 ((4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I))) := by
  obtain ⟨R,C,hR,hC,hb⟩ := half_arc_nonlinear_error_bound hk hn (turnShift k n j)
  have hzero : Tendsto (fun x => (∫ y in (0:ℝ)..turnShift k n j, halfArcKernel k hk.le n x y*S x y)-
      (∫ y in (0:ℝ)..turnShift k n j, halfArcKernel k hk.le n x y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hε.const_mul (|turnShift k n j| * C)
    simp only [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hS,eventually_ge_atTop R] with x hx hxR
    exact hb x hxR (S x) (ε x) hx.1 hx.2.1 hx.2.2
  have h := hzero.add (half_concrete_born_jump hk hn j)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with x
  ring

end M15.Normalized.ComplexGeometry
