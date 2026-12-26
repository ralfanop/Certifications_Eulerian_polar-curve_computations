import M15_V590S_RayChangeVariables

/-! Quantitative error transfer for the nonlinear connector integral.
Together with horizontal-ray cancellation, only matching the global
holomorphic solution at the moving endpoint remains. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

theorem arc_nonlinear_error_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (a : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ x ≥ R,
      ∀ (S : ℝ → ℂ) (ε : ℝ), 0 ≤ ε →
        ContinuousOn S [[(0:ℝ),a]] → (∀ y ∈ [[(0:ℝ),a]], ‖S y-1‖ ≤ ε) →
        ‖(∫ y in (0:ℝ)..a, arcKernel k hk.le n c x y*S y)-
          (∫ y in (0:ℝ)..a, arcKernel k hk.le n c x y)‖ ≤ |a| * C * ε := by
  let B := |a|
  obtain ⟨R,hR,hcont⟩ := arcKernel_continuousOn hk hn c (B:=B)
  obtain ⟨T,hT,hbound⟩ := uniform_arcKernel_bound hk hn c (abs_nonneg a)
  let C := (‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4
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
  have he : (fun y => arcKernel k hk.le n c x y*S y-arcKernel k hk.le n c x y) =
      fun y => arcKernel k hk.le n c x y*(S y-1) := by funext y; ring
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=a)
    (f:=fun y => arcKernel k hk.le n c x y*(S y-1)) (C:=C*ε)
    (fun y hy => by
      rw [norm_mul]
      have hy' := uIoc_subset_uIcc hy
      exact mul_le_mul (hbound x hxT y (abs_le.mpr (hinc hy'))) (hεS y hy')
        (norm_nonneg _) hC)
  convert h using 1 <;> ring

theorem nonlinear_arc_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (j : ℤ) (S : ℝ → ℝ → ℂ) (ε : ℝ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hS : ∀ᶠ x in atTop, 0 ≤ ε x ∧ ContinuousOn (S x) [[(0:ℝ),turnShift k n j]] ∧
      ∀ y ∈ [[(0:ℝ),turnShift k n j]], ‖S x y-1‖ ≤ ε x) :
    Tendsto (fun x => ∫ y in (0:ℝ)..turnShift k n j, arcKernel k hk.le n c x y*S x y)
      atTop (𝓝 ((4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I))) := by
  obtain ⟨R,C,hR,hC,hb⟩ := arc_nonlinear_error_bound hk hn c (turnShift k n j)
  have hzero : Tendsto (fun x => (∫ y in (0:ℝ)..turnShift k n j, arcKernel k hk.le n c x y*S x y)-
      (∫ y in (0:ℝ)..turnShift k n j, arcKernel k hk.le n c x y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hε.const_mul (|turnShift k n j| * C)
    simp only [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hS,eventually_ge_atTop R] with x hx hxR
    exact hb x hxR (S x) (ε x) hx.1 hx.2.1 hx.2.2
  have h := hzero.add (concrete_cubic_born_jump hk hn c j)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with x
  ring

end M15.Normalized.ComplexGeometry
