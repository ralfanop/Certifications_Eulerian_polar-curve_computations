import M15_V590S_ActualArc
import M15_V590S_CubicResidue

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem arcKernel_integral_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (a b : ℝ) :
    Tendsto (fun x => ∫ y in a..b, arcKernel k hk.le n c x y) atTop
      (𝓝 (∫ y in a..b, arcLimit k n c y)) := by
  let B := max |a| |b|
  have hB : 0 ≤ B := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨R,hR,hcont⟩ := arcKernel_continuousOn (n:=n) hk hn c (B:=B)
  obtain ⟨T,hT,hbound⟩ := uniform_arcKernel_bound hk hn c hB
  let C := (‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1)*Real.exp 4
  have hc (u v : ℝ) (h₁ : -B ≤ u) (h₂ : v ≤ B) :
      Tendsto (fun x => ∫ y in Ioc u v, arcKernel k hk.le n c x y) atTop
        (𝓝 (∫ y in Ioc u v, arcLimit k n c y)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [eventually_ge_atTop R] with x hx
      exact ((hcont x hx).mono (fun y hy => ⟨h₁.trans hy.1.le,hy.2.trans h₂⟩)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [eventually_ge_atTop T] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hbound x hx y (abs_le.mpr ⟨h₁.trans hy.1.le,hy.2.trans h₂⟩)
    · exact integrable_const _
    · exact ae_of_all _ fun y => arcKernel_limit hk hn c y
  have ha : |a| ≤ B := le_max_left _ _
  have hb : |b| ≤ B := le_max_right _ _
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact (hc a b ha'.1 hb'.2).sub (hc b a hb'.1 ha'.2)

def turnShift (k : ℝ) (n : ℕ) (j : ℤ) : ℝ := -(j:ℝ)*(2*Real.pi)/(2*(n:ℝ)*k)

theorem turnShift_eq_logShift {k : ℝ} {n : ℕ}
    (j : ℤ) {r : ℝ} (_hr : 0 < r) :
    logShift k n (LogGeometry.deck j (thresholdChart r)) = turnShift k n j := by
  unfold logShift LogGeometry.deck thresholdChart turnShift
  simp [Complex.add_im,Complex.mul_im]

theorem arcLimit_eq_loop (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) :
    arcLimit k n c y = (2*(n:ℂ)*(k:ℂ))*loopIntegrand (inverseFourth k n c) (2*(n:ℝ)*k*y) := by
  have hph : phase k n y = Complex.exp (((2*(n:ℝ)*k*y:ℝ):ℂ)*I) := by
    unfold phase
    push_cast
    ring
  unfold arcLimit loopIntegrand
  rw [← hph]
  have hnz : phase k n y ≠ 0 := Complex.exp_ne_zero _
  field_simp [hnz] <;> ring

theorem arcLimit_turn {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (j : ℤ) :
    (∫ y in (0:ℝ)..turnShift k n j, arcLimit k n c y) =
      (4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I) := by
  let aL : ℝ := 2*(n:ℝ)*k
  have haL : 0 < aL := by dsimp [aL]; positivity
  have h := intervalIntegral.integral_comp_mul_left (a:=0) (b:=turnShift k n j)
    (f:=loopIntegrand (inverseFourth k n c)) haL.ne'
  have he : aL*turnShift k n j = ((-j:ℤ):ℝ)*(2*Real.pi) := by
    unfold turnShift
    push_cast
    change aL*(-(j:ℝ)*(2*Real.pi)/aL)=_
    field_simp [haL.ne'] <;> ring
  have hcast : (aL:ℂ) = 2*(n:ℂ)*(k:ℂ) := by unfold aL; push_cast; ring
  simp only [mul_zero] at h
  rw [he,arbitrary_winding_cubic_residue] at h
  simp_rw [arcLimit_eq_loop,← hcast]
  change (∫ x in (0:ℝ)..turnShift k n j, (aL:ℂ)*loopIntegrand (inverseFourth k n c) (aL*x))=_
  rw [intervalIntegral.integral_const_mul,h,Complex.real_smul]
  push_cast
  have hz : (aL:ℂ) ≠ 0 := by exact_mod_cast haL.ne'
  field_simp [hz]
  <;> ring

/-- The normalized cubic Born jump is computed for every actual
Eulerian deformation turn, not merely for an exact power-tail model. -/
theorem concrete_cubic_born_jump {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (j : ℤ) :
    Tendsto (fun x => ∫ y in (0:ℝ)..turnShift k n j, arcKernel k hk.le n c x y)
      atTop (𝓝 ((4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I))) := by
  rw [← arcLimit_turn hk hn c j]
  exact arcKernel_integral_limit hk hn c 0 _

theorem concrete_cubic_born_jump_ne {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (hc : c ≠ 1/2) {j : ℤ} (hj : j ≠ 0) :
    (4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((inverseFourth_ne_iff hk hn c).mpr hc))
    (by exact_mod_cast hj)) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)

end M15.Normalized.ComplexGeometry
