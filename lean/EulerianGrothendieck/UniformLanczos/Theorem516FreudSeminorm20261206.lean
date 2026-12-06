import UniformLanczos.Theorem516FreudAssembly20261206
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Finset Metric
open scoped ContDiff
open UniformLanczos.Theorem516FreudAssembly20261206
namespace UniformLanczos.Theorem516FreudSeminorm20261206

theorem finite_freud_smooth (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n : ℕ) (h : ℝ) : ContDiff ℝ ∞ (finiteFreud η χ n h) := by
  induction n with
  | zero =>
    have he : finiteFreud η χ 0 h = extension η χ 0 := by
      funext y
      simp [finiteFreud]
    rw [he]
    exact extension_smooth η χ hη 0
  | succ n ih =>
    have he : finiteFreud η χ (n+1) h =
        fun x => finiteFreud η χ n h x + h^(n+1)*extension η χ (n+1) x := by
      funext x
      simp only [finiteFreud,Finset.sum_range_succ]
      ring
    rw [he]
    exact ih.add (contDiff_const.mul (extension_smooth η χ hη (n+1)))

theorem finite_freud_odd (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n : ℕ) (h x : ℝ) : finiteFreud η χ n h (-x) = -finiteFreud η χ n h x := by
  unfold finiteFreud
  simp_rw [extension_odd η χ hη,mul_neg,Finset.sum_neg_distrib]
  ring

theorem finite_freud_support (η χ : ContDiffBump (0:ℝ)) (n : ℕ) (h x : ℝ)
    (hx : max η.rOut χ.rOut ≤ |x|) : finiteFreud η χ n h x = 0 := by
  unfold finiteFreud
  simp_rw [extension_support η χ _ x hx,mul_zero,Finset.sum_const_zero,add_zero]

/-- Each derivative of the actual finite symbol is the finite sum of
the corresponding derivatives of the extended coefficients. -/
theorem finite_freud_derivative (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n p : ℕ) (h x : ℝ) :
    iteratedDeriv p (finiteFreud η χ n h) x =
      iteratedDeriv p (extension η χ 0) x +
        ∑ k ∈ range n,h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x := by
  induction n with
  | zero =>
    have he : finiteFreud η χ 0 h = extension η χ 0 := by
      funext y
      simp [finiteFreud]
    rw [he]
    simp
  | succ n ih =>
    have he : finiteFreud η χ (n+1) h = finiteFreud η χ n h +
        (fun y => h^(n+1)*extension η χ (n+1) y) := by
      funext y
      simp only [finiteFreud,Finset.sum_range_succ,Pi.add_apply]
      ring
    rw [he]
    have hf := ((contDiff_infty.mp (finite_freud_smooth η χ hη n h)) p).contDiffAt (x:=x)
    have hg := ((contDiff_infty.mp (extension_smooth η χ hη (n+1))) p).contDiffAt (x:=x)
    rw [iteratedDeriv_add hf (contDiffAt_const.mul hg),iteratedDeriv_const_mul hg,ih,Finset.sum_range_succ]
    ring

/-- A uniform bound on each fixed derivative order, on the entire
real line and for all 0≤h≤1. The support is independent of h. -/
theorem finite_freud_global_seminorm (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n p : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ h∈Set.Icc (0:ℝ) 1, ∀ x : ℝ,
      |iteratedDeriv p (finiteFreud η χ n h) x|≤D := by
  let R := max η.rOut χ.rOut
  let K := Metric.closedBall (0:ℝ) R
  let A : ℝ → ℝ := fun x => |iteratedDeriv p (extension η χ 0) x|+
      ∑ k ∈ range n, |iteratedDeriv p (extension η χ (k+1)) x|
  have hc (q : ℕ) : Continuous (iteratedDeriv p (extension η χ q)) :=
    ContDiff.continuous_iteratedDeriv' p ((contDiff_infty.mp (extension_smooth η χ hη q)) p)
  have hA : Continuous A := (hc 0).abs.add (continuous_finset_sum _ (fun k _ => (hc (k+1)).abs))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℝ) R).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro h hh x
  by_cases hx : x∈K
  · have hb := hD x hx
    have hA0 : 0≤A x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg hA0] at hb
    rw [finite_freud_derivative η χ hη]
    calc
      _ ≤ |iteratedDeriv p (extension η χ 0) x|+
        |∑ k ∈ range n,h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x| := abs_add_le _ _
      _ ≤ |iteratedDeriv p (extension η χ 0) x|+
        ∑ k ∈ range n, |h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x| := by
        apply add_le_add_left
        simpa only [Real.norm_eq_abs] using norm_sum_le (range n)
          (fun k => h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x)
      _ ≤ A x := by
        unfold A
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_pow,abs_of_nonneg hh.1]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (pow_le_one₀ hh.1 hh.2) (abs_nonneg (iteratedDeriv p (extension η χ (k+1)) x))
      _ ≤ |D| := hb.trans (le_abs_self _)
  · have hx' : R < |x| := by
      change x∉Metric.closedBall (0:ℝ) R at hx
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
      exact lt_of_not_ge hx
    let U : Set ℝ := {y | R < |y|}
    have ho : IsOpen U := isOpen_lt continuous_const continuous_abs
    have he : EqOn (finiteFreud η χ n h) (fun _ : ℝ => (0:ℝ)) U := by
      intro y hy
      exact finite_freud_support η χ n h y (le_of_lt hy)
    have hxU : x ∈ U := hx'
    rw [he.iteratedDeriv_of_isOpen ho p hxU]
    have hz : iteratedDeriv p (fun _ : ℝ => (0:ℝ)) x = 0 := by
      simpa only [zero_mul] using (iteratedDeriv_const_mul
        (f:=fun _ : ℝ => (1:ℝ)) (n:=p) (x:=x) contDiffAt_const (0:ℝ))
    rw [hz,abs_zero]
    exact abs_nonneg _

end UniformLanczos.Theorem516FreudSeminorm20261206
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_smooth
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_odd
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_support
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_derivative
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_global_seminorm
