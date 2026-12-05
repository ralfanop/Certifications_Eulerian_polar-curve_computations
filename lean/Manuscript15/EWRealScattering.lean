import Mathlib
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.EWRealScattering

theorem first_moment_tends_zero (M : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ n, 0 ≤ M n)
    (tail : ℝ → ℕ → ℝ)
    (ht : ∀ ε > 0, Tendsto (tail ε) atTop (𝓝 0))
    (hb : ∀ ε > 0, ∀ n, M n ≤ ε/a+tail ε n) :
    Tendsto M atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  have he : 0 < a*δ/2 := by positivity
  have hh := Metric.tendsto_atTop.mp (ht (a*δ/2) he) (δ/2) (by positivity)
  obtain ⟨N,hN⟩ := hh
  refine ⟨N, ?_⟩
  intro n hn
  have htail := hN n hn
  rw [Real.dist_eq, sub_zero] at htail ⊢
  rw [abs_of_nonneg (hM n)]
  have hbound := hb (a*δ/2) he n
  have heq : a*δ/2/a=δ/2 := by field_simp [ha.ne']
  rw [heq] at hbound
  linarith [le_abs_self (tail (a*δ/2) n)]

theorem jost_product_error (m d w : ℂ) (e f B : ℝ)
    (hm : ‖m-1‖ ≤ e) (hd : ‖d-w‖ ≤ f) (hw : ‖w‖ ≤ B) :
    ‖m*d-w‖ ≤ e*(B+f)+f := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans hm
  have h1 : ‖d‖ ≤ B+f := by
    calc
      ‖d‖ = ‖w+(d-w)‖ := by congr 1; ring
      _ ≤ ‖w‖+‖d-w‖ := norm_add_le _ _
      _ ≤ B+f := add_le_add hw hd
  calc
    ‖m*d-w‖ = ‖(m-1)*d+(d-w)‖ := by congr 1; ring
    _ ≤ ‖(m-1)*d‖+‖d-w‖ := norm_add_le _ _
    _ = ‖m-1‖*‖d‖+‖d-w‖ := by rw [norm_mul]
    _ ≤ e*(B+f)+f := add_le_add
      (mul_le_mul hm h1 (norm_nonneg _) h0) hd

theorem stable_denominator (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) : b/2 ≤ ‖z‖ := by
  have hh : ‖w‖ ≤ ‖z‖+‖w-z‖ := by
    calc
      ‖w‖ = ‖z+(w-z)‖ := by congr 1; ring
      _ ≤ ‖z‖+‖w-z‖ := norm_add_le _ _
  linarith

theorem normalized_transmission_error (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) :
    ‖Complex.I/z-Complex.I/w‖ ≤ 2*e/b^2 := by
  have hz := stable_denominator z w b e hb he hw h
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz
    linarith
  have hw0 : w ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hw
    linarith
  have he0 : 0 ≤ e := (norm_nonneg _).trans h
  have hd : b/2*b ≤ ‖z‖*‖w‖ :=
    mul_le_mul hz hw (by positivity) (norm_nonneg _)
  have heq : Complex.I/z-Complex.I/w=Complex.I*(w-z)/(z*w) := by
    field_simp [hz0,hw0] <;> ring
  rw [heq, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul]
  calc
    ‖w-z‖/(‖z‖*‖w‖) ≤ e/(‖z‖*‖w‖) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ ≤ e/(b/2*b) := div_le_div_of_nonneg_left he0 (by positivity) hd
    _ = 2*e/b^2 := by ring

end Manuscript15.EWRealScattering

#print axioms Manuscript15.EWRealScattering.first_moment_tends_zero
#print axioms Manuscript15.EWRealScattering.jost_product_error
#print axioms Manuscript15.EWRealScattering.stable_denominator
#print axioms Manuscript15.EWRealScattering.normalized_transmission_error
