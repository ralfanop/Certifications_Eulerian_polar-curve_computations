import M15_V590J_RayNormalization

/-! The connector at spatial infinity disappears for any uniformly bounded
factor multiplying the full Eulerian potential and Jacobian. This is
the quantitative tail estimate required in an analytic contour argument. -/
noncomputable section
set_option maxHeartbeats 500000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

theorem vertical_connector_bound {k : ℝ} {n : ℕ} {c : ℂ} {R C y x B : ℝ}
    (_hR : 0 < R) (hx : R ≤ x) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hm : ∀ z ∈ stripEnd R |y|, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6)
    (f : ℂ → ℂ) (hf : ∀ z ∈ stripEnd R |y|, ‖f z‖ ≤ B) :
    ‖I*(∫ t in (0:ℝ)..y, (P k n c (shifted t x)*Jplus k n (shifted t x))*f (shifted t x))‖ ≤
      |y| *(C*B)/x^6 := by
  rw [norm_mul,Complex.norm_I,one_mul]
  have ht (t : ℝ) (ht : t ∈ [[(0:ℝ),y]]) : shifted t x ∈ stripEnd R |y| := by
    refine ⟨by simpa [shifted_re] using hx,?_⟩
    rw [shifted_im,abs_le]
    exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg y)) (neg_abs_le y)).trans ht.1,
      ht.2.trans (max_le (abs_nonneg y) (le_abs_self y))⟩
  have hb (t : ℝ) (h : t ∈ [[(0:ℝ),y]]) :
      ‖(P k n c (shifted t x)*Jplus k n (shifted t x))*f (shifted t x)‖ ≤ C*B/x^6 := by
    rw [norm_mul]
    have hh := hm (shifted t x) (ht t h)
    rw [shifted_re] at hh
    calc
      _ ≤ (C/x^6)*B := mul_le_mul hh (hf _ (ht t h)) (norm_nonneg _) (div_nonneg hC (by positivity))
      _ = _ := by ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hb t (uIoc_subset_uIcc ht))
  rw [sub_zero] at hh
  calc
    _ ≤ (C*B/x^6)*|y| := hh
    _ = _ := by ring

theorem vertical_connector_tendsto {k : ℝ} {n : ℕ} {c : ℂ} {R C y B : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hm : ∀ z ∈ stripEnd R |y|, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6)
    (f : ℂ → ℂ) (hf : ∀ z ∈ stripEnd R |y|, ‖f z‖ ≤ B) :
    Tendsto (fun x : ℝ => I*(∫ t in (0:ℝ)..y,
      (P k n c (shifted t x)*Jplus k n (shifted t x))*f (shifted t x))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_ge_atTop R |>.mono fun x hx => vertical_connector_bound hR hx hC hB hm f hf)
  have h : Tendsto (fun x : ℝ => (x^6)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 6 ≠ 0))
  simpa [div_eq_mul_inv] using h.const_mul (|y| *(C*B))

end M15.Normalized.ComplexGeometry
