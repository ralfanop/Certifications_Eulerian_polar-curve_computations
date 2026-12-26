import M15_V607B_HalfRay

noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory M15.Threshold
namespace M15.Normalized.ComplexGeometry
open RayData

theorem real_generator_over_distance_zero {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Tendsto (fun x : ℝ => x/(scaledGenerator k hk.le n).distance x) atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  have h0 := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (2:ℝ)
  simp only [mul_zero] at h0
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (by linarith) ((by linarith : 0 ≤ x).trans (g.distance_ge (by linarith)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hd : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
    have hquad := M15.Normalized.h_ge_quadratic (k:=k) n x
    have hdist := g.height_le_one_distance hx0.le
    change h k n x ≤ 1+g.distance x at hdist
    have hle : x^2/2 ≤ g.distance x := by linarith
    change x/g.distance x ≤ 2*x⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hd hx0).mpr
    linarith

/-- The previously established O(d^-5) nonlinear error is negligible
even on the finer exceptional-coupling scale x² d³. -/
theorem half_scaled_ray_freeCross_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : phase k n y=1) (F : ℝ → ℂ)
    (hF : ∀ᶠ x in atTop, ∃ d : RayData k n (1/2) y
      (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x ∧
      F x = ((scaledGenerator k hk.le n).distance x:ℂ)^3*
      freeCross (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x) (d.spatialMomentum x)) :
    Tendsto (fun x : ℝ => (x:ℂ)^2*F x) atTop
      (𝓝 (-(∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ))))) := by
  let g := scaledGenerator k hk.le n
  let B := fun x => ∫ s in Ioi (1:ℝ), halfRayScaledIntegrand k hk.le n y x s
  obtain ⟨R,hR,he⟩ := ray_born_scaled_identity hk hn (1/2) hy
  obtain ⟨T,C,hT,hC,herr⟩ := actual_ray_born_error hk hn (1/2) hy
  have hsmall : Tendsto (fun x : ℝ => (x:ℂ)^2*F x+B x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (real_generator_over_distance_zero hk n).pow 2
    have h' := h.const_mul C
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h'
    filter_upwards [hF,eventually_ge_atTop (max R T)] with x hx hx'
    obtain ⟨d,hd,hF'⟩ := hx
    have hxR := (le_max_left R T).trans hx'
    have hxT := (le_max_right R T).trans hx'
    have hx0 := hR.trans_le hxR
    have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
    have hb := he x hxR d hd
    have hb' : B x = (x:ℂ)^2*((g.distance x:ℂ)^3*d.bornTail x) := by
      change (∫ s in Ioi (1:ℝ), (x:ℂ)^2*rayScaledIntegrand k hk.le n (1/2) y x s) = _
      rw [MeasureTheory.integral_const_mul,← hb]
    rw [hF',hb',← mul_add,← mul_add,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hx0.le,Real.norm_of_nonneg hp.le]
    have hh := mul_le_mul_of_nonneg_left (herr x hxT d hd) (show 0 ≤ g.distance x^3 by positivity)
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg x)).trans_eq ?_
    change x^2*(g.distance x^3*(C/g.distance x^5)) = C*(x/g.distance x)^2
    field_simp [hp.ne'] <;> ring
  have h := hsmall.sub (halfRayScaled_integral_limit hk hn hy)
  simp only [zero_sub] at h
  exact h.congr (fun x => by change (x:ℂ)^2*F x+B x-B x=(x:ℂ)^2*F x; ring)

end M15.Normalized.ComplexGeometry
