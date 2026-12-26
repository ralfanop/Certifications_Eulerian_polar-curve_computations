import M15_V590J_Connector

/-! Infinite-rectangle deformation for actual Eulerian potential mass,
including bounded holomorphic factors. The boundary at infinity vanishes,
not just the boundary of a finite rectangle. -/
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

theorem interval_integral_tail_tendsto {f : ℝ → ℂ} {a : ℝ} (hf : IntegrableOn f (Ioi a)) :
    Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (𝓝 (∫ x in Ioi a, f x)) := by
  have ht := tendsto_setIntegral_of_monotone (f:=f) (μ:=volume) (s:=fun b : ℝ => Ioc a b)
    (fun _ => measurableSet_Ioc) (fun _ _ h => Ioc_subset_Ioc_right h) (by simpa only [iUnion_Ioc_right] using hf)
  rw [iUnion_Ioc_right] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (intervalIntegral.integral_of_le hb).symm

theorem weighted_horizontal_integrable {k : ℝ} {n : ℕ} {c : ℂ} {R C y B a v : ℝ}
    (hR : 0 < R) (ha : R ≤ a) (hC : 0 ≤ C) (_hB : 0 ≤ B) (hv : |v| ≤ |y|)
    (hreg : ∀ z ∈ stripEnd R |y|, z ∈ regular k n ∧ z ∈ outer k n)
    (hm : ∀ z ∈ stripEnd R |y|, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (stripEnd R |y|))
    (hb : ∀ z ∈ stripEnd R |y|, ‖f z‖ ≤ B) :
    IntegrableOn (fun x => (P k n c (shifted v x)*Jplus k n (shifted v x))*f (shifted v x)) (Ioi a) := by
  have hmemb (x : ℝ) (hx : x ∈ Ioi a) : shifted v x ∈ stripEnd R |y| :=
    ⟨by simpa [shifted_re] using ha.trans hx.le,by simpa [shifted_im] using hv⟩
  have hcont : ContinuousOn (fun x => (P k n c (shifted v x)*Jplus k n (shifted v x))*f (shifted v x)) (Ioi a) := by
    intro x hx
    have h := hreg _ (hmemb x hx)
    exact (((P_analytic k n c h.1).mul (Jplus_analytic k n h.2)).mul
      (hf _ (hmemb x hx))).continuousAt.comp (shifted_cont v).continuousAt |>.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => x^(-6:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (hR.trans_le ha)
  apply (hi.const_mul (C*B)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul]
  have h := hm _ (hmemb x hx)
  rw [shifted_re] at h
  calc
    _ ≤ (C/x^6)*B := mul_le_mul h (hb _ (hmemb x hx)) (norm_nonneg _) (div_nonneg hC (by positivity))
    _ = _ := by rw [Real.rpow_neg (hR.trans_le ha |>.trans hx).le,show (6:ℝ)=(6:ℕ) by norm_num,
        Real.rpow_natCast]; ring

theorem weighted_infinite_rectangle {k : ℝ} {n : ℕ} {c : ℂ} {R C y B a : ℝ}
    (hR : 0 < R) (ha : R ≤ a) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hreg : ∀ z ∈ stripEnd R |y|, z ∈ regular k n ∧ z ∈ outer k n)
    (hm : ∀ z ∈ stripEnd R |y|, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (stripEnd R |y|))
    (hb : ∀ z ∈ stripEnd R |y|, ‖f z‖ ≤ B) :
    (∫ x in Ioi a, (P k n c (shifted 0 x)*Jplus k n (shifted 0 x))*f (shifted 0 x)) =
      I*(∫ t in (0:ℝ)..y, (P k n c (shifted t a)*Jplus k n (shifted t a))*f (shifted t a)) +
      (∫ x in Ioi a, (P k n c (shifted y x)*Jplus k n (shifted y x))*f (shifted y x)) := by
  let F := fun z => (P k n c z*Jplus k n z)*f z
  have hF : AnalyticOnNhd ℂ F (stripEnd R |y|) := fun z hz =>
    ((P_analytic k n c (hreg z hz).1).mul (Jplus_analytic k n (hreg z hz).2)).mul (hf z hz)
  have h0 := weighted_horizontal_integrable hR ha hC hB (v:=0) (by simp) hreg hm f hf hb
  have hy := weighted_horizontal_integrable hR ha hC hB (v:=y) le_rfl hreg hm f hf hb
  have hL := interval_integral_tail_tendsto h0
  have hU := interval_integral_tail_tendsto hy
  have hV := vertical_connector_tendsto hR hC hB hm f hb
  have ht := ((hL.sub hU).add hV).sub (tendsto_const_nhds (x:=I*(∫ t in (0:ℝ)..y,F (shifted t a))))
  have he : ∀ᶠ b : ℝ in atTop,
      ((∫ x in a..b,F (shifted 0 x))-(∫ x in a..b,F (shifted y x)))+
        I*(∫ t in (0:ℝ)..y,F (shifted t b))-I*(∫ t in (0:ℝ)..y,F (shifted t a)) = 0 := by
    filter_upwards [eventually_ge_atTop R] with b hb'
    have hz : (a:ℂ) ∈ stripEnd R |y| := by simp [stripEnd,ha,abs_nonneg]
    have hw : shifted y b ∈ stripEnd R |y| := by simp [stripEnd,shifted_re,shifted_im,hb']
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (a:ℂ) (shifted y b)
      (fun z hz' => (hF z (stripEnd_rectangle hz hw hz')).differentiableAt.differentiableWithinAt)
    simp only [Complex.ofReal_re,Complex.ofReal_im,shifted_re,shifted_im,smul_eq_mul] at hh
    exact hh
  have hzero := tendsto_nhds_unique (ht.congr' he) (tendsto_const_nhds (x:=(0:ℂ)))
  dsimp [F] at hzero
  linear_combination hzero

end M15.Normalized.ComplexGeometry
