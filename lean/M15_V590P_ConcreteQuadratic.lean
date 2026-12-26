import M15_V590P_ThresholdQuadratic
import M15_V590P_GreenThresholdExpansion

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def thresholdCross (r : ℝ) :=
  g.zeroA c*g.centerB c (thresholdChart r)-g.zeroB c*g.centerA c (thresholdChart r)

def thresholdIntegral :=
  ∫ x in Ioi (0:ℝ), laplaceSol g.generator.scatteringProfile 1 c 0 x^2-1

theorem concrete_threshold_cross_integral {r : ℝ} (hr : 0 < r) :
    g.thresholdCross c r = -(r:ℂ)^2*(∫ x in Ioi (0:ℝ), laplaceProduct g.generator.scatteringProfile 1 c r x) := by
  rw [thresholdCross,g.chart_centerA c hr,g.chart_centerB c hr]
  exact laplaceCross_integral g.generator.scatteringProfile 1 c hr

theorem concrete_threshold_cross_linear :
    Tendsto (fun r : ℝ => g.thresholdCross c r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  apply (laplaceCross_linear g.generator.scatteringProfile 1 c).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [thresholdCross,g.chart_centerA c hr,g.chart_centerB c hr]
  rfl

theorem concrete_threshold_cross_quadratic :
    Tendsto (fun r : ℝ => (g.thresholdCross c r+(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ))
      (𝓝 (-(g.thresholdIntegral c))) := by
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper c
  apply (laplaceCross_quadratic g.generator.scatteringProfile 1 c C hC hv).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [thresholdCross,g.chart_centerA c hr,g.chart_centerB c hr]
  rfl

theorem concrete_threshold_integral_integrable :
    IntegrableOn (fun x : ℝ => laplaceSol g.generator.scatteringProfile 1 c 0 x^2-1) (Ioi 0) := by
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper c
  apply (tailMajor_integrable (∑' j,major 0 g.generator.scatteringProfile 1 c j) C).mono'
  · exact (((laplaceSol_cont g.generator.scatteringProfile 1 c 0).pow 2).sub continuous_const).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [reducedProduct,pow_two] using reducedProduct_bound g.generator.scatteringProfile 1 c C hC hv
      (r:=0) (x:=x) le_rfl (le_of_lt hx)

theorem concrete_threshold_no_cross_log :
    Tendsto (fun r : ℝ => (g.thresholdCross c r+(r:ℂ))/((r:ℂ)^2*(Real.log (1/r):ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log (1/r)) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hInv : Tendsto (fun r : ℝ => ((Real.log (1/r):ℂ))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp (tendsto_inv_atTop_zero.comp hlog)
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using h
  have h := (g.concrete_threshold_cross_quadratic c).mul hInv
  simp only [mul_zero] at h
  apply h.congr
  intro r
  simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]

end M15.Normalized.ComplexGeometry.LogGeometry
