import M15_V590R_MomentumDifferential

noncomputable section
set_option maxHeartbeats 500000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def ALinear : ℂ :=
  letI := moment2_finite _ g.profile_secondMoment
  solutionDerivative g.generator.scatteringProfile 1 c 0

def BLinear : ℂ :=
  letI := moment2_finite _ g.profile_secondMoment
  show ℂ from -g.zeroA c-(∫ y in Ioi (0:ℝ), modDerivativeLimit g.generator.scatteringProfile 1 c y)

theorem chart_A_derivative :
    Tendsto (fun r : ℝ => (g.centerA c (thresholdChart r)-g.zeroA c)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (g.ALinear c)) := by
  letI := moment2_finite _ g.profile_secondMoment
  apply (laplaceA_derivative g.generator.scatteringProfile 1 c).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [g.chart_centerA c hr,zeroA]

theorem chart_B_derivative :
    Tendsto (fun r : ℝ => (g.centerB c (thresholdChart r)-g.zeroB c)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (g.BLinear c)) := by
  letI := moment2_finite _ g.profile_secondMoment
  apply (laplaceB_derivative g.generator.scatteringProfile 1 c).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [g.chart_centerB c hr,zeroB]

def impedanceQuadratic :=
    -(g.thresholdIntegral c)/(g.zeroA c)^2+g.ALinear c/(g.zeroA c)^3

def admittanceQuadratic :=
    g.thresholdIntegral c/(g.zeroB c)^2-g.BLinear c/(g.zeroB c)^3

theorem chart_impedance_quadratic (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-g.zeroB c/g.zeroA c+(r:ℂ)/(g.zeroA c)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.impedanceQuadratic c)) := by
  letI := moment2_finite _ g.profile_secondMoment
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper c
  let A := laplaceA g.generator.scatteringProfile 1 c
  let B := laplaceB g.generator.scatteringProfile 1 c
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (A 0)) :=
    (laplaceA_cont _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := quotient_quadratic_of_cross A B (g.ALinear c) (g.thresholdIntegral c) hA ha
    (laplaceA_derivative _ _ _) (laplaceCross_quadratic _ _ _ C hC hv)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [A,B,impedance,g.chart_centerA c hr,g.chart_centerB c hr,zeroA,zeroB]

theorem chart_admittance_quadratic (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.admittance c (thresholdChart r)-g.zeroA c/g.zeroB c-(r:ℂ)/(g.zeroB c)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.admittanceQuadratic c)) := by
  letI := moment2_finite _ g.profile_secondMoment
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper c
  let A := laplaceA g.generator.scatteringProfile 1 c
  let B := laplaceB g.generator.scatteringProfile 1 c
  have hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (B 0)) :=
    (laplaceB_cont _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := reciprocal_quadratic_of_cross A B (g.BLinear c) (g.thresholdIntegral c) hB hb
    (laplaceB_derivative _ _ _) (laplaceCross_quadratic _ _ _ C hC hv)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [A,B,admittance,g.chart_centerA c hr,g.chart_centerB c hr,zeroA,zeroB]

theorem chart_impedance_no_quadratic_log (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-g.zeroB c/g.zeroA c+(r:ℂ)/(g.zeroA c)^2)/
      ((r:ℂ)^2*(Real.log (1/r):ℂ))) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  quadratic_log_cancels _ _ (g.chart_impedance_quadratic c ha)

theorem chart_admittance_no_quadratic_log (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.admittance c (thresholdChart r)-g.zeroA c/g.zeroB c-(r:ℂ)/(g.zeroB c)^2)/
      ((r:ℂ)^2*(Real.log (1/r):ℂ))) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  quadratic_log_cancels _ _ (g.chart_admittance_quadratic c hb)

end M15.Normalized.ComplexGeometry.LogGeometry
