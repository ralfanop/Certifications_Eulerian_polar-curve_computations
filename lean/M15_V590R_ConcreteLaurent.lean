import M15_V590R_ConcreteScalar
import M15_V590R_ReciprocalLaurent

noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedTactic false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem chart_even_laurent_constant (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => g.admittance c (thresholdChart r)+(g.zeroA c)^2/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-g.impedanceQuadratic c/(-1/(g.zeroA c)^2)^2)) := by
  have h₁ := g.chart_impedance_linear c ha
  have h₂ := g.chart_impedance_quadratic c ha
  simp only [hb,zero_div,sub_zero] at h₁ h₂
  have h₂' : Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-(-1/(g.zeroA c)^2)*(r:ℂ))/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.impedanceQuadratic c)) := by
    apply h₂.congr
    intro r
    congr 1
    ring
  have h := reciprocal_constant_of_quadratic _ _ _
    (div_ne_zero (by norm_num) (pow_ne_zero 2 ha)) h₁ h₂'
  apply h.congr
  intro r
  rw [impedance,reciprocal_mutual,← admittance]
  congr 1
  simp [div_eq_mul_inv,mul_assoc,mul_comm]

theorem chart_odd_laurent_constant (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => g.impedance c (thresholdChart r)-(g.zeroB c)^2/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-g.admittanceQuadratic c/(1/(g.zeroB c)^2)^2)) := by
  have h₁ := g.chart_admittance_linear c hb
  have h₂ := g.chart_admittance_quadratic c hb
  simp only [ha,zero_div,sub_zero] at h₁ h₂
  have h₂' : Tendsto (fun r : ℝ => (g.admittance c (thresholdChart r)-(1/(g.zeroB c)^2)*(r:ℂ))/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.admittanceQuadratic c)) := by
    apply h₂.congr
    intro r
    congr 1
    ring
  have h := reciprocal_constant_of_quadratic _ _ _
    (div_ne_zero (by norm_num) (pow_ne_zero 2 hb)) h₁ h₂'
  apply h.congr
  intro r
  rw [admittance,reciprocal_mutual,← impedance]
  congr 1
  simp [div_eq_mul_inv,mul_assoc,mul_comm]

end M15.Normalized.ComplexGeometry.LogGeometry
