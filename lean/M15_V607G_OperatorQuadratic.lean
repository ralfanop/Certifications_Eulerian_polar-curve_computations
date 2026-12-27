import M15_V590R_ConcreteScalar
import M15_V590Q_OperatorRadial

/-! The concrete scalar second-order cancellations imply an actual
second-order expansion of the weighted projective resolvent in norm,
not just pointwise convergence of its Green kernel. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
open scoped Topology
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem radial_core_quadratic {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => ((r:ℂ)^2)⁻¹ •
      (f (M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r))-f 0))
      (𝓝[>] (0:ℝ)) (𝓝 (-deriv f 0)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf.differentiableAt.hasDerivAt
  have he : Tendsto (fun r : ℝ => M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r))
      (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨radial_energy_tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_compl_iff,mem_singleton_iff,thresholdChart_energy hr]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hr.ne'))
  apply (h.comp he).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_def,neg_smul,slope_def_module,sub_zero,thresholdChart_energy hr,inv_neg,neg_neg]

theorem scalar_vector_quadratic {F : ℝ → ℂ} {G : ℝ → E}
    {a α γ : ℂ} {b δ : E}
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    (hF₂ : Tendsto (fun r : ℝ => (F r-a-(r:ℂ)*α)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 γ))
    (hG₂ : Tendsto (fun r : ℝ => ((r:ℂ)^2)⁻¹ • (G r-b))
      (𝓝[>] (0:ℝ)) (𝓝 δ)) :
    Tendsto (fun r : ℝ => ((r:ℂ)^2)⁻¹ • (F r • G r-a • b-(r:ℂ) • (α • b)))
      (𝓝[>] (0:ℝ)) (𝓝 (γ • b+a • δ)) := by
  apply ((hF₂.smul_const b).add (hF.smul hG₂)).congr
  intro r
  simp only [div_eq_mul_inv,smul_sub,sub_smul,smul_smul]
  rw [sub_mul,sub_mul,mul_comm (F r) (((r:ℂ)^2)⁻¹),mul_comm a (((r:ℂ)^2)⁻¹),
    mul_comm ((r:ℂ)*α) (((r:ℂ)^2)⁻¹)]
  simp only [sub_smul,← mul_assoc]
  abel

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def quadraticOp (R : ℝ) : g.CoreOp c R :=
  -deriv (g.crossOp c R) 0 +
  (g.admittanceQuadratic c • g.evenOp c R 0-
    (g.zeroA c/g.zeroB c) • deriv (g.evenOp c R) 0)+
  (g.impedanceQuadratic c • g.oddOp c R 0-
    (g.zeroB c/g.zeroA c) • deriv (g.oddOp c R) 0)

theorem radial_projective_regular_quadratic (R : ℝ) (hR : 0 < R)
    (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => ((r:ℂ)^2)⁻¹ •
      (g.projectiveOp c R (thresholdChart r)-g.zeroOp c R-(r:ℂ) • g.linearOp c R))
      (𝓝[>] (0:ℝ)) (𝓝 (g.quadraticOp c R)) := by
  have hC := radial_core_quadratic (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := scalar_vector_quadratic (g.chart_admittance_limit c hb)
    (show Tendsto (fun r : ℝ => (g.admittance c (thresholdChart r)-g.zeroA c/g.zeroB c-
        (r:ℂ)*(1/(g.zeroB c)^2))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (g.admittanceQuadratic c)) from
      (g.chart_admittance_quadratic c hb).congr (fun r => by ring))
    (radial_core_quadratic (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := scalar_vector_quadratic (g.chart_impedance_limit c ha)
    (show Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-g.zeroB c/g.zeroA c-
        (r:ℂ)*(-1/(g.zeroA c)^2))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (g.impedanceQuadratic c)) from
      (g.chart_impedance_quadratic c ha).congr (fun r => by ring))
    (radial_core_quadratic (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have h := (hC.add hE).add hO
  simp only [smul_neg,← sub_eq_add_neg] at h
  apply h.congr
  intro r
  simp only [projectiveOp,zeroOp,linearOp,smul_sub,smul_add]
  abel

end M15.Normalized.ComplexGeometry.LogGeometry
