import M15_V590Q_ProjectiveOperator

noncomputable section
set_option maxHeartbeats 1050000
open Set Complex Filter Topology Metric MeasureTheory
open scoped Topology
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem radial_energy_tendsto :
    Tendsto (fun r : ℝ => M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  have h : Continuous (fun r : ℝ => -(r:ℂ)^2) := (Complex.continuous_ofReal.pow 2).neg
  have ht : Tendsto (fun r : ℝ => -(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((h.continuousAt (x:=0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [thresholdChart_energy hr]

theorem radial_ofReal_tendsto :
    Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))

theorem radial_core_limit {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => f (M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r)))
      (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
  hf.continuousAt.tendsto.comp radial_energy_tendsto

theorem radial_core_flat {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (f (M15.Normalized.ComplexGeometry.LogGeometry.energy (thresholdChart r))-f 0))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : HasDerivAt (fun r : ℝ => -(r:ℂ)^2) 0 0 := by
    have h₁ : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 :=
      Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
    simpa [pow_two] using (h₁.mul h₁).neg
  have hh := hf.differentiableAt.hasDerivAt
  have hh' : HasDerivAt (fun r : ℝ => f (-(r:ℂ)^2)) 0 0 := by
    have he : -(↑(0:ℝ):ℂ)^2=0 := by norm_num
    simpa [Function.comp_def] using hh.scomp_of_eq (0:ℝ) h he.symm
  have ht := (hasDerivAt_iff_tendsto_slope.mp hh').mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ ({0}ᶜ : Set ℝ) from fun r hr => ne_of_gt hr))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_module,sub_zero,thresholdChart_energy hr,← Complex.ofReal_inv,Complex.coe_smul]
  simp

theorem scalar_vector_linear {F : ℝ → ℂ} {G : ℝ → E} {a α : ℂ} {b β : E}
    (ha : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    (hF : Tendsto (fun r : ℝ => (F r-a)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 α))
    (hG : Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (G r-b)) (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (F r • G r-a • b)) (𝓝[>] (0:ℝ))
      (𝓝 (α • b+a • β)) := by
  have h := (hF.smul_const b).add (ha.smul hG)
  apply h.congr
  intro r
  change ((F r-a)/(r:ℂ)) • b+F r • ((r:ℂ)⁻¹ • (G r-b)) = _
  simp only [div_eq_mul_inv,smul_sub,sub_smul,smul_smul]
  rw [sub_mul,mul_comm (F r) ((r:ℂ)⁻¹),mul_comm (a) ((r:ℂ)⁻¹),sub_smul]
  abel

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def zeroOp (R : ℝ) : g.CoreOp c R :=
  g.crossOp c R 0+(g.zeroA c/g.zeroB c) • g.evenOp c R 0+(g.zeroB c/g.zeroA c) • g.oddOp c R 0

def linearOp (R : ℝ) : g.CoreOp c R :=
  (1/(g.zeroB c)^2) • g.evenOp c R 0+(-1/(g.zeroA c)^2) • g.oddOp c R 0

theorem radial_projective_regular_limit (R : ℝ) (hR : 0 < R) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => g.projectiveOp c R (thresholdChart r)) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroOp c R)) := by
  have hC := radial_core_limit (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR))
  have hO := radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR))
  exact (hC.add ((g.chart_admittance_limit c hb).smul hE)).add ((g.chart_impedance_limit c ha).smul hO)

theorem radial_projective_regular_linear (R : ℝ) (hR : 0 < R) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (g.projectiveOp c R (thresholdChart r)-g.zeroOp c R))
      (𝓝[>] (0:ℝ)) (𝓝 (g.linearOp c R)) := by
  have hC := radial_core_flat (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := scalar_vector_linear (g.chart_admittance_limit c hb) (g.chart_admittance_linear c hb)
    (radial_core_flat (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := scalar_vector_linear (g.chart_impedance_limit c ha) (g.chart_impedance_linear c ha)
    (radial_core_flat (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have h := (hC.add hE).add hO
  simp only [smul_zero,zero_add,add_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,zeroOp,smul_sub,smul_add]
  abel

theorem radial_projective_even_residue (R : ℝ) (hR : 0 < R) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => (r:ℂ) • g.projectiveOp c R (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 (-(g.zeroA c)^2 • g.evenOp c R 0)) := by
  have hC := radial_ofReal_tendsto.smul (radial_core_limit (g.crossOp_analytic c R 0 (mem_ball_self hR)))
  have hE := (g.chart_even_residue c ha hb).smul (radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := (radial_ofReal_tendsto.mul (g.chart_impedance_limit c ha)).smul (radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have h := (hC.add hE).add hO
  simp only [zero_smul,zero_mul,zero_add,add_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,smul_add,smul_smul]

theorem radial_projective_odd_residue (R : ℝ) (hR : 0 < R) (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (r:ℂ) • g.projectiveOp c R (thresholdChart r)) (𝓝[>] (0:ℝ))
      (𝓝 ((g.zeroB c)^2 • g.oddOp c R 0)) := by
  have hC := radial_ofReal_tendsto.smul (radial_core_limit (g.crossOp_analytic c R 0 (mem_ball_self hR)))
  have hE := (radial_ofReal_tendsto.mul (g.chart_admittance_limit c hb)).smul (radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := (g.chart_odd_residue c ha hb).smul (radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have h := (hC.add hE).add hO
  simp only [zero_smul,zero_mul,zero_add,add_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,smul_add,smul_smul]

end M15.Normalized.ComplexGeometry.LogGeometry
