import M15_V607J_ControlledWindow
import M15_V607G_OperatorQuadratic

/-! Absolute threshold coefficients, in operator norm, on every fixed
logarithmic sheet. The operator-valued core depends only on energy. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem global_impedance_limit (j : ℤ) (ha : g.zeroA c≠0) :
    Tendsto (fun r => g.Iat c j r) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroB c/g.zeroA c)) :=
  (g.Bat_limit c j).div (g.Aat_limit c j) ha

theorem global_admittance_limit (j : ℤ) (hb : g.zeroB c≠0) :
    Tendsto (fun r => g.Hat c j r) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroA c/g.zeroB c)) :=
  (g.Aat_limit c j).div (g.Bat_limit c j) hb

theorem global_regular_quadratic (R : ℝ) (hR : 0<R) (j : ℤ)
    (ha : g.zeroA c≠0) (hb : g.zeroB c≠0) :
    Tendsto (fun r : ℝ => ((r:ℂ)^2)⁻¹ •
      (g.projectiveOp c R (deck j (thresholdChart r))-g.zeroOp c R-(r:ℂ) • g.linearOp c R))
      (𝓝[>] (0:ℝ)) (𝓝 (g.quadraticOp c R)) := by
  have hC := radial_core_quadratic (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := scalar_vector_quadratic (g.global_admittance_limit c j hb)
    (show Tendsto (fun r : ℝ => (g.Hat c j r-g.zeroA c/g.zeroB c-
        (r:ℂ)*(1/(g.zeroB c)^2))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (g.admittanceQuadratic c)) from
      (g.sheet_admittance_quadratic c j hb).congr (fun r => by ring))
    (radial_core_quadratic (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := scalar_vector_quadratic (g.global_impedance_limit c j ha)
    (show Tendsto (fun r : ℝ => (g.Iat c j r-g.zeroB c/g.zeroA c-
        (r:ℂ)*(-1/(g.zeroA c)^2))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (g.impedanceQuadratic c)) from
      (g.sheet_impedance_quadratic c j ha).congr (fun r => by ring))
    (radial_core_quadratic (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have h := (hC.add hE).add hO
  simp only [smul_neg,← sub_eq_add_neg] at h
  apply h.congr
  intro r
  simp only [projectiveOp,zeroOp,linearOp,smul_sub,smul_add,energy,deck_exp,Iat,Hat]
  abel

def evenLaurentConstantOp (R : ℝ) : g.CoreOp c R :=
  g.crossOp c R 0+(-g.impedanceQuadratic c/(-1/(g.zeroA c)^2)^2) • g.evenOp c R 0

def oddLaurentConstantOp (R : ℝ) : g.CoreOp c R :=
  g.crossOp c R 0+(-g.admittanceQuadratic c/(1/(g.zeroB c)^2)^2) • g.oddOp c R 0

theorem global_even_laurent_constant (R : ℝ) (hR : 0<R) (j : ℤ)
    (ha : g.zeroA c≠0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => g.projectiveOp c R (deck j (thresholdChart r))+
      ((g.zeroA c)^2/(r:ℂ)) • g.evenOp c R 0)
      (𝓝[>] (0:ℝ)) (𝓝 (g.evenLaurentConstantOp c R)) := by
  have hC := radial_core_limit (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := (g.sheet_even_laurent_constant c j ha hb).smul
    (radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := (g.global_impedance_limit c j ha).smul
    (radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have hf := (radial_core_flat (g.evenOp_analytic c R 0 (mem_ball_self hR))).const_smul (-(g.zeroA c)^2)
  have h := ((hC.add hE).add hO).add hf
  simp only [hb,zero_div,zero_smul,add_zero,smul_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,energy,deck_exp,Iat,Hat,add_smul,smul_sub,smul_smul,div_eq_mul_inv,neg_mul,neg_smul]
  abel

theorem global_odd_laurent_constant (R : ℝ) (hR : 0<R) (j : ℤ)
    (ha : g.zeroA c=0) (hb : g.zeroB c≠0) :
    Tendsto (fun r : ℝ => g.projectiveOp c R (deck j (thresholdChart r))-
      ((g.zeroB c)^2/(r:ℂ)) • g.oddOp c R 0)
      (𝓝[>] (0:ℝ)) (𝓝 (g.oddLaurentConstantOp c R)) := by
  have hC := radial_core_limit (g.crossOp_analytic c R 0 (mem_ball_self hR))
  have hE := (g.global_admittance_limit c j hb).smul
    (radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR)))
  have hO := (g.sheet_odd_laurent_constant c j ha hb).smul
    (radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR)))
  have hf := (radial_core_flat (g.oddOp_analytic c R 0 (mem_ball_self hR))).const_smul ((g.zeroB c)^2)
  have h := ((hC.add hE).add hO).add hf
  simp only [ha,zero_div,zero_smul,add_zero,smul_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,energy,deck_exp,Iat,Hat,sub_smul,smul_sub,smul_smul,div_eq_mul_inv]
  abel

end M15.Normalized.ComplexGeometry.LogGeometry
