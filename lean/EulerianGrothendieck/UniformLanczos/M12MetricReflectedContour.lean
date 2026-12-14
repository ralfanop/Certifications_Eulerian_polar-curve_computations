import UniformLanczos.KreinMetric521Contract
import UniformLanczos.Theorem516CommonContour20261206

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516CommonContour20261206
namespace UniformLanczos.M12MetricReflectedContour

theorem metric_reflected_contour_real (b : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ) (q : ℕ)
    (hg : ∀ v : ℝ, conj (γ a v) = γ a (1-v))
    (hd : ∀ v : ℝ, conj (deriv (γ a) v) = -deriv (γ a) (1-v)) :
    (contourCoefficient b γ a t q).im = 0 := by
  let F : ℝ → ℂ := fun v =>
    Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet b a (γ a v) q 0 0*deriv (γ a) v
  have hF (v : ℝ) : conj (F v) = -F (1-v) := by
    simp only [F,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
      resolvent_jet_conjugation,hg,hd,mul_neg]
  have hI : conj (∫ v in (0:ℝ)..1, F v) = -(∫ v in (0:ℝ)..1, F v) := by
    rw [conjugate_interval]
    simp_rw [hF]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
    simp
  apply Complex.conj_eq_iff_im.mp
  change conj ((2*(Real.pi:ℂ)*I)⁻¹*(∫ v in (0:ℝ)..1,F v)) = _
  change _ = (2*(Real.pi:ℂ)*I)⁻¹*(∫ v in (0:ℝ)..1,F v)
  rw [map_mul,hI,map_inv₀,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp [Complex.conj_ofNat]

theorem metric_ellipse_real (b : Profiles) (a t r e : ℝ) (q : ℕ) :
    (contourCoefficient b (fun _ => ellipse r e) a t q).im = 0 :=
  metric_reflected_contour_real b _ a t q (ellipse_reflection r e) (ellipse_tangent_reflection r e)

end UniformLanczos.M12MetricReflectedContour
#print axioms UniformLanczos.M12MetricReflectedContour.metric_reflected_contour_real
#print axioms UniformLanczos.M12MetricReflectedContour.metric_ellipse_real
