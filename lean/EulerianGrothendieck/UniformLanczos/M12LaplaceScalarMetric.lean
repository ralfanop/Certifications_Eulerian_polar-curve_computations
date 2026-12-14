import UniformLanczos.M12ScaledLaplace
import Bridge.Saddle.AFun

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Complex
open EulerianBridge.Saddle UniformLanczos.KreinExactContract UniformLanczos.M12ScaledLaplace
namespace UniformLanczos.M12LaplaceScalarMetric

/-- Exact removable evaluation of the uniform Laplace transform
at the scale appearing in the metric. -/
theorem laplace_scalar_metric (M : ℕ) (hM : 0<M) (t : ℝ) :
    A (((2*t:ℝ):ℂ)/(M:ℂ))^M = (eulerianMetric M t:ℂ) := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hmc : (M:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  by_cases ht : t=0
  · subst t
    simp [eulerianMetric,A_zero]
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have harg : ((2*t:ℝ):ℂ)/(M:ℂ) ≠ 0 := by
    push_cast
    exact div_ne_zero (mul_ne_zero (by norm_num) htc) hmc
  have hhalf : (((2*t:ℝ):ℂ)/(M:ℂ))/2 = ((t/(M:ℝ):ℝ):ℂ) := by
    push_cast
    ring
  have hneg : -(((2*t:ℝ):ℂ)/(M:ℂ))/2 = ((-(t/(M:ℝ)):ℝ):ℂ) := by
    push_cast
    ring
  have he : A (((2*t:ℝ):ℂ)/(M:ℂ)) = ((Real.sinh (t/(M:ℝ))/(t/(M:ℝ)):ℝ):ℂ) := by
    rw [A_eq_closed harg,hhalf,hneg,← Complex.ofReal_exp,← Complex.ofReal_exp]
    rw [Real.sinh_eq]
    push_cast
    field_simp [hmc,htc] <;> ring
  rw [he,eulerianMetric,if_neg ht,Complex.ofReal_pow]

theorem density_laplace_metric (M : ℕ) (hM : 0<M) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (((2*t:ℝ):ℂ)*(x:ℂ))*(gM M x:ℂ)) =
      (eulerianMetric M t:ℂ) :=
  (scaled_laplace M hM ((2*t:ℝ):ℂ)).trans (laplace_scalar_metric M hM t)

theorem density_mass_complex (M : ℕ) (hM : 0<M) :
    (∫ x : ℝ, (gM M x:ℂ))=1 := by
  simpa [eulerianMetric] using density_laplace_metric M hM 0

end UniformLanczos.M12LaplaceScalarMetric
#print axioms UniformLanczos.M12LaplaceScalarMetric.laplace_scalar_metric
#print axioms UniformLanczos.M12LaplaceScalarMetric.density_laplace_metric
#print axioms UniformLanczos.M12LaplaceScalarMetric.density_mass_complex
