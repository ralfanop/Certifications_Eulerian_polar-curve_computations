import UniformLanczos.M12NormalizedSimplePole
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12ExponentialPoleIntegrability

/-- Integrability of every literal scalar pole weight on an
arbitrary smooth trace disjoint from its pole. -/
theorem exponential_pole_integrable (c w : ℂ) (γ : ℝ → ℂ) (p : ℕ)
    (hγ : ContDiff ℝ 1 γ) (havoid : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ w) :
    IntervalIntegrable (fun v => (Complex.exp (c*γ v)/(γ v-w)^p)*deriv γ v) volume 0 1 := by
  have he : Continuous (fun v : ℝ => Complex.exp (c*γ v)) :=
    Complex.continuous_exp.comp (continuous_const.mul hγ.continuous)
  have hd : Continuous (fun v : ℝ => (γ v-w)^p) :=
    (hγ.continuous.sub continuous_const).pow p
  have hn : ∀ v ∈ Icc (0:ℝ) 1, (γ v-w)^p ≠ 0 :=
    fun v hv => pow_ne_zero _ (sub_ne_zero.mpr (havoid v hv))
  exact ((he.continuousOn.div hd.continuousOn hn).mul
    hγ.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)

end UniformLanczos.M12ExponentialPoleIntegrability
#print axioms UniformLanczos.M12ExponentialPoleIntegrability.exponential_pole_integrable
