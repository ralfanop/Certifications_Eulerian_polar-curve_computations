import UniformLanczos.M12AllOrderWeightedMeasure
import UniformLanczos.M12LaplaceScalarMetric

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal
open EulerianBridge.Saddle
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderDensitySupport UniformLanczos.M12LaplaceScalarMetric
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
namespace UniformLanczos.M12WeightedIntegralTransport

/-- Transport the full weighted integral through the actual
subtype measure, using the zero density outside the closed support. -/
theorem weighted_integral_transport (M : ℕ) (hM : 0<M) (f : ℝ → ℂ) :
    (∫ x : supportInterval, f x ∂weightedMeasure M) =
      ∫ x : ℝ, f x*(gM M x:ℂ) := by
  unfold weightedMeasure
  have hm : Measurable (fun x : supportInterval => ENNReal.ofReal (gM M x)) :=
    ENNReal.measurable_ofReal.comp ((density_measurable M).comp continuous_subtype_val.measurable)
  have ht : ∀ᵐ (x : supportInterval) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume),
      ENNReal.ofReal (gM M x) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht (fun x : supportInterval => f x)]
  simp only [ENNReal.toReal_ofReal (density_bounded M _).1,Complex.real_smul]
  rw [integral_subtype_comap (show MeasurableSet supportInterval from measurableSet_Icc)
    (fun x : ℝ => (gM M x:ℂ)*f x)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hh : (1/2:ℝ) < |x| := by
      by_contra! h
      exact hx (abs_le.mp h)
    rw [density_outside M hM hh,Complex.ofReal_zero,zero_mul])]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem weighted_laplace_metric (M : ℕ) (hM : 0<M) (t : ℝ) :
    (∫ x : supportInterval, Complex.exp (((2*t:ℝ):ℂ)*((x:ℝ):ℂ)) ∂weightedMeasure M) =
      (UniformLanczos.KreinExactContract.eulerianMetric M t:ℂ) := by
  exact (weighted_integral_transport M hM (fun x : ℝ => Complex.exp (((2*t:ℝ):ℂ)*(x:ℂ)))).trans
    (density_laplace_metric M hM t)

end UniformLanczos.M12WeightedIntegralTransport
#print axioms UniformLanczos.M12WeightedIntegralTransport.weighted_integral_transport
#print axioms UniformLanczos.M12WeightedIntegralTransport.weighted_laplace_metric
