import UniformLanczos.M12WeightedExactSpectrum
import UniformLanczos.M12TransvectionFromInterval

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set IsometricContinuousFunctionalCalculus
open M12BilateralJacobi
open scoped ContinuousFunctionalCalculus
open UniformLanczos.KreinExactContract UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral UniformLanczos.M12WeightedExactSpectrum
open UniformLanczos.M12TransvectionFromInterval
namespace UniformLanczos.M12AllOrderExactNorm

/-- The actual spectral endpoint forces equality in the global
operator bound for every positive order. -/
theorem all_order_exact_norm (M : ℕ) (hM : 0<M) [Fact (0<M)] :
    ‖J (allOrderBonds M hM)‖=1/2 := by
  have hs := all_order_exact_spectrum M hM
  have hr := actual_real_spectrum (allOrderBonds M hM) hs
  have he : (1/2:ℝ)∈spectrum ℝ (J (allOrderBonds M hM)) := by rw [hr]; norm_num
  have h := norm_spectrum_le (J (allOrderBonds M hM)) he (J_selfAdjoint _)
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h
  apply le_antisymm _ h
  rw [all_order_bilateral_norm M hM]
  exact all_order_coordinate_bound M

theorem all_order_transvection (M : ℕ) (hM : 0<M) [Fact (0<M)] (t v : ℝ) :
    spectrum ℂ (symmetry (allOrderBonds M hM) t*symmetry (allOrderBonds M hM) v) =
      realInterval (Real.exp (-|t-v|)) (Real.exp |t-v|) :=
  transvection_from_actual_spectrum _ t v (all_order_exact_spectrum M hM)

end UniformLanczos.M12AllOrderExactNorm
#print axioms UniformLanczos.M12AllOrderExactNorm.all_order_exact_norm
#print axioms UniformLanczos.M12AllOrderExactNorm.all_order_transvection
