import UniformLanczos.M12AllOrderResolventLift
import UniformLanczos.M12AllOrderResolventDescend

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit
open UniformLanczos.M12AllOrderResolventLift UniformLanczos.M12AllOrderResolventDescend
namespace UniformLanczos.M12AllOrderSpectrumTransfer

/-- Exact spectrum of the literal bilateral operator is the spectrum
of the actual half-line operator with the zero summand included. -/
theorem actual_bilateral_spectrum (M : ℕ) (hM : 0 < M) [Fact (0 < M)] :
    spectrum ℂ (J (allOrderBonds M hM)) = insert 0 (spectrum ℂ (complexJacobi M)) := by
  ext z
  by_cases hz : z = 0
  · subst z
    simp [contract_actual_zero_spectrum M (allOrderBonds M hM) (all_order_bonds_literal M hM)]
  · rw [Set.mem_insert_iff,or_iff_right hz]
    rw [spectrum.mem_iff,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact not_congr ⟨descend_resolvent M hM z,
      lift_resolvent M hM z hz⟩

/-- Once the actual weighted half-line interval is identified, its zero
is already contained in the interval and no spurious component remains. -/
theorem actual_bilateral_interval (M : ℕ) (hM : 0 < M) [Fact (0 < M)]
    (hs : spectrum ℂ (complexJacobi M) = realInterval (-1/2) (1/2)) :
    spectrum ℂ (J (allOrderBonds M hM)) = realInterval (-1/2) (1/2) := by
  rw [actual_bilateral_spectrum M hM,hs]
  apply Set.insert_eq_of_mem
  exact ⟨0,by norm_num,by norm_num⟩

end UniformLanczos.M12AllOrderSpectrumTransfer
#print axioms UniformLanczos.M12AllOrderSpectrumTransfer.actual_bilateral_spectrum
#print axioms UniformLanczos.M12AllOrderSpectrumTransfer.actual_bilateral_interval
