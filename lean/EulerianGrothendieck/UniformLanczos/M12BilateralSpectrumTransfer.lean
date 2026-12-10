import UniformLanczos.M12BilateralResolventLift
import UniformLanczos.M12BilateralResolventDescend

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction UniformLanczos.M12BilateralResolventLift UniformLanczos.M12BilateralResolventDescend
namespace UniformLanczos.M12BilateralSpectrumTransfer

/-- Exact spectrum of the literal bilateral operator is the spectrum
of the actual half-line operator with the zero summand included. -/
theorem actual_bilateral_spectrum (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) :
    spectrum ℂ (J u) = insert 0 (spectrum ℂ (complexJacobi M)) := by
  ext z
  by_cases hz : z = 0
  · subst z
    simp [contract_actual_zero_spectrum M u hu]
  · rw [Set.mem_insert_iff,or_iff_right hz]
    rw [spectrum.mem_iff,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact not_congr ⟨descend_resolvent M u hu z,
      lift_resolvent M u hu z hz⟩

/-- Once the actual weighted half-line interval is identified, its zero
is already contained in the interval and no spurious component remains. -/
theorem actual_bilateral_interval (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k)
    (hs : spectrum ℂ (complexJacobi M) = realInterval (-1/2) (1/2)) :
    spectrum ℂ (J u) = realInterval (-1/2) (1/2) := by
  rw [actual_bilateral_spectrum M u hu,hs]
  apply Set.insert_eq_of_mem
  exact ⟨0,by norm_num,by norm_num⟩

end UniformLanczos.M12BilateralSpectrumTransfer
#print axioms UniformLanczos.M12BilateralSpectrumTransfer.actual_bilateral_spectrum
#print axioms UniformLanczos.M12BilateralSpectrumTransfer.actual_bilateral_interval
