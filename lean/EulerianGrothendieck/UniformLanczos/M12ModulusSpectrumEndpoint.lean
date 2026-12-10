import UniformLanczos.M12SuccessorBlockNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open Set IsometricContinuousFunctionalCalculus
open scoped ContinuousFunctionalCalculus
open UniformLanczos.M12SuccessorBlockNorm
namespace UniformLanczos.M12ModulusSpectrumEndpoint

local instance : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let v : H := lp.single 2 (0:ℤ) (1:ℂ)
  have he := congrArg (fun A : Op => A v (0:ℤ)) h
  change (0:ℂ) = v 0 at he
  norm_num [v,lp.single_apply,Pi.single_apply] at he

theorem actual_modulus_spectral_bound (u : Bonds) :
    spectrum ℝ (polarModulus u)⊆Icc 0 ‖J u‖ := by
  have hD : 0≤polarModulus u := CFC.sqrt_nonneg _
  intro x hx
  have h0 := spectrum_nonneg_of_nonneg hD hx
  have hn := norm_spectrum_le (polarModulus u) hx (contract_polar_modulus u).1
  rw [Real.norm_of_nonneg h0,modulus_norm_eq_generator u] at hn
  exact ⟨h0,hn⟩

theorem actual_modulus_endpoint (u : Bonds) :
    ‖J u‖∈spectrum ℝ (polarModulus u) := by
  rw [← modulus_norm_eq_generator u]
  exact CStarAlgebra.norm_mem_spectrum_of_nonneg (CFC.sqrt_nonneg _)

/-- The endpoint at one half is attained, not merely a supremum
of the bounded real spectrum. -/
theorem actual_modulus_half_endpoint (u : Bonds) (h : ‖J u‖=1/2) :
    spectrum ℝ (polarModulus u)⊆Icc 0 (1/2) ∧
      (1/2:ℝ)∈spectrum ℝ (polarModulus u) := by
  rw [← h]
  exact ⟨actual_modulus_spectral_bound u,actual_modulus_endpoint u⟩

end UniformLanczos.M12ModulusSpectrumEndpoint
#print axioms UniformLanczos.M12ModulusSpectrumEndpoint.actual_modulus_spectral_bound
#print axioms UniformLanczos.M12ModulusSpectrumEndpoint.actual_modulus_endpoint
#print axioms UniformLanczos.M12ModulusSpectrumEndpoint.actual_modulus_half_endpoint
