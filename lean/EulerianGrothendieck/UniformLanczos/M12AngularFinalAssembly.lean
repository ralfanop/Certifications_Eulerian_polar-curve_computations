import UniformLanczos.M12SuccessorPolar
import UniformLanczos.M12AngularGraphActual
import UniformLanczos.M12AngularExactNorm
import UniformLanczos.M12TransvectionFromInterval

set_option maxHeartbeats 6000000
noncomputable section
open scoped ContinuousFunctionalCalculus
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12SuccessorPolar
open UniformLanczos.M12AngularGraphActual UniformLanczos.M12AngularExactNorm
open UniformLanczos.M12AngularCFCQuotient UniformLanczos.M12FollowupA2
open UniformLanczos.M12TransvectionFromInterval
namespace UniformLanczos.M12AngularFinalAssembly

/-- Assemble every clause of the actual angular contract for a generator
with the prescribed full spectrum and norm. The polar pair is chosen
once, independently of the real parameter. -/
theorem angular_complete_from_spectrum (u : Bonds)
    (hs : spectrum ℂ (J u) = realInterval (-1/2) (1/2))
    (hn : ‖J u‖=1/2) : AngularStatement u := by
  obtain ⟨V,hV⟩ := polar_literal_complete u
  refine ⟨polarModulus u,V,hV,?_⟩
  intro t
  let P := V*cfc (angularScalar t) (polarModulus u)
  have hP := angular_cfc_product u V t
  have hnorm : ‖P‖=Real.tanh (|t|/2) := angular_actual_norm_exact u V t hV hn
  have hzero : symmetry u 0 = S0 := by simp [symmetry,exponential]
  have hspec := transvection_from_actual_spectrum u t 0 hs
  rw [hzero,sub_zero] at hspec
  obtain ⟨hr,hr'⟩ := contract_angular_radius u t P hspec hnorm
  exact ⟨P,angular_quotient_support u V P hV t hP,
    modulus_cosh_unit u t,hP,actual_angular_graph u V P hV t hP,hnorm,hr,hr'⟩

end UniformLanczos.M12AngularFinalAssembly
#print axioms UniformLanczos.M12AngularFinalAssembly.angular_complete_from_spectrum
