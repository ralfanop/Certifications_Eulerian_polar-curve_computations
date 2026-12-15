import UniformLanczos.M12ExactLaplaceMetric
import UniformLanczos.M12AllOrderExactNorm
import UniformLanczos.M12AngularFinalAssembly

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12AllOrderBondBound UniformLanczos.M12WeightedExactSpectrum UniformLanczos.M12AllOrderExactNorm UniformLanczos.M12ExactLaplaceMetric UniformLanczos.M12AngularFinalAssembly
namespace UniformLanczos.M12EulerianExactAssembly

/-- All literal Eulerian clauses, without an order-four restriction. -/
theorem eulerian_complete : EulerianStatement := by
  intro M hM
  letI : Fact (0<M) := ⟨hM⟩
  let u := allOrderBonds M hM
  have hs := all_order_exact_spectrum M hM
  have hn := all_order_exact_norm M hM
  exact ⟨u,all_order_bonds_literal M hM,hs,hn,exact_laplace_metric M hM,
    all_order_transvection M hM,angular_complete_from_spectrum u hs hn⟩

end UniformLanczos.M12EulerianExactAssembly
#print axioms UniformLanczos.M12EulerianExactAssembly.eulerian_complete
