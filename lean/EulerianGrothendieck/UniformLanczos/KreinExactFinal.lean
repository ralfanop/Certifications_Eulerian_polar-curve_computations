import UniformLanczos.M12EulerianExactAssembly
import UniformLanczos.M12GaussianUniformCompletion

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open UniformLanczos.KreinExactContract UniformLanczos.M12EulerianExactAssembly UniformLanczos.M12GaussianUniformCompletion
namespace UniformLanczos.KreinExactFinal

/-- The exact original conjunction, checked by the unchanged
acceptance gate. No additional premise is introduced. -/
theorem krein_exact : FinalStatement :=
  ⟨contract_geodesic_complete,eulerian_complete,gaussian_complete,contract_curvature_complete⟩

end UniformLanczos.KreinExactFinal
#print axioms UniformLanczos.KreinExactFinal.krein_exact
