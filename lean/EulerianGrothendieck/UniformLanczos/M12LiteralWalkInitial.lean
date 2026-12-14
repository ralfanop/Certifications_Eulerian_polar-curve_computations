import UniformLanczos.M12LiteralWalkPowerSum

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12LiteralWalkInitial

open UniformLanczos.M12LiteralWalkPowerSum
/-- Empty words contribute the exact Kronecker delta, not a
separately normalized initial condition. -/
theorem walk_power_sum_zero (u : ℤ → ℝ) (i : ℤ) (d : ℝ) :
    walkPowerSum u 0 i d = if d=0 then 1 else 0 := by
  classical
  by_cases hd : d=0
  · subst d
    let w : Walk 0 0 := ⟨fun k => Fin.elim0 k, by simp⟩
    haveI : Unique (Walk 0 0) :=
      ⟨⟨w⟩,fun v => Subtype.ext (funext (fun k => Fin.elim0 k))⟩
    simp [walkPowerSum]
  · haveI : IsEmpty (Walk 0 d) := ⟨fun w => hd (by
      have h := w.property
      simpa using h.symm)⟩
    simp [walkPowerSum,hd]

end UniformLanczos.M12LiteralWalkInitial
#print axioms UniformLanczos.M12LiteralWalkInitial.walk_power_sum_zero
