import UniformLanczos.M12LiteralWalkOperatorIdentity
import UniformLanczos.M12MetricRealExponentialTerm

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricExactWalkTerm

open M12BilateralJacobi UniformLanczos.M12MetricRealPowerRecursion
open UniformLanczos.M12MetricRealExponentialTerm UniformLanczos.M12LiteralWalkOperatorIdentity
open UniformLanczos.M12LiteralWalkPowerSum UniformLanczos.M12MetricFiniteWindow
/-- Exact finite-length contribution with the relative walk indices
and the actual, untruncated Eulerian bonds. -/
theorem actual_exp_literal_closed_walk (M : ℕ) (hM : 4≤M)
    (j l : ℕ) (t : ℝ) :
    expTerm (bonds M hM) ((2*t:ℝ):ℂ) j (2*l) =
      (((2*t)^(2*l)/((2*l).factorial:ℝ)) *
        ∑ w : Walk (2*l) 0, ∏ k : Fin (2*l),
          actualBond M ((j:ℤ)+walkBondIndex 0 w k):ℝ) := by
  rw [actual_real_exp_term,real_power_literal_walk]
  have hz : ((0:ℤ):ℝ)-((0:ℤ):ℝ) = 0 := sub_self _
  rw [hz]
  rfl

end UniformLanczos.M12MetricExactWalkTerm
#print axioms UniformLanczos.M12MetricExactWalkTerm.actual_exp_literal_closed_walk
