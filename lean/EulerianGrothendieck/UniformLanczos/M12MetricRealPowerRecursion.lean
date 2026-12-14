import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricRealPowerRecursion

open M12BilateralJacobi
/-- Real finite path recursion for arbitrary nearest-neighbour
bonds, with the delta initial value fixed at the actual target. -/
def realPowerEntry (u : ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, i, j => if i=j then 1 else 0
  | n+1, i, j => u i*realPowerEntry u n (i-1) j +
      u (i+1)*realPowerEntry u n (i+1) j

theorem actual_power_real_recursion (u : Bonds) (n : ℕ) (i j : ℤ) :
    entry ((J u)^n) i j = (realPowerEntry u.1 n i j:ℂ) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · subst i; simp [entry,realPowerEntry,lp.single_apply,Pi.single_apply]
    · simp [entry,realPowerEntry,lp.single_apply,Pi.single_apply,h,Ne.symm h]
  | succ n ih =>
    rw [pow_succ']
    change J u (((J u)^n) (lp.single 2 j 1)) i = _
    rw [J_apply]
    change (u.1 i:ℂ)*entry ((J u)^n) (i-1) j +
      (u.1 (i+1):ℂ)*entry ((J u)^n) (i+1) j = _
    rw [ih,ih,realPowerEntry]
    push_cast
    rfl

end UniformLanczos.M12MetricRealPowerRecursion
#print axioms UniformLanczos.M12MetricRealPowerRecursion.actual_power_real_recursion
