import UniformLanczos.M12LiteralWalkInitial
import UniformLanczos.M12MetricRealPowerRecursion

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12LiteralWalkOperatorIdentity

open M12BilateralJacobi UniformLanczos.M12MetricRealPowerRecursion UniformLanczos.M12LiteralWalkPowerSum UniformLanczos.M12LiteralWalkInitial
/-- Both the actual operator and literal closed/open walk sum
satisfy the same nearest-neighbour recursion with the same delta. -/
theorem real_power_literal_walk (u : ℤ → ℝ) (n : ℕ) (i j : ℤ) :
    realPowerEntry u n i j = walkPowerSum u n i ((j:ℝ)-(i:ℝ)) := by
  induction n generalizing i with
  | zero =>
    rw [realPowerEntry,walk_power_sum_zero]
    by_cases h : i=j
    · simp [h]
    · have h' : (j:ℝ)-(i:ℝ) ≠ 0 := by
        intro he
        apply h
        exact_mod_cast (sub_eq_zero.mp he).symm
      simp [h,h']
  | succ n ih =>
    rw [realPowerEntry,walk_power_sum_succ,ih,ih]
    have hl : (j:ℝ)-((i-1:ℤ):ℝ) = (j:ℝ)-(i:ℝ)+1 := by push_cast; ring
    have hr : (j:ℝ)-((i+1:ℤ):ℝ) = (j:ℝ)-(i:ℝ)-1 := by push_cast; ring
    rw [hl,hr]

theorem actual_power_literal_walk (u : Bonds) (n : ℕ) (i j : ℤ) :
    entry ((J u)^n) i j =
      (walkPowerSum u.1 n i ((j:ℝ)-(i:ℝ)):ℂ) := by
  rw [actual_power_real_recursion,real_power_literal_walk]

end UniformLanczos.M12LiteralWalkOperatorIdentity
#print axioms UniformLanczos.M12LiteralWalkOperatorIdentity.real_power_literal_walk
#print axioms UniformLanczos.M12LiteralWalkOperatorIdentity.actual_power_literal_walk
