import UniformLanczos.M12WalkHeadEquivalence
import UniformLanczos.M12WalkHeadBond

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12LiteralWalkPowerSum

open UniformLanczos.M12WalkHeadTail UniformLanczos.M12WalkHeadEquivalence UniformLanczos.M12WalkHeadBond
/-- Actual finite walk weights, at the original absolute bond indices. -/
def walkPowerSum (u : ℤ → ℝ) (n : ℕ) (i : ℤ) (d : ℝ) : ℝ :=
  ∑ w : Walk n d, ∏ k : Fin n, u (walkBondIndex i w k)

theorem walk_power_sum_succ (u : ℤ → ℝ) (n : ℕ) (i : ℤ) (d : ℝ) :
    walkPowerSum u (n+1) i d =
      u i*walkPowerSum u n (i-1) (d+1) +
      u (i+1)*walkPowerSum u n (i+1) (d-1) := by
  classical
  unfold walkPowerSum
  rw [walk_head_sum]
  simp_rw [Fin.prod_univ_succ,head_bond_index,tail_bond_index]
  simp only [if_true,if_false,Bool.false_eq_true,add_zero,← Finset.mul_sum]
  change u (i+1)*walkPowerSum u n (i+1) (d-step true) +
    u i*walkPowerSum u n (i+(-1)) (d-step false) =
    u i*walkPowerSum u n (i-1) (d+1) +
    u (i+1)*walkPowerSum u n (i+1) (d-1)
  have ht : step true = (1:ℝ) := by norm_num [step]
  have hf : step false = (-1:ℝ) := by norm_num [step]
  have hi : i+(-1) = i-1 := by ring
  rw [ht,hf,sub_neg_eq_add,hi]
  exact add_comm _ _

end UniformLanczos.M12LiteralWalkPowerSum
#print axioms UniformLanczos.M12LiteralWalkPowerSum.walk_power_sum_succ
