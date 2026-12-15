import UniformLanczos.M12WalkHeadTail

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12WalkHeadBond

open UniformLanczos.M12WalkHeadTail
/-- The literal integer bond index at the first step is the right
endpoint, with the same convention used by the formal resolvent jets. -/
theorem head_bond_index {n : ℕ} {d : ℝ} (v : Bool)
    (w : Walk n (d-step v)) (i : ℤ) :
    walkBondIndex i (prependWalk v w) 0 = i+(if v then 1 else 0) := by
  simp [walkBondIndex,prependWalk,Fin.cons_zero]

theorem tail_bond_index {n : ℕ} {d : ℝ} (v : Bool)
    (w : Walk n (d-step v)) (i : ℤ) (k : Fin n) :
    walkBondIndex i (prependWalk v w) k.succ =
      walkBondIndex (i+(if v then 1 else -1)) w k := by
  unfold walkBondIndex
  rw [Fin.sum_univ_succ]
  have hk : (0 : Fin (n+1)) < k.succ := by
    change 0 < k.val + 1
    omega
  simp only [hk,if_true,Fin.succ_lt_succ_iff,integerStep,
    prependWalk,Fin.cons_zero,Fin.cons_succ]
  ring

end UniformLanczos.M12WalkHeadBond
#print axioms UniformLanczos.M12WalkHeadBond.head_bond_index
#print axioms UniformLanczos.M12WalkHeadBond.tail_bond_index
