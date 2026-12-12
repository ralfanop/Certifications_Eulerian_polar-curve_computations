import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12WalkHeadTail

/-- Decompose a genuine fixed-endpoint increment word at its first
step, retaining the exact displacement in the type. -/
def prependWalk {n : ℕ} {d : ℝ} (v : Bool) (w : Walk n (d-step v)) :
    Walk (n+1) d :=
  ⟨Fin.cons v w.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [w.property]
    ring⟩

def tailWalk {n : ℕ} {d : ℝ} (w : Walk (n+1) d) :
    Walk n (d-step (w.val 0)) :=
  ⟨Fin.tail w.val, by
    have h := w.property
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin n, step (w.val i.succ)) = _
    linarith⟩

theorem prepend_tail {n : ℕ} {d : ℝ} (w : Walk (n+1) d) :
    prependWalk (w.val 0) (tailWalk w) = w := by
  apply Subtype.ext
  exact Fin.cons_self_tail w.val

theorem prepend_head {n : ℕ} {d : ℝ} (v : Bool) (w : Walk n (d-step v)) :
    (prependWalk v w).val 0 = v := by
  change Fin.cons v w.val 0 = v
  simp only [Fin.cons_zero]

end UniformLanczos.M12WalkHeadTail
#print axioms UniformLanczos.M12WalkHeadTail.prepend_tail
#print axioms UniformLanczos.M12WalkHeadTail.prepend_head
