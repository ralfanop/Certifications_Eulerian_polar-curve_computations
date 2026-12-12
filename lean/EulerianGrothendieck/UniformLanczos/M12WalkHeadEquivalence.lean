import UniformLanczos.M12WalkHeadTail

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12WalkHeadEquivalence

open UniformLanczos.M12WalkHeadTail
/-- Disjoint decomposition of the literal walk subtype into its
two possible first-step classes. -/
def headWalkEquiv (n : ℕ) (d : ℝ) :
    Walk n (d-step true) ⊕ Walk n (d-step false) ≃ Walk (n+1) d where
  toFun := Sum.elim (prependWalk true) (prependWalk false)
  invFun w := if h : w.val 0 = true then
    Sum.inl ⟨Fin.tail w.val, by
      have ht := (tailWalk w).property
      simpa only [tailWalk,h] using ht⟩
    else Sum.inr ⟨Fin.tail w.val, by
      have hf : w.val 0 = false := by cases e : w.val 0 <;> simp_all
      have ht := (tailWalk w).property
      simpa only [tailWalk,hf] using ht⟩
  left_inv w := by
    cases w with
    | inl w =>
      simp only [Sum.elim_inl,prepend_head,dif_pos rfl]
      congr 1
      apply Subtype.ext
      exact Fin.tail_cons _ _
    | inr w =>
      simp only [Sum.elim_inr,prepend_head,Bool.false_eq_true,dif_neg]
      congr 1
      apply Subtype.ext
      exact Fin.tail_cons _ _
  right_inv w := by
    by_cases h : w.val 0 = true
    · simp only [h,dif_pos,Sum.elim_inl]
      apply Subtype.ext
      change Fin.cons true (Fin.tail w.val) = w.val
      rw [← h,Fin.cons_self_tail]
    · have hf : w.val 0 = false := by cases e : w.val 0 <;> simp_all
      simp only [h,dif_neg,Sum.elim_inr]
      apply Subtype.ext
      change Fin.cons false (Fin.tail w.val) = w.val
      rw [← hf,Fin.cons_self_tail]

theorem walk_head_sum (n : ℕ) (d : ℝ) (F : Walk (n+1) d → ℝ) :
    (∑ w : Walk (n+1) d, F w) =
      (∑ w : Walk n (d-step true), F (prependWalk true w)) +
      (∑ w : Walk n (d-step false), F (prependWalk false w)) := by
  classical
  calc
    _ = ∑ w : Walk n (d-step true) ⊕ Walk n (d-step false),
        F (headWalkEquiv n d w) :=
      (Fintype.sum_equiv (headWalkEquiv n d) _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

end UniformLanczos.M12WalkHeadEquivalence
#print axioms UniformLanczos.M12WalkHeadEquivalence.walk_head_sum
