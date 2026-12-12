import UniformLanczos.KreinMetric521Contract
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12JetPolynomialDegree

open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- The degree cutoff of every bond polynomial and of its entire
literal walk product is explicit. -/
theorem truncated_bond_degree (b : Profiles) (a : ℝ) (Q : ℕ) (m : ℤ) :
    (truncatedBond b a Q m).natDegree ≤ Q := by
  unfold truncatedBond
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  calc
    _ ≤ k := by apply Polynomial.natDegree_monomial_le
    _ ≤ Q := by have := mem_range.mp hk; omega

theorem truncated_walk_degree {n : ℕ} {d : ℝ} (b : Profiles) (a : ℝ)
    (i : ℤ) (Q : ℕ) (w : Walk n d) :
    (truncatedWalk b a i Q w).natDegree ≤ n*Q := by
  unfold truncatedWalk
  calc
    (∏ k : Fin n, truncatedBond b a Q (walkBondIndex i w k)).natDegree ≤
        ∑ k : Fin n, (truncatedBond b a Q (walkBondIndex i w k)).natDegree := by
      apply Polynomial.natDegree_prod_le
    _ ≤ ∑ _k : Fin n, Q := Finset.sum_le_sum (fun k _ => truncated_bond_degree b a Q _)
    _ = _ := by simp

end UniformLanczos.M12JetPolynomialDegree
#print axioms UniformLanczos.M12JetPolynomialDegree.truncated_bond_degree
#print axioms UniformLanczos.M12JetPolynomialDegree.truncated_walk_degree
