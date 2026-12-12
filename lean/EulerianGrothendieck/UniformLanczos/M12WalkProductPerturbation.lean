import UniformLanczos.M12MetricProfileWindow
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516WalkCoefficientTransfer20261208 UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12WalkProductPerturbation

/-- Quantitative replacement of the literal factors on one walk.
The error is linear in its length and in the individual bond error.
The bound is useful before the factorial summation. -/
theorem literal_walk_product_perturbation {n : ℕ} {d : ℝ}
    (w : Walk n d) (start : ℤ) (u v : ℤ → ℝ)
    (A D : ℝ) (hA : 1≤A) (hD : 0≤D)
    (hu : ∀ k : Fin n, |u (walkBondIndex start w k)|≤A)
    (hv : ∀ k : Fin n, |v (walkBondIndex start w k)|≤A)
    (hd : ∀ k : Fin n, |u (walkBondIndex start w k)-v (walkBondIndex start w k)|≤D) :
    |(∏ k : Fin n, u (walkBondIndex start w k)) -
      ∏ k : Fin n, v (walkBondIndex start w k)| ≤ (n:ℝ)*D*A^n := by
  classical
  let U := fun k : Fin n => u (walkBondIndex start w k)
  let V := fun k : Fin n => v (walkBondIndex start w k)
  have hA0 : 0≤A := by linarith
  have hp (S : Finset (Fin n)) : |∏ k∈S, U k|≤A^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [prod_insert hk,abs_mul,card_insert_of_notMem hk,pow_succ]
      calc
        _ ≤ A*A^S.card := mul_le_mul (hu k) ih (abs_nonneg _) hA0
        _ = _ := by ring
  have he (S : Finset (Fin n)) :
      |(∏ k∈S, U k)-∏ k∈S, V k|≤(S.card:ℝ)*D*A^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [prod_insert hk,prod_insert hk,card_insert_of_notMem hk]
      let X := ∏ i∈S, U i
      let Y := ∏ i∈S, V i
      change |U k*X-V k*Y|≤_
      have hr : U k*X-V k*Y=(U k-V k)*X+V k*(X-Y) := by ring
      rw [hr]
      calc
        _ ≤ |(U k-V k)*X|+|V k*(X-Y)| := abs_add_le _ _
        _ ≤ D*A^S.card + A*((S.card:ℝ)*D*A^S.card) := by
          rw [abs_mul,abs_mul]
          exact add_le_add
            (mul_le_mul (hd k) (hp S) (abs_nonneg _) hD)
            (mul_le_mul (hv k) ih (abs_nonneg _) hA0)
        _ ≤ ((S.card:ℝ)+1)*D*A^(S.card+1) := by
          have hh : D*A^S.card≤(D*A^S.card)*A := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hA (show 0≤D*A^S.card by positivity)
          rw [pow_succ]
          nlinarith only [hh]
        _ = _ := by push_cast; ring
  simpa only [U,V,Finset.card_univ,Fintype.card_fin] using he Finset.univ

/-- The truncated polynomial walk evaluates to precisely the
product of the actual finite bond Taylor polynomials. -/
theorem literal_walk_evaluation {n : ℕ} {d : ℝ}
    (w : Walk n d) (b : Profiles) (a x : ℝ) (start : ℤ) (q : ℕ) :
    (truncatedWalk b a start q w).eval x =
      ∏ k : Fin n, ∑ i∈range (q+1),
        bondJet b a i (walkBondIndex start w k)*x^i := by
  unfold truncatedWalk truncatedBond
  simp only [Polynomial.eval_prod,Polynomial.eval_finset_sum,Polynomial.eval_monomial]

end UniformLanczos.M12WalkProductPerturbation
#print axioms UniformLanczos.M12WalkProductPerturbation.literal_walk_product_perturbation
#print axioms UniformLanczos.M12WalkProductPerturbation.literal_walk_evaluation
