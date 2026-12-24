import M15_Jost522_Nuclear
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Real.ConjExponents

/-! Basis independence of the trace of a norm-summable rank-one presentation.
No positivity or self-adjointness is assumed; this is crucial for the outgoing
resolvent. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open scoped InnerProductSpace
open ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]
variable {ι : Type*}

theorem rankOne_trace_norm_bound (b : HilbertBasis ι ℂ E) (u : E)
    (ell : E →L[ℂ] ℂ) :
    (Summable fun i : ι => ‖ell (b i) * ⟪b i,u⟫_ℂ‖) ∧
    (∑' i : ι, ‖ell (b i) * ⟪b i,u⟫_ℂ‖) ≤ ‖ell‖*‖u‖ := by
  let v := (InnerProductSpace.toDual ℂ E).symm ell
  have hv : ‖v‖ = ‖ell‖ := (InnerProductSpace.toDual ℂ E).symm.norm_map ell
  have h := lp.tsum_mul_le_mul_norm
    (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two) (b.repr v) (b.repr u)
  have heq (i : ι) : ‖ell (b i) * ⟪b i,u⟫_ℂ‖ =
      ‖b.repr v i‖ * ‖b.repr u i‖ := by
    rw [norm_mul,b.repr_apply_apply,b.repr_apply_apply,← InnerProductSpace.toDual_symm_apply]
    rw [norm_inner_symm v (b i)]
  simp_rw [heq]
  rw [b.repr.norm_map, b.repr.norm_map, hv] at h
  exact h

theorem rankOne_trace_sum (b : HilbertBasis ι ℂ E) (u : E)
    (ell : E →L[ℂ] ℂ) :
    (∑' i : ι, ell (b i) * ⟪b i,u⟫_ℂ) = ell u := by
  let v := (InnerProductSpace.toDual ℂ E).symm ell
  simpa only [v, InnerProductSpace.toDual_symm_apply] using b.tsum_inner_mul_inner v u

namespace NuclearPresentation
variable (P : NuclearPresentation E)

theorem operator_apply (x : E) :
    P.operator x = ∑' j, P.ell j x • P.u j := by
  have h := (ContinuousLinearMap.apply ℂ E x).hasSum P.term_summable_norm.of_norm.hasSum
  simpa [operator, term] using h.tsum_eq.symm

theorem diagonal_sum (b : HilbertBasis ι ℂ E) (i : ι) :
    ⟪b i,P.operator (b i)⟫_ℂ = ∑' j, P.ell j (b i) * ⟪b i,P.u j⟫_ℂ := by
  have h := (ContinuousLinearMap.apply ℂ E (b i)).hasSum P.term_summable_norm.of_norm.hasSum
  have h' := (innerSL ℂ (b i)).hasSum h
  simpa [operator, term, inner_smul_right] using h'.tsum_eq.symm

theorem double_summable_norm (b : HilbertBasis ι ℂ E) :
    Summable (fun p : ℕ × ι => ‖P.ell p.1 (b p.2) * ⟪b p.2,P.u p.1⟫_ℂ‖) := by
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun j => (rankOne_trace_norm_bound b (P.u j) (P.ell j)).1, ?_⟩
  refine Summable.of_norm_bounded _ P.summable_mass (fun j => ?_)
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  exact (rankOne_trace_norm_bound b (P.u j) (P.ell j)).2

theorem basis_trace (b : HilbertBasis ι ℂ E) :
    (∑' i, ⟪b i,P.operator (b i)⟫_ℂ) = P.powerTrace P.operator 0 := by
  have hs := (P.double_summable_norm b).of_norm
  calc
    _ = ∑' i : ι, ∑' j : ℕ, P.ell j (b i) * ⟪b i,P.u j⟫_ℂ :=
      tsum_congr (P.diagonal_sum b)
    _ = ∑' j : ℕ, ∑' i : ι, P.ell j (b i) * ⟪b i,P.u j⟫_ℂ := hs.tsum_comm
    _ = ∑' j : ℕ, P.ell j (P.u j) := tsum_congr (fun j => rankOne_trace_sum b (P.u j) (P.ell j))
    _ = _ := by simp [powerTrace]

-- Apply the same presentation to any bounded left factor: nuclear ideals are
-- closed under multiplication and hence all positive powers admit a trace.
def leftMultiply (T : E →L[ℂ] E) : NuclearPresentation E where
  u j := T (P.u j)
  ell := P.ell
  summable_mass := by
    refine Summable.of_norm_bounded _ (P.summable_mass.mul_left ‖T‖) (fun j => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ ‖P.ell j‖*(‖T‖*‖P.u j‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring

theorem leftMultiply_operator (T : E →L[ℂ] E) :
    (P.leftMultiply T).operator = T * P.operator := by
  ext x
  change (P.leftMultiply T).operator x = T (P.operator x)
  rw [(P.leftMultiply T).operator_apply, P.operator_apply]
  have hs : Summable (fun j => P.ell j x • P.u j) := by
    have h := (ContinuousLinearMap.apply ℂ E x).hasSum P.term_summable_norm.of_norm.hasSum
    simpa [term] using h.summable
  rw [T.map_tsum hs]
  apply tsum_congr
  intro j
  simp [leftMultiply]

theorem power_trace_basis (b : HilbertBasis ι ℂ E) (n : ℕ) :
    (∑' i, ⟪b i, (P.operator^(n+1)) (b i)⟫_ℂ) = P.traceCoefficient n := by
  let Q := P.leftMultiply (P.operator^n)
  have h := Q.basis_trace b
  have hQ : Q.operator = P.operator^(n+1) := by
    unfold Q
    rw [leftMultiply_operator, pow_succ]
  rw [hQ] at h
  simpa [Q, leftMultiply, powerTrace, traceCoefficient] using h

theorem power_trace_independent (P' : NuclearPresentation E)
    (h : P.operator = P'.operator) (b : HilbertBasis ι ℂ E) (n : ℕ) :
    P.traceCoefficient n = P'.traceCoefficient n := by
  rw [← P.power_trace_basis b n, ← P'.power_trace_basis b n, h]

end NuclearPresentation
end M15.Jost522.Fredholm
