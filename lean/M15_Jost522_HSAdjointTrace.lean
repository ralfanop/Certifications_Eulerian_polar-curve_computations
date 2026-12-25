import M15_Jost522_NuclearAlgebra

/-! Trace of a product of square-integrable integral kernels.
The conjugation and order of the factors are explicit. Neither the trace
identity nor a pointwise diagonal identity is a hypothesis. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped InnerProductSpace
open ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem hs_adjoint_trace_formula {ι κ : Type*}
    (b : HilbertBasis ι ℂ F) (e : HilbertBasis κ ℂ E)
    (A C : F →L[ℂ] E)
    (hA : Summable fun i => ‖A (b i)‖^2)
    (hC : Summable fun i => ‖C (b i)‖^2) :
    (∑' j, ⟪e j,(A.comp C.adjoint) (e j)⟫_ℂ) =
      ∑' i, ⟪C (b i), A (b i)⟫_ℂ := by
  have hs : Summable fun i => ‖innerSL ℂ (C (b i))‖ * ‖A (b i)‖ := by
    refine Summable.of_norm_bounded _ ((hA.add hC).mul_left (1/2:ℝ)) ?_
    intro i
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [show ‖innerSL ℂ (C (b i))‖ = ‖C (b i)‖ from
      (InnerProductSpace.toDual ℂ E).norm_map _]
    nlinarith [sq_nonneg (‖A (b i)‖-‖C (b i)‖)]
  let f : ι × κ → ℂ := fun p => ⟪C (b p.1),e p.2⟫_ℂ * ⟪e p.2,A (b p.1)⟫_ℂ
  have hf : Summable f := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun i => ?_, ?_⟩
    · exact (rankOne_trace_norm_bound e (A (b i)) (innerSL ℂ (C (b i)))).1
    · refine Summable.of_norm_bounded _ hs (fun i => ?_)
      rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
      exact (rankOne_trace_norm_bound e (A (b i)) (innerSL ℂ (C (b i)))).2
  have hdiag (j : κ) : ⟪e j,(A.comp C.adjoint) (e j)⟫_ℂ =
      ∑' i, f (i,j) := by
    have h := (innerSL ℂ (e j)).hasSum (A.hasSum (b.hasSum_repr (C.adjoint (e j))))
    simpa only [f, innerSL_apply_coe, b.repr_apply_apply, adjoint_inner_right,
      map_smul, inner_smul_right, coe_comp', Function.comp_apply] using h.tsum_eq.symm
  calc
    _ = ∑' j, ∑' i, f (i,j) := tsum_congr hdiag
    _ = ∑' i, ∑' j, f (i,j) := hf.tsum_comm
    _ = _ := tsum_congr (fun i => e.tsum_inner_mul_inner (C (b i)) (A (b i)))

-- Separability provides a countable index without imposing an artificial
-- finite-rank approximation or assuming a particular basis of L².
theorem countable_orthonormal_index {ι : Type*} [TopologicalSpace.SeparableSpace F]
    (b : ι → F) (hb : Orthonormal ℂ b) : Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (b i) (1/3))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hdist : dist (b i) (b j) < 2/3 := by
      have h := dist_triangle (b i) x (b j)
      rw [dist_comm (b i) x] at h
      exact lt_of_le_of_lt h (by have := Metric.mem_ball.mp hx; have := Metric.mem_ball.mp hy; linarith)
    have hsq : (dist (b i) (b j))^2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hb.norm_eq_one, hb.norm_eq_one, hb.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j), sq_nonneg (dist (b i) (b j) - 2/3)]
  · intro i; exact Metric.isOpen_ball
  · intro i; exact ⟨b i, Metric.mem_ball_self (by norm_num)⟩

end M15.Jost522.Fredholm
