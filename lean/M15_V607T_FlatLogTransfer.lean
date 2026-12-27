import M15_V607T_ForwardPotential

/-! Transfer of absolute logarithmic coefficient arrays under multiplication
by frequency-independent scalars and radially flat perturbations. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem logLayerSum_const_mul (a : ℂ) (Q : ℕ→ℂ[X]) (N : ℕ) (ell : ℝ) :
    logLayerSum (fun m => Polynomial.C a*Q m) N ell=a*logLayerSum Q N ell := by
  unfold logLayerSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.eval_mul,Polynomial.eval_C,mul_div_assoc]

theorem logLayers_const_mul {f : ℝ→ℂ} {Q : ℕ→ℂ[X]} (h : HasLogLayers f Q) (a : ℂ) :
    HasLogLayers (fun ell => a*f ell) (fun m => Polynomial.C a*Q m) := by
  intro N
  have H := (h N).const_mul ‖a‖
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [] with ell
  rw [logLayerSum_const_mul,← mul_sub,norm_mul]
  ring

theorem logLayers_flat_transfer {f F : ℝ→ℂ} {Q : ℕ→ℂ[X]} (h : HasLogLayers F Q)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F ell‖) atTop (𝓝 0)) :
    HasLogLayers f Q := by
  intro N
  have H := (hf N).add (h N)
  simp only [add_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    positivity
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg he N)

theorem logLayers_const_mul_degree (a : ℂ) {Q : ℕ→ℂ[X]} (hQ : ∀ m,(Q m).natDegree≤m) :
    ∀ m, (Polynomial.C a*Q m).natDegree≤m := by
  intro m
  exact (Polynomial.natDegree_mul_le).trans (by simpa using hQ m)

end M15.Normalized.ComplexGeometry
