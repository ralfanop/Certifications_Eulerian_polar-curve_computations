import M15_V607H_LogCoefficientPolynomials

/-! Explicit subset formula for every iterated-log power at the source.
L is a free real variable. The coefficient profiles use only p and v,
and are therefore independent of frequency. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry

def logSubsetProfile (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (S : Finset (Fin m)) (v : ℝ) : ℂ :=
  p m (fun i => if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v)))

theorem logSubsetProfile_meas (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ)
    (S : Finset (Fin m)) : StronglyMeasurable (logSubsetProfile p m S) := by
  apply ((p m).cont.measurable.comp ?_).stronglyMeasurable
  apply measurable_pi_lambda
  intro i
  by_cases hi : i∈S
  · simp only [hi,if_pos]; exact measurable_const
  · simp only [hi,if_neg]
    exact measurable_const.prodMk (measurable_const.prodMk Real.measurable_log)

theorem logSubsetProfile_bound (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ)
    (S : Finset (Fin m)) {v : ℝ} (hv : 1≤v) :
    ‖logSubsetProfile p m S v‖ ≤ (‖p m‖*((m.factorial:ℝ)*Real.exp 1))*v := by
  have hl := Real.log_nonneg hv
  have hp (i : Fin m) : ‖(if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v)))‖ ≤ 1+Real.log v := by
    split_ifs
    · simp [Prod.norm_def]; linarith
    · simp only [Prod.norm_def,norm_one,norm_zero,Real.norm_of_nonneg hl,max_eq_right hl]
      exact max_le (by linarith) (by linarith)
  have h := (p m).le_opNorm (fun i => if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v)))
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _=>hp i)) (norm_nonneg _)).trans ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_power_growth m hv) (norm_nonneg _)

theorem logHomogeneousProfile_subset_expansion (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (L v : ℝ) :
    logHomogeneousProfile p m L v =
      ∑ S : Finset (Fin m), (L:ℂ)^S.card*logSubsetProfile p m S v := by
  classical
  let A : LogTriple := ((0:ℝ),(L,0))
  let B : LogTriple := ((1:ℝ),((0:ℝ),Real.log v))
  have h : ((1:ℝ),(L,Real.log v))=A+B := by ext <;> simp [A,B]
  unfold logHomogeneousProfile
  rw [h]
  change (p m).toMultilinearMap ((fun _ => A)+(fun _ => B))=_
  rw [MultilinearMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro S hS
  have he : S.piecewise (fun _ => A) (fun _ => B) =
      fun i => (if i∈S then L else 1) • (if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v))) := by
    funext i
    by_cases hi : i∈S <;> simp [hi,Finset.piecewise,A,B]
  rw [he]
  change (p m) (fun i => (if i∈S then L else 1) • _) = _
  rw [(p m).map_smul_univ]
  have hprod : (∏ i : Fin m, if i∈S then L else 1)=L^S.card := by
    rw [← Finset.prod_filter]
    simp
  rw [hprod,Complex.real_smul,Complex.ofReal_pow,logSubsetProfile]

/-- The coefficient of each inverse-log power is an actual polynomial
in the independent iterated-log parameter. Its coefficients are fixed,
absolutely convergent source integrals indexed by finite subsets. -/
def iteratedLogSourcePolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (s : ℝ) : ℂ[X] :=
  ∑ S : Finset (Fin m), Polynomial.C (fixedSource (logSubsetProfile p m S) s)*Polynomial.X^S.card

theorem iteratedLogSourcePolynomial_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (s : ℝ) :
    (iteratedLogSourcePolynomial p m s).natDegree≤m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S hS
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simpa using Finset.card_le_univ S)

theorem iteratedLogSourcePolynomial_eval (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (L : ℝ) {s : ℝ} (hs : 1≤s) :
    (iteratedLogSourcePolynomial p m s).eval (L:ℂ)=fixedSource (logHomogeneousProfile p m L) s := by
  unfold iteratedLogSourcePolynomial
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [fixedSource_integral hs]
  simp only [fixedSource_integral hs]
  have he : (fun v => fixedSourceIntegrand s (logHomogeneousProfile p m L) v) =
      fun v => ∑ S : Finset (Fin m), (L:ℂ)^S.card*fixedSourceIntegrand s (logSubsetProfile p m S) v := by
    funext v
    unfold fixedSourceIntegrand
    rw [logHomogeneousProfile_subset_expansion,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  rw [he,integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [integral_const_mul,mul_comm]
  · intro S hS
    exact (fixedSourceIntegrand_integrable (logSubsetProfile_meas p m S)
      (by positivity : 0≤‖p m‖*((m.factorial:ℝ)*Real.exp 1)) hs
      (fun _ hv => logSubsetProfile_bound p m S hv)).const_mul _

end M15.Normalized.ComplexGeometry
