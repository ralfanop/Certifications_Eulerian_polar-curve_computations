import M15_V607H_WeightedLogRadial
import M15_V607F_PolynomialSourceExpansion

/-! Extract the inverse-log coefficients as fixed integrals of the
homogeneous Taylor terms, with an independent argument for log ell.
Polynomial recursion then computes any nonlinear radial coefficient. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def logHomogeneousProfile (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (L v : ℝ) : ℂ :=
  p m (fun _ => ((1:ℝ),(L,Real.log v)))

theorem logHomogeneousProfile_meas (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (L : ℝ) :
    StronglyMeasurable (logHomogeneousProfile p m L) := by
  apply ((p m).cont.measurable.comp ?_).stronglyMeasurable
  exact measurable_pi_lambda _ (fun _ => measurable_const.prodMk
    (measurable_const.prodMk Real.measurable_log))

def logHomogeneousBound (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (L : ℝ) : ℝ :=
  ‖p m‖*(1+‖L‖)^m*((m.factorial:ℝ)*Real.exp 1)

theorem logHomogeneousBound_nonneg (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (L : ℝ) :
    0≤logHomogeneousBound p m L := by unfold logHomogeneousBound; positivity

theorem logHomogeneousProfile_bound (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (L : ℝ)
    {v : ℝ} (hv : 1≤v) : ‖logHomogeneousProfile p m L v‖ ≤ logHomogeneousBound p m L*v := by
  have hl := Real.log_nonneg hv
  have hn : ‖((1:ℝ),(L,Real.log v))‖ ≤ (1+‖L‖)*(1+Real.log v) := by
    simp only [Prod.norm_def,norm_one,Real.norm_of_nonneg hl]
    apply max_le
    · nlinarith [norm_nonneg L,mul_nonneg (norm_nonneg L) hl]
    · apply max_le <;> nlinarith [norm_nonneg L,mul_nonneg (norm_nonneg L) hl]
  have h := (p m).le_opNorm (fun _ => ((1:ℝ),(L,Real.log v)))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn m) (norm_nonneg _)).trans ?_)
  unfold logHomogeneousBound
  rw [mul_pow,← mul_assoc, mul_assoc (‖p m‖*(1+‖L‖)^m)]
  exact mul_le_mul_of_nonneg_left (log_power_growth m hv) (by positivity)

def fixedLogSourcePolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L s : ℝ) : ℂ[X] :=
  ∑ m ∈ Finset.range N, Polynomial.C (fixedSource (logHomogeneousProfile p m L) s)*Polynomial.X^m

theorem fixedLogSourcePolynomial_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L s : ℝ) :
    (fixedLogSourcePolynomial p N L s).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hm).le

theorem fixedLogSourcePolynomial_coeff (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N m : ℕ) (L s : ℝ) :
    (fixedLogSourcePolynomial p N L s).coeff m =
      if m<N then fixedSource (logHomogeneousProfile p m L) s else 0 := by
  classical
  unfold fixedLogSourcePolynomial
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]

theorem fixedLogSourcePolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L : ℝ) :
    PolynomialAdmissible (Ici 1) (fixedLogSourcePolynomial p N L) := by
  intro m
  simp only [fixedLogSourcePolynomial_coeff]
  by_cases h : m<N
  · simp only [if_pos h]
    refine ⟨fixedSource_meas _ (logHomogeneousProfile_meas p m L),
      logHomogeneousBound p m L/2,div_nonneg (logHomogeneousBound_nonneg p m L) (by norm_num),fun s hs => ?_⟩
    exact fixedSource_bound (logHomogeneousProfile_meas p m L) (logHomogeneousBound_nonneg p m L)
      (fun _ hv => logHomogeneousProfile_bound p m L hv) hs
  · simp only [if_neg h]
    exact admissible_zero _

theorem fixedLogSourcePolynomial_eval (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ)
    (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    (fixedLogSourcePolynomial p N (Real.log ell) s).eval ((ell:ℂ)⁻¹) =
      fixedSource (fun v => p.partialSum N (movingLogInputs ell v)) s := by
  unfold fixedLogSourcePolynomial
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  have h : (fun v => p.partialSum N (movingLogInputs ell v)) =
      fun v => ∑ m ∈ Finset.range N, ((ell:ℂ)⁻¹)^m*logHomogeneousProfile p m (Real.log ell) v := by
    funext v
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_congr rfl
    intro m hm
    rw [movingHomogeneous,logHomogeneousProfile,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv]
  rw [h,fixedSource_integral hs]
  simp only [fixedSource_integral hs]
  have he : (fun v => fixedSourceIntegrand s (fun u => ∑ m ∈ Finset.range N, ((ell:ℂ)⁻¹)^m*logHomogeneousProfile p m (Real.log ell) u) v) =
      fun v => ∑ m ∈ Finset.range N, ((ell:ℂ)⁻¹)^m*fixedSourceIntegrand s (logHomogeneousProfile p m (Real.log ell)) v := by
    funext v
    unfold fixedSourceIntegrand
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [he,integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_const_mul,mul_comm]
  · intro m hm
    exact (fixedSourceIntegrand_integrable (logHomogeneousProfile_meas p m (Real.log ell))
      (logHomogeneousBound_nonneg p m (Real.log ell)) hs
      (fun _ hv => logHomogeneousProfile_bound p m (Real.log ell) hv)).const_mul _

end M15.Normalized.ComplexGeometry
