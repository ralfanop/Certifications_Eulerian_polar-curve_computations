import M15_V607H_CoefficientCoherence
import M15_V607H_IteratedLogCoefficients

/-! Polynomial extraction of the iterated-log coefficients through the
entire quadratic radial recursion. The polynomials have degree at most
the inverse-log order, with fixed integrals as scalar coefficients. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.VolterraCoefficients M15.VolterraRemainder

theorem iteratedLogSourcePolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) :
    PolynomialAdmissible (Ici 1) (iteratedLogSourcePolynomial p m) := by
  unfold iteratedLogSourcePolynomial
  apply polynomialAdmissible_sum
  intro S hS i
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i=S.card
  · simp [h]
    let C := ‖p m‖*((m.factorial:ℝ)*Real.exp 1)
    refine ⟨fixedSource_meas _ (logSubsetProfile_meas p m S),C/2,by unfold C; positivity,fun s hs => ?_⟩
    exact fixedSource_bound (logSubsetProfile_meas p m S) (by positivity)
      (fun v hv => logSubsetProfile_bound p m S hv) hs
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact admissible_zero _

theorem logRadialCoefficient_succ (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j m : ℕ) (L s : ℝ) :
    logRadialCoefficient p (j+1) m L s =
      applyKernel (volume.restrict (Ioi (1:ℝ))) fixedKernel fixedWeight
        (fun u => ∑ i : Fin (j+1), ∑ ab ∈ Finset.antidiagonal m,
          logRadialCoefficient p i.val ab.1 L u * logRadialCoefficient p (j-i.val) ab.2 L u) s := by
  unfold logRadialCoefficient at ⊢
  unfold fixedLogRadialPolynomial
  rw [sourcePolynomialCoefficient_succ,polynomialKernel_coeff,if_pos
    (show m≤(j+2)*(m+1) from (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega)))]
  congr 1
  funext u
  simp only [Polynomial.finset_sum_coeff,Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro ab hab
  have h := Finset.mem_antidiagonal.mp hab
  change (fixedLogRadialPolynomial p (m+1) L i.val u).coeff ab.1 *
      (fixedLogRadialPolynomial p (m+1) L (j-i.val) u).coeff ab.2 = _
  rw [fixedLogRadialPolynomial_stable p (by omega : ab.1<m+1) (Nat.lt_succ_self _) L i.val u,
    fixedLogRadialPolynomial_stable p (by omega : ab.2<m+1) (Nat.lt_succ_self _) L (j-i.val) u]
  rfl

def iteratedLogRadialPolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ) :
    (j : ℕ) → ℕ → ℝ → ℂ[X]
  | 0,m,s => iteratedLogSourcePolynomial p m s
  | j+1,m,s => polynomialKernel (volume.restrict (Ioi (1:ℝ))) fixedKernel fixedWeight
      (fun u => ∑ i : Fin (j+1), ∑ ab ∈ Finset.antidiagonal m,
        iteratedLogRadialPolynomial p i.val ab.1 u *
        iteratedLogRadialPolynomial p (j-i.val) ab.2 u) m s
termination_by j _ _ => j
decreasing_by all_goals have := i.isLt; omega

theorem iteratedLogRadialPolynomial_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j m : ℕ) (s : ℝ) : (iteratedLogRadialPolynomial p j m s).natDegree≤m := by
  cases j with
  | zero => rw [iteratedLogRadialPolynomial]; exact iteratedLogSourcePolynomial_degree p m s
  | succ j => rw [iteratedLogRadialPolynomial]; exact polynomialKernel_degree _ _ _ _ _ _

theorem iteratedLogRadialPolynomial_product_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j m : ℕ) (u : ℝ) :
    (∑ i : Fin (j+1), ∑ ab ∈ Finset.antidiagonal m, iteratedLogRadialPolynomial p i.val ab.1 u *
      iteratedLogRadialPolynomial p (j-i.val) ab.2 u).natDegree≤m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro ab hab
  exact Polynomial.natDegree_mul_le.trans ((add_le_add
    (iteratedLogRadialPolynomial_degree p i.val ab.1 u)
    (iteratedLogRadialPolynomial_degree p (j-i.val) ab.2 u)).trans_eq (Finset.mem_antidiagonal.mp hab))

theorem iteratedLogRadialPolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) (j : ℕ) :
    ∀ m : ℕ, PolynomialAdmissible (Ici 1) (iteratedLogRadialPolynomial p j m) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro m
    cases j with
    | zero =>
      rw [show iteratedLogRadialPolynomial p 0 m = iteratedLogSourcePolynomial p m from funext fun s => by rw [iteratedLogRadialPolynomial]]
      exact iteratedLogSourcePolynomial_admissible p m
    | succ j =>
      rw [show iteratedLogRadialPolynomial p (j+1) m =
        fun s => polynomialKernel μ fixedKernel fixedWeight
          (fun u => ∑ i : Fin (j+1), ∑ ab ∈ Finset.antidiagonal m,
            iteratedLogRadialPolynomial p i.val ab.1 u *
            iteratedLogRadialPolynomial p (j-i.val) ab.2 u) m s from funext fun s => by rw [iteratedLogRadialPolynomial]]
      apply polynomialAdmissible_kernel μ (Ici 1) fixedKernel fixedWeight _ _ fixedKernel_meas fixedKernel_norm
        fixedWeight_meas fixedWeight_mass.1 hset
      · apply polynomialAdmissible_sum
        intro i hi
        apply polynomialAdmissible_sum
        intro ab hab
        exact polynomialAdmissible_mul _ (ih i.val (by have := i.isLt; omega) ab.1)
          (ih (j-i.val) (by omega) ab.2)
      · exact iteratedLogRadialPolynomial_product_degree p j m

theorem iteratedLogRadialPolynomial_eval (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j : ℕ) (L : ℝ) : ∀ m : ℕ, ∀ s≥1,
      (iteratedLogRadialPolynomial p j m s).eval (L:ℂ)=logRadialCoefficient p j m L s := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro m s hs
    cases j with
    | zero =>
      rw [iteratedLogRadialPolynomial,fixedLogRadialPolynomial_zero_coeff]
      exact iteratedLogSourcePolynomial_eval p m L hs
    | succ j =>
      rw [iteratedLogRadialPolynomial,logRadialCoefficient_succ]
      have hA : PolynomialAdmissible (Ici 1) (fun u => ∑ i : Fin (j+1), ∑ ab ∈ Finset.antidiagonal m,
        iteratedLogRadialPolynomial p i.val ab.1 u * iteratedLogRadialPolynomial p (j-i.val) ab.2 u) := by
        apply polynomialAdmissible_sum
        intro i hi
        apply polynomialAdmissible_sum
        intro ab hab
        exact polynomialAdmissible_mul _ (iteratedLogRadialPolynomial_admissible p i.val ab.1)
          (iteratedLogRadialPolynomial_admissible p (j-i.val) ab.2)
      rw [polynomialKernel_eval μ (Ici 1) fixedKernel fixedWeight _ _ fixedKernel_meas fixedKernel_norm
        fixedWeight_mass.1 hset hA (iteratedLogRadialPolynomial_product_degree p j m)]
      unfold applyKernel
      apply integral_congr_ae
      filter_upwards [hset] with u hu
      congr 1
      congr 1
      simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro ab hab
      rw [ih i.val (by have := i.isLt; omega) ab.1 u hu,ih (j-i.val) (by omega) ab.2 u hu]

/-- Each coefficient of each inverse-log radial layer is a polynomial
of degree at most that inverse-log order, in the iterated logarithm. -/
theorem logRadialCoefficient_iterated_sum (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j m : ℕ) (L : ℝ) {s : ℝ} (hs : 1≤s) :
    logRadialCoefficient p j m L s =
      ∑ a ∈ Finset.range (m+1), (iteratedLogRadialPolynomial p j m s).coeff a*(L:ℂ)^a := by
  rw [← iteratedLogRadialPolynomial_eval p j L m s hs]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (iteratedLogRadialPolynomial_degree p j m s)) _

end M15.Normalized.ComplexGeometry
