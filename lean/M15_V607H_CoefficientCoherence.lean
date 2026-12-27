import M15_V607H_LogRadialPolynomials

/-! Stabilization of each individual inverse-log coefficient when the
Taylor cutoff is increased. This avoids cutoff-dependent coefficients. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem sourcePolynomialCoefficient_low_congr (μ : Measure ℝ) [SFinite μ]
    (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ) (b b' : ℝ → ℂ[X]) {N N' m : ℕ}
    (hm : m≤N) (hm' : m≤N') (hb : ∀ u i, i≤m → (b u).coeff i=(b' u).coeff i) :
    ∀ j : ℕ, ∀ s : ℝ, ∀ i≤m,
      (sourcePolynomialCoefficient μ K w b N j s).coeff i =
      (sourcePolynomialCoefficient μ K w b' N' j s).coeff i := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s i hi
    cases j with
    | zero => simpa only [sourcePolynomialCoefficient_zero] using hb s i hi
    | succ j =>
      rw [sourcePolynomialCoefficient_succ,sourcePolynomialCoefficient_succ,
        polynomialKernel_coeff,polynomialKernel_coeff,if_pos (hi.trans (hm.trans (Nat.le_mul_of_pos_left _ (by omega)))),
        if_pos (hi.trans (hm'.trans (Nat.le_mul_of_pos_left _ (by omega))))]
      congr 1
      funext u
      simp only [Polynomial.finset_sum_coeff,Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro ij hij
      have h := Finset.mem_antidiagonal.mp hij
      rw [ih a.val (by have := a.isLt; omega) u ij.1 (by omega),
        ih (j-a.val) (by omega) u ij.2 (by omega)]

end M15.VolterraCoefficients
namespace M15.Normalized.ComplexGeometry
open M15.VolterraCoefficients

theorem fixedLogRadialPolynomial_stable (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    {N N' m : ℕ} (hm : m<N) (hm' : m<N') (L : ℝ) (j : ℕ) (s : ℝ) :
    (fixedLogRadialPolynomial p N L j s).coeff m =
      (fixedLogRadialPolynomial p N' L j s).coeff m := by
  unfold fixedLogRadialPolynomial
  exact sourcePolynomialCoefficient_low_congr _ _ _ _ _ hm.le hm'.le
    (fun u i hi => by rw [fixedLogSourcePolynomial_coeff,fixedLogSourcePolynomial_coeff,
      if_pos (hi.trans_lt hm),if_pos (hi.trans_lt hm')]) j s m le_rfl

/-- A single, cutoff-independent radial coefficient function. The free
argument L denotes the iterated logarithm, not a chosen frequency. -/
def logRadialCoefficient (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j m : ℕ) (L s : ℝ) : ℂ :=
  (fixedLogRadialPolynomial p (m+1) L j s).coeff m

theorem fixedLogRadialPolynomial_coeff_eq (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    {N m : ℕ} (hm : m<N) (L : ℝ) (j : ℕ) (s : ℝ) :
    (fixedLogRadialPolynomial p N L j s).coeff m=logRadialCoefficient p j m L s :=
  fixedLogRadialPolynomial_stable p hm (Nat.lt_succ_self _) L j s

theorem fixedLogRadialPolynomial_zero_coeff (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (L s : ℝ) :
    logRadialCoefficient p 0 m L s=fixedSource (logHomogeneousProfile p m L) s := by
  simp [logRadialCoefficient,fixedLogRadialPolynomial,sourcePolynomialCoefficient_zero,
    fixedLogSourcePolynomial_coeff]

end M15.Normalized.ComplexGeometry
