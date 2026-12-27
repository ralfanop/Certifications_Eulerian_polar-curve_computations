import M15_V607H_IteratedRadialPolynomials
import M15_V607M_LogLayerUniqueness

/-! Exact identification of the polynomial coefficients even beyond
the Taylor cutoff, by evaluating the recursion for a truncated formal
multilinear series. This makes the high inverse-log tail quantitative. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.VolterraCoefficients M15.VolterraRemainder

def truncatedLogSeries (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) :
    FormalMultilinearSeries ℝ LogTriple ℂ :=
  fun m => if m<N then p m else 0

theorem truncatedLogSource_eq (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    {N Q : ℕ} (hN : N≤Q) (L s : ℝ) :
    fixedLogSourcePolynomial (truncatedLogSeries p N) Q L s =
      fixedLogSourcePolynomial p N L s := by
  ext m
  rw [fixedLogSourcePolynomial_coeff,fixedLogSourcePolynomial_coeff]
  by_cases hm : m<N
  · rw [if_pos (hm.trans_le hN),if_pos hm]
    congr 1
    funext v
    simp [logHomogeneousProfile,truncatedLogSeries,hm]
  · by_cases hq : m<Q
    · simp [if_pos hq,if_neg hm,logHomogeneousProfile,truncatedLogSeries,fixedSource,applyKernel]
    · simp [hq,hm]

theorem fixedLogRadialPolynomial_truncated (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    {N Q : ℕ} (hN : N≤Q) (L : ℝ) (j : ℕ) (s : ℝ) :
    fixedLogRadialPolynomial (truncatedLogSeries p N) Q L j s =
      fixedLogRadialPolynomial p N L j s := by
  apply Polynomial.funext
  intro z
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u∈Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  unfold fixedLogRadialPolynomial
  rw [sourcePolynomialCoefficient_eval μ fixedKernel fixedWeight _ Q (Ici 1)
    fixedKernel_meas fixedKernel_norm fixedWeight_meas fixedWeight_mass.1 hset
    (fixedLogSourcePolynomial_admissible (truncatedLogSeries p N) Q L)
    (fixedLogSourcePolynomial_degree (truncatedLogSeries p N) Q L),
    sourcePolynomialCoefficient_eval μ fixedKernel fixedWeight _ N (Ici 1)
    fixedKernel_meas fixedKernel_norm fixedWeight_meas fixedWeight_mass.1 hset
    (fixedLogSourcePolynomial_admissible p N L) (fixedLogSourcePolynomial_degree p N L)]
  simp only [truncatedLogSource_eq p hN]

theorem fixedLogRadialPolynomial_full_iterated (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (N j m : ℕ) (L : ℝ) {s : ℝ} (hs : 1≤s) :
    (fixedLogRadialPolynomial p N L j s).coeff m =
      (iteratedLogRadialPolynomial (truncatedLogSeries p N) j m s).eval (L:ℂ) := by
  let Q := max N (m+1)
  have hN : N≤Q := le_max_left _ _
  have hm : m<Q := (Nat.lt_succ_self m).trans_le (le_max_right _ _)
  rw [← fixedLogRadialPolynomial_truncated p hN L j s,
    fixedLogRadialPolynomial_coeff_eq _ hm,
    iteratedLogRadialPolynomial_eval _ j L m s hs]

theorem fixedLogRadialPolynomial_low_iterated (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    {N m : ℕ} (hm : m<N) (j : ℕ) (L : ℝ) {s : ℝ} (hs : 1≤s) :
    (fixedLogRadialPolynomial p N L j s).coeff m =
      (iteratedLogRadialPolynomial p j m s).eval (L:ℂ) := by
  rw [fixedLogRadialPolynomial_coeff_eq _ hm,iteratedLogRadialPolynomial_eval _ j L m s hs]

end M15.Normalized.ComplexGeometry
