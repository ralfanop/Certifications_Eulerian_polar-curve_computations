import Manuscript15.RiccatiPeriodicV4


/- M15 §15.16. Collect powers before estimating the high-order tail.
Index i here starts at zero and refers to p_(i+1).
The two finite coefficient sums express equality of powers in
the derivative and the Cauchy product in (1480)–(1481). -/
noncomputable section
namespace Manuscript15.ReviewV4.Residual
open Finset
set_option maxHeartbeats 2000000

def series (K : ℕ) (p : ℕ → ℝ) (u : ℝ) :=
  ∑ i ∈ range K, p i * u^i

def coeff (K : ℕ) (p d : ℕ → ℝ) (k : ℕ) :=
  2 * p k + (∑ i ∈ range K, if i+1 = k then d i else 0) +
  ∑ i ∈ range K, ∑ j ∈ range K, if i+j+2 = k then p i * p j else 0

def tailTerm (K r : ℕ) (c u : ℝ) := if K ≤ r then c * u^r else 0

theorem scatter (K r : ℕ) (c u : ℝ) :
    c*u^r = (∑ k ∈ range K, (if r=k then c else 0)*u^k) + tailTerm K r c u := by
  by_cases hr : r < K
  · rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
    · simp [tailTerm, not_le.mpr hr]
    · intro j _ hj
      simp [Ne.symm hj]
  · have hz : ∀ k ∈ range K, (if r=k then c else 0)*u^k = 0 := by
      intro k hk
      have hn : r ≠ k := ne_of_gt ((Finset.mem_range.mp hk).trans_le (not_lt.mp hr))
      simp [hn]
    rw [Finset.sum_eq_zero hz]
    simp [tailTerm, not_lt.mp hr]

theorem scatterSum (K : ℕ) (I : Finset ℕ) (r : ℕ → ℕ) (c : ℕ → ℝ) (u : ℝ) :
    ∑ i ∈ I, c i * u^(r i) =
      (∑ k ∈ range K, (∑ i ∈ I, if r i=k then c i else 0)*u^k) +
      ∑ i ∈ I, tailTerm K (r i) (c i) u := by
  calc
    _ = ∑ i ∈ I, ((∑ k ∈ range K, (if r i=k then c i else 0)*u^k) +
        tailTerm K (r i) (c i) u) :=
      Finset.sum_congr rfl (fun i _ => scatter K (r i) (c i) u)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_mul]

theorem derivativeTail (K : ℕ) (d : ℕ → ℝ) (u : ℝ) :
    u * series K d u =
      (∑ k ∈ range K, (∑ i ∈ range K, if i+1=k then d i else 0)*u^k) +
      ∑ i ∈ range K, tailTerm K (i+1) (d i) u := by
  rw [← scatterSum K (range K) (fun i => i+1) d u]
  unfold series
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem productTail (K : ℕ) (p : ℕ → ℝ) (u : ℝ) :
    (u * series K p u)^2 =
      (∑ k ∈ range K, (∑ i ∈ range K, ∑ j ∈ range K,
        if i+j+2 = k then p i * p j else 0)*u^k) +
      ∑ i ∈ range K, ∑ j ∈ range K, tailTerm K (i+j+2) (p i*p j) u := by
  have hprod : (u * series K p u)^2 =
      ∑ i ∈ range K, ∑ j ∈ range K, (p i*p j)*u^(i+j+2) := by
    rw [pow_two, series, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, pow_add]
    ring
  rw [hprod]
  calc
    _ = ∑ i ∈ range K, ((∑ k ∈ range K,
        (∑ j ∈ range K, if i+j+2=k then p i * p j else 0)*u^k) +
        ∑ j ∈ range K, tailTerm K (i+j+2) (p i*p j) u) :=
      Finset.sum_congr rfl (fun i _ =>
        scatterSum K (range K) (fun j => i+j+2) (fun j => p i*p j) u)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_mul]

/-- Exact finite cancellation, valid at every positive order, with no limits. -/
theorem residualIdentity (K : ℕ) (n u : ℝ) (p d v : ℕ → ℝ) (hnu : n*u = 1)
    (hv : ∀ k ∈ range K, v k = coeff K p d k) :
    u * series K d u + (n + u * series K p u)^2 - (n^2 + series K v u) =
    (∑ i ∈ range K, tailTerm K (i+1) (d i) u) +
      ∑ i ∈ range K, ∑ j ∈ range K, tailTerm K (i+j+2) (p i*p j) u := by
  have hv' : series K v u = 2 * series K p u +
      (∑ k ∈ range K, (∑ i ∈ range K, if i+1=k then d i else 0)*u^k) +
      ∑ k ∈ range K, (∑ i ∈ range K, ∑ j ∈ range K,
        if i+j+2=k then p i * p j else 0)*u^k := by
    unfold series
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hv k hk, coeff, add_mul, add_mul, mul_assoc]
  have hs : (n + u * series K p u)^2 =
      n^2 + 2 * series K p u + (u * series K p u)^2 := by
    calc
      _ = n^2 + 2 * (n*u) * series K p u + (u * series K p u)^2 := by ring
      _ = _ := by rw [hnu, mul_one]
  rw [hs, hv', derivativeTail, productTail]
  ring

theorem tailBound (K r : ℕ) (c u : ℝ) (hu : |u| ≤ 1) :
    |tailTerm K r c u| ≤ |c| * |u|^K := by
  unfold tailTerm
  split_ifs with h
  · rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg u) hu h) (abs_nonneg c)
  · rw [abs_zero]
    positivity

def size (K : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range K, |p i|

theorem estimate (K : ℕ) (n u : ℝ) (p d v : ℕ → ℝ) (hnu : n*u = 1)
    (hu : |u| ≤ 1) (hv : ∀ k ∈ range K, v k = coeff K p d k) :
    |u * series K d u + (n + u * series K p u)^2 - (n^2 + series K v u)| ≤
      (size K d + (size K p)^2) * |u|^K := by
  rw [residualIdentity K n u p d v hnu hv, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold size
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => tailBound K (i+1) (d i) u hu)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold size
    rw [pow_two, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← abs_mul]
    exact tailBound K (i+j+2) (p i * p j) u hu

/-- Combine cancellation with an approximation to the exact potential.
A bound on the coefficient sums is enough. No derivative of the potential
remainder is required. -/
theorem physicalEstimate (K : ℕ) (n B R V : ℝ) (p d v : ℕ → ℝ)
    (hn : 1 ≤ n) (hv : ∀ k ∈ range K, v k = coeff K p d k)
    (hB : size K d + (size K p)^2 ≤ B)
    (hV : |n^2 + series K v (1/n) - V| ≤ R / n^K) :
    |(1/n)*series K d (1/n) + (n + (1/n)*series K p (1/n))^2 - V| ≤
      (B+R) / n^K := by
  have hp : 0 < n := by linarith
  have hu : |1/n| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/n)]
    exact (div_le_iff₀ hp).mpr (by simpa using hn)
  have h := estimate K n (1/n) p d v (by field_simp) hu hv
  rw [abs_of_pos (by positivity : 0 < 1/n), div_pow, one_pow, ← mul_div_assoc, mul_one] at h
  have hb := h.trans (div_le_div_of_nonneg_right hB (by positivity : 0 ≤ n^K))
  rw [add_div]
  exact (abs_sub_le _ (n^2 + series K v (1/n)) _).trans (add_le_add hb hV)

/-- The same coefficient bound certifies the lower bound used by the inverse. -/
theorem lower (K : ℕ) (n : ℝ) (p : ℕ → ℝ)
    (hn : 1 ≤ n) (hsize : 2 * size K p ≤ n^2) :
    n/2 ≤ n + (1/n) * series K p (1/n) := by
  have hp : 0 < n := by linarith
  have hu : |1/n| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/n)]
    exact (div_le_iff₀ hp).mpr (by simpa using hn)
  have h : |series K p (1/n)| ≤ size K p := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
  have h' := (abs_le.mp h).1
  rw [show 1/n * series K p (1/n) = series K p (1/n) / n by ring]
  have h'' : -(n/2) ≤ series K p (1/n) / n := by
    apply (le_div_iff₀ hp).2
    linarith
  linarith

end Manuscript15.ReviewV4.Residual
end
#print axioms Manuscript15.ReviewV4.Residual.scatter
#print axioms Manuscript15.ReviewV4.Residual.scatterSum
#print axioms Manuscript15.ReviewV4.Residual.derivativeTail
#print axioms Manuscript15.ReviewV4.Residual.productTail
#print axioms Manuscript15.ReviewV4.Residual.residualIdentity
#print axioms Manuscript15.ReviewV4.Residual.tailBound
#print axioms Manuscript15.ReviewV4.Residual.estimate
#print axioms Manuscript15.ReviewV4.Residual.physicalEstimate
#print axioms Manuscript15.ReviewV4.Residual.lower


noncomputable section
namespace Manuscript15.ReviewV4.Residual
open Finset Multiplier
set_option maxHeartbeats 1500000

theorem series_cont (K : ℕ) (p : ℝ → ℕ → ℝ) (u : ℝ)
    (hp : ∀ i, Continuous (fun t => p t i)) :
    Continuous (fun t => series K (p t) u) := by
  induction K with
  | zero =>
    simp only [series, range_zero, sum_empty]
    exact continuous_const
  | succ K ih =>
    have h (t : ℝ) : series (K+1) (p t) u = series K (p t) u + p t K*u^K :=
      Finset.sum_range_succ _ _
    simp_rw [h]
    exact ih.add ((hp K).mul continuous_const)

theorem series_deriv (K : ℕ) (p d : ℝ → ℕ → ℝ) (u t : ℝ)
    (hp : ∀ i, HasDerivAt (fun s => p s i) (d t i) t) :
    HasDerivAt (fun s => series K (p s) u) (series K (d t) u) t := by
  induction K with
  | zero =>
    simp only [series, range_zero, sum_empty]
    exact hasDerivAt_const t 0
  | succ K ih =>
    have h (v : ℕ → ℝ) : series (K+1) v u = series K v u + v K*u^K :=
      Finset.sum_range_succ _ _
    simp_rw [h]
    exact ih.add ((hp K).mul_const _)

/-- Supply the coefficient recurrence and the potential remainder.
The uniform lower bound, residual, inverse and growing eigenvalue are derived.
This statement concerns the conjugated scalar equation on one period. -/
theorem recurrenceToFloquet (T n B R : ℝ) (p d v : ℝ → ℕ → ℝ) (V : ℝ → ℝ)
    (hT : 0 < T) (hn : 1 ≤ n) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hlarge : 8*(B+R) ≤ n^22)
    (hp : ∀ i, Continuous (fun t => p t i)) (hd : ∀ i, Continuous (fun t => d t i))
    (hc : Continuous V) (hper : p 0 = p T)
    (hD : ∀ t ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (d t i) t)
    (hv : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ range 20, v t k = coeff 20 (p t) (d t) k)
    (hsize : ∀ t ∈ Set.Icc 0 T, 2*size 20 (p t) ≤ n^2)
    (hsum : ∀ t ∈ Set.Icc 0 T, size 20 (d t) + (size 20 (p t))^2 ≤ B)
    (hV : ∀ t ∈ Set.Icc 0 T, |n^2 + series 20 (v t) (1/n) - V t| ≤ R/n^20) :
    ∃ (M : Module.End ℝ (ℝ × ℝ)) (μ b : ℝ),
      Propagates V T M ∧ (∀ N, Propagates V T N → N = M) ∧
      Module.End.HasEigenvector M μ (1,b) ∧ 1 < μ ∧
      |Real.log μ - ∫ t in (0:ℝ)..T, n + (1/n)*series 20 (p t) (1/n)| ≤
        2*(B+R)*T/n^21 := by
  let P := fun t => n + (1/n)*series 20 (p t) (1/n)
  let E := fun t => (1/n)*series 20 (d t) (1/n) + P t ^ 2 - V t
  have hP : Continuous P :=
    continuous_const.add (continuous_const.mul (series_cont 20 p (1/n) hp))
  have hP2 : Continuous (fun t => P t^2) := by fun_prop
  have hE : Continuous E := ((continuous_const.mul
    (series_cont 20 d (1/n) hd)).add hP2).sub hc
  refine residualToFloquet T n (B+R) P E V hT (by linarith) (add_nonneg hB hR)
    hlarge hP hE (by unfold P; rw [hper]) ?_ ?_ ?_
  · exact fun t ht => lower 20 n (p t) hn (hsize t ht)
  · exact fun t ht => physicalEstimate 20 n B R (V t) (p t) (d t) (v t) hn
      (hv t ht) (hsum t ht) (hV t ht)
  · intro t ht
    rw [show V t - P t^2 + E t = (1/n)*series 20 (d t) (1/n) by unfold E; ring]
    exact ((series_deriv 20 p d (1/n) t (hD t ht)).const_mul (1/n)).const_add n

end Manuscript15.ReviewV4.Residual
end
#print axioms Manuscript15.ReviewV4.Residual.series_cont
#print axioms Manuscript15.ReviewV4.Residual.series_deriv
#print axioms Manuscript15.ReviewV4.Residual.recurrenceToFloquet
