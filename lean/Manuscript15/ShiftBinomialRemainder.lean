import Mathlib

noncomputable section
open Finset

namespace Manuscript15.ShiftBinomialRemainder

def term (a z : ℝ) (n : ℕ) : ℝ :=
  (-1:ℝ)^n * Ring.choose (-a) n * z^n

theorem choose_step (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*Ring.choose a (n+1) = Ring.choose a n*(a-n) := by
  have h := Ring.choose_smul_choose a (n:=n+1) (k:=n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n+1-n=1 by omega, Ring.choose_one_right] at h
  simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

theorem term_step (a z : ℝ) (n : ℕ) :
    term a z (n+1) = term a z n * ((a+n)/((n:ℝ)+1)*z) := by
  have h := choose_step (-a) n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hc : Ring.choose (-a) (n+1) =
      Ring.choose (-a) n*(-a-n)/((n:ℝ)+1) := by
    apply (eq_div_iff hn).2
    linarith
  unfold term
  rw [hc, pow_succ, pow_succ]
  ring

theorem term_nonneg (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ term a z n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term_step]
    exact mul_nonneg ih (by positivity)

theorem term_step_bound (a z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) (n : ℕ) :
    term a z (n+1) ≤ term a z n*(a*z) := by
  rw [term_step]
  apply mul_le_mul_of_nonneg_left _ (term_nonneg a z (by linarith) hz n)
  apply mul_le_mul_of_nonneg_right _ hz
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  have h := mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith

theorem term_geometric (a z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) (n : ℕ) :
    term a z n ≤ (a*z)^n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [pow_succ]
    exact (term_step_bound a z ha hz n).trans
      (mul_le_mul_of_nonneg_right ih (mul_nonneg (by linarith) hz))

theorem term_summable (a z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) (h : a*z < 1) :
    Summable (term a z) := by
  exact Summable.of_nonneg_of_le (term_nonneg a z (by linarith) hz)
    (term_geometric a z ha hz) (summable_geometric_of_lt_one (by positivity) h)

theorem term_antitone (a z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) (h : a*z ≤ 1) :
    Antitone (term a z) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (term_step_bound a z ha hz n).trans
    (mul_le_of_le_one_right (term_nonneg a z (by linarith) hz n) h)

theorem signed_term (a z : ℝ) (n : ℕ) :
    (-1:ℝ)^n * term a z n = Ring.choose (-a) n*z^n := by
  unfold term
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

/-- Actual generalized binomial remainder, bounded by the first omitted coefficient. -/
theorem shift_remainder (a z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) (h : a*z < 1) (m : ℕ) :
    |(1+z)^(-a)-∑ n ∈ range m, Ring.choose (-a) n*z^n| ≤
      |Ring.choose (-a) m| * z^m := by
  have hz1 : z < 1 := by
    have h' := mul_nonneg (sub_nonneg.mpr ha) hz
    nlinarith
  have hb : z ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz]
    exact hz1
  have hh := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum_sub hb
  have hs : HasSum (fun n : ℕ => Ring.choose (-a) n*z^n) ((1+z)^(-a)) := by
    convert hh using 1
    funext n
    simp [binomialSeries, FormalMultilinearSeries.ofScalars]
  have herr := alternating_series_error_bound (term a z)
    (term_antitone a z ha hz h.le) (term_summable a z ha hz h) m
  simp_rw [signed_term] at herr
  rw [hs.tsum_eq] at herr
  have habs : term a z m = |Ring.choose (-a) m| * z^m := by
    rw [← abs_of_nonneg (term_nonneg a z (by linarith) hz m)]
    unfold term
    simp [abs_mul, abs_pow, abs_of_nonneg hz]
  rwa [habs] at herr

/-- Specialization to both parity normalizations and every retained index k<30. -/
theorem parity_shift_remainder (a b N : ℝ) (k : ℕ)
    (ha : a=3/2 ∨ a=5/2) (hb : b=2 ∨ b=3)
    (hN : 2048 ≤ N) (hk : k<30) :
    |(1+b/N)^(-a-(k:ℝ))-
      ∑ m ∈ range (30-k), Ring.choose (-a-(k:ℝ)) m*(b/N)^m| ≤
      |Ring.choose (-a-(k:ℝ)) (30-k)| * (b/N)^(30-k) := by
  have hp : 0 < N := by linarith
  have hk' : (k:ℝ)<30 := by exact_mod_cast hk
  have hkn : (0:ℝ)≤k := Nat.cast_nonneg _
  have ha1 : 1 ≤ a := by rcases ha with h|h <;> linarith
  have ha2 : a ≤ 5/2 := by rcases ha with h|h <;> linarith
  have hb1 : 0 ≤ b := by rcases hb with h|h <;> linarith
  have hb2 : b ≤ 3 := by rcases hb with h|h <;> linarith
  have hz : (a+(k:ℝ))*(b/N) < 1 := by
    rw [← mul_div_assoc, div_lt_one hp]
    have hbound : (a+(k:ℝ))*b ≤ (5/2+30:ℝ)*3 :=
      mul_le_mul (by linarith) hb2 hb1 (by norm_num)
    linarith
  have h := shift_remainder (a+(k:ℝ)) (b/N) (by linarith)
    (div_nonneg hb1 hp.le) hz (30-k)
  have he : -(a+(k:ℝ)) = -a-(k:ℝ) := by ring
  simpa only [he] using h

end Manuscript15.ShiftBinomialRemainder

#print axioms Manuscript15.ShiftBinomialRemainder.choose_step
#print axioms Manuscript15.ShiftBinomialRemainder.term_step
#print axioms Manuscript15.ShiftBinomialRemainder.term_nonneg
#print axioms Manuscript15.ShiftBinomialRemainder.term_step_bound
#print axioms Manuscript15.ShiftBinomialRemainder.term_geometric
#print axioms Manuscript15.ShiftBinomialRemainder.term_summable
#print axioms Manuscript15.ShiftBinomialRemainder.term_antitone
#print axioms Manuscript15.ShiftBinomialRemainder.signed_term
#print axioms Manuscript15.ShiftBinomialRemainder.shift_remainder
#print axioms Manuscript15.ShiftBinomialRemainder.parity_shift_remainder
