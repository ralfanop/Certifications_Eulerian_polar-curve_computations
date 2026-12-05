import Mathlib

noncomputable section
open Finset

namespace Manuscript15.PositivePowerTruncation

/-- The actual Cauchy coefficients of the k-th power of the positive logarithmic series. -/
def powerCoeff (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ i ∈ range (n+1), powerCoeff a k i * a (n-i)

theorem powerCoeff_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (k n : ℕ) :
    0 ≤ powerCoeff a k n := by
  induction k generalizing n with
  | zero => simp [powerCoeff]; split <;> norm_num
  | succ k ih =>
    rw [powerCoeff]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (ha _)

/-- Absolute convergence of the actual Cauchy coefficients and evaluation of each power. -/
theorem powerCoeff_hasSum (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Summable a) (k : ℕ) :
    HasSum (powerCoeff a k) ((∑' n, a n)^k) := by
  induction k with
  | zero =>
    simpa [powerCoeff] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  | succ k ih =>
    have h1 : Summable (fun n => ‖powerCoeff a k n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (powerCoeff_nonneg a ha k _)] using ih.summable
    have h2 : Summable (fun n => ‖a n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using h
    have hh := hasSum_sum_range_mul_of_summable_norm h1 h2
    simpa only [powerCoeff, ih.tsum_eq, pow_succ] using hh

theorem weighted_summable (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Summable a) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun n => a n*t^n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n) (pow_nonneg ht _)) _ h
  intro n
  exact mul_le_of_le_one_right (ha n) (pow_le_one₀ ht ht1)

/-- Cauchy product commutes with evaluation at t, without an extra convergence assumption. -/
theorem powerCoeff_weighted (a : ℕ → ℝ) (t : ℝ) (k n : ℕ) :
    powerCoeff (fun i => a i*t^i) k n = powerCoeff a k n*t^n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n=0 <;> simp [powerCoeff, hn]
  | succ k ih =>
    rw [powerCoeff, powerCoeff, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i]
    calc
      powerCoeff a k i * t^i * (a (n-i)*t^(n-i)) =
          powerCoeff a k i * a (n-i) * (t^i*t^(n-i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]

theorem powerCoeff_eval (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Summable a) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    HasSum (fun n => powerCoeff a k n*t^n) ((∑' n, a n*t^n)^k) := by
  have hh := powerCoeff_hasSum (fun n => a n*t^n)
    (fun n => mul_nonneg (ha n) (pow_nonneg ht _))
    (weighted_summable a ha h t ht ht1) k
  have he : powerCoeff (fun i => a i*t^i) k = (fun n => powerCoeff a k n*t^n) :=
    funext (powerCoeff_weighted a t k)
  rw [he] at hh
  exact hh

/-- Positive power truncation: exact bound for every degree cutoff m. -/
theorem power_tail (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Summable a) (t U : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hU : (∑' n, a n) ≤ U) (k m : ℕ) :
    0 ≤ (∑' n, a n*t^n)^k -
          ∑ n ∈ range m, powerCoeff a k n*t^n ∧
    (∑' n, a n*t^n)^k -
          ∑ n ∈ range m, powerCoeff a k n*t^n ≤
      t^m*(U^k-∑ n ∈ range m, powerCoeff a k n) := by
  have h1 := powerCoeff_hasSum a ha h k
  have h2 := powerCoeff_eval a ha h t ht ht1 k
  have hs1 := h1.summable.sum_add_tsum_nat_add m
  have hs2 := h2.summable.sum_add_tsum_nat_add m
  rw [h1.tsum_eq] at hs1
  rw [h2.tsum_eq] at hs2
  have hr1 : (∑' n : ℕ, powerCoeff a k (n+m)) =
      (∑' n, a n)^k - ∑ n ∈ range m, powerCoeff a k n := by linarith
  have hr2 : (∑' n : ℕ, powerCoeff a k (n+m)*t^(n+m)) =
      (∑' n, a n*t^n)^k - ∑ n ∈ range m, powerCoeff a k n*t^n := by linarith
  rw [← hr2]
  constructor
  · exact tsum_nonneg fun n => mul_nonneg (powerCoeff_nonneg a ha k _) (pow_nonneg ht _)
  · have htail1 : Summable (fun n => powerCoeff a k (n+m)) :=
      (summable_nat_add_iff m).2 h1.summable
    have htail2 : Summable (fun n => powerCoeff a k (n+m)*t^(n+m)) :=
      (summable_nat_add_iff m).2 h2.summable
    calc
      (∑' n, powerCoeff a k (n+m)*t^(n+m)) ≤
          ∑' n, t^m*powerCoeff a k (n+m) := by
        apply htail2.tsum_le_tsum _ (htail1.mul_left _)
        intro n
        rw [pow_add]
        have hh := mul_le_of_le_one_right (powerCoeff_nonneg a ha k (n+m))
          (pow_le_one₀ ht ht1 : t^n ≤ 1)
        calc
          powerCoeff a k (n+m)*(t^n*t^m) =
            t^m*(powerCoeff a k (n+m)*t^n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (pow_nonneg ht _)
      _ = t^m*((∑' n, a n)^k-∑ n ∈ range m, powerCoeff a k n) := by
        rw [tsum_mul_left, hr1]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
        apply sub_le_sub_right
        exact pow_le_pow_left₀ (tsum_nonneg ha) hU k

/-- Literal cutoff P+k appearing in the manuscript for P=30. -/
theorem order30_power_tail (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : Summable a) (t U : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hU : (∑' n, a n) ≤ U) (k : ℕ) :
    0 ≤ (∑' n, a n*t^n)^k -
          ∑ n ∈ range (30+k), powerCoeff a k n*t^n ∧
    (∑' n, a n*t^n)^k -
          ∑ n ∈ range (30+k), powerCoeff a k n*t^n ≤
      t^(30+k)*(U^k-∑ n ∈ range (30+k), powerCoeff a k n) :=
  power_tail a ha h t U ht ht1 hU k (30+k)

end Manuscript15.PositivePowerTruncation

#print axioms Manuscript15.PositivePowerTruncation.powerCoeff_nonneg
#print axioms Manuscript15.PositivePowerTruncation.powerCoeff_hasSum
#print axioms Manuscript15.PositivePowerTruncation.weighted_summable
#print axioms Manuscript15.PositivePowerTruncation.powerCoeff_weighted
#print axioms Manuscript15.PositivePowerTruncation.powerCoeff_eval
#print axioms Manuscript15.PositivePowerTruncation.power_tail
#print axioms Manuscript15.PositivePowerTruncation.order30_power_tail
