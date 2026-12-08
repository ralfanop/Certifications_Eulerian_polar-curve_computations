import Mathlib
noncomputable section
open Filter Finset
open scoped Topology
namespace Manuscript15.EWFredholmProduct
theorem log_term_bound (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ Real.log (1+t) ∧ Real.log (1+t) ≤ t := by
  constructor
  · exact Real.log_nonneg (by linarith)
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
theorem log_summable (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    Summable (fun n => Real.log (1+e n)) :=
  Summable.of_nonneg_of_le (fun n => (log_term_bound (e n) (he n)).1)
    (fun n => (log_term_bound (e n) (he n)).2) hs
theorem product_exponential (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    HasProd (fun n => 1+e n) (Real.exp (∑' n, Real.log (1+e n))) := by
  have h := (Real.continuous_exp.tendsto _).comp (log_summable e he hs).hasSum
  change Tendsto (fun s : Finset ℕ => Real.exp (∑ n ∈ s, Real.log (1+e n)))
    atTop (𝓝 (Real.exp (∑' n,Real.log (1+e n)))) at h
  change Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1+e n)) atTop _
  have heq : (fun s : Finset ℕ => Real.exp (∑ n ∈ s, Real.log (1+e n))) =
      (fun s : Finset ℕ => ∏ n ∈ s, (1+e n)) := by
    funext s
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro n hn
    rw [Real.exp_log (by linarith [he n])]
  rw [heq] at h
  exact h
theorem determinant_le_trace (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e) :
    (∏' n, (1+e n)) ≤ Real.exp (∑' n,e n) := by
  rw [(product_exponential e he hs).tprod_eq]
  apply Real.exp_le_exp.mpr
  exact (log_summable e he hs).tsum_le_tsum (fun n => (log_term_bound (e n) (he n)).2) hs
theorem determinant_gt_one (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (k : ℕ) (hk : 0 < e k) : 1 < ∏' n, (1+e n) := by
  rw [(product_exponential e he hs).tprod_eq]
  have hzero : 0 < ∑' n, Real.log (1+e n) := by
    have hlog : 0 < Real.log (1+e k) := Real.log_pos (by linarith)
    have hle := (log_summable e he hs).le_tsum k (fun n hn => (log_term_bound (e n) (he n)).1)
    exact hlog.trans_le hle
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hzero
theorem determinant_bound (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (a eta I : ℝ) (ha : 0 < a) (heta : 0 < eta) (hI : I < 2/a)
    (htrace : ∑' n,e n=I/(2*eta)) :
    (∏' n, (1+e n)) < Real.exp (1/(a*eta)) := by
  apply (determinant_le_trace e he hs).trans_lt
  rw [htrace]
  apply Real.exp_lt_exp.mpr
  have h := div_lt_div_of_pos_right hI (show 0 < 2*eta by positivity)
  convert h using 1 <;> field_simp [ha.ne',heta.ne'] <;> ring
end Manuscript15.EWFredholmProduct
#print axioms Manuscript15.EWFredholmProduct.log_term_bound
#print axioms Manuscript15.EWFredholmProduct.log_summable
#print axioms Manuscript15.EWFredholmProduct.product_exponential
#print axioms Manuscript15.EWFredholmProduct.determinant_le_trace
#print axioms Manuscript15.EWFredholmProduct.determinant_gt_one
#print axioms Manuscript15.EWFredholmProduct.determinant_bound
