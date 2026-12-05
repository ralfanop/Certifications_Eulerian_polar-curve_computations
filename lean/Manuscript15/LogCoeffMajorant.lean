import Mathlib

noncomputable section
open Finset

namespace Manuscript15.LogCoeffMajorant

def zetaEven (l : ℕ) : ℝ := ∑' n : ℕ, 1/(n:ℝ)^(2*l)

def beta (l : ℕ) : ℝ :=
  if 2 ≤ l then zetaEven l/((l:ℝ)*Real.pi^(2*l)) else 0

theorem zetaEven_nonneg (l : ℕ) : 0 ≤ zetaEven l := by
  unfold zetaEven
  exact tsum_nonneg fun n => by positivity

theorem zetaEven_le_two (l : ℕ) (hl : 1 ≤ l) : zetaEven l ≤ 2 := by
  have hsum := (hasSum_zeta_nat (k := l) (by omega)).summable
  have hbase := hasSum_zeta_two
  have h : zetaEven l ≤ Real.pi^2/6 := by
    unfold zetaEven
    rw [← hbase.tsum_eq]
    apply hsum.tsum_le_tsum _ hbase.summable
    intro n
    by_cases hn : n=0
    · subst n
      simp [show 2*l ≠ 0 by omega]
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
      have hn0 : (0:ℝ) < n := by linarith
      have hp : (n:ℝ)^2 ≤ (n:ℝ)^(2*l) :=
        pow_le_pow_right₀ hn1 (by omega)
      exact one_div_le_one_div_of_le (pow_pos hn0 _) hp
  have hpi : Real.pi < 3.15 := Real.pi_lt_d20.trans (by norm_num)
  have hp := Real.pi_pos
  nlinarith

theorem beta_nonneg (l : ℕ) : 0 ≤ beta l := by
  unfold beta
  split
  · exact div_nonneg (zetaEven_nonneg _) (by positivity)
  · norm_num

theorem beta_le_geometric (l : ℕ) :
    beta l ≤ 2/(9:ℝ)^l := by
  unfold beta
  split_ifs with hl
  · have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (show 1≤l by omega)
    have hp : (9:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hpow : (9:ℝ)^l ≤ Real.pi^(2*l) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hp _
    have hden : (9:ℝ)^l ≤ (l:ℝ)*Real.pi^(2*l) := by
      exact hpow.trans (le_mul_of_one_le_left (by positivity) hl1)
    calc
      zetaEven l/((l:ℝ)*Real.pi^(2*l)) ≤ 2/((l:ℝ)*Real.pi^(2*l)) :=
        div_le_div_of_nonneg_right (zetaEven_le_two l (by omega)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  · positivity

theorem geometric_summable : Summable (fun l : ℕ => 2/(9:ℝ)^l) := by
  have h := summable_geometric_of_lt_one (by norm_num : 0≤(1/9:ℝ)) (by norm_num : (1/9:ℝ)<1)
  simpa [div_pow, div_eq_mul_inv] using h.mul_left 2

theorem beta_summable : Summable beta :=
  Summable.of_nonneg_of_le beta_nonneg beta_le_geometric geometric_summable

/-- Exact geometric remainder after l=50. -/
theorem geometric_tail50 :
    (∑' n : ℕ, 2/(9:ℝ)^(n+51)) = 2/(8*(9:ℝ)^50) := by
  have h (n : ℕ) : 2/(9:ℝ)^(n+51) =
      (2/(9:ℝ)^51)*(1/9:ℝ)^n := by
    rw [pow_add, div_pow, one_pow]
    ring
  have he : (fun n : ℕ => 2/(9:ℝ)^(n+51)) = (fun n : ℕ => (2/(9:ℝ)^51)*(1/9:ℝ)^n) := funext h
  rw [he, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0≤(1/9:ℝ))
    (by norm_num : (1/9:ℝ)<1)]
  norm_num

def U : ℝ := (∑ l ∈ range 51, beta l) + 2/(8*(9:ℝ)^50)

/-- The literal U used in the exact rational certificate. -/
theorem beta_sum_bound : (∑' l : ℕ, beta l) ≤ U := by
  have hs := beta_summable.sum_add_tsum_nat_add 51
  rw [← hs]
  unfold U
  apply add_le_add_right
  have h1 := (summable_nat_add_iff 51).2 beta_summable
  have h2 := (summable_nat_add_iff 51).2 geometric_summable
  have hh := h1.tsum_le_tsum (fun n => beta_le_geometric (n+51)) h2
  rwa [geometric_tail50] at hh

/-- The coefficient identity is the specialization of the imported even zeta formula. -/
theorem beta_explicit (l : ℕ) (hl : 2 ≤ l) :
    beta l =
      (-1:ℝ)^(l+1)*2^(2*l-1)*(bernoulli (2*l):ℝ)/
        ((l:ℝ)*((2*l).factorial:ℝ)) := by
  unfold beta zetaEven
  rw [if_pos hl, (hasSum_zeta_nat (k := l) (by omega)).tsum_eq]
  have hpi : Real.pi^(2*l) ≠ 0 := by positivity
  have hf : ((2*l).factorial:ℝ) ≠ 0 := by positivity
  have hl0 : (l:ℝ) ≠ 0 := by positivity
  field_simp [hpi,hf,hl0] <;> ring

end Manuscript15.LogCoeffMajorant

#print axioms Manuscript15.LogCoeffMajorant.zetaEven_nonneg
#print axioms Manuscript15.LogCoeffMajorant.zetaEven_le_two
#print axioms Manuscript15.LogCoeffMajorant.beta_nonneg
#print axioms Manuscript15.LogCoeffMajorant.beta_le_geometric
#print axioms Manuscript15.LogCoeffMajorant.geometric_summable
#print axioms Manuscript15.LogCoeffMajorant.beta_summable
#print axioms Manuscript15.LogCoeffMajorant.geometric_tail50
#print axioms Manuscript15.LogCoeffMajorant.beta_sum_bound
#print axioms Manuscript15.LogCoeffMajorant.beta_explicit
