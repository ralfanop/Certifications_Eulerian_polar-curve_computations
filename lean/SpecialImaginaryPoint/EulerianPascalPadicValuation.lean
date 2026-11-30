import Mathlib

open scoped BigOperators
open Filter Topology

namespace Manuscript14PascalPadic

variable {p : ℕ} [Fact p.Prime]

/-- Exact equality of ordinary p-adic valuations from equal nonzero norms. -/
theorem valuation_eq_of_norm_eq {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ = ‖b‖) : a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  have hp : p.Prime := Fact.out
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hone : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have he := (zpow_right_injective₀ hpos hone) h
  omega

/-- A strictly smaller p-adic error cannot cancel the leading term. -/
theorem valuation_add_small {a e : ℚ_[p]} (ha : a ≠ 0) (he : ‖e‖ < ‖a‖) :
    (a + e).valuation = a.valuation := by
  have hn : ‖a + e‖ = ‖a‖ := by
    rw [Padic.add_eq_max_of_ne (ne_of_gt he), max_eq_left (le_of_lt he)]
  have hne : a + e ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact ha (norm_eq_zero.mp hn.symm)
  exact valuation_eq_of_norm_eq hne ha hn

/-- The coefficient -8 is a unit for any odd prime. -/
theorem odd_prime_coprime_eight (hpodd : 2 < p) : p.Coprime 8 := by
  have hp : p.Prime := Fact.out
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hle : p ≤ 8 := Nat.le_of_dvd (by decide) hd
  interval_cases p <;> norm_num at *

theorem valuation_neg_eight (hpodd : 2 < p) :
    (-8 : ℚ_[p]).valuation = 0 := by
  have h8 : ‖(8 : ℚ_[p])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 8)).2
      (odd_prime_coprime_eight (p := p) hpodd)
  have hneg : ‖(-8 : ℚ_[p])‖ = ‖(1 : ℚ_[p])‖ := by
    rw [norm_neg, h8, norm_one]
  have hne : (-8 : ℚ_[p]) ≠ 0 := by norm_num
  rw [valuation_eq_of_norm_eq hne one_ne_zero hneg, Padic.valuation_one]

/-- Exact valuation of the actual leading term -8 p^n q^2. -/
theorem leading_valuation (hpodd : 2 < p) (n : ℕ) (q : ℚ_[p]) (hq : q ≠ 0) :
    ((-8 : ℚ_[p]) * (p : ℚ_[p]) ^ n * q ^ 2).valuation =
      (n : ℤ) + 2 * q.valuation := by
  have hp : p.Prime := Fact.out
  have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h8 : (-8 : ℚ_[p]) ≠ 0 := by norm_num
  rw [Padic.valuation_mul (mul_ne_zero h8 (pow_ne_zero _ hpne)) (pow_ne_zero _ hq),
    Padic.valuation_mul h8 (pow_ne_zero _ hpne), valuation_neg_eight hpodd,
    Padic.valuation_pow, Padic.valuation_p, Padic.valuation_pow]
  ring

/-- All finite partial sums inherit a uniform ultrametric norm bound. -/
theorem partial_sum_norm_le (f : ℕ → ℚ_[p]) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ k, ‖f k‖ ≤ b) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, f k‖ ≤ b := by
  induction N with
  | zero => simpa using hb
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (Padic.nonarchimedean _ _) (max_le ih (hf N))

/-- The uniform bound passes to an actual limit of finite partial sums. -/
theorem tail_limit_norm_le (f : ℕ → ℚ_[p]) (e : ℚ_[p]) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ k, ‖f k‖ ≤ b)
    (hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k) atTop (𝓝 e)) :
    ‖e‖ ≤ b := by
  have ht : Tendsto (fun N : ℕ => ‖∑ k ∈ Finset.range N, f k‖) atTop (𝓝 ‖e‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim
  exact le_of_tendsto ht (Filter.Eventually.of_forall (partial_sum_norm_le f hb hf))

/-- Actual hypergeometric factors, after the Pfaff transformation. -/
noncomputable def aCoeff (P : ℚ_[p]) (k : ℕ) : ℚ_[p] :=
  ∏ j ∈ Finset.range k,
    (((2 * (j : ℚ_[p]) + 1)^2 - P^2) /
      (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - P)))

noncomputable def bCoeff (P : ℚ_[p]) (k : ℕ) : ℚ_[p] :=
  ∏ j ∈ Finset.range k,
    (((2 * (j : ℚ_[p]) + 1 - P) * (2 * (j : ℚ_[p]) + 1 - 3 * P)) /
      (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - P)))

noncomputable def casperU (n : ℕ) (z : ℚ_[p]) : ℚ_[p] :=
  (∑ k ∈ Finset.range ((p^n - 1)/2 + 1), aCoeff ((p : ℚ_[p])^n) k * z^k) *
  (∑ k ∈ Finset.range ((p^n - 1)/2 + 1), bCoeff ((p : ℚ_[p])^n) k * z^k)

noncomputable def greenCoeff (k : ℕ) : ℚ_[p] := (Nat.choose (2*k) k : ℚ_[p])^2

noncomputable def greenR (q : ℚ_[p]) : ℚ_[p] :=
  ∑' k : ℕ, greenCoeff k * q^(2*k)

theorem aCoeff_one (P : ℚ_[p]) (hP : P ≠ 1) :
    aCoeff P 1 = (1 + P)/4 := by
  simp [aCoeff]
  have h : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
  field_simp [h] <;> ring

theorem bCoeff_one (P : ℚ_[p]) (hP : P ≠ 1) :
    bCoeff P 1 = (1 - 3*P)/4 := by
  simp [bCoeff]
  have h : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
  field_simp [h] <;> ring

theorem linear_error (P : ℚ_[p]) (hP : P ≠ 1) (q : ℚ_[p]) :
    (aCoeff P 1 + bCoeff P 1 - 1/2) * (16*q^2) = -8*P*q^2 := by
  rw [aCoeff_one P hP, bCoeff_one P hP]
  ring

/-- Exact terminal step for the actual U and R, conditional on the strict
higher-coefficient tail estimate. This is NOT the unconditional manuscript theorem. -/
theorem exact_valuation_of_tail_bound (hpodd : 2 < p) (n : ℕ) (q : ℚ_[p])
    (hq : q ≠ 0)
    (htail : ‖casperU n (16*q^2) - greenR q ^ 2 -
      ((-8 : ℚ_[p]) * (p : ℚ_[p]) ^ n * q ^ 2)‖ <
      ‖(-8 : ℚ_[p]) * (p : ℚ_[p]) ^ n * q ^ 2‖) :
    (casperU n (16*q^2) - greenR q ^ 2).valuation =
      (n : ℤ) + 2 * q.valuation := by
  let a : ℚ_[p] := -8 * (p : ℚ_[p])^n * q^2
  let e : ℚ_[p] := casperU n (16*q^2) - greenR q^2 - a
  have hp : p.Prime := Fact.out
  have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hpne))
    (pow_ne_zero _ hq)
  have hh : ‖e‖ < ‖a‖ := htail
  have h := valuation_add_small ha hh
  have heq : a + e = casperU n (16*q^2) - greenR q^2 := by dsimp [a,e]; ring
  rw [heq] at h
  exact h.trans (leading_valuation hpodd n q hq)

end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.valuation_eq_of_norm_eq
#print axioms Manuscript14PascalPadic.valuation_add_small
#print axioms Manuscript14PascalPadic.odd_prime_coprime_eight
#print axioms Manuscript14PascalPadic.valuation_neg_eight
#print axioms Manuscript14PascalPadic.leading_valuation
#print axioms Manuscript14PascalPadic.partial_sum_norm_le
#print axioms Manuscript14PascalPadic.tail_limit_norm_le
#print axioms Manuscript14PascalPadic.aCoeff_one
#print axioms Manuscript14PascalPadic.bCoeff_one
#print axioms Manuscript14PascalPadic.linear_error
#print axioms Manuscript14PascalPadic.exact_valuation_of_tail_bound
