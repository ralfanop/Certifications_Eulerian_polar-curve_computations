import Mathlib

noncomputable section
open Set

namespace Manuscript15.OptimalRemainder30

/-- Taylor polynomial of exp(-w) in the actual sinc expansion. -/
def negExpPolynomial (n : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * w^k / (k.factorial:ℝ)

theorem negExp_taylor (n : ℕ) (w : ℝ) (hw : 0 < w) :
    |Real.exp (-w) - negExpPolynomial n w| ≤
      w^(n+1)/(Nat.factorial (n+1):ℝ) := by
  let f : ℝ → ℝ := fun t => Real.exp ((-1:ℝ)*t)
  have hc (k : ℕ) : ContDiff ℝ k f := by
    dsimp [f]
    fun_prop
  have hn : (0:ℝ) ≠ w := ne_of_lt hw
  have hu : UniqueDiffOn ℝ (uIcc 0 w) := uniqueDiffOn_uIcc hn
  have hz : (0:ℝ) ∈ uIcc 0 w := by
    rw [uIcc_of_le hw.le]
    exact ⟨le_rfl, hw.le⟩
  have ht : taylorWithinEval f n (uIcc 0 w) 0 w = negExpPolynomial n w := by
    rw [taylor_within_apply, negExpPolynomial]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hc k).contDiffAt hz]
    change ((k.factorial:ℝ)⁻¹ * (w-0)^k) •
      iteratedDeriv k (fun t : ℝ => Real.exp ((-1:ℝ)*t)) 0 = _
    rw [Real.iteratedDeriv_exp_const_mul]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := n) hn (hc (n+1)).contDiffOn
  rw [ht] at he
  change f w - negExpPolynomial n w =
    iteratedDeriv (n+1) (fun t : ℝ => Real.exp ((-1:ℝ)*t)) y *
      (w-0)^(n+1)/(Nat.factorial (n+1):ℝ) at he
  rw [Real.iteratedDeriv_exp_const_mul] at he
  simp only [f, neg_one_mul, sub_zero] at he
  rw [he]
  have hy0 : 0 ≤ y := by
    rw [uIoo_of_le hw.le] at hy
    exact hy.1.le
  have hey : Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hw.le, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg hw.le _) hey) (by positivity)

theorem negExp_taylor30 (w : ℝ) (hw : 0 ≤ w) :
    |Real.exp (-w) - negExpPolynomial 29 w| ≤
      w^30/(Nat.factorial 30:ℝ) := by
  rcases eq_or_lt_of_le hw with h | h
  · subst w
    simp [negExpPolynomial, Finset.sum_range_succ]
  · exact negExp_taylor 29 w h

/-- The Gaussian split used on the exterior part of the polynomial integral. -/
theorem gaussian_tail_split (M u : ℝ) (hM : 0 ≤ M) (hu : 1 ≤ u) :
    Real.exp (-M*u^2/6) ≤
      Real.exp (-M/12) * Real.exp (-M*u^2/12) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 1 ≤ u^2 := by nlinarith
  have hm := mul_nonneg hM (sub_nonneg.mpr hsq)
  nlinarith

/-- Exponential tail conversion, using the existing Mathlib power bound. -/
theorem exp_neg_le_factorial_div (x : ℝ) (hx : 0 < x) (m : ℕ) :
    Real.exp (-x) ≤ (m.factorial:ℝ)/x^m := by
  have h := Real.pow_div_factorial_le_exp hx.le m
  have hf : 0 < (m.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hp : 0 < x^m := pow_pos hx _
  have h' := (div_le_iff₀ hf).mp h
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) hp).2
  simpa [mul_comm] using h'

/-- Explicit exponent 170 and constants of the order-20 certificate. -/
theorem exp_tail170 (N : ℝ) (hN : 0 < N) :
    10 * Real.exp (-N/12) ≤
      (10 * (Nat.factorial 170:ℝ) * 12^170)/N^170 := by
  have h := exp_neg_le_factorial_div (N/12) (by positivity) 170
  calc
    10 * Real.exp (-N/12) =
        10 * Real.exp (-(N/12)) := by ring
    _ ≤ 10 * ((Nat.factorial 170:ℝ)/(N/12)^170) := by
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [div_pow]; ring

/-- Concrete pure-power upper bound for the scaled residual used by all 42 tail comparisons.
The analytic order-30 remainder estimate itself is not assumed to be kernel-certified here. -/
theorem scaled_tail (N r : ℝ) (j : ℕ) (hN : 2048 ≤ N) (hj : j ≤ 21)
    (hr : |r| ≤ 5*10^37/N^30 + 10*Real.exp (-N/12)) :
    N^j * |r| ≤ 5*10^37/N^(30-j) +
      (10*(Nat.factorial 170:ℝ)*12^170)/N^(170-j) := by
  have hp : 0 < N := by linarith
  have h30 : j ≤ 30 := by omega
  have h170 : j ≤ 170 := by omega
  have hs (k : ℕ) (hk : j ≤ k) (c : ℝ) :
      N^j * (c/N^k) = c/N^(k-j) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
    field_simp [ne_of_gt hp] <;> ring
  calc
    N^j * |r| ≤ N^j * (5*10^37/N^30 + 10*Real.exp (-N/12)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ N^j * (5*10^37/N^30 +
          (10*(Nat.factorial 170:ℝ)*12^170)/N^170) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (exp_tail170 N hp) _) (by positivity)
    _ = _ := by rw [mul_add, hs 30 h30, hs 170 h170]

end Manuscript15.OptimalRemainder30

#print axioms Manuscript15.OptimalRemainder30.negExp_taylor
#print axioms Manuscript15.OptimalRemainder30.negExp_taylor30
#print axioms Manuscript15.OptimalRemainder30.gaussian_tail_split
#print axioms Manuscript15.OptimalRemainder30.exp_neg_le_factorial_div
#print axioms Manuscript15.OptimalRemainder30.exp_tail170
#print axioms Manuscript15.OptimalRemainder30.scaled_tail
