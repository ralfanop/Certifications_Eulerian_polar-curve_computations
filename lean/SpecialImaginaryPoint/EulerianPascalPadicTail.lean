import SpecialImaginaryPoint.EulerianPascalPadicValuation

open scoped BigOperators
open Filter Topology

namespace Manuscript14PascalPadic

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000

theorem natural_norm_le_one (a : ℕ) : ‖(a : ℚ_[p])‖ ≤ 1 := by
  simpa only [Int.cast_natCast] using
    (Padic.norm_int_le_one (p := p) (a : ℤ))

/-- Every actual central-binomial coefficient of the lattice series is integral. -/
theorem greenCoeff_norm_le_one (k : ℕ) : ‖greenCoeff (p := p) k‖ ≤ 1 := by
  rw [greenCoeff, norm_pow]
  have h := natural_norm_le_one (p := p) (Nat.choose (2*k) k)
  nlinarith [norm_nonneg ((Nat.choose (2*k) k : ℕ) : ℚ_[p])]

theorem green_term_norm_le (q : ℚ_[p]) (k : ℕ) :
    ‖greenCoeff k * q^(2*k)‖ ≤ ‖q‖^(2*k) := by
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right
    (greenCoeff_norm_le_one (p := p) k) (pow_nonneg (norm_nonneg q) (2*k))

/-- Actual convergence of the infinite Green series, not a limit hypothesis. -/
theorem greenR_summable (q : ℚ_[p]) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => greenCoeff k * q^(2*k)) := by
  have h0 : 0 ≤ ‖q‖^2 := by positivity
  have h1 : ‖q‖^2 < 1 := by nlinarith [norm_nonneg q]
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1)
  intro k
  simpa only [pow_mul] using green_term_norm_le q k

theorem green_tail_summable (q : ℚ_[p]) (hq : ‖q‖ < 1) (M : ℕ) :
    Summable (fun k : ℕ => greenCoeff (k+M) * q^(2*(k+M))) := by
  have hs := greenR_summable q hq
  exact (summable_nat_add_iff M).2 hs

/-- Uniform ultrametric estimate on the actual infinite tail. -/
theorem green_tail_norm_le (q : ℚ_[p]) (hq : ‖q‖ < 1) (M : ℕ) :
    ‖∑' k : ℕ, greenCoeff (k+M) * q^(2*(k+M))‖ ≤ ‖q‖^(2*M) := by
  let f : ℕ → ℚ_[p] := fun k => greenCoeff (k+M) * q^(2*(k+M))
  have hs : Summable f := green_tail_summable q hq M
  have hf : ∀ k, ‖f k‖ ≤ ‖q‖^(2*M) := by
    intro k
    refine (green_term_norm_le q (k+M)).trans ?_
    rw [Nat.mul_add, pow_add]
    have hpow : ‖q‖^(2*k) ≤ 1 := pow_le_one₀ (norm_nonneg q) (le_of_lt hq)
    simpa using mul_le_mul_of_nonneg_right hpow (pow_nonneg (norm_nonneg q) (2*M))
  exact tail_limit_norm_le f _ (by positivity) hf hs.hasSum.tendsto_sum_nat

/-- Bound on the difference between the actual Green series and its first M terms. -/
theorem greenR_remainder_norm_le (q : ℚ_[p]) (hq : ‖q‖ < 1) (M : ℕ) :
    ‖greenR q - ∑ k ∈ Finset.range M, greenCoeff k * q^(2*k)‖ ≤ ‖q‖^(2*M) := by
  have h := (greenR_summable q hq).sum_add_tsum_nat_add M
  change (∑ k ∈ Finset.range M, greenCoeff k * q^(2*k)) +
      (∑' k : ℕ, greenCoeff (k+M) * q^(2*(k+M))) = greenR q at h
  rw [← h, add_sub_cancel_left]
  exact green_tail_norm_le q hq M

/-- Uniform elementary index bound needed for every hypergeometric denominator. -/
theorem odd_index_le_prime_pow (hpodd : 2 < p) (j : ℕ) : 2*j+1 ≤ p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    calc
      2*(j+1)+1 ≤ (2*j+1)*p := by nlinarith
      _ ≤ p^j*p := Nat.mul_le_mul_right p ih

/-- A positive natural bounded by a p-power has valuation bounded by that exponent. -/
theorem nat_valuation_le_of_le_pow {a e : ℕ} (ha : a ≠ 0) (h : a ≤ p^e) :
    padicValNat p a ≤ e := by
  have hp : p.Prime := Fact.out
  have hd : p^(padicValNat p a) ∣ a := (padicValNat_dvd_iff_le ha).2 le_rfl
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd).trans h
  by_contra! hn
  exact (not_lt_of_ge hle) (Nat.pow_lt_pow_right hp.one_lt hn)

theorem nat_valuation_lt_of_lt_pow {a n : ℕ} (ha : a ≠ 0) (h : a < p^n) :
    padicValNat p a < n := by
  have hp : p.Prime := Fact.out
  have hd : p^(padicValNat p a) ∣ a := (padicValNat_dvd_iff_le ha).2 le_rfl
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd
  by_contra! hn
  have hpow : p^n ≤ p^(padicValNat p a) := Nat.pow_le_pow_right hp.pos hn
  exact (not_le_of_gt h) (hpow.trans hle)

/-- Actual odd denominator in both hypergeometric coefficient products. -/
theorem odd_denominator_valuation (hpodd : 2 < p) (j : ℕ) :
    padicValNat p (2*j+1) ≤ j :=
  nat_valuation_le_of_le_pow (by omega) (odd_index_le_prime_pow hpodd j)

/-- Actual consecutive denominator in both hypergeometric coefficient products. -/
theorem consecutive_denominator_valuation (hpodd : 2 < p) (j : ℕ) :
    padicValNat p (j+1) ≤ j :=
  nat_valuation_le_of_le_pow (by omega)
    ((show j+1 ≤ 2*j+1 by omega).trans (odd_index_le_prime_pow hpodd j))

theorem one_sub_norm_eq_one {u : ℚ_[p]} (hu : ‖u‖ < 1) : ‖1-u‖ = 1 := by
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, norm_one,
    max_eq_left (le_of_lt hu)]
  simpa only [norm_one, norm_neg] using (ne_of_gt hu).symm.symm

/-- Multiplication preserves a closed ball around the multiplicative identity. -/
theorem product_error_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : ℕ → ℚ_[p]) (N : ℕ) (hf : ∀ j < N, ‖f j-1‖ ≤ δ) :
    ‖(∏ j ∈ Finset.range N, f j)-1‖ ≤ δ := by
  induction N with
  | zero => simpa using hδ
  | succ N ih =>
    have hN : ‖f N-1‖ ≤ δ := hf N (Nat.lt_succ_self N)
    have hnorm : ‖f N‖ ≤ 1 := by
      have h := Padic.nonarchimedean (f N-1) (1 : ℚ_[p])
      rw [sub_add_cancel, norm_one] at h
      exact h.trans (max_le (hN.trans hδ1) le_rfl)
    have hprev := ih (fun j hj => hf j (Nat.lt.step hj))
    rw [Finset.prod_range_succ]
    have heq : (∏ j ∈ Finset.range N, f j)*f N-1 =
        ((∏ j ∈ Finset.range N, f j)-1)*f N+(f N-1) := by ring
    rw [heq]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hN)
    rw [norm_mul]
    calc
      _ ≤ δ * ‖f N‖ := mul_le_mul_of_nonneg_right hprev (norm_nonneg _)
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hnorm hδ
      _ = δ := mul_one _

/-- The first Pfaff ratio factor is controlled by the actual denominator errors. -/
theorem pfaff_ratio_a_bound (u v : ℚ_[p]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hu : ‖u‖ ≤ δ) (hv : ‖v‖ ≤ δ) :
    ‖(1-u^2)/(1-v)-1‖ ≤ δ := by
  have hden := one_sub_norm_eq_one (hv.trans_lt hδ1)
  have hne : 1-v ≠ 0 := by intro h; rw [h,norm_zero] at hden; norm_num at hden
  have he : (1-u^2)/(1-v)-1 = (v-u^2)/(1-v) := by field_simp [hne] <;> ring
  rw [he,norm_div,hden,div_one,sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le hv ?_)
  rw [norm_neg,norm_pow]
  nlinarith [norm_nonneg u]

/-- The second Pfaff ratio factor is controlled by the same denominator errors. -/
theorem pfaff_ratio_b_bound (u v : ℚ_[p]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hu : ‖u‖ ≤ δ) (hv : ‖v‖ ≤ δ) :
    ‖(1-u)*(1-3*u)/(1-v)-1‖ ≤ δ := by
  have hden := one_sub_norm_eq_one (hv.trans_lt hδ1)
  have hne : 1-v ≠ 0 := by intro h; rw [h,norm_zero] at hden; norm_num at hden
  have he : (1-u)*(1-3*u)/(1-v)-1 = (v+(-4*u+3*u^2))/(1-v) := by
    field_simp [hne] <;> ring
  rw [he,norm_div,hden,div_one]
  refine (Padic.nonarchimedean _ _).trans (max_le hv ?_)
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul,norm_neg]
    have h4 : ‖(4 : ℚ_[p])‖ ≤ 1 := by simpa using natural_norm_le_one (p := p) 4
    exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg u)).trans (by simpa using hu)
  · rw [norm_mul,norm_pow]
    have h3 : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using natural_norm_le_one (p := p) 3
    refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u‖)).trans ?_
    simp only [one_mul]
    nlinarith [norm_nonneg u]

end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.natural_norm_le_one
#print axioms Manuscript14PascalPadic.greenCoeff_norm_le_one
#print axioms Manuscript14PascalPadic.green_term_norm_le
#print axioms Manuscript14PascalPadic.greenR_summable
#print axioms Manuscript14PascalPadic.green_tail_summable
#print axioms Manuscript14PascalPadic.green_tail_norm_le
#print axioms Manuscript14PascalPadic.greenR_remainder_norm_le
#print axioms Manuscript14PascalPadic.odd_index_le_prime_pow
#print axioms Manuscript14PascalPadic.nat_valuation_le_of_le_pow
#print axioms Manuscript14PascalPadic.nat_valuation_lt_of_lt_pow
#print axioms Manuscript14PascalPadic.odd_denominator_valuation
#print axioms Manuscript14PascalPadic.consecutive_denominator_valuation
#print axioms Manuscript14PascalPadic.one_sub_norm_eq_one
#print axioms Manuscript14PascalPadic.product_error_norm_le
#print axioms Manuscript14PascalPadic.pfaff_ratio_a_bound
#print axioms Manuscript14PascalPadic.pfaff_ratio_b_bound
