import Manuscript16.MaxwellGibbsW1OptimalCoupling20261125
import Manuscript16.V166HolonomyPair

/-! M16 §§14.3–14.5: quantitative consequences of the certified Gibbs and holonomy formulas. -/
noncomputable section
open Manuscript16.V165 Manuscript16.MaxwellGibbsTail20261125 Manuscript16.MaxwellGibbsW1_20261125 Manuscript16.V166HolonomyPair
namespace M16GibbsHolonomyRefinements

theorem tail_ratio_formula (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) :
    maxwellTailClosed q N / q^N = 1 + (N:ℝ)*(1-q)*(((N:ℝ)+4)*(1-q)+2*q)/(3-q) := by
  have h1 : 1-q ≠ 0 := by linarith
  have h3 : 3-q ≠ 0 := by linarith
  have hp : q^N ≠ 0 := (pow_pos hq N).ne'
  unfold maxwellTailClosed maxwellNorm
  field_simp [h1,h3,hp] <;> ring

theorem tail_ratio_increment (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) :
    maxwellTailClosed q (N+1) / q^(N+1) - maxwellTailClosed q N / q^N =
      (1-q)*((2*(N:ℝ)+5)*(1-q)+2*q)/(3-q) := by
  rw [tail_ratio_formula q (N+1) hq hq1,tail_ratio_formula q N hq hq1]
  push_cast
  ring

theorem tail_ratio_strict_increase (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) :
    maxwellTailClosed q N / q^N < maxwellTailClosed q (N+1) / q^(N+1) := by
  have h1 : 0 < 1-q := by linarith
  have h3 : 0 < 3-q := by linarith
  have hp : 0 < (1-q)*((2*(N:ℝ)+5)*(1-q)+2*q)/(3-q) := by positivity
  have h := tail_ratio_increment q N hq hq1
  linarith

theorem tail_ratio_second_difference (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) :
    maxwellTailClosed q (N+2)/q^(N+2) - 2*(maxwellTailClosed q (N+1)/q^(N+1)) + maxwellTailClosed q N/q^N = 2*(1-q)^2/(3-q) := by
  rw [tail_ratio_formula q (N+2) hq hq1,tail_ratio_formula q (N+1) hq hq1,tail_ratio_formula q N hq hq1]
  push_cast
  ring

theorem tail_dominance_strict (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) (hN : 0<N) : q^N < maxwellTailClosed q N := by
  have h1 : 0 < 1-q := by linarith
  have h3 : 0 < 3-q := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ)*(1-q)*(((N:ℝ)+4)*(1-q)+2*q)/(3-q) := by positivity
  have h : 1 < maxwellTailClosed q N / q^N := by rw [tail_ratio_formula q N hq hq1]; linarith
  have hh := (lt_div_iff₀ (pow_pos hq N)).mp h
  simpa only [one_mul] using hh

theorem tail_ratio_quadratic_lower (q : ℝ) (N : ℕ) (hq : 0 < q) (hq1 : q < 1) :
    (N:ℝ)^2*(1-q)^2/(3-q) ≤ maxwellTailClosed q N/q^N := by
  rw [tail_ratio_formula q N hq hq1]
  have h1 : 0 ≤ 1-q := by linarith
  have h3 : 0 < 3-q := by linarith
  have he : (N:ℝ)*(1-q)*(((N:ℝ)+4)*(1-q)+2*q)/(3-q) =
      (N:ℝ)^2*(1-q)^2/(3-q) + (N:ℝ)*(1-q)*(4*(1-q)+2*q)/(3-q) := by ring
  rw [he]
  have hp : 0 ≤ (N:ℝ)*(1-q)*(4*(1-q)+2*q)/(3-q) := by positivity
  linarith

theorem maxwell_ground_mass (q : ℝ) (hq : 0<q) (hq1 : q<1) : maxwellLaw q 0 = 3*(1-q)^3/(3-q) := by
  have h1 : 1-q ≠ 0 := by linarith
  have h3 : 3-q ≠ 0 := by linarith
  unfold maxwellLaw maxwellNorm resonanceWeight
  norm_num
  field_simp [h1,h3] <;> ring

theorem maxwell_ground_ratio (q : ℝ) (hq : 0<q) (hq1 : q<1) : maxwellLaw q 0/magneticLaw q 0 = 3*(1-q)^2/(3-q) := by
  rw [maxwell_ground_mass q hq hq1]
  have h1 : 1-q ≠ 0 := by linarith
  have h3 : 3-q ≠ 0 := by linarith
  unfold magneticLaw
  norm_num
  field_simp [h1,h3] <;> ring

theorem maxwell_ground_suppression (q : ℝ) (hq : 0<q) (hq1 : q<1) : maxwellLaw q 0 < magneticLaw q 0 := by
  have h1 : 0 < 1-q := by linarith
  have h3 : 0 < 3-q := by linarith
  have hp : 0 < q*(5-3*q) := mul_pos hq (by linarith)
  have h : 3*(1-q)^2/(3-q) < 1 := by
    apply (div_lt_iff₀ h3).2
    nlinarith only [hp]
  rw [← maxwell_ground_ratio q hq hq1] at h
  have hm : 0 < magneticLaw q 0 := by simp [magneticLaw]; linarith
  simpa using (div_lt_iff₀ hm).mp h

theorem mean_gap_scaled (q : ℝ) (hq : 0<q) (hq1 : q<1) : (1-q)*meanGap q = q*(5-q)/(3-q) := by
  have h1 : 1-q ≠ 0 := by linarith
  have h3 : 3-q ≠ 0 := by linarith
  unfold meanGap
  field_simp [h1,h3] <;> ring

theorem mean_gap_lower_strict (q : ℝ) (hq : 0<q) (hq1 : q<1) : q/(1-q) < meanGap q := by
  have h1 : 0<1-q := by linarith
  have h3 : 0<3-q := by linarith
  unfold meanGap
  apply (div_lt_div_iff₀ h1 (mul_pos h1 h3)).2
  nlinarith only [mul_pos hq h1]

theorem mean_gap_upper_strict (q : ℝ) (hq : 0<q) (hq1 : q<1) : meanGap q < 2*q/(1-q) := by
  have h1 : 0<1-q := by linarith
  have h3 : 0<3-q := by linarith
  unfold meanGap
  apply (div_lt_div_iff₀ (mul_pos h1 h3) h1).2
  have hp := mul_pos hq (pow_pos h1 2)
  nlinarith only [hp]

theorem mean_gap_ratio_formula (q : ℝ) (hq : 0<q) (hq1 : q<1) : meanGap q / (q/(1-q)) = (5-q)/(3-q) := by
  have h1 : 1-q ≠ 0 := by linarith
  have h3 : 3-q ≠ 0 := by linarith
  unfold meanGap
  field_simp [hq.ne',h1,h3] <;> ring

theorem mean_gap_ratio_increase (q u : ℝ) (hq : 0<q) (hu : q<u) (hu1 : u<1) : meanGap q/(q/(1-q)) < meanGap u/(u/(1-u)) := by
  have hq1 : q<1 := lt_trans hu hu1
  have hu0 : 0<u := lt_trans hq hu
  rw [mean_gap_ratio_formula q hq hq1,mean_gap_ratio_formula u hu0 hu1]
  apply (div_lt_div_iff₀ (by linarith : 0<3-q) (by linarith : 0<3-u)).2
  nlinarith only [hu]

theorem opt_mass_translation (q : ℝ) (m n k : ℕ) (h : m≤n) : optMass q (m+k) (n+k) = q^k*optMass q m n := by
  simp only [optMass,if_pos h,if_pos (Nat.add_le_add_right h k),Nat.cast_add,pow_add]
  ring

theorem opt_mass_conditional_factor (q : ℝ) (m k : ℕ) : optMass q m (m+k) = magneticLaw q m*((1-q)^2*q^k*(2*(k:ℝ)+3)/(3-q)) := by
  have h : m ≤ m + k := by omega
  simp only [optMass,if_pos h,magneticLaw,Nat.cast_add,pow_add]
  ring

theorem opt_mass_diagonal_formula (q : ℝ) (m : ℕ) : optMass q m m = 3*(1-q)^3*q^m/(3-q) := by
  simp only [optMass,if_pos (le_refl m),sub_self,mul_zero,zero_add]
  ring

theorem opt_mass_conditional_zero_gap (q : ℝ) (m : ℕ) (hq : 0<q) (hq1 : q<1) : optMass q m m / magneticLaw q m = 3*(1-q)^2/(3-q) := by
  rw [opt_mass_diagonal_formula]
  have h1 : 1-q ≠ 0 := by linarith
  have hp : q^m ≠ 0 := (pow_pos hq m).ne'
  have h3 : 3-q ≠ 0 := by linarith
  unfold magneticLaw
  field_simp [h1,hp,h3] <;> ring

theorem opt_mass_column_difference (q : ℝ) (m n : ℕ) (h : m+1≤n) : optMass q m n - optMass q (m+1) n = 2*(1-q)^3*q^n/(3-q) := by
  have h' : m≤n := by omega
  simp only [optMass,if_pos h,if_pos h',Nat.cast_add,Nat.cast_one]
  ring

theorem opt_mass_column_strict (q : ℝ) (m n : ℕ) (h : m+1≤n) (hq : 0<q) (hq1 : q<1) : optMass q (m+1) n < optMass q m n := by
  have h1 : 0<1-q := by linarith
  have h3 : 0<3-q := by linarith
  have hp : 0 < 2*(1-q)^3*q^n/(3-q) := by positivity
  linarith [opt_mass_column_difference q m n h]

theorem pair_even_phase (a φ n : ℝ) : pairRatio a (-φ) n = pairRatio a φ n := by
  unfold pairRatio
  rw [show (n-(-φ))^2=(-n-φ)^2 by ring,show (-n-(-φ))^2=(n-φ)^2 by ring,mul_comm ((-n-φ)^2+a^2) ((n-φ)^2+a^2)]

theorem pair_even_mode (a φ n : ℝ) : pairRatio a φ (-n) = pairRatio a φ n := by
  unfold pairRatio
  rw [neg_neg,show (-n)^2=n^2 by ring,mul_comm ((-n-φ)^2+a^2) ((n-φ)^2+a^2)]

theorem pair_even_shift (a φ n : ℝ) : pairRatio (-a) φ n = pairRatio a φ n := by
  unfold pairRatio
  rw [show (-a)^2=a^2 by ring]

theorem pair_zero_phase (a n : ℝ) (ha : 0<a) : pairRatio a 0 n = 1 := by
  have hd : n^2+a^2 ≠ 0 := by positivity
  unfold pairRatio
  simp only [sub_zero,neg_sq]
  field_simp [hd] <;> ring

theorem pair_factor_deviation (a φ n : ℝ) (hn : 1≤n) : pairRatio a φ n-1 = φ^2*(2*(a^2-n^2)+φ^2)/(n^2+a^2)^2 := by
  rw [pair_sub_one a φ n hn]
  ring

theorem pair_below_one_iff (a φ n : ℝ) (hn : 1≤n) (hφ : φ≠0) : pairRatio a φ n < 1 ↔ 2*a^2+φ^2<2*n^2 := by
  have hd : 0 < (n^2+a^2)^2 := by positivity
  have hp : 0 < φ^2 := sq_pos_of_ne_zero hφ
  have he := pair_factor_deviation a φ n hn
  constructor
  · intro h
    have h' : φ^2*(2*(a^2-n^2)+φ^2)/(n^2+a^2)^2 < 0 := by rw [← he]; linarith
    have hm : φ^2*(2*(a^2-n^2)+φ^2) < 0 := by simpa only [zero_mul] using (div_lt_iff₀ hd).1 h'
    have hl : 2*(a^2-n^2)+φ^2 < 0 := by
      by_contra! hbad
      exact (not_lt_of_ge (mul_nonneg hp.le hbad)) hm
    linarith
  · intro h
    have h' : 2*(a^2-n^2)+φ^2 < 0 := by linarith
    have hm := mul_neg_of_pos_of_neg hp h'
    have hdiv := div_neg_of_neg_of_pos hm hd
    rw [← he] at hdiv
    linarith

theorem pair_at_transition (a φ n : ℝ) (hn : 1≤n) (h : 2*a^2+φ^2=2*n^2) : pairRatio a φ n = 1 := by
  have he := pair_factor_deviation a φ n hn
  rw [show 2*(a^2-n^2)+φ^2=0 by linarith,mul_zero,zero_div] at he
  linarith

theorem pair_above_transition (a φ n : ℝ) (hn : 1≤n) (hφ : φ≠0) (h : 2*n^2<2*a^2+φ^2) : 1 < pairRatio a φ n := by
  have hp : 0 < φ^2 := sq_pos_of_ne_zero hφ
  have h' : 0 < 2*(a^2-n^2)+φ^2 := by linarith
  have hd : 0 < (n^2+a^2)^2 := by positivity
  have hh := div_pos (mul_pos hp h') hd
  rw [← pair_factor_deviation a φ n hn] at hh
  linarith

theorem pair_half_phase_transition (a n : ℝ) (hn : 1≤n) (h : a^2+1/8=n^2) : pairRatio a (1/2) n=1 := by
  apply pair_at_transition a (1/2) n hn
  nlinarith only [h]

theorem pair_half_phase_below (a n : ℝ) (hn : 1≤n) (h : a^2+1/8<n^2) : pairRatio a (1/2) n<1 := by
  apply (pair_below_one_iff a (1/2) n hn (by norm_num)).2
  nlinarith only [h]

#print axioms tail_ratio_formula
#print axioms tail_ratio_increment
#print axioms tail_ratio_strict_increase
#print axioms tail_ratio_second_difference
#print axioms tail_dominance_strict
#print axioms tail_ratio_quadratic_lower
#print axioms maxwell_ground_mass
#print axioms maxwell_ground_ratio
#print axioms maxwell_ground_suppression
#print axioms mean_gap_scaled
#print axioms mean_gap_lower_strict
#print axioms mean_gap_upper_strict
#print axioms mean_gap_ratio_formula
#print axioms mean_gap_ratio_increase
#print axioms opt_mass_translation
#print axioms opt_mass_conditional_factor
#print axioms opt_mass_diagonal_formula
#print axioms opt_mass_conditional_zero_gap
#print axioms opt_mass_column_difference
#print axioms opt_mass_column_strict
#print axioms pair_even_phase
#print axioms pair_even_mode
#print axioms pair_even_shift
#print axioms pair_zero_phase
#print axioms pair_factor_deviation
#print axioms pair_below_one_iff
#print axioms pair_at_transition
#print axioms pair_above_transition
#print axioms pair_half_phase_transition
#print axioms pair_half_phase_below
end M16GibbsHolonomyRefinements
