import SpecialImaginaryPoint.Section89Certificate

/-! M14.130 (255–257): the genuine complex Gauss series and its
Green substitution; exact coefficient recurrence underlying the
Picard–Fuchs equation. Integral evaluation and analytic derivative
identification remain separate obligations. -/
open scoped BigOperators
noncomputable section
namespace Manuscript14PascalComplexPeriod

def coeffReal (n : ℕ) : ℝ := (Nat.centralBinom n:ℝ)^2/16^n
def coeff (n : ℕ) : ℂ := (coeffReal n : ℂ)
def period (z : ℂ) : ℂ := ∑' n : ℕ, coeff n*z^n
def green (q : ℂ) : ℂ := ∑' n : ℕ, (Nat.centralBinom n:ℂ)^2*q^(2*n)

theorem coeff_real_nonneg (n : ℕ) : 0 ≤ coeffReal n := by
  unfold coeffReal
  positivity

theorem coeff_real_le_one (n : ℕ) : coeffReal n ≤ 1 := by
  unfold coeffReal
  apply (div_le_one (by positivity)).2
  have h : (Nat.centralBinom n:ℝ) ≤ 4^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  calc
    _ ≤ ((4:ℝ)^n)^2 := by gcongr
    _ = 16^n := by rw [pow_two,← mul_pow]; norm_num

theorem coeff_norm_le_one (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  unfold coeff
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_real_nonneg n)]
  exact coeff_real_le_one n

theorem gauss_coeff (n : ℕ) :
    coeffReal n =
      (∏ k ∈ Finset.range n, ((1:ℝ)/2+k))^2/(n.factorial:ℝ)^2 := by
  unfold coeffReal
  rw [Nat.centralBinom_eq_two_mul_choose, ← Manuscript14Section89.hyper_coeff n]
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have h16 : (16:ℝ)^n ≠ 0 := by positivity
  field_simp [hf,h16] <;> ring

theorem period_summable (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => coeff n*z^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [norm_mul,norm_pow]
  simpa using mul_le_mul_of_nonneg_right (coeff_norm_le_one n)
    (pow_nonneg (norm_nonneg z) n)

theorem coeff_complex_formula (n : ℕ) :
    coeff n = (Nat.centralBinom n:ℂ)^2/16^n := by
  simp [coeff,coeffReal]

theorem green_substitution (q : ℂ) : period (16*q^2) = green q := by
  unfold period green
  apply tsum_congr
  intro n
  rw [coeff_complex_formula,mul_pow,← pow_mul]
  have hn : (16:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hn] <;> ring

/-- Exact complex coefficient identity of the Gauss differential equation. -/
theorem picard_fuchs_coeff (n : ℕ) :
    ((n:ℂ)+1)^2*coeff (n+1) = ((n:ℂ)+1/2)^2*coeff n := by
  have h : ((n:ℂ)+1)*(Nat.centralBinom (n+1):ℂ) =
      2*(2*(n:ℂ)+1)*(Nat.centralBinom n:ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hsq := congrArg (fun x : ℂ => x^2) h
  have he : ((n:ℂ)+1)^2*(Nat.centralBinom (n+1):ℂ)^2 =
      16*((n:ℂ)+1/2)^2*(Nat.centralBinom n:ℂ)^2 := by
    linear_combination hsq
  rw [coeff_complex_formula,coeff_complex_formula,pow_succ]
  calc
    _ = (((n:ℂ)+1)^2*(Nat.centralBinom (n+1):ℂ)^2)/(16^n*16) := by ring
    _ = _ := by rw [he]; ring

/-- A genuinely summable second Euler-moment series, as required for
termwise analytic differentiation inside the unit disk. -/
theorem euler_second_moment_summable (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (n:ℂ)^2*coeff n*z^n) := by
  have hr : ‖(‖z‖:ℝ)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz
  apply Summable.of_norm_bounded
    (summable_pow_mul_geometric_of_norm_lt_one 2 hr)
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coeff_norm_le_one n) (sq_nonneg (n:ℝ)))
    (pow_nonneg (norm_nonneg z) n)
  simpa using h

#print axioms Manuscript14PascalComplexPeriod.coeff_real_nonneg
#print axioms Manuscript14PascalComplexPeriod.coeff_real_le_one
#print axioms Manuscript14PascalComplexPeriod.coeff_norm_le_one
#print axioms Manuscript14PascalComplexPeriod.gauss_coeff
#print axioms Manuscript14PascalComplexPeriod.period_summable
#print axioms Manuscript14PascalComplexPeriod.coeff_complex_formula
#print axioms Manuscript14PascalComplexPeriod.green_substitution
#print axioms Manuscript14PascalComplexPeriod.picard_fuchs_coeff
#print axioms Manuscript14PascalComplexPeriod.euler_second_moment_summable
end Manuscript14PascalComplexPeriod
