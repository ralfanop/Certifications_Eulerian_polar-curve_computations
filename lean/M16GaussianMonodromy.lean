import Mathlib

/-! Manuscript 16 (20261126 KREIN), §10.4.
This file proves the scalar Fourier obstruction on the full infinite
sequence of positive frequency indices, not the compactness of a
geometric Maxwell evolution operator. -/
namespace M16GaussianMonodromy

def ell (n : ℕ) : ℝ := (n : ℝ) + 2

noncomputable def shift (lam ε : ℝ) (n : ℕ) : ℝ :=
  lam * Real.exp (-ε * ell n ^ 2)

noncomputable def frequency (lam ε : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (ell n ^ 2 + shift lam ε n)

noncomputable def source (ε : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-ε * ell n ^ 2 / 2)

noncomputable def coefficient (lam ε : ℝ) (n : ℕ) : ℝ :=
  Real.exp (ε * ell n ^ 2 / 2) / lam

theorem ell_lower (n : ℕ) : 2 ≤ ell n := by
  unfold ell
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem shift_positive {lam ε : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < shift lam ε n := by
  exact mul_pos hlam (Real.exp_pos _)

theorem shift_lt_one {lam ε : ℝ} (hlam : lam < 1) (hlam0 : 0 < lam)
    (hε : 0 < ε) (n : ℕ) : shift lam ε n < 1 := by
  have he : Real.exp (-ε * ell n ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg hε.le (sq_nonneg (ell n))
    linarith
  unfold shift
  calc
    lam * Real.exp (-ε * ell n ^ 2) ≤ lam * 1 :=
      mul_le_mul_of_nonneg_left he hlam0.le
    _ < 1 := by simpa using hlam

theorem frequency_sq {lam ε : ℝ} (hlam : 0 < lam) (n : ℕ) :
    frequency lam ε n ^ 2 = ell n ^ 2 + shift lam ε n := by
  unfold frequency
  apply Real.sq_sqrt
  exact add_nonneg (sq_nonneg _) (shift_positive hlam n).le

theorem frequency_between {lam ε : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1)
    (hε : 0 < ε) (n : ℕ) :
    ell n < frequency lam ε n ∧ frequency lam ε n < ell n + 1 := by
  have hl := ell_lower n
  have hf : 0 ≤ frequency lam ε n := Real.sqrt_nonneg _
  have hs := frequency_sq (ε := ε) hlam0 n
  have hp := shift_positive (ε := ε) hlam0 n
  have ht := shift_lt_one hlam hlam0 hε n
  constructor
  · by_contra! h
    have hh := mul_self_le_mul_self hf h
    nlinarith
  · by_contra! h
    have hh := mul_self_le_mul_self (by linarith : 0 ≤ ell n + 1) h
    nlinarith

theorem exact_frequency_displacement {lam ε : ℝ} (hlam : 0 < lam) (n : ℕ) :
    frequency lam ε n - ell n =
      shift lam ε n / (frequency lam ε n + ell n) := by
  have hf : 0 ≤ frequency lam ε n := Real.sqrt_nonneg _
  have hl := ell_lower n
  have hh : 0 < frequency lam ε n + ell n := by linarith
  apply (eq_div_iff (ne_of_gt hh)).mpr
  nlinarith [frequency_sq (ε := ε) hlam n]

/-- A perturbation in (0,1) cannot cancel any integral unperturbed eigenvalue. -/
theorem integer_shift_nonzero (d : ℤ) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    (d : ℝ) + v ≠ 0 := by
  by_cases h : 0 ≤ d
  · have hd : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
    exact ne_of_gt (by linarith)
  · have hd : d ≤ -1 := by omega
    have hdc : (d : ℝ) ≤ -1 := by exact_mod_cast hd
    exact ne_of_lt (by linarith)

theorem fourier_eigenvalue_nonzero {lam ε : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1)
    (hε : 0 < ε) (n : ℕ) (m : ℤ) :
    ell n ^ 2 - (m : ℝ) ^ 2 + shift lam ε n ≠ 0 := by
  have h := integer_shift_nonzero (((n : ℤ) + 2)^2 - m^2)
    (shift_positive (ε := ε) hlam0 n) (shift_lt_one hlam hlam0 hε n)
  push_cast at h
  simpa [ell] using h

theorem source_positive (ε : ℝ) (n : ℕ) : 0 < source ε n :=
  Real.exp_pos _

theorem exact_particular_coefficient {lam ε : ℝ} (hlam : 0 < lam) (n : ℕ) :
    shift lam ε n * coefficient lam ε n = source ε n := by
  unfold shift coefficient source
  calc
    lam * Real.exp (-ε * ell n ^ 2) * (Real.exp (ε * ell n ^ 2 / 2) / lam) =
        Real.exp (-ε * ell n ^ 2) * Real.exp (ε * ell n ^ 2 / 2) := by
          field_simp [ne_of_gt hlam] <;> ring
    _ = Real.exp (-ε * ell n ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem coefficient_unique {lam ε : ℝ} (hlam : 0 < lam) (n : ℕ) (x : ℝ)
    (hx : shift lam ε n * x = source ε n) : x = coefficient lam ε n := by
  have h := exact_particular_coefficient (ε := ε) hlam n
  exact mul_left_cancel₀ (ne_of_gt (shift_positive (ε := ε) hlam n)) (hx.trans h.symm)

theorem coefficient_lower {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (n : ℕ) :
    1 / lam ≤ coefficient lam ε n := by
  apply div_le_div_of_nonneg_right _ hlam.le
  apply Real.one_le_exp_iff.mpr
  positivity

theorem coefficient_unbounded {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (C : ℝ) :
    ∃ n : ℕ, C < coefficient lam ε n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((lam * C + 1) / ε)
  have h1 := (div_lt_iff₀ hε).mp hn
  have h2 : (n : ℝ) ≤ ell n ^ 2 / 2 := by
    unfold ell
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have h3 := mul_le_mul_of_nonneg_left h2 hε.le
  have h4 := Real.add_one_le_exp (ε * ell n ^ 2 / 2)
  refine ⟨n, ?_⟩
  apply (lt_div_iff₀ hlam).mpr
  linarith

/-- No bounded coefficient sequence can solve the entire forced resonant subsystem. -/
theorem no_bounded_solution {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ¬ ∃ x : ℕ → ℝ, (∀ n, shift lam ε n * x n = source ε n) ∧
      (∃ C : ℝ, ∀ n, |x n| ≤ C) := by
  rintro ⟨x, hx, C, hC⟩
  obtain ⟨n, hn⟩ := coefficient_unbounded hlam hε C
  have he := coefficient_unique (ε := ε) hlam n (x n) (hx n)
  have hbound : x n ≤ C := (le_abs_self (x n)).trans (hC n)
  linarith

theorem source_square_summable {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => source ε n ^ 2) := by
  have he : 0 < Real.exp (-ε) := Real.exp_pos _
  have he1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one he.le he1)
  unfold source
  rw [pow_two, ← Real.exp_add, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) ≤ ell n ^ 2 := by
    unfold ell
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul_of_nonneg_left hn hε.le
  linarith

theorem no_square_summable_solution {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ¬ ∃ x : ℕ → ℝ, (∀ n, shift lam ε n * x n = source ε n) ∧
      Summable (fun n => x n ^ 2) := by
  rintro ⟨x, hx, hs⟩
  have hlow : ∀ n, (1 / lam)^2 ≤ x n ^ 2 := by
    intro n
    rw [coefficient_unique (ε := ε) hlam n (x n) (hx n)]
    have h := coefficient_lower hlam hε n
    have hp : 0 ≤ (1 / lam : ℝ) := by positivity
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h), sq_nonneg (coefficient lam ε n - 1 / lam)]
  have hlim : Filter.Tendsto (fun n => x n ^ 2) Filter.atTop (nhds 0) :=
    hs.tendsto_atTop_zero
  have hcontr : (1 / lam)^2 ≤ (0 : ℝ) :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hlow)
  have hp : 0 < (1 / lam : ℝ)^2 := by positivity
  linarith

/-- Infinite coefficient-level non-surjectivity despite absence of zero eigenvalues. -/
theorem zero_free_not_surjective {lam ε : ℝ} (hlam0 : 0 < lam) (hlam : lam < 1)
    (hε : 0 < ε) :
    (∀ n : ℕ, ∀ m : ℤ, ell n ^ 2 - (m : ℝ)^2 + shift lam ε n ≠ 0) ∧
      Summable (fun n : ℕ => source ε n ^ 2) ∧
      ¬ ∃ x : ℕ → ℝ, (∀ n, shift lam ε n * x n = source ε n) ∧
        Summable (fun n => x n ^ 2) := by
  exact ⟨fourier_eigenvalue_nonzero hlam0 hlam hε, source_square_summable hε,
    no_square_summable_solution hlam0 hε⟩

end M16GaussianMonodromy

#print axioms M16GaussianMonodromy.ell_lower
#print axioms M16GaussianMonodromy.shift_positive
#print axioms M16GaussianMonodromy.shift_lt_one
#print axioms M16GaussianMonodromy.frequency_sq
#print axioms M16GaussianMonodromy.frequency_between
#print axioms M16GaussianMonodromy.exact_frequency_displacement
#print axioms M16GaussianMonodromy.integer_shift_nonzero
#print axioms M16GaussianMonodromy.fourier_eigenvalue_nonzero
#print axioms M16GaussianMonodromy.source_positive
#print axioms M16GaussianMonodromy.exact_particular_coefficient
#print axioms M16GaussianMonodromy.coefficient_unique
#print axioms M16GaussianMonodromy.coefficient_lower
#print axioms M16GaussianMonodromy.coefficient_unbounded
#print axioms M16GaussianMonodromy.no_bounded_solution
#print axioms M16GaussianMonodromy.source_square_summable
#print axioms M16GaussianMonodromy.no_square_summable_solution
#print axioms M16GaussianMonodromy.zero_free_not_surjective
