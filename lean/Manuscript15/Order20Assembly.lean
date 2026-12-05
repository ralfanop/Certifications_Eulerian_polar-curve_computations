import Mathlib

noncomputable section
open Filter Set
open scoped Topology

namespace Manuscript15.Order20Assembly

def remainder (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ) : ℝ :=
  F N - ∑ k ∈ Finset.range j, a k/N^k

def scaled (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ) : ℝ :=
  N^j * remainder a F j N

theorem scaled_succ (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) :
    scaled a F j N = a j + scaled a F (j+1) N/N := by
  unfold scaled remainder
  rw [Finset.sum_range_succ, pow_succ]
  field_simp [ne_of_gt hN]
  <;> ring

/-- Exact splitting at order 30; this uses the actual Taylor remainder, not an abstract residual. -/
theorem remainder_split (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hj : j ≤ 30) :
    remainder a F j N = remainder a F 30 N +
      ∑ i ∈ Finset.range (30-j), a (j+i)/N^(j+i) := by
  have h := Finset.sum_range_add (f := fun k => a k/N^k) j (30-j)
  rw [Nat.add_sub_of_le hj] at h
  unfold remainder
  rw [h]
  ring

/-- Transfer the explicit order-30 residual into the coefficient error.
The bound hR is the remaining analytic input, not a certified conclusion of this file. -/
theorem coefficient_error (a : ℕ → ℝ) (F : ℝ → ℝ) (N : ℝ) (j : ℕ)
    (hN : 2048 ≤ N) (hj : j ≤ 21)
    (hR : |scaled a F 30 N| ≤ 5*10^37 +
      (10*(Nat.factorial 170:ℝ)*12^170)/N^140) :
    |scaled a F j N-a j| ≤
      (∑ i ∈ Finset.range (29-j), |a (j+1+i)|/(2048:ℝ)^(1+i)) +
      5*10^37/(2048:ℝ)^(30-j) +
      (10*(Nat.factorial 170:ℝ)*12^170)/(2048:ℝ)^(170-j) := by
  have hp : 0 < N := by linarith
  have ht : (0:ℝ) < 2048 := by norm_num
  have hj' : j+1 ≤ 30 := by omega
  have hsplit := remainder_split a F (j+1) N hj'
  have he : scaled a F j N-a j =
      scaled a F 30 N/N^(30-j) +
        ∑ i ∈ Finset.range (29-j), a (j+1+i)/N^(1+i) := by
    rw [scaled_succ a F j N hp]
    unfold scaled
    rw [hsplit, show 30-(j+1)=29-j by omega, mul_add, add_div,
      Finset.mul_sum, Finset.sum_div]
    have h1 : N^30 = N^(30-j)*N^j := by rw [← pow_add, Nat.sub_add_cancel (by omega : j≤30)]
    have h2 : N^(j+1)=N^j*N := by rw [pow_succ]
    rw [h1, h2]
    have hm : N^j * N * remainder a F 30 N / N =
        N^(30-j)*N^j*remainder a F 30 N/N^(30-j) := by
      field_simp [ne_of_gt hp] <;> ring
    have hs : (∑ i ∈ Finset.range (29-j), N^j*N*(a (j+1+i)/N^(j+1+i))/N) =
        ∑ i ∈ Finset.range (29-j), a (j+1+i)/N^(1+i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hpow : N^(j+1+i) = N^j*N^(1+i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      field_simp [ne_of_gt hp] <;> ring
    rw [hm, hs]
    ring
  rw [he]
  have hmono (k : ℕ) : (2048:ℝ)^k ≤ N^k := pow_le_pow_left₀ ht.le hN k
  have hterm (i : ℕ) : |a (j+1+i)/N^(1+i)| ≤
      |a (j+1+i)|/(2048:ℝ)^(1+i) := by
    rw [abs_div, abs_of_pos (pow_pos hp _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos ht _) (hmono _)
  have hpow : N^140*N^(30-j)=N^(170-j) := by
    rw [← pow_add, show 140+(30-j)=170-j by omega]
  calc
    |scaled a F 30 N/N^(30-j)+∑ i ∈ Finset.range (29-j), a (j+1+i)/N^(1+i)| ≤
      |scaled a F 30 N|/N^(30-j) +
        ∑ i ∈ Finset.range (29-j), |a (j+1+i)/N^(1+i)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (pow_pos hp _)]
      exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ (5*10^37 + (10*(Nat.factorial 170:ℝ)*12^170)/N^140)/N^(30-j) +
      ∑ i ∈ Finset.range (29-j), |a (j+1+i)|/(2048:ℝ)^(1+i) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right hR (pow_nonneg hp.le _)
      · exact Finset.sum_le_sum fun i _ => hterm i
    _ = 5*10^37/N^(30-j) +
        (10*(Nat.factorial 170:ℝ)*12^170)/N^(170-j) +
        ∑ i ∈ Finset.range (29-j), |a (j+1+i)|/(2048:ℝ)^(1+i) := by
      rw [add_div, div_div, hpow]
    _ ≤ _ := by
      have h1 := div_le_div_of_nonneg_left (show (0:ℝ)≤5*10^37 by positivity)
        (pow_pos ht (30-j)) (hmono (30-j))
      have h2 := div_le_div_of_nonneg_left
        (show (0:ℝ)≤10*(Nat.factorial 170:ℝ)*12^170 by positivity)
        (pow_pos ht (170-j)) (hmono (170-j))
      linarith

/-- Consecutive opposite coefficients and strict coefficient errors give a strict envelope. -/
theorem strict_envelope (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) (ha : a j * a (j+1) < 0)
    (h1 : |scaled a F j N-a j| < |a j|)
    (h2 : |scaled a F (j+1) N-a (j+1)| < |a (j+1)|) :
    0 < scaled a F j N/a j ∧ scaled a F j N/a j < 1 := by
  have hs := scaled_succ a F j N hN
  rcases lt_or_ge (a j) 0 with hj | hj
  · have hnext : 0 < a (j+1) := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hj.le hh)) ha
    rw [abs_of_neg hj, abs_lt] at h1
    rw [abs_of_pos hnext, abs_lt] at h2
    have hsn : 0 < scaled a F (j+1) N := by linarith
    have hdiv := div_pos hsn hN
    constructor
    · exact div_pos_of_neg_of_neg (by linarith) hj
    · apply (div_lt_iff_of_neg hj).2
      linarith
  · have hj' : 0 < a j := by
      by_contra! hh
      have hz : a j=0 := le_antisymm hh hj
      simp [hz] at ha
    have hnext : a (j+1) < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg hj hh)) ha
    rw [abs_of_pos hj', abs_lt] at h1
    rw [abs_of_neg hnext, abs_lt] at h2
    have hsn : scaled a F (j+1) N < 0 := by linarith
    have hdiv := div_neg_of_neg_of_pos hsn hN
    constructor
    · exact div_pos (by linarith) hj'
    · apply (div_lt_one hj').2
      linarith

/-- Absolute envelope on the infinite tail, with no additive exponential term. -/
theorem absolute_envelope (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) (ha : a j*a (j+1)<0)
    (h1 : |scaled a F j N-a j| < |a j|)
    (h2 : |scaled a F (j+1) N-a (j+1)| < |a (j+1)|) :
    |remainder a F j N| < |a j|/N^j := by
  obtain ⟨hpos,hlt⟩ := strict_envelope a F j N hN ha h1 h2
  have h := abs_lt.mpr (show -1 < scaled a F j N/a j ∧ _ from ⟨by linarith,hlt⟩)
  rw [abs_div] at h
  have han : a j ≠ 0 := by intro hz; simp [hz] at ha
  have hh := (div_lt_one (abs_pos.mpr han)).mp h
  unfold scaled at hh
  rw [abs_mul, abs_of_pos (pow_pos hN _)] at hh
  exact (lt_div_iff₀ (pow_pos hN _)).2 (by linarith)

def admissibleConstants (v : ℕ → ℝ) (nmin : ℕ) : Set ℝ :=
  {K | ∀ n ≥ nmin, v n ≤ K}

/-- Exact global minimax conclusion when the finite maximum is attained. -/
theorem finite_optimal (v : ℕ → ℝ) (nmin T nstar : ℕ) (K A : ℝ)
    (hn : nmin ≤ nstar) (hfin : ∀ n, nmin ≤ n → n < T → v n ≤ K)
    (htail : ∀ n ≥ T, v n ≤ A) (hAK : A ≤ K) (hattain : v nstar = K) :
    IsLeast (admissibleConstants v nmin) K := by
  constructor
  · intro n h
    by_cases ht : n<T
    · exact hfin n h ht
    · exact (htail n (by omega)).trans hAK
  · intro L hL
    exact hattain ▸ hL nstar hn

/-- Exact global minimax conclusion when the first omitted coefficient is the limit. -/
theorem asymptotic_optimal (v : ℕ → ℝ) (nmin T : ℕ) (A : ℝ)
    (hfin : ∀ n, nmin ≤ n → n < T → v n ≤ A)
    (htail : ∀ n ≥ T, v n ≤ A) (hlim : Tendsto v atTop (𝓝 A)) :
    IsLeast (admissibleConstants v nmin) A := by
  constructor
  · intro n h
    by_cases ht : n<T
    · exact hfin n h ht
    · exact htail n (by omega)
  · intro L hL
    apply le_of_tendsto hlim
    exact eventually_atTop.2 ⟨nmin,fun n hn => hL n hn⟩

end Manuscript15.Order20Assembly

#print axioms Manuscript15.Order20Assembly.scaled_succ
#print axioms Manuscript15.Order20Assembly.remainder_split
#print axioms Manuscript15.Order20Assembly.coefficient_error
#print axioms Manuscript15.Order20Assembly.strict_envelope
#print axioms Manuscript15.Order20Assembly.absolute_envelope
#print axioms Manuscript15.Order20Assembly.finite_optimal
#print axioms Manuscript15.Order20Assembly.asymptotic_optimal
