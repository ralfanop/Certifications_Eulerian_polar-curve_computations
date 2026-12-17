import Mathlib
noncomputable section
namespace Manuscript17.Dec17MarkedBonds
open Finset Matrix
/-! M17 prop:m17-res-hierarchy. Finite Jacobi marked-bond words:
the differentiated matrix power and the actual finite propagation bound.
The analytic norm-convergent Taylor series is an input, not proved here. -/
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def Band (A : Mat n) (r : ℕ) : Prop :=
  ∀ i j : Fin n, i.val+r < j.val ∨ j.val+r < i.val → A i j=0
def Bond (k : ℕ) : Mat n := fun i j =>
  if (i.val=k ∧ j.val=k+1) ∨ (j.val=k ∧ i.val=k+1) then 1 else 0
def marked (A E : Mat n) : ℕ → Mat n
  | 0 => 0
  | m+1 => marked A E m*A+A^m*E

theorem band_one (n : ℕ) : Band (1:Mat n) 0 := by
  intro i j h
  have hn : i≠j := by intro he; subst j; omega
  simp [Matrix.one_apply,hn]
theorem band_zero (n r : ℕ) : Band (0:Mat n) r := by intro i j h; rfl
theorem band_mono (A : Mat n) (r s : ℕ) (h : Band A r) (hrs : r ≤ s) : Band A s := by
  intro i j hj; exact h i j (by omega)
theorem band_add (A B : Mat n) (r : ℕ) (ha : Band A r) (hb : Band B r) :
    Band (A+B) r := by
  intro i j h
  change A i j+B i j=0
  rw [ha i j h,hb i j h,add_zero]
theorem band_smul (A : Mat n) (r : ℕ) (c : ℝ) (h : Band A r) : Band (c • A) r := by
  intro i j hj
  change c*A i j=0
  rw [h i j hj,mul_zero]
theorem band_mul (A B : Mat n) (r s : ℕ) (ha : Band A r) (hb : Band B s) :
    Band (A*B) (r+s) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hh : i.val+r < k.val ∨ k.val+r < i.val
  · rw [ha i k hh,zero_mul]
  · have he : k.val+s < j.val ∨ j.val+s < k.val := by omega
    rw [hb k j he,mul_zero]
theorem band_pow (A : Mat n) (h : Band A 1) (m : ℕ) : Band (A^m) m := by
  induction m with
  | zero => simpa using band_one n
  | succ m ih =>
    rw [pow_succ]
    exact band_mul _ _ _ _ ih h
theorem bond_forward (i j : Fin n) (k : ℕ) (hi : i.val=k) (hj : j.val=k+1) :
    Bond k i j=1 := by simp [Bond,hi,hj]
theorem bond_reverse (i j : Fin n) (k : ℕ) (hi : i.val=k+1) (hj : j.val=k) :
    Bond k i j=1 := by simp [Bond,hi,hj]
theorem bond_band (n k : ℕ) : Band (Bond k:Mat n) 1 := by
  intro i j h
  unfold Bond
  rw [if_neg]
  omega
theorem bond_diagonal (i : Fin n) (k : ℕ) : Bond k i i=0 := by
  unfold Bond
  rw [if_neg]
  omega
theorem bond_symmetric (n k : ℕ) : (Bond k:Mat n)ᵀ=Bond k := by
  ext i j
  change Bond k j i=Bond k i j
  unfold Bond
  by_cases h : (j.val=k ∧ i.val=k+1) ∨ (i.val=k ∧ j.val=k+1)
  · have h' : (i.val=k ∧ j.val=k+1) ∨ (j.val=k ∧ i.val=k+1) := h.elim Or.inr Or.inl
    simp [h,h']
  · have h' : ¬ ((i.val=k ∧ j.val=k+1) ∨ (j.val=k ∧ i.val=k+1)) := fun hh => h (hh.elim Or.inr Or.inl)
    simp [h,h']
theorem marked_zero (A E : Mat n) : marked A E 0=0 := rfl
theorem marked_one (A E : Mat n) : marked A E 1=E := by simp [marked]
theorem marked_two (A E : Mat n) : marked A E 2=E*A+A*E := by simp [marked,marked_one]
theorem marked_add (A E F : Mat n) (m : ℕ) :
    marked A (E+F) m=marked A E m+marked A F m := by
  induction m with
  | zero => simp [marked]
  | succ m ih =>
    simp only [marked,ih,add_mul,mul_add]
    abel
theorem marked_band (A E : Mat n) (ha : Band A 1) (he : Band E 1) (m : ℕ) :
    Band (marked A E m) m := by
  induction m with
  | zero => exact band_zero n 0
  | succ m ih =>
    exact band_add _ _ _ (band_mul _ _ _ _ ih ha) (band_mul _ _ _ _ (band_pow A ha m) he)
theorem word_band (A : Mat n) (ha : Band A 1) (k r s : ℕ) :
    Band (A^r*(Bond k : Mat n)*A^s) (r+1+s) :=
  band_mul _ _ _ _ (band_mul _ _ _ _ (band_pow A ha r) (bond_band n k)) (band_pow A ha s)

theorem forward_length_bound (i k r s : ℕ) (h₁ : i+r ≥ k) (h₂ : i+s ≥ k) :
    2*k ≤ 2*i+r+s := by omega
theorem reverse_length_bound (i k r s : ℕ) (h₁ : k+r ≥ i) (h₂ : k+s ≥ i) :
    2*i ≤ 2*k+r+s := by omega
theorem bond_word_far_right (A : Mat n) (ha : Band A 1) (i j : Fin n) (k r s : ℕ)
    (h : i.val+r < k) : (A^r*(Bond k : Mat n)*A^s) i j=0 := by
  have hA := band_pow A ha r
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v hv
  have hz : (A^r*(Bond k : Mat n)) i v=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u hu
    by_cases h' : i.val+r < u.val
    · rw [hA i u (Or.inl h'),zero_mul]
    · have hb : Bond k u v=0 := by
        unfold Bond
        rw [if_neg]
        omega
      rw [hb,mul_zero]
  rw [hz,zero_mul]
theorem bond_word_far_left (A : Mat n) (ha : Band A 1) (i j : Fin n) (k r s : ℕ)
    (h : k+1+r < i.val) : (A^r*(Bond k : Mat n)*A^s) i j=0 := by
  have hA := band_pow A ha r
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v hv
  have hz : (A^r*(Bond k : Mat n)) i v=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u hu
    by_cases h' : u.val+r < i.val
    · rw [hA i u (Or.inr h'),zero_mul]
    · have hb : Bond k u v=0 := by
        unfold Bond
        rw [if_neg]
        omega
      rw [hb,mul_zero]
  rw [hz,zero_mul]
theorem word_return_far_right (A : Mat n) (ha : Band A 1) (i j : Fin n) (k r s : ℕ)
    (h : j.val+s < k) : (A^r*(Bond k : Mat n)*A^s) i j=0 := by
  rw [mul_assoc,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u hu
  have hz : ((Bond k : Mat n)*A^s) u j=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h' : j.val+s < v.val
    · rw [band_pow A ha s v j (Or.inr h'),mul_zero]
    · have hb : Bond k u v=0 := by unfold Bond; rw [if_neg]; omega
      rw [hb,zero_mul]
  rw [hz,mul_zero]
theorem word_return_far_left (A : Mat n) (ha : Band A 1) (i j : Fin n) (k r s : ℕ)
    (h : k+1+s < j.val) : (A^r*(Bond k : Mat n)*A^s) i j=0 := by
  rw [mul_assoc,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u hu
  have hz : ((Bond k : Mat n)*A^s) u j=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h' : v.val+s < j.val
    · rw [band_pow A ha s v j (Or.inl h'),mul_zero]
    · have hb : Bond k u v=0 := by unfold Bond; rw [if_neg]; omega
      rw [hb,zero_mul]
  rw [hz,mul_zero]
theorem marked_word_range (A : Mat n) (ha : Band A 1) (i j : Fin n)
    (k l r s m : ℕ) (hi : i.val=l) (hj : j.val=l+1) (hm : r+s=2*m)
    (hfar : l+m < k ∨ k+m < l) : (A^r*(Bond k : Mat n)*A^s) i j=0 := by
  rcases hfar with h | h
  · by_cases h' : i.val+r < k
    · exact bond_word_far_right A ha i j k r s h'
    · have he : j.val+s < k := by omega
      exact word_return_far_right A ha i j k r s he
  · by_cases h' : k+1+r < i.val
    · exact bond_word_far_left A ha i j k r s h'
    · have he : k+1+s < j.val := by omega
      exact word_return_far_left A ha i j k r s he
#print axioms band_one
#print axioms band_zero
#print axioms band_mono
#print axioms band_add
#print axioms band_smul
#print axioms band_mul
#print axioms band_pow
#print axioms bond_forward
#print axioms bond_reverse
#print axioms bond_band
#print axioms bond_diagonal
#print axioms bond_symmetric
#print axioms marked_zero
#print axioms marked_one
#print axioms marked_two
#print axioms marked_add
#print axioms marked_band
#print axioms word_band
#print axioms forward_length_bound
#print axioms reverse_length_bound
#print axioms bond_word_far_right
#print axioms bond_word_far_left
#print axioms word_return_far_right
#print axioms word_return_far_left
#print axioms marked_word_range
end Manuscript17.Dec17MarkedBonds
