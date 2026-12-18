import Mathlib
noncomputable section
namespace Manuscript17.Thm89BondNormalization
open Finset
/-! Theorem 8.9: exact Hilbert--Schmidt normalization of the actual
two-sided nearest-neighbour bond embedding. This is the finite
normalization used with the divided-difference multiplier bound. -/
def directed {n : ℕ} (i j : Fin (n+1)) (k : Fin n) : Prop :=
  i.val = k.val ∧ j.val = k.val+1
def adjacent {n : ℕ} (i j : Fin (n+1)) (k : Fin n) : Prop :=
  directed i j k ∨ directed j i k

theorem orientation_disjoint {n : ℕ} (i j : Fin (n+1)) (k : Fin n) :
    ¬ (directed i j k ∧ directed j i k) := by
  unfold directed
  omega

theorem bond_index_unique {n : ℕ} (i j : Fin (n+1)) (k l : Fin n)
    (hk : adjacent i j k) (hl : adjacent i j l) : k=l := by
  apply Fin.ext
  unfold adjacent directed at hk hl
  omega

instance {n : ℕ} (i j : Fin (n+1)) (k : Fin n) : Decidable (directed i j k) := by
  unfold directed
  infer_instance
instance {n : ℕ} (i j : Fin (n+1)) (k : Fin n) : Decidable (adjacent i j k) := by
  unfold adjacent
  infer_instance

def embed {n : ℕ} (v : Fin n → ℂ) (i j : Fin (n+1)) : ℂ :=
  ∑ k : Fin n, if adjacent i j k then v k else 0
def energy {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem embedded_entry {n : ℕ} (v : Fin n → ℂ) (i j : Fin (n+1)) (k : Fin n)
    (h : adjacent i j k) : embed v i j = v k := by
  classical
  unfold embed
  rw [Finset.sum_eq_single k]
  · simp [h]
  · intro l hl hne
    exact if_neg (fun h' => hne (bond_index_unique i j l k h' h))
  · simp

theorem embedded_entry_zero {n : ℕ} (v : Fin n → ℂ) (i j : Fin (n+1))
    (h : ∀ k, ¬ adjacent i j k) : embed v i j=0 := by
  classical
  unfold embed
  exact Finset.sum_eq_zero (fun k _ => if_neg (h k))

theorem energy_entry {n : ℕ} (v : Fin n → ℂ) (i j : Fin (n+1)) :
    ‖embed v i j‖^2 = ∑ k : Fin n, if adjacent i j k then ‖v k‖^2 else 0 := by
  classical
  by_cases h : ∃ k, adjacent i j k
  · obtain ⟨k,hk⟩ := h
    rw [embedded_entry v i j k hk,Finset.sum_eq_single k]
    · simp [hk]
    · intro l hl hne
      exact if_neg (fun h' => hne (bond_index_unique i j l k h' hk))
    · simp
  · have h' : ∀ k, ¬ adjacent i j k := fun k hk => h ⟨k,hk⟩
    rw [embedded_entry_zero v i j h']
    simp [h']

theorem one_orientation_mass {n : ℕ} (k : Fin n) (w : ℝ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if directed i j k then w else 0) = w := by
  classical
  rw [Finset.sum_eq_single k.castSucc]
  · rw [Finset.sum_eq_single k.succ]
    · simp [directed]
    · intro j hj hne
      apply if_neg
      intro h
      apply hne
      apply Fin.ext
      exact h.2
    · simp
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    intro h
    apply hne
    apply Fin.ext
    exact h.1
  · simp

theorem two_orientation_mass {n : ℕ} (k : Fin n) (w : ℝ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if adjacent i j k then w else 0) = 2*w := by
  classical
  have h (i j : Fin (n+1)) :
      (if adjacent i j k then w else 0) =
      (if directed i j k then w else 0)+(if directed j i k then w else 0) := by
    by_cases h1 : directed i j k <;> by_cases h2 : directed j i k
    · exact (orientation_disjoint i j k ⟨h1,h2⟩).elim
    · simp [adjacent,h1,h2]
    · simp [adjacent,h1,h2]
    · simp [adjacent,h1,h2]
  simp only [h,Finset.sum_add_distrib]
  rw [one_orientation_mass k w]
  have hswap : (∑ i : Fin (n+1), ∑ j : Fin (n+1), if directed j i k then w else 0) = w := by
    rw [Finset.sum_comm]
    exact one_orientation_mass k w
  rw [hswap]
  ring

theorem hilbert_schmidt_square_exact {n : ℕ} (v : Fin n → ℂ) :
    energy (embed v) = 2*(∑ k, ‖v k‖^2) := by
  classical
  unfold energy
  simp only [energy_entry]
  calc
    _ = ∑ i : Fin (n+1), ∑ k : Fin n, ∑ j : Fin (n+1), if adjacent i j k then ‖v k‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ k : Fin n, ∑ i : Fin (n+1), ∑ j : Fin (n+1), if adjacent i j k then ‖v k‖^2 else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by simp only [two_orientation_mass,Finset.mul_sum]

theorem hilbert_schmidt_norm_exact {n : ℕ} (v : Fin n → ℂ) :
    Real.sqrt (energy (embed v)) = Real.sqrt 2 * Real.sqrt (∑ k, ‖v k‖^2) := by
  rw [hilbert_schmidt_square_exact,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

/-- The two orientations of one bond are both recovered exactly. -/
theorem embedded_bond_recovery {n : ℕ} (v : Fin n → ℂ) (k : Fin n) :
    (embed v k.castSucc k.succ + embed v k.succ k.castSucc)/2 = v k := by
  have h : directed k.castSucc k.succ k := by simp [directed]
  rw [embedded_entry v _ _ k (Or.inl h),embedded_entry v _ _ k (Or.inr h)]
  ring

#print axioms orientation_disjoint
#print axioms bond_index_unique
#print axioms embedded_entry
#print axioms embedded_entry_zero
#print axioms energy_entry
#print axioms one_orientation_mass
#print axioms two_orientation_mass
#print axioms hilbert_schmidt_square_exact
#print axioms hilbert_schmidt_norm_exact
#print axioms embedded_bond_recovery
end Manuscript17.Thm89BondNormalization
