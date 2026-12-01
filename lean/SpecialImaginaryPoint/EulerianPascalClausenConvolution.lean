import Mathlib

/-! M14.130 (258–259): exact coefficient extraction from the two
finite truncations in the variable x=q². This proves the polynomial
interpretation of both sides, not yet their all-degree equality. -/
open scoped BigOperators
noncomputable section
namespace Manuscript14PascalClausen
open Polynomial

def latticeTrunc (N : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (N+1), C ((Nat.centralBinom k:ℤ)^2)*X^k

def clausenTrunc (N : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (N+1),
    C ((Nat.centralBinom k:ℤ)^3)*X^k*(1-C 16*X)^k

theorem latticeTrunc_coeff (N j : ℕ) (hj : j≤N) :
    (latticeTrunc N).coeff j = (Nat.centralBinom j:ℤ)^2 := by
  unfold latticeTrunc
  simp only [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k hk hne
    simp [Ne.symm hne]

theorem lattice_square_coeff_antidiagonal (N j : ℕ) (hj : j≤N) :
    (latticeTrunc N^2).coeff j =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (Nat.centralBinom a.1:ℤ)^2*(Nat.centralBinom a.2:ℤ)^2 := by
  rw [pow_two,coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [latticeTrunc_coeff N a.1 (by omega),
    latticeTrunc_coeff N a.2 (by omega)]

theorem linear_power_expansion (a : ℤ) (k : ℕ) :
    (1+C a*X : ℤ[X])^k =
      ∑ j ∈ Finset.range (k+1), C (a^j*(k.choose j:ℤ))*X^j := by
  rw [add_comm,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow,one_pow,mul_one]
  simp only [← C_pow,← C_eq_natCast, C_mul]
  ring

theorem linear_power_coeff (a : ℤ) (k j : ℕ) :
    ((1+C a*X : ℤ[X])^k).coeff j =
      a^j*(k.choose j:ℤ) := by
  rw [linear_power_expansion]
  simp only [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hj : j≤k
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k<j)]
    simp only [Nat.cast_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hne : j≠i := by omega
    simp [hne]

theorem clausen_term_coeff (k j : ℕ) (hk : k≤j) :
    (C ((Nat.centralBinom k:ℤ)^3)*X^k*(1-C 16*X)^k : ℤ[X]).coeff j =
      (-16:ℤ)^(j-k)*(k.choose (j-k):ℤ)*(Nat.centralBinom k:ℤ)^3 := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos hk]
  have he : (1-C 16*X : ℤ[X]) = 1+C (-16)*X := by
    simp [sub_eq_add_neg,neg_mul]
  rw [he,linear_power_coeff]
  ring

theorem clausen_right_coeff (j : ℕ) :
    (clausenTrunc j).coeff j =
      ∑ k ∈ Finset.range (j+1),
        (-16:ℤ)^(j-k)*(k.choose (j-k):ℤ)*(Nat.centralBinom k:ℤ)^3 := by
  unfold clausenTrunc
  simp only [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  exact clausen_term_coeff k j (by have := Finset.mem_range.mp hk; omega)

theorem right_summand_below_half_zero (j k : ℕ) (h : 2*k<j) :
    (-16:ℤ)^(j-k)*(k.choose (j-k):ℤ)*(Nat.centralBinom k:ℤ)^3=0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : k<j-k)]
  simp

#print axioms Manuscript14PascalClausen.latticeTrunc_coeff
#print axioms Manuscript14PascalClausen.lattice_square_coeff_antidiagonal
#print axioms Manuscript14PascalClausen.linear_power_expansion
#print axioms Manuscript14PascalClausen.linear_power_coeff
#print axioms Manuscript14PascalClausen.clausen_term_coeff
#print axioms Manuscript14PascalClausen.clausen_right_coeff
#print axioms Manuscript14PascalClausen.right_summand_below_half_zero
end Manuscript14PascalClausen
