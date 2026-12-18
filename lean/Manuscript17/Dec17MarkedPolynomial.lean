import Mathlib
noncomputable section
namespace Manuscript17.Dec17MarkedPolynomial
open Finset Matrix
/-! M17 prop:m17-res-hierarchy. Exact coefficient of the first variation
of a finite matrix polynomial: sums of marked words, product formula,
linearity, and cubic/quintic derivative in the manuscript's normalization.
The operator calculus and infinite Taylor series are external inputs. -/
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def W (A E : M n) (k : ℕ) : M n := ∑ r ∈ range k, A^r*E*A^(k-1-r)
def recW (A E : M n) : ℕ → M n
  | 0 => 0
  | k+1 => recW A E k*A+A^k*E
def P (A : M n) (c : ℕ→ℝ) (N : ℕ) : M n := ∑ k ∈ range N,c k • A^k
def J (A E : M n) (c : ℕ→ℝ) (N : ℕ) : M n := ∑ k ∈ range N,c k • W A E k

theorem W_zero (A E : M n) : W A E 0=0 := by simp [W]
theorem W_one (A E : M n) : W A E 1=E := by simp [W]
theorem W_two (A E : M n) : W A E 2=E*A+A*E := by simp [W,Finset.sum_range_succ]
theorem W_step (A E : M n) (k : ℕ) : W A E (k+1)=W A E k*A+A^k*E := by
  unfold W
  rw [Finset.sum_range_succ,Finset.sum_mul]
  have hh : ∑ r ∈ range k, A^r*E*A^(k+1-1-r)=∑ r ∈ range k, A^r*E*A^(k-1-r)*A := by
    apply Finset.sum_congr rfl
    intro r hr
    have h : k+1-1-r=(k-1-r)+1 := by have := mem_range.mp hr; omega
    rw [h,pow_succ]
    simp only [mul_assoc]
  rw [hh]
  simp
theorem W_rec (A E : M n) (k : ℕ) : W A E k=recW A E k := by
  induction k with
  | zero => simp [recW,W]
  | succ k ih => rw [W_step,recW,ih]
theorem W_linear_add (A E F : M n) (k : ℕ) : W A (E+F) k=W A E k+W A F k := by
  unfold W
  simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
theorem W_linear_smul (A E : M n) (c : ℝ) (k : ℕ) : W A (c • E) k=c • W A E k := by
  unfold W
  simp_rw [mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
theorem W_zero_direction (A : M n) (k : ℕ) : W A 0 k=0 := by simp [W]
theorem W_commuting (A E : M n) (h : Commute A E) (k : ℕ) :
    W A E (k+1)=(k+1:ℝ) • (A^k*E) := by
  unfold W
  have hh : ∀ r ∈ range (k+1), A^r*E*A^(k+1-1-r)=A^k*E := by
    intro r hr
    have hr' : r≤k := by have := mem_range.mp hr; omega
    have he := (h.pow_left (k-r)).eq
    rw [show k+1-1-r=k-r by omega,mul_assoc,← he,← mul_assoc,← pow_add,Nat.add_sub_of_le hr']
  rw [Finset.sum_congr rfl hh]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1 <;> push_cast <;> ring
theorem W_cubic (A E : M n) : W A E 3=E*A^2+A*E*A+A^2*E := by
  rw [show (3:ℕ)=2+1 by norm_num,W_step,W_two,add_mul]
  noncomm_ring
theorem W_quintic (A E : M n) :
    W A E 5=E*A^4+A*E*A^3+A^2*E*A^2+A^3*E*A+A^4*E := by
  norm_num [W,Finset.sum_range_succ] <;> noncomm_ring
theorem P_zero (A : M n) (c : ℕ→ℝ) : P A c 0=0 := by simp [P]
theorem J_zero (A E : M n) (c : ℕ→ℝ) : J A E c 0=0 := by simp [J]
theorem J_step (A E : M n) (c : ℕ→ℝ) (N : ℕ) :
    J A E c (N+1)=J A E c N+c N • W A E N := by simp [J,Finset.sum_range_succ]
theorem J_direction_add (A E F : M n) (c : ℕ→ℝ) (N : ℕ) :
    J A (E+F) c N=J A E c N+J A F c N := by
  unfold J
  simp_rw [W_linear_add,smul_add,Finset.sum_add_distrib]
theorem J_direction_scale (A E : M n) (c : ℕ→ℝ) (N : ℕ) (d : ℝ) :
    J A (d • E) c N=d • J A E c N := by
  unfold J
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [W_linear_smul,smul_comm]
theorem J_coefficient_add (A E : M n) (c d : ℕ→ℝ) (N : ℕ) :
    J A E (fun k => c k+d k) N=J A E c N+J A E d N := by
  unfold J
  simp_rw [add_smul,Finset.sum_add_distrib]
theorem J_coefficient_scale (A E : M n) (c : ℕ→ℝ) (N : ℕ) (d : ℝ) :
    J A E (fun k => d*c k) N=d • J A E c N := by
  unfold J
  simp_rw [mul_smul,Finset.smul_sum]
theorem J_constant_annihilates (A E : M n) (c : ℕ→ℝ) :
    J A E c 1=0 := by simp [J,W,Finset.sum_range_succ]
theorem J_linear (A E : M n) (c : ℕ→ℝ) :
    J A E c 2=c 1 • E := by rw [show (2:ℕ)=1+1 by norm_num,J_step,J_constant_annihilates,W_one,zero_add]
theorem W_scale_base (A E : M n) (a : ℝ) (k : ℕ) :
    W (a • A) E (k+1)=a^k • W A E (k+1) := by
  unfold W
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h : (k+1-1-r)+r=k := by have := mem_range.mp hr; omega
  simp only [smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,h]
theorem odd_degree_scale (A E : M n) (a : ℝ) (k : ℕ) :
    W (a • A) E (2*k+1)=a^(2*k) • W A E (2*k+1) :=
  W_scale_base A E a (2*k)
theorem inverse_Langevin_cubic_transfer (A E : M n) :
    (144/5:ℝ) • W A E 3=(144/5:ℝ) • (E*A^2+A*E*A+A^2*E) := by rw [W_cubic]
theorem inverse_Langevin_quintic_transfer (A E : M n) :
    (19008/175:ℝ) • W A E 5=(19008/175:ℝ) • (E*A^4+A*E*A^3+A^2*E*A^2+A^3*E*A+A^4*E) := by rw [W_quintic]
theorem residual_fifth_order (A E : M n) (a : ℝ) :
    12 • W (a • A) E 1+(144/5:ℝ) • W (a • A) E 3+(19008/175:ℝ) • W (a • A) E 5 =
    12 • E+(144/5*a^2:ℝ) • W A E 3+(19008/175*a^4:ℝ) • W A E 5 := by
  have h3 : W (a • A) E 3 = a^2 • W A E 3 := W_scale_base A E a 2
  have h5 : W (a • A) E 5 = a^4 • W A E 5 := W_scale_base A E a 4
  rw [W_one,h3,h5]
  simp only [smul_smul]
#print axioms W_zero
#print axioms W_one
#print axioms W_two
#print axioms W_step
#print axioms W_rec
#print axioms W_linear_add
#print axioms W_linear_smul
#print axioms W_zero_direction
#print axioms W_commuting
#print axioms W_cubic
#print axioms W_quintic
#print axioms P_zero
#print axioms J_zero
#print axioms J_step
#print axioms J_direction_add
#print axioms J_direction_scale
#print axioms J_coefficient_add
#print axioms J_coefficient_scale
#print axioms J_constant_annihilates
#print axioms J_linear
#print axioms W_scale_base
#print axioms odd_degree_scale
#print axioms inverse_Langevin_cubic_transfer
#print axioms inverse_Langevin_quintic_transfer
#print axioms residual_fifth_order
end Manuscript17.Dec17MarkedPolynomial
