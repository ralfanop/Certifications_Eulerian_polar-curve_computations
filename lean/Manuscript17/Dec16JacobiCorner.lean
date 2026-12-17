import Mathlib
noncomputable section
namespace Manuscript17.Dec16JacobiCorner
open Finset Matrix
/-! Corollary prop:Jacobi-cycle-closure and Proposition prop:ext-basis.
Actual finite Jacobi entries and one-corner closure. A support/pivot
induction for powers applied to the last coordinate is included.
The standard cyclic-matrix classification and classical Jacobi determinant
recurrence are not reproved. -/
def J {n : ℕ} (a b : Fin (n+2) → ℂ) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  fun i j => if i=j then a i else if j.val=i.val+1 then b i
    else if i.val=j.val+1 then b j else 0
def corner {n : ℕ} (c : ℂ) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  fun i j => if i.val=n+1 ∧ j.val=0 then c else 0
def closed {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ) := J a b + corner c

theorem J_diag {n : ℕ} (a b : Fin (n+2) → ℂ) (i : Fin (n+2)) :
    J a b i i=a i := by simp [J]
theorem J_upper {n : ℕ} (a b : Fin (n+2) → ℂ) (i j : Fin (n+2))
    (h : j.val=i.val+1) : J a b i j=b i := by
  have hn : i ≠ j := by intro he; subst j; omega
  simp [J,hn,h]
theorem J_lower {n : ℕ} (a b : Fin (n+2) → ℂ) (i j : Fin (n+2))
    (h : i.val=j.val+1) : J a b i j=b j := by
  have hn : i ≠ j := by intro he; subst j; omega
  have hh : j.val ≠ i.val+1 := by omega
  unfold J
  rw [if_neg hn,if_neg hh,if_pos h]
theorem J_off_band {n : ℕ} (a b : Fin (n+2) → ℂ) (i j : Fin (n+2))
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) : J a b i j=0 := by
  have hn : i ≠ j := by intro he; subst j; omega
  have h₁ : j.val ≠ i.val+1 := by omega
  have h₂ : i.val ≠ j.val+1 := by omega
  simp [J,hn,h₁,h₂]
theorem J_symmetric {n : ℕ} (a b : Fin (n+2) → ℂ) : (J a b)ᵀ=J a b := by
  ext i j
  change J a b j i=J a b i j
  by_cases h : i=j
  · subst j; rfl
  · by_cases h₁ : j.val=i.val+1
    · rw [J_lower a b j i h₁,J_upper a b i j h₁]
    · by_cases h₂ : i.val=j.val+1
      · rw [J_upper a b j i h₂,J_lower a b i j h₂]
      · simp [J,h,Ne.symm h,h₁,h₂]
theorem corner_diag {n : ℕ} (c : ℂ) (i : Fin (n+2)) :
    corner c i i=0 := by
  have h : ¬(i.val=n+1 ∧ i.val=0) := by omega
  unfold corner
  rw [if_neg h]
theorem corner_at_last_first (n : ℕ) (c : ℂ) :
    corner c (Fin.last (n+1)) 0=c := by simp [corner]
theorem corner_upper_zero {n : ℕ} (c : ℂ) (i j : Fin (n+2))
    (h : i.val < j.val) : corner c i j=0 := by
  have hn : ¬(i.val=n+1 ∧ j.val=0) := by omega
  unfold corner
  rw [if_neg hn]
theorem closed_diag {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ) (i : Fin (n+2)) :
    closed a b c i i=a i := by simp [closed,J_diag,corner_diag]
theorem closed_upper {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ) (i j : Fin (n+2))
    (h : j.val=i.val+1) : closed a b c i j=b i := by
  change J a b i j+corner c i j=b i
  rw [J_upper a b i j h,corner_upper_zero c i j (by omega),add_zero]
theorem closed_hessenberg {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ) (i j : Fin (n+2))
    (h : i.val+1 < j.val) : closed a b c i j=0 := by
  change J a b i j+corner c i j=0
  rw [J_off_band a b i j (Or.inl h),corner_upper_zero c i j (by omega),add_zero]

def seed (n : ℕ) : Fin (n+2) → ℂ := fun i => if i=Fin.last (n+1) then 1 else 0
def reaches {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) : ℕ → Fin (n+2) → ℂ
  | 0 => seed n
  | k+1 => A *ᵥ reaches A k

theorem seed_support (n : ℕ) (i : Fin (n+2)) (h : i.val < n+1) : seed n i=0 := by
  have hn : i ≠ Fin.last (n+1) := by
    intro he
    subst i
    simpa using h
  simp [seed,hn]
theorem seed_pivot (n : ℕ) : seed n (Fin.last (n+1))=1 := by simp [seed]
theorem reach_support {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hA : ∀ i j, i.val+1 < j.val → A i j=0) (k : ℕ) (i : Fin (n+2))
    (hi : i.val+k<n+1) : reaches A k i=0 := by
  induction k generalizing i with
  | zero =>
    exact seed_support n i (by omega)
  | succ k ih =>
    simp only [reaches,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : i.val+1<j.val
    · rw [hA i j h,zero_mul]
    · rw [ih j (by omega),mul_zero]
theorem reach_pivot_step {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hA : ∀ i j, i.val+1 < j.val → A i j=0)
    (k : ℕ) (i j : Fin (n+2)) (hij : j.val=i.val+1)
    (hk : i.val+k+1=n+1) :
    reaches A (k+1) i=A i j*reaches A k j := by
  simp only [reaches,Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single j]
  · intro u hu hne
    have hn : u.val≠j.val := fun h => hne (Fin.ext h)
    by_cases h : i.val+1<u.val
    · rw [hA i u h,zero_mul]
    · rw [reach_support A hA k u (by omega),mul_zero]
  · simp
theorem reach_closed_support {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ)
    (k : ℕ) (i : Fin (n+2)) (hi : i.val+k<n+1) :
    reaches (closed a b c) k i=0 :=
  reach_support _ (closed_hessenberg a b c) k i hi
theorem reach_closed_pivot_step {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ)
    (k : ℕ) (i j : Fin (n+2)) (hij : j.val=i.val+1) (hk : i.val+k+1=n+1) :
    reaches (closed a b c) (k+1) i=b i*reaches (closed a b c) k j := by
  rw [reach_pivot_step _ (closed_hessenberg a b c) k i j hij hk,closed_upper a b c i j hij]
theorem reach_pivot_nonzero {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ)
    (hb : ∀ i : Fin (n+2), i.val<n+1 → b i≠0)
    (k : ℕ) (i : Fin (n+2)) (hi : i.val+k=n+1) :
    reaches (closed a b c) k i≠0 := by
  induction k generalizing i with
  | zero =>
    have he : i=Fin.last (n+1) := Fin.ext (by simpa using hi)
    subst i
    simp [reaches,seed]
  | succ k ih =>
    let j : Fin (n+2) := ⟨i.val+1,by omega⟩
    rw [reach_closed_pivot_step a b c k i j rfl (by omega)]
    exact mul_ne_zero (hb i (by omega)) (ih j (by dsimp [j]; omega))

theorem reaches_eq_pow_mulVec {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (k : ℕ) :
    reaches A k=(A^k)*ᵥ seed n := by
  induction k with
  | zero => simp [reaches]
  | succ k ih =>
    rw [reaches,ih,pow_succ',Matrix.mulVec_mulVec]
theorem trace_closed {n : ℕ} (a b : Fin (n+2) → ℂ) (c : ℂ) :
    Matrix.trace (closed a b c)=∑ i,a i := by
  change (∑ i, closed a b c i i) = ∑ i, a i
  simp_rw [closed_diag]

theorem trace_square_formula {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
    Matrix.trace (A*A)=∑ i,∑ j,A i j*A j i := by
  simp [Matrix.trace,Matrix.mul_apply]

theorem trace_square_J {n : ℕ} (a b : Fin (n+2) → ℂ) :
    Matrix.trace (J a b * J a b)=∑ i,∑ j,(J a b i j)^2 := by
  rw [trace_square_formula]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hs := congrFun (congrFun (J_symmetric a b) i) j
  change J a b j i=J a b i j at hs
  rw [hs,pow_two]

theorem corner_weight_product (n : ℕ) (w : ℂ) (b : ℕ → ℂ)
    (h : ∏ j ∈ range (n+1), b j ≠ 0) :
    (w/(∏ j ∈ range (n+1),b j))*(∏ j ∈ range (n+1),b j)=w := by
  field_simp [h]
theorem directed_cheb_corner_weight (n : ℕ) (w : ℂ) (q : ℂ) (hq : q^2=2) (hn : q≠0) :
    (w/q)*(1/q)*(1/2:ℂ)^n=w/(2:ℂ)^(n+1) := by
  rw [pow_succ,div_pow]
  field_simp [hn]
  linear_combination -w*hq
theorem localisation_noninvariance_example :
    (Complex.I:ℂ)^3*4-3*Complex.I= -7*Complex.I := by
  linear_combination (4*Complex.I)*Complex.I_sq
#print axioms J_diag
#print axioms J_upper
#print axioms J_lower
#print axioms J_off_band
#print axioms J_symmetric
#print axioms corner_diag
#print axioms corner_at_last_first
#print axioms corner_upper_zero
#print axioms closed_diag
#print axioms closed_upper
#print axioms closed_hessenberg
#print axioms seed_support
#print axioms seed_pivot
#print axioms reach_support
#print axioms reach_pivot_step
#print axioms reach_closed_support
#print axioms reach_closed_pivot_step
#print axioms reach_pivot_nonzero
#print axioms reaches_eq_pow_mulVec
#print axioms trace_closed
#print axioms trace_square_formula
#print axioms trace_square_J
#print axioms corner_weight_product
#print axioms directed_cheb_corner_weight
#print axioms localisation_noninvariance_example
end Manuscript17.Dec16JacobiCorner
