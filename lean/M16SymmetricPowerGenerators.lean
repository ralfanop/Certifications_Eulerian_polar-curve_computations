import Mathlib

/-! M16: coefficient realization of the homogeneous degree-n binary
polynomial module. The basis coefficient k represents z^(n-k) w^k.
The three infinitesimal generators are explicit linear maps, including
both boundary coefficients. The Casimir identity is proved on the
coefficient module, not assumed from an abstract spin decomposition.
Integration of these infinitesimal actions to SU(2) matrix coefficients
and the geometric Haar-space identification are distinct obligations. -/

noncomputable section
namespace M16SymmetricPowerGenerators

abbrev Seq := ℕ → ℂ

def degreeSpace (n : ℕ) : Submodule ℂ Seq where
  carrier := {v | ∀ k : ℕ, n < k → v k = 0}
  zero_mem' := by
    intro k hk
    rfl
  add_mem' := by
    intro u v hu hv k hk
    change u k + v k = 0
    rw [hu k hk,hv k hk,add_zero]
  smul_mem' := by
    intro a v hv k hk
    change a * v k = 0
    rw [hv k hk,mul_zero]

def raising : Seq →ₗ[ℂ] Seq where
  toFun v k := ((k:ℂ)+1) * v (k+1)
  map_add' u v := by
    funext k
    change ((k:ℂ)+1) * (u (k+1)+v (k+1)) = _
    simp only [Pi.add_apply]
    ring
  map_smul' a v := by
    funext k
    change ((k:ℂ)+1) * (a*v (k+1)) = a*(((k:ℂ)+1)*v (k+1))
    ring

def loweringValue (n : ℕ) (v : Seq) : Seq
  | 0 => 0
  | k+1 => ((n:ℂ)-(k:ℂ)) * v k

def lowering (n : ℕ) : Seq →ₗ[ℂ] Seq where
  toFun := loweringValue n
  map_add' u v := by
    funext k
    cases k with
    | zero => simp [loweringValue]
    | succ k =>
      simp [loweringValue] <;> ring
  map_smul' a v := by
    funext k
    cases k with
    | zero => simp [loweringValue]
    | succ k =>
      simp [loweringValue,smul_eq_mul] <;> ring

def weight (n : ℕ) : Seq →ₗ[ℂ] Seq where
  toFun v k := ((n:ℂ)-2*(k:ℂ))*v k
  map_add' u v := by
    funext k
    simp only [Pi.add_apply]
    ring
  map_smul' a v := by
    funext k
    change ((n:ℂ)-2*(k:ℂ))*(a*v k) = a*(((n:ℂ)-2*(k:ℂ))*v k)
    ring

@[simp] theorem raising_apply (v : Seq) (k : ℕ) :
    raising v k = ((k:ℂ)+1)*v (k+1) := rfl

@[simp] theorem lowering_zero (n : ℕ) (v : Seq) :
    lowering n v 0 = 0 := rfl

@[simp] theorem lowering_succ (n : ℕ) (v : Seq) (k : ℕ) :
    lowering n v (k+1) = ((n:ℂ)-(k:ℂ))*v k := rfl

@[simp] theorem weight_apply (n : ℕ) (v : Seq) (k : ℕ) :
    weight n v k = ((n:ℂ)-2*(k:ℂ))*v k := rfl

theorem raising_preserves (n : ℕ) (v : Seq) (hv : v ∈ degreeSpace n) :
    raising v ∈ degreeSpace n := by
  intro k hk
  rw [raising_apply,hv (k+1) (by omega),mul_zero]

theorem lowering_preserves (n : ℕ) (v : Seq) (hv : v ∈ degreeSpace n) :
    lowering n v ∈ degreeSpace n := by
  intro k hk
  cases k with
  | zero => exact lowering_zero n v
  | succ k =>
    rw [lowering_succ]
    by_cases he : k=n
    · subst k
      rw [sub_self,zero_mul]
    · rw [hv k (by omega),mul_zero]

theorem weight_preserves (n : ℕ) (v : Seq) (hv : v ∈ degreeSpace n) :
    weight n v ∈ degreeSpace n := by
  intro k hk
  rw [weight_apply,hv k hk,mul_zero]

/-- The actual finite coefficient space, with no imposed relation
among the n+1 coefficients. -/
def finiteCoefficients (n : ℕ) : degreeSpace n ≃ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun v k := v.val k.val
  invFun a := ⟨fun k => if h : k<n+1 then a ⟨k,h⟩ else 0,by
    intro k hk
    have hn : ¬ k<n+1 := by omega
    simp [hn]⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    change (if h : k<n+1 then v.val k else 0) = v.val k
    split
    · rfl
    · symm
      exact v.property k (by omega)
  right_inv a := by
    funext k
    change (if h : k.val<n+1 then a ⟨k.val,h⟩ else 0) = a k
    simp [k.isLt]
  map_add' u v := rfl
  map_smul' a v := rfl

theorem degree_finrank (n : ℕ) :
    Module.finrank ℂ (degreeSpace n) = n+1 := by
  calc
    _ = Module.finrank ℂ (Fin (n+1) → ℂ) := (finiteCoefficients n).finrank_eq
    _ = n+1 := by simp

/-- Chevalley commutator [E,F]=H with the highest/lowest boundaries. -/
theorem commutator_ef (n : ℕ) (v : Seq) :
    raising (lowering n v)-lowering n (raising v) = weight n v := by
  funext k
  cases k with
  | zero =>
    simp [Pi.sub_apply]
  | succ k =>
    simp [Pi.sub_apply,Nat.cast_succ] <;> ring

theorem commutator_he (n : ℕ) (v : Seq) :
    weight n (raising v)-raising (weight n v) = (2:ℂ) • raising v := by
  funext k
  simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add] <;> ring

theorem commutator_hf (n : ℕ) (v : Seq) :
    weight n (lowering n v)-lowering n (weight n v) = (-2:ℂ) • lowering n v := by
  funext k
  cases k with
  | zero => simp
  | succ k =>
    simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ] <;> ring

/-- Casimir H²+2(EF+FE), in the normalization of the round unit S³. -/
theorem orbital_casimir (n : ℕ) (v : Seq) :
    weight n (weight n v) +
      (2:ℂ) • (raising (lowering n v)+lowering n (raising v)) =
      ((n:ℂ)*((n:ℂ)+2)) • v := by
  funext k
  cases k with
  | zero =>
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  | succ k =>
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_succ] <;> ring

def monomial (k : ℕ) : Seq := fun j => if j=k then 1 else 0

theorem monomial_mem (n k : ℕ) (hk : k≤n) :
    monomial k ∈ degreeSpace n := by
  intro j hj
  have hne : j≠k := by omega
  simp [monomial,hne]

theorem monomial_nonzero (k : ℕ) : monomial k ≠ 0 := by
  intro h
  have h' := congrFun h k
  simpa [monomial] using h'

theorem monomial_weight (n k : ℕ) :
    weight n (monomial k) = ((n:ℂ)-2*(k:ℂ)) • monomial k := by
  funext j
  by_cases h : j=k
  · subst j
    simp [monomial,Pi.smul_apply,smul_eq_mul]
  · simp [monomial,h,Pi.smul_apply,smul_eq_mul]

theorem monomial_raising_zero : raising (monomial 0) = 0 := by
  funext j
  have h : j+1≠0 := by omega
  simp [monomial,h]

theorem monomial_raising (k : ℕ) :
    raising (monomial (k+1)) = ((k:ℂ)+1) • monomial k := by
  funext j
  by_cases h : j=k
  · subst j
    simp [monomial,Pi.smul_apply,smul_eq_mul]
  · have h' : j+1≠k+1 := by omega
    simp [monomial,h,h',Pi.smul_apply,smul_eq_mul]

theorem monomial_lowering (n k : ℕ) :
    lowering n (monomial k) = ((n:ℂ)-(k:ℂ)) • monomial (k+1) := by
  funext j
  cases j with
  | zero =>
    have h : 0≠k+1 := by omega
    simp [monomial,h,Pi.smul_apply,smul_eq_mul]
  | succ j =>
    by_cases h : j=k
    · subst j
      simp [monomial,Pi.smul_apply,smul_eq_mul]
    · have h' : j+1≠k+1 := by omega
      simp [monomial,h,h',Pi.smul_apply,smul_eq_mul]

theorem monomial_lowering_top (n : ℕ) :
    lowering n (monomial n) = 0 := by
  rw [monomial_lowering,sub_self,zero_smul]

#print axioms raising_apply
#print axioms lowering_zero
#print axioms lowering_succ
#print axioms weight_apply
#print axioms raising_preserves
#print axioms lowering_preserves
#print axioms weight_preserves
#print axioms finiteCoefficients
#print axioms degree_finrank
#print axioms commutator_ef
#print axioms commutator_he
#print axioms commutator_hf
#print axioms orbital_casimir
#print axioms monomial_mem
#print axioms monomial_nonzero
#print axioms monomial_weight
#print axioms monomial_raising_zero
#print axioms monomial_raising
#print axioms monomial_lowering
#print axioms monomial_lowering_top
end M16SymmetricPowerGenerators
