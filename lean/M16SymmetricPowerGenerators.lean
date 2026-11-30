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

/-- Removing an individual weight is an explicit polynomial operation in H. -/
def killWeight (n j : ℕ) (v : Seq) : Seq :=
  weight n v - ((n:ℂ)-2*(j:ℂ)) • v

theorem killWeight_apply (n j k : ℕ) (v : Seq) :
    killWeight n j v k = (2*((j:ℂ)-(k:ℂ)))*v k := by
  simp [killWeight,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def isolateWeights (n : ℕ) : List ℕ → Seq → Seq
  | [], v => v
  | j::js, v => killWeight n j (isolateWeights n js v)

theorem isolate_zero (n : ℕ) (js : List ℕ) (v : Seq) (k : ℕ)
    (hk : k ∈ js) : isolateWeights n js v k = 0 := by
  induction js with
  | nil => simp at hk
  | cons j js ih =>
    rw [isolateWeights,killWeight_apply]
    rcases List.mem_cons.mp hk with h | h
    · subst j
      simp
    · rw [ih h,mul_zero]

theorem isolate_nonzero (n : ℕ) (js : List ℕ) (v : Seq) (k : ℕ)
    (hk : k ∉ js) (hv : v k ≠ 0) : isolateWeights n js v k ≠ 0 := by
  induction js with
  | nil => exact hv
  | cons j js ih =>
    rw [isolateWeights,killWeight_apply]
    have hne : j ≠ k := by
      intro h
      subst j
      exact hk (by simp)
    have hcast : (j:ℂ) ≠ (k:ℂ) := by exact_mod_cast hne
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hcast))
      (ih (fun h => hk (List.mem_cons_of_mem j h)))

theorem isolate_mem (n : ℕ) (W : Submodule ℂ Seq)
    (hW : ∀ v ∈ W, weight n v ∈ W) (js : List ℕ) (v : Seq) (hv : v ∈ W) :
    isolateWeights n js v ∈ W := by
  induction js with
  | nil => exact hv
  | cons j js ih =>
    exact W.sub_mem (hW _ ih) (W.smul_mem _ ih)

theorem isolate_monomial (n k : ℕ) (W : Submodule ℂ Seq)
    (hsub : W ≤ degreeSpace n) (hW : ∀ v ∈ W, weight n v ∈ W)
    (v : Seq) (hv : v ∈ W) (hk : k ≤ n) (hnz : v k ≠ 0) :
    monomial k ∈ W := by
  classical
  let js := ((Finset.range (n+1)).erase k).toList
  let u := isolateWeights n js v
  have hu : u ∈ W := isolate_mem n W hW js v hv
  have hkjs : k ∉ js := by simp [js]
  have hn : u k ≠ 0 := isolate_nonzero n js v k hkjs hnz
  have hu_eq : u = (u k) • monomial k := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [monomial,Pi.smul_apply,smul_eq_mul]
    · have hz : u j = 0 := by
        by_cases h : j ≤ n
        · have hm : j ∈ js := by
            simp [js,hj,Finset.mem_range]
            omega
          exact isolate_zero n js v j hm
        · exact hsub hu j (by omega)
      simp [monomial,hj,hz,Pi.smul_apply,smul_eq_mul]
  have hu' : (u k) • monomial k ∈ W := by
    rw [← hu_eq]
    exact hu
  have hv' := W.smul_mem ((u k)⁻¹) hu'
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hv'
  exact hv'

theorem descend_monomial (W : Submodule ℂ Seq)
    (hW : ∀ v ∈ W, raising v ∈ W) (k : ℕ) :
    monomial k ∈ W → monomial 0 ∈ W := by
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hk
    have h := hW _ hk
    rw [monomial_raising] at h
    have hne : (k:ℂ)+1 ≠ 0 := by
      have hr : (k:ℝ)+1 ≠ 0 := by positivity
      exact_mod_cast hr
    have h' := W.smul_mem (((k:ℂ)+1)⁻¹) h
    rw [smul_smul,inv_mul_cancel₀ hne,one_smul] at h'
    exact ih h'

theorem ascend_monomial (n : ℕ) (W : Submodule ℂ Seq)
    (hW : ∀ v ∈ W, lowering n v ∈ W) (h0 : monomial 0 ∈ W) :
    ∀ k ≤ n, monomial k ∈ W := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have h := hW _ (ih (by omega))
    rw [monomial_lowering] at h
    have hcast : (n:ℂ) ≠ (k:ℂ) := by
      exact_mod_cast (show n ≠ k by omega)
    have h' := W.smul_mem (((n:ℂ)-(k:ℂ))⁻¹) h
    rw [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hcast),one_smul] at h'
    exact h'

theorem degree_expansion (n : ℕ) (v : Seq) (hv : v ∈ degreeSpace n) :
    v = ∑ k ∈ Finset.range (n+1), v k • monomial k := by
  classical
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j ≤ n
  · have hm : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j]
    · simp [monomial,Pi.smul_apply,smul_eq_mul]
    · intro k _ hne
      have hne' : j ≠ k := Ne.symm hne
      simp [monomial,hne',Pi.smul_apply,smul_eq_mul]
    · exact fun h => (h hm).elim
  · rw [hv j (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : j ≠ k := by
      have h := Finset.mem_range.mp hk
      omega
    simp [monomial,hne,Pi.smul_apply,smul_eq_mul]

/-- Irreducibility at the Lie algebra level: a nonzero invariant subspace
of the finite degree module equals the entire module. The proof isolates
a weight vector, lowers/raises along the weight chain and spans by the
actual monomial basis. -/
theorem degree_irreducible (n : ℕ) (W : Submodule ℂ Seq)
    (hsub : W ≤ degreeSpace n) (hne : W ≠ ⊥)
    (hH : ∀ v ∈ W, weight n v ∈ W)
    (hE : ∀ v ∈ W, raising v ∈ W)
    (hF : ∀ v ∈ W, lowering n v ∈ W) : W = degreeSpace n := by
  classical
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra! h
    apply hne
    apply le_antisymm ?_ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    exact h v hv
  obtain ⟨v,hv,hvne⟩ := hex
  have hk : ∃ k : ℕ, v k ≠ 0 := by
    by_contra! h
    apply hvne
    funext k
    exact h k
  obtain ⟨k,hk⟩ := hk
  have hk' : k ≤ n := by
    by_contra! h
    exact hk (hsub hv k h)
  have hm := isolate_monomial n k W hsub hH v hv hk' hk
  have hz := descend_monomial W hE k hm
  have hall := ascend_monomial n W hF hz
  apply le_antisymm hsub
  intro w hw
  rw [degree_expansion n w hw]
  exact W.sum_mem (fun i hi => W.smul_mem _ (hall i (by
    have h := Finset.mem_range.mp hi
    omega)))

#print axioms killWeight_apply
#print axioms isolate_zero
#print axioms isolate_nonzero
#print axioms isolate_mem
#print axioms isolate_monomial
#print axioms descend_monomial
#print axioms ascend_monomial
#print axioms degree_expansion
#print axioms degree_irreducible

end M16SymmetricPowerGenerators
