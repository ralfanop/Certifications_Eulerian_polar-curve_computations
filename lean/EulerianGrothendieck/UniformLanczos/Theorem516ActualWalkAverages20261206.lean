import UniformLanczos.Theorem516WalkMoments20261206

noncomputable section
open Finset
open UniformLanczos.Theorem516WalkMoments20261206

namespace UniformLanczos.Theorem516ActualWalkAverages20261206

/-- The actual nearest-neighbour increment words with fixed displacement.
The uniform average is over the entire finite set, not an assumed moment model. -/
def step (b : Bool) : ℝ := if b then 1 else -1

def Walk (n : ℕ) (d : ℝ) :=
  {w : Fin n → Bool // (∑ i, step (w i)) = d}

instance (n : ℕ) (d : ℝ) : Fintype (Walk n d) := by
  classical
  unfold Walk
  exact Fintype.ofFinite _

def increment {n : ℕ} {d : ℝ} (w : Walk n d) (i : Fin n) : ℝ :=
  step (w.val i)

def average {n : ℕ} {d : ℝ} (f : Walk n d → ℝ) : ℝ :=
  (∑ w, f w) / (Fintype.card (Walk n d) : ℝ)

theorem increment_sum {n : ℕ} {d : ℝ} (w : Walk n d) :
    (∑ i, increment w i) = d := w.property

theorem increment_square {n : ℕ} {d : ℝ} (w : Walk n d) (i : Fin n) :
    increment w i * increment w i = 1 := by
  unfold increment step
  cases w.val i <;> norm_num

theorem average_const {n : ℕ} {d : ℝ} [Nonempty (Walk n d)] (a : ℝ) :
    average (fun _ : Walk n d => a) = a := by
  have h : (Fintype.card (Walk n d) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Walk n d)).ne'
  unfold average
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ a h

theorem average_sum {n : ℕ} {d : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → Walk n d → ℝ) :
    average (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, average (f i) := by
  unfold average
  rw [Finset.sum_comm,Finset.sum_div]

theorem average_mul_left {n : ℕ} {d : ℝ} (a : ℝ) (f : Walk n d → ℝ) :
    average (fun w => a * f w) = a * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Reindexing a word by a permutation preserves the actual endpoint. -/
def reindex {n : ℕ} {d : ℝ} (e : Equiv.Perm (Fin n)) :
    Walk n d ≃ Walk n d where
  toFun w := ⟨fun i => w.val (e i), by
    calc
      (∑ i, step (w.val (e i))) = ∑ i, step (w.val i) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = d := w.property⟩
  invFun w := ⟨fun i => w.val (e.symm i), by
    calc
      (∑ i, step (w.val (e.symm i))) = ∑ i, step (w.val i) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = d := w.property⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change w.val (e (e.symm i)) = w.val i
    rw [e.apply_symm_apply]
  right_inv w := by
    apply Subtype.ext
    funext i
    change w.val (e.symm (e i)) = w.val i
    rw [e.symm_apply_apply]

theorem average_reindex {n : ℕ} {d : ℝ} (e : Equiv.Perm (Fin n))
    (f : Walk n d → ℝ) :
    average (fun w => f (reindex e w)) = average f := by
  unfold average
  congr 1
  exact Fintype.sum_equiv (reindex e) _ _ (fun _ => rfl)

theorem first_moment_equal {n : ℕ} {d : ℝ} (i j : Fin n) :
    average (fun w : Walk n d => increment w i) =
      average (fun w : Walk n d => increment w j) := by
  have h := average_reindex (Equiv.swap i j)
    (fun w : Walk n d => increment w i)
  change average (fun w : Walk n d => step (w.val (Equiv.swap i j i))) =
    average (fun w => increment w i) at h
  rw [Equiv.swap_apply_left] at h
  exact h.symm

theorem pair_moment_equal {n : ℕ} {d : ℝ} {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) :
    average (fun w : Walk n d => increment w i * increment w j) =
      average (fun w : Walk n d => increment w k * increment w l) := by
  let e₁ : Equiv.Perm (Fin n) := Equiv.swap i k
  have h₁ : e₁ i = k := Equiv.swap_apply_left i k
  have h₂ : e₁ j ≠ k := by
    intro he
    apply hij
    exact e₁.injective (h₁.trans he.symm)
  let e₂ : Equiv.Perm (Fin n) := Equiv.swap (e₁ j) l
  let e := e₁.trans e₂
  have hei : e i = k := by
    change e₂ (e₁ i) = k
    rw [h₁]
    exact Equiv.swap_apply_of_ne_of_ne h₂.symm hkl
  have hej : e j = l := Equiv.swap_apply_left (e₁ j) l
  have h := average_reindex e
    (fun w : Walk n d => increment w i * increment w j)
  change average (fun w : Walk n d => step (w.val (e i)) * step (w.val (e j))) =
    average (fun w => increment w i * increment w j) at h
  rw [hei,hej] at h
  exact h.symm

/-- The actual uniform mean of each increment, including the one-step case. -/
theorem actual_first_moment {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (i : Fin n) :
    average (fun w : Walk n d => increment w i) = d/(n:ℝ) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have h : (∑ j : Fin n, average (fun w : Walk n d => increment w j)) = d := by
    rw [← average_sum]
    simp_rw [increment_sum]
    exact average_const d
  have hc : (∑ j : Fin n, average (fun w : Walk n d => increment w j)) =
      (n:ℝ)*average (fun w : Walk n d => increment w i) := by
    calc
      _ = ∑ _j : Fin n, average (fun w : Walk n d => increment w i) := by
        apply Finset.sum_congr rfl
        intro j _
        exact first_moment_equal j i
      _ = _ := by simp [nsmul_eq_mul]
  rw [hc] at h
  apply (eq_div_iff hn).2
  linarith [h]

/-- The off-diagonal moment of the actual conditional walk ensemble.
It is derived from its exact total displacement and permutation symmetry. -/
theorem actual_pair_moment {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    {i j : Fin n} (hn : 1 < n) (hij : i ≠ j) :
    average (fun w : Walk n d => increment w i * increment w j) =
      rawPair (n:ℝ) d := by
  classical
  let a := average (fun w : Walk n d => increment w i * increment w j)
  have h : (∑ k : Fin n, average
      (fun w : Walk n d => increment w i * increment w k)) =
      d*(d/(n:ℝ)) := by
    rw [← average_sum]
    have he : (fun w : Walk n d => ∑ k : Fin n, increment w i * increment w k) =
        (fun w => d * increment w i) := by
      funext w
      rw [← Finset.mul_sum, increment_sum, mul_comm]
    rw [he,average_mul_left,actual_first_moment i]
  have hs : (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      average (fun w : Walk n d => increment w i * increment w k)) =
      ((n-1:ℕ):ℝ)*a := by
    calc
      _ = ∑ _k ∈ (Finset.univ : Finset (Fin n)).erase i, a := by
        apply Finset.sum_congr rfl
        intro k hk
        exact pair_moment_equal (Finset.mem_erase.mp hk).1.symm hij
      _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul]
  have hd : average (fun w : Walk n d => increment w i * increment w i) = 1 := by
    simp_rw [increment_square]
    exact average_const 1
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => average (fun w : Walk n d => increment w i * increment w k))
    (Finset.mem_univ i)
  change (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i,
    average (fun w : Walk n d => increment w i * increment w k)) +
    average (fun w : Walk n d => increment w i * increment w i) =
    (∑ k : Fin n, average (fun w : Walk n d => increment w i * increment w k)) at he
  rw [hs,hd,h] at he
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega : 1≤n)] at he
  simp only [Nat.cast_one] at he
  change a = rawPair (n:ℝ) d
  unfold rawPair
  apply (eq_div_iff (mul_ne_zero hn0 hn1)).2
  field_simp [hn0] at he
  nlinarith [he]

end UniformLanczos.Theorem516ActualWalkAverages20261206
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.increment_sum
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.increment_square
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.average_const
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.average_sum
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.average_mul_left
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.average_reindex
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.first_moment_equal
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.pair_moment_equal
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.actual_first_moment
#print axioms UniformLanczos.Theorem516ActualWalkAverages20261206.actual_pair_moment
