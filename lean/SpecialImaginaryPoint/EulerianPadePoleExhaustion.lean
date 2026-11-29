import SpecialImaginaryPoint.EulerianPadeChebyshevPoles
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Exhaustion, simplicity, and exact degree of all continuant poles.
The multiset equality proves multiplicities as well as absence of additional
real zeros. Base change to ℂ gives absence of any nonreal zeros. -/
namespace M14.EulerianSpin
noncomputable section
open Polynomial

theorem continuant_eval_zero (n : ℕ) : contEval 0 n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact contEval_zero 0
  | one => exact contEval_one 0
  | more n ih ih' => rw [contEval_rec,ih,ih']; ring

theorem continuant_ne_zero (n : ℕ) : continuant n ≠ 0 := by
  intro h
  have he := continuant_eval_zero n
  simp [contEval,h] at he

theorem continuant_degree_upper (n : ℕ) : (continuant n).natDegree ≤ n/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [continuant]
  | one => simp [continuant]
  | more n ih ih' =>
    change (continuant (n+1)+X*continuant n).natDegree ≤ (n+2)/2
    apply le_trans (natDegree_add_le _ _)
    rw [natDegree_X_mul (continuant_ne_zero n)]
    omega

def poleIndices (n : ℕ) : Finset ℕ :=
  (Finset.range ((n+1)/2)).image Nat.succ

theorem poleIndices_card (n : ℕ) : (poleIndices n).card = (n+1)/2 := by
  unfold poleIndices
  rw [Finset.card_image_of_injective _ Nat.succ_injective,Finset.card_range]

theorem poleIndices_mem (n k : ℕ) :
    k ∈ poleIndices n ↔ 0 < k ∧ 2*k < n+2 := by
  simp only [poleIndices,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    refine ⟨k-1,by omega,by omega⟩

theorem poleAngle_range (n k : ℕ) (hk : k ∈ poleIndices n) :
    (k:ℝ)*Real.pi/((n:ℝ)+2) ∈ Set.Ioo (0:ℝ) (Real.pi/2) := by
  have h := (poleIndices_mem n k).mp hk
  have hk' : 2*(k:ℝ) < (n:ℝ)+2 := by exact_mod_cast h.2
  constructor
  · have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast h.1
    positivity
  · apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < (n:ℝ)+2-2*k by linarith)]

theorem pole_strictAnti (n k l : ℕ) (hk : k ∈ poleIndices n)
    (hl : l ∈ poleIndices n) (hkl : k < l) :
    padePole n l < padePole n k := by
  let t := (k:ℝ)*Real.pi/((n:ℝ)+2)
  let u := (l:ℝ)*Real.pi/((n:ℝ)+2)
  have ht : t ∈ Set.Ioo (0:ℝ) (Real.pi/2) := poleAngle_range n k hk
  have hu : u ∈ Set.Ioo (0:ℝ) (Real.pi/2) := poleAngle_range n l hl
  have htu : t < u := by
    dsimp [t,u]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hkl) Real.pi_pos) (by positivity)
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1,Real.pi_pos],hu.2⟩
  have hc : Real.cos u < Real.cos t :=
    Real.strictAntiOn_cos ⟨ht.1.le,by linarith [ht.2,Real.pi_pos]⟩
      ⟨hu.1.le,by linarith [hu.2,Real.pi_pos]⟩ htu
  have hs : Real.cos u^2 < Real.cos t^2 := by
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < Real.cos t+Real.cos u by positivity)]
  change -1/(Real.cos u)^2 < -1/(Real.cos t)^2
  have hd : 1/(Real.cos t)^2 < 1/(Real.cos u)^2 :=
    (div_lt_div_iff₀ (pow_pos hct _) (pow_pos hcu _)).2 (by linarith)
  simpa only [neg_div] using (neg_lt_neg hd)

def poleRootSet (n : ℕ) : Finset ℝ :=
  (poleIndices n).image (fun k => padePole n k/4)

theorem poleRootSet_card (n : ℕ) : (poleRootSet n).card = (n+1)/2 := by
  unfold poleRootSet
  rw [Finset.card_image_of_injOn]
  · exact poleIndices_card n
  · intro k hk l hl he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := pole_strictAnti n k l hk hl h
      linarith
    · have hh := pole_strictAnti n l k hl hk h
      linarith

theorem continuant_roots_exact (n : ℕ) :
    (continuant (n+1)).roots = (poleRootSet n).val := by
  apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have h := (poleIndices_mem n k).mp hk
    exact padePole_zero n k h.1 h.2
  · rw [poleRootSet_card]
    exact continuant_degree_upper (n+1)
  · exact continuant_ne_zero _

theorem continuant_degree_exact (n : ℕ) : (continuant n).natDegree = n/2 := by
  cases n with
  | zero => simp [continuant]
  | succ n =>
    apply le_antisymm (continuant_degree_upper _)
    have h := Polynomial.card_roots' (continuant (n+1))
    rw [continuant_roots_exact,Finset.card_val,poleRootSet_card] at h
    exact h

theorem pade_poles_exhaustive_real (n : ℕ) (s : ℝ) :
    contEval (s/4) (n+1)=0 ↔
      ∃ k : ℕ, 0 < k ∧ 2*k < n+2 ∧ s=padePole n k := by
  change (continuant (n+1)).eval (s/4)=0 ↔ _
  rw [← Polynomial.IsRoot.def,← Polynomial.mem_roots (continuant_ne_zero _),
    continuant_roots_exact]
  change s/4 ∈ poleRootSet n ↔ _
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    have hh := (poleIndices_mem n k).mp hk
    exact ⟨k,hh.1,hh.2,by linarith⟩
  · rintro ⟨k,hk,hk',rfl⟩
    exact Finset.mem_image.mpr ⟨k,(poleIndices_mem n k).mpr ⟨hk,hk'⟩,rfl⟩

theorem continuant_roots_complex (n : ℕ) :
    ((continuant (n+1)).map (algebraMap ℝ ℂ)).roots =
      ((poleRootSet n).val.map (algebraMap ℝ ℂ)) := by
  have hc : (continuant (n+1)).roots.card = (continuant (n+1)).natDegree := by
    rw [continuant_roots_exact,Finset.card_val,poleRootSet_card,continuant_degree_exact]
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (FaithfulSMul.algebraMap_injective ℝ ℂ) hc,continuant_roots_exact]

theorem continuant_roots_simple (n : ℕ) : (continuant (n+1)).roots.Nodup := by
  rw [continuant_roots_exact]
  exact (poleRootSet n).nodup

theorem pade_poles_exhaustive_complex (n : ℕ) (z : ℂ) :
    ((continuant (n+1)).map (algebraMap ℝ ℂ)).eval (z/4)=0 ↔
      ∃ k : ℕ, 0 < k ∧ 2*k < n+2 ∧ z=(padePole n k : ℂ) := by
  have hp : (continuant (n+1)).map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).mpr (continuant_ne_zero _)
  rw [← Polynomial.IsRoot.def,← Polynomial.mem_roots hp,continuant_roots_complex,Multiset.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    change x ∈ poleRootSet n at hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have hh := (poleIndices_mem n k).mp hk
    refine ⟨k,hh.1,hh.2,?_⟩
    push_cast at he
    linear_combination -4*he
  · rintro ⟨k,hk,hk',rfl⟩
    refine ⟨padePole n k/4,?_,by push_cast; rfl⟩
    change padePole n k/4 ∈ poleRootSet n
    exact Finset.mem_image.mpr ⟨k,(poleIndices_mem n k).mpr ⟨hk,hk'⟩,rfl⟩

#print axioms continuant_eval_zero
#print axioms continuant_ne_zero
#print axioms continuant_degree_upper
#print axioms poleIndices_card
#print axioms poleIndices_mem
#print axioms poleAngle_range
#print axioms pole_strictAnti
#print axioms poleRootSet_card
#print axioms continuant_roots_exact
#print axioms continuant_degree_exact
#print axioms pade_poles_exhaustive_real
#print axioms continuant_roots_complex
#print axioms continuant_roots_simple
#print axioms pade_poles_exhaustive_complex
end
end M14.EulerianSpin
