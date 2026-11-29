import Mathlib
import Manuscript17.OriginalJordanChains20261128

noncomputable section
namespace Manuscript17.GlobalJordanBasis

open Matrix Polynomial Module.End
open Manuscript17.StrongCycleJordan Manuscript17.OriginalJordanChains

/-- The actual vectors in a length-two chain belong to the maximal
generalized eigenspace and are independent there. -/
theorem chain_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (z : ℂ) (x y : V)
    (hx : x ≠ 0) (he : f x = z • x) (hy : f y = z • y + x) :
    ∃ X Y : f.maxGenEigenspace z,
      (X : V) = x ∧ (Y : V) = y ∧ LinearIndependent ℂ ![X,Y] := by
  classical
  let D : Module.End ℂ V := f - z • 1
  have hDx : D x = 0 := by simp [D, he]
  have hDy : D y = x := by simp [D, hy, add_comm]
  have hxG : x ∈ f.maxGenEigenspace z :=
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr he)
  have hyG : y ∈ f.maxGenEigenspace z := by
    apply (Module.End.mem_maxGenEigenspace f z y).mpr
    refine ⟨2, ?_⟩
    change (D ^ 2) y = 0
    rw [pow_two]
    change D (D y) = 0
    rw [hDy, hDx]
  let X : f.maxGenEigenspace z := ⟨x,hxG⟩
  let Y : f.maxGenEigenspace z := ⟨y,hyG⟩
  refine ⟨X,Y,rfl,rfl,?_⟩
  rw [linearIndependent_fin2]
  change Y ≠ 0 ∧ ∀ a : ℂ, a • Y ≠ X
  constructor
  · intro h
    have h0 : y = 0 := congrArg Subtype.val h
    exact hx (by simpa [h0] using hDy.symm)
  · intro a h
    have h0 : a • y = x := congrArg Subtype.val h
    have h1 := congrArg D h0
    rw [map_smul, hDy, hDx] at h1
    have ha : a = 0 := (smul_eq_zero.mp h1).resolve_right hx
    exact hx (by simpa [ha] using h0.symm)

/-- In dimension at most one the generalized eigenspace is an eigenspace.
The proof uses an actual independent pair, not an assumed Jordan form. -/
theorem eigen_of_small_generalized {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (z : ℂ)
    (hd : Module.finrank ℂ (f.maxGenEigenspace z) ≤ 1)
    (v : f.maxGenEigenspace z) : f (v : V) = z • (v : V) := by
  by_contra h
  have hn : (v : V) ∉ f.eigenspace z :=
    fun hv => h (Module.End.mem_eigenspace_iff.mp hv)
  obtain ⟨x,y,hx,he,hy⟩ := chain_of_generalized_not_eigen f z v v.property hn
  obtain ⟨X,Y,_,_,hli⟩ := chain_pair f z x y hx he hy
  have hc := hli.fintype_card_le_finrank
  simp at hc
  omega

/-- A basis of the actual two-dimensional primary space consists of
the two vectors of the chain certified in #737. -/
theorem double_primary_basis (n : ℕ) (w z : ℂ)
    (hm : rootMultiplicity z (A n w).charpoly = 2) :
    ∃ b : Module.Basis (Fin 2) ℂ (Module.End.maxGenEigenspace (A n w).mulVecLin z),
      (A n w).mulVecLin (b 0 : Fin (n+2) → ℂ) = z • (b 0 : Fin (n+2) → ℂ) ∧
      (A n w).mulVecLin (b 1 : Fin (n+2) → ℂ) =
        z • (b 1 : Fin (n+2) → ℂ) + (b 0 : Fin (n+2) → ℂ) := by
  classical
  obtain ⟨x,y,hx,he,hy⟩ := double_root_chain n w z hm
  obtain ⟨X,Y,hX,hY,hli⟩ := chain_pair (A n w).mulVecLin z x y hx he hy
  have hc : Fintype.card (Fin 2) =
      Module.finrank ℂ (Module.End.maxGenEigenspace (A n w).mulVecLin z) := by
    rw [generalized_dimension, hm]
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hc
  have hb : (⇑b) = ![X,Y] := coe_basisOfLinearIndependentOfCardEqFinrank hli hc
  have h0 : (b 0 : Fin (n+2) → ℂ) = x := by rw [show b 0 = X by rw [hb]; rfl]; exact hX
  have h1 : (b 1 : Fin (n+2) → ℂ) = y := by rw [show b 1 = Y by rw [hb]; rfl]; exact hY
  exact ⟨b, by simpa only [h0] using he, by simpa only [h0,h1] using hy⟩

/-- Each primary space has a chain basis indexed by its multiplicity.
Zero-dimensional spaces contribute no indices. -/
theorem primary_basis (n : ℕ) (w z : ℂ) (d : ℕ)
    (hd : d = rootMultiplicity z (A n w).charpoly) :
    ∃ b : Module.Basis (Fin d) ℂ (Module.End.maxGenEigenspace (A n w).mulVecLin z),
      (∀ i : Fin d, i.val = 0 →
        (A n w).mulVecLin (b i : Fin (n+2) → ℂ) = z • (b i : Fin (n+2) → ℂ)) ∧
      (∀ i j : Fin d, j.val = i.val + 1 →
        (A n w).mulVecLin (b j : Fin (n+2) → ℂ) =
          z • (b j : Fin (n+2) → ℂ) + (b i : Fin (n+2) → ℂ)) := by
  classical
  have hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (A n w).mulVecLin z) = d :=
    (generalized_dimension n w z).trans hd.symm
  have hle : d ≤ 2 := hd.trans_le (algebraic_multiplicity_le_two n w z)
  interval_cases d
  · refine ⟨Module.finBasisOfFinrankEq ℂ _ hdim, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · let b := Module.finBasisOfFinrankEq ℂ _ hdim
    refine ⟨b, ?_, ?_⟩
    · intro i _
      exact eigen_of_small_generalized _ z (by omega) (b i)
    · intro i j h
      have hi := i.isLt
      have hj := j.isLt
      omega
  · obtain ⟨b,h0,h1⟩ := double_primary_basis n w z hd.symm
    refine ⟨b, ?_, ?_⟩
    · intro i hi
      have h : i = 0 := Fin.ext hi
      subst i
      exact h0
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      have hi0 : i = 0 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by omega)
      subst i; subst j
      exact h1

/-- Classical primary decomposition is a Mathlib theorem, not a premise
of the manuscript. The collected basis uses the actual chain bases above. -/
theorem global_chain_basis (n : ℕ) (w : ℂ) :
    ∃ b : Module.Basis (Σ z : ℂ, Fin (rootMultiplicity z (A n w).charpoly))
        ℂ (Fin (n+2) → ℂ),
      (∀ z i, i.val = 0 →
        (A n w).mulVecLin (b ⟨z,i⟩) = z • b ⟨z,i⟩) ∧
      (∀ z i j, j.val = i.val + 1 →
        (A n w).mulVecLin (b ⟨z,j⟩) = z • b ⟨z,j⟩ + b ⟨z,i⟩) := by
  classical
  let f : Module.End ℂ (Fin (n+2) → ℂ) := (A n w).mulVecLin
  have h : ∀ z : ℂ, ∃ b : Module.Basis (Fin (rootMultiplicity z (A n w).charpoly))
      ℂ (f.maxGenEigenspace z),
      (∀ i, i.val = 0 → f (b i : Fin (n+2) → ℂ) = z • (b i : Fin (n+2) → ℂ)) ∧
      (∀ i j, j.val = i.val + 1 → f (b j : Fin (n+2) → ℂ) =
         z • (b j : Fin (n+2) → ℂ) + (b i : Fin (n+2) → ℂ)) :=
    fun z => primary_basis n w z _ rfl
  choose b hb using h
  have hi : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.independent_maxGenEigenspace f)
      (Module.End.iSup_maxGenEigenspace_eq_top f)
  let c := hi.collectedBasis b
  have hc : (⇑c) = fun a => (b a.1 a.2 : Fin (n+2) → ℂ) :=
    hi.collectedBasis_coe b
  refine ⟨c, ?_, ?_⟩
  · intro z i hz
    change f (c ⟨z,i⟩) = z • c ⟨z,i⟩
    rw [hc]
    exact (hb z).1 i hz
  · intro z i j hij
    change f (c ⟨z,j⟩) = z • c ⟨z,j⟩ + c ⟨z,i⟩
    rw [hc]
    exact (hb z).2 i j hij

#print axioms chain_pair
#print axioms eigen_of_small_generalized
#print axioms double_primary_basis
#print axioms primary_basis
#print axioms global_chain_basis
end Manuscript17.GlobalJordanBasis
