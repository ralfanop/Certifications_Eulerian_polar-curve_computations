import Mathlib
import Manuscript17.GlobalJordanBasis20261129

noncomputable section
namespace Manuscript17.ExplicitJordanSimilarity
open Matrix Polynomial Module.End
open Manuscript17.StrongCycleJordan Manuscript17.GlobalJordanBasis

abbrev ChainIndex (n : ℕ) (w : ℂ) :=
  Σ z : ℂ, Fin (rootMultiplicity z (A n w).charpoly)

/-- A finite reindexing of the certified global chain basis. The two
matrices of the identity between bases are mutually inverse, and the
entries of the conjugate are precisely the Jordan chain coefficients.
The indexing retains the eigenvalue and chain position for every column. -/
theorem explicit_similarity (n : ℕ) (w : ℂ) :
    ∃ e : Fin (n+2) ≃ ChainIndex n w,
      ∃ P Q J : Matrix (Fin (n+2)) (Fin (n+2)) ℂ,
        P * Q = 1 ∧ Q * P = 1 ∧ Q * A n w * P = J ∧
        (∀ i j, (e j).2.val = 0 →
          J i j = if i = j then (e j).1 else 0) ∧
        (∀ i j k, (e k).1 = (e j).1 →
          (e k).2.val + 1 = (e j).2.val →
          J i j = (if i = j then (e j).1 else 0) +
            (if i = k then 1 else 0)) := by
  classical
  obtain ⟨b,h0,h1⟩ := global_chain_basis n w
  letI : Finite (ChainIndex n w) := by
    first | exact Module.Finite.finite_basis b
          | exact FiniteDimensional.finite_basis b
          | exact b.finite
          | exact Finite.of_fintype (ι := ChainIndex n w)
  letI : Fintype (ChainIndex n w) := Fintype.ofFinite _
  have hc : Fintype.card (ChainIndex n w) = n+2 := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e : Fin (n+2) ≃ ChainIndex n w := (Fintype.equivFinOfCardEq hc).symm
  let c := b.reindex e.symm
  let s := Pi.basisFun ℂ (Fin (n+2))
  let f := (A n w).mulVecLin
  let P := LinearMap.toMatrix c s (LinearMap.id : (Fin (n+2) → ℂ) →ₗ[ℂ] _)
  let Q := LinearMap.toMatrix s c (LinearMap.id : (Fin (n+2) → ℂ) →ₗ[ℂ] _)
  let J := LinearMap.toMatrix c c f
  have hP : P * Q = 1 := by
    dsimp [P,Q]
    rw [← LinearMap.toMatrix_comp]
    simp
  have hQ : Q * P = 1 := by
    dsimp [P,Q]
    rw [← LinearMap.toMatrix_comp]
    simp
  have hf : LinearMap.toMatrix s s f = A n w := by
    change LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (A n w).mulVecLin = A n w
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  have hJ : Q * A n w * P = J := by
    rw [← hf]
    dsimp [P,Q,J]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simp
  have hcol (j : Fin (n+2)) : c j = b (e j) := by simp [c]
  refine ⟨e,P,Q,J,hP,hQ,hJ,?_,?_⟩
  · intro i j hj
    have hv : f (c j) = (e j).1 • c j := by
      rw [hcol]
      exact h0 (e j).1 (e j).2 hj
    simp [J, LinearMap.toMatrix_apply, hv, Finsupp.single_apply, eq_comm]
  · intro i j k hz hk
    have hv : f (c j) = (e j).1 • c j + c k := by
      rw [hcol,hcol]
      have hchain (u v : ChainIndex n w) (hval : u.1 = v.1)
          (hstep : u.2.val + 1 = v.2.val) :
          f (b v) = v.1 • b v + b u := by
        rcases u with ⟨t,d⟩
        rcases v with ⟨z,a⟩
        change t = z at hval
        subst t
        exact h1 z d a (by simpa only using hstep.symm)
      exact hchain (e k) (e j) hz hk
    simp [J, LinearMap.toMatrix_apply, hv, Finsupp.single_apply, eq_comm]

#print axioms explicit_similarity
end Manuscript17.ExplicitJordanSimilarity
