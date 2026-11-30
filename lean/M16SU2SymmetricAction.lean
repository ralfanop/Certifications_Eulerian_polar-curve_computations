import M16SU2Harmonic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Integration to the concrete group of unit quaternions:
substitute the columns of the faithful SU(2) matrix in binary
homogeneous polynomials. The composition law holds on every polynomial,
and each homogeneous component is preserved. No exponential or
infinitesimal-to-global existence hypothesis is used. The identification
of the differential of this action with the previously defined
coefficient generators is a separate bridge. -/

noncomputable section
open M16S3Geometry M16S3Frame M16SU2Harmonic
open scoped BigOperators Matrix

namespace M16SU2SymmetricAction

abbrev Poly := MvPolynomial (Fin 2) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def linearVariable (A : Mat) (i : Fin 2) : Poly :=
  ∑ j : Fin 2, MvPolynomial.C (A j i) * MvPolynomial.X j

def substitution (A : Mat) : Poly →ₐ[ℂ] Poly :=
  MvPolynomial.aeval (linearVariable A)

@[simp] theorem substitution_X (A : Mat) (i : Fin 2) :
    substitution A (MvPolynomial.X i) = linearVariable A i := by
  simp [substitution]

theorem substitution_one : substitution (1 : Mat) = AlgHom.id ℂ Poly := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [substitution_X]
  fin_cases i <;> simp [linearVariable,Fin.sum_univ_two,Matrix.one_apply]

theorem substitution_mul (A B : Mat) :
    (substitution A).comp (substitution B) = substitution (A*B) := by
  apply MvPolynomial.algHom_ext
  intro i
  change substitution A (substitution B (MvPolynomial.X i)) =
    substitution (A*B) (MvPolynomial.X i)
  rw [substitution_X,substitution_X]
  fin_cases i <;>
    simp [linearVariable,Fin.sum_univ_two,Matrix.mul_apply,map_add,map_mul,
      MvPolynomial.C_mul, MvPolynomial.C_add, substitution, MvPolynomial.aeval_X] <;> ring

theorem linearVariable_homogeneous (A : Mat) (i : Fin 2) :
    (linearVariable A i).IsHomogeneous 1 := by
  unfold linearVariable
  rw [Fin.sum_univ_two]
  exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add
    (MvPolynomial.isHomogeneous_C_mul_X _ _)

theorem substitution_homogeneous (A : Mat) (n : ℕ) (p : Poly)
    (hp : p.IsHomogeneous n) :
    (substitution A p).IsHomogeneous n := by
  unfold substitution
  simpa only [one_mul] using hp.aeval (linearVariable A)
    (linearVariable_homogeneous A)

abbrev Degree (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n

def degreeAction (n : ℕ) (A : Mat) : Degree n →ₗ[ℂ] Degree n where
  toFun p := ⟨substitution A p.val,
    substitution_homogeneous A n p.val p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (substitution A) p.val q.val
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (substitution A).toLinearMap c p.val

theorem degreeAction_one (n : ℕ) (p : Degree n) :
    degreeAction n (1 : Mat) p = p := by
  apply Subtype.ext
  change substitution (1 : Mat) p.val = p.val
  rw [substitution_one]
  rfl

theorem degreeAction_mul (n : ℕ) (A B : Mat) (p : Degree n) :
    degreeAction n A (degreeAction n B p) = degreeAction n (A*B) p := by
  apply Subtype.ext
  exact DFunLike.congr_fun (substitution_mul A B) p.val

/-- The group element acts invertibly, with its inverse given by the
conjugate unit quaternion, on each homogeneous polynomial space. -/
def symmetricAction (n : ℕ) (x : S3) : Degree n ≃ₗ[ℂ] Degree n :=
  { degreeAction n (rep x.val) with
    invFun := degreeAction n (rep (qConj x.val))
    left_inv := by
      intro p
      change degreeAction n (rep (qConj x.val)) (degreeAction n (rep x.val) p) = p
      rw [degreeAction_mul,← rep_mul,qConj_mul_self x.val x.property,rep_one]
      exact degreeAction_one n p
    right_inv := by
      intro p
      change degreeAction n (rep x.val) (degreeAction n (rep (qConj x.val)) p) = p
      rw [degreeAction_mul,← rep_mul,qMul_self_conj x.val x.property,rep_one]
      exact degreeAction_one n p }

def groupProduct (x y : S3) : S3 :=
  ⟨qMul x.val y.val,by rw [qSq_mul,x.property,y.property,one_mul]⟩

def groupIdentity : S3 := ⟨qOne,by norm_num [qSq,qOne]⟩

theorem symmetricAction_identity (n : ℕ) (p : Degree n) :
    symmetricAction n groupIdentity p = p := by
  change degreeAction n (rep qOne) p = p
  rw [rep_one]
  exact degreeAction_one n p

theorem symmetricAction_product (n : ℕ) (x y : S3) (p : Degree n) :
    symmetricAction n x (symmetricAction n y p) =
      symmetricAction n (groupProduct x y) p := by
  change degreeAction n (rep x.val) (degreeAction n (rep y.val) p) =
    degreeAction n (rep (qMul x.val y.val)) p
  rw [rep_mul]
  exact degreeAction_mul n _ _ p

#print axioms substitution_X
#print axioms substitution_one
#print axioms substitution_mul
#print axioms linearVariable_homogeneous
#print axioms substitution_homogeneous
#print axioms degreeAction
#print axioms degreeAction_one
#print axioms degreeAction_mul
#print axioms symmetricAction
#print axioms symmetricAction_identity
#print axioms symmetricAction_product

end M16SU2SymmetricAction
