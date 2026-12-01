import M16HodgeDiracCoframe
import M16GeometricFibres

/-! SU(2) matrix model and the first actual spinor modes on S³.
The matrix representation is derived from quaternion multiplication.
Higher symmetric powers, Haar orthogonality and Peter–Weyl totality
are not consequences of these finite computations alone. -/

noncomputable section
open M16S3Geometry M16S3Frame M16HodgeDiracCoframe
open scoped Matrix

namespace M16SU2Harmonic

def rep (x : Q) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x.1,x.2.1⟩, ⟨x.2.2.1,x.2.2.2⟩;
     ⟨-x.2.2.1,x.2.2.2⟩, ⟨x.1,-x.2.1⟩]

theorem rep_mul (x y : Q) : rep (qMul x y) = rep x * rep y := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rep,qMul,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem rep_one : rep qOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [rep,qOne,Matrix.one_apply]

theorem rep_conj (x : Q) : rep (qConj x) = (rep x).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rep,qConj,Matrix.conjTranspose_apply,Complex.conj_re,Complex.conj_im]

theorem rep_det (x : Q) : (rep x).det = (qSq x : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp [rep,qSq,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem rep_unitary (x : S3) :
    (rep x.val).conjTranspose * rep x.val = 1 ∧
    rep x.val * (rep x.val).conjTranspose = 1 := by
  rw [← rep_conj,← rep_mul,← rep_mul,qConj_mul_self x.val x.property,
    qMul_self_conj x.val x.property,rep_one]
  exact ⟨rfl,rfl⟩

theorem rep_special (x : S3) : (rep x.val).det = 1 := by
  rw [rep_det,x.property]
  norm_num

theorem rep_injective : Function.Injective rep := by
  intro x y h
  have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
  apply Prod.ext
  · simpa [rep] using congrArg Complex.re h0
  · apply Prod.ext
    · simpa [rep] using congrArg Complex.im h0
    · apply Prod.ext
      · simpa [rep] using congrArg Complex.re h1
      · simpa [rep] using congrArg Complex.im h1

/-- Fundamental matrix coefficients separate points of the unit sphere. -/
theorem matrix_coeff_separate (x y : S3)
    (h : ∀ i j, rep x.val i j = rep y.val i j) : x = y := by
  apply Subtype.ext
  apply rep_injective
  exact funext fun i => funext fun j => h i j

/-- Real-linear ambient map producing the positive ground eigenspinors. -/
def conjugateRightLinear (s : Q) : Q →ₗ[ℝ] Q where
  toFun x := qMul (qConj x) s
  map_add' x y := by
    apply Prod.ext
    · simp [qMul,qConj] <;> ring
    · apply Prod.ext
      · simp [qMul,qConj] <;> ring
      · apply Prod.ext <;> simp [qMul,qConj] <;> ring
  map_smul' c x := by
    apply Prod.ext
    · simp [qMul,qConj,smul_eq_mul] <;> ring
    · apply Prod.ext
      · simp [qMul,qConj,smul_eq_mul] <;> ring
      · apply Prod.ext <;> simp [qMul,qConj,smul_eq_mul] <;> ring

def conjugateRight (s : Q) : Q →L[ℝ] Q :=
  (conjugateRightLinear s).toContinuousLinearMap

def groundPositive (s : Q) (x : Q) : Q := qMul (qConj x) s

def groundNegative (s : Q) (_ : Q) : Q := s

theorem positive_spin_derivative (s j x : Q) :
    spinDeriv j (groundPositive s) x = qMul (qConj (qMul x j)) s := by
  let A := conjugateRight s
  let p1 : Q →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let p2 : Q →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let p3 : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp p2
  let p4 : Q →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp p2
  let p5 : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p4
  let p6 : Q →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p4
  have h1 : fderiv ℝ (fun y => (groundPositive s y).1) x = p1.comp A :=
    (p1.comp A).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fun y => (groundPositive s y).2.1) x = p3.comp A :=
    (p3.comp A).hasFDerivAt.fderiv
  have h3 : fderiv ℝ (fun y => (groundPositive s y).2.2.1) x = p5.comp A :=
    (p5.comp A).hasFDerivAt.fderiv
  have h4 : fderiv ℝ (fun y => (groundPositive s y).2.2.2) x = p6.comp A :=
    (p6.comp A).hasFDerivAt.fderiv
  unfold spinDeriv frameDeriv
  rw [h1,h2,h3,h4]
  rfl

theorem dirac_ground_negative (s x : Q) :
    diracFrame (groundNegative s) x = (-(3/2):ℝ) • groundNegative s x := by
  have h (j : Q) : spinDeriv j (groundNegative s) x = 0 := by
    simp [spinDeriv,groundNegative,frameDeriv_const]
  rw [diracFrame,dirac_connection_shift,h,h,h]
  apply Prod.ext
  · simp [cliff,imagQ,e1,e2,e3,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [cliff,imagQ,e1,e2,e3,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [cliff,imagQ,e1,e2,e3,qMul,smul_eq_mul] <;> ring

theorem dirac_ground_positive (s x : Q) :
    diracFrame (groundPositive s) x = (3/2:ℝ) • groundPositive s x := by
  rw [diracFrame,dirac_connection_shift]
  simp only [positive_spin_derivative]
  apply Prod.ext
  · simp [groundPositive,cliff,imagQ,e1,e2,e3,qi,qj,qk,qConj,qMul,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [groundPositive,cliff,imagQ,e1,e2,e3,qi,qj,qk,qConj,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp [groundPositive,cliff,imagQ,e1,e2,e3,qi,qj,qk,qConj,qMul,smul_eq_mul] <;> ring

/-- The parameters of both ground families are recoverable at the identity. -/
theorem ground_positive_injective :
    Function.Injective (fun s : Q => fun x : S3 => groundPositive s x.val) := by
  intro s t h
  let e : S3 := ⟨qOne,by norm_num [qSq,qOne]⟩
  have hh := congrFun h e
  change qMul (qConj qOne) s = qMul (qConj qOne) t at hh
  have he : qConj qOne = qOne := by norm_num [qConj,qOne]
  simpa only [he,qOne_mul] using hh

theorem ground_negative_injective :
    Function.Injective (fun s : Q => fun x : S3 => groundNegative s x.val) := by
  intro s t h
  exact congrFun h (⟨qOne,by norm_num [qSq,qOne]⟩ : S3)

#print axioms rep_mul
#print axioms rep_one
#print axioms rep_conj
#print axioms rep_det
#print axioms rep_unitary
#print axioms rep_special
#print axioms rep_injective
#print axioms matrix_coeff_separate
#print axioms positive_spin_derivative
#print axioms dirac_ground_negative
#print axioms dirac_ground_positive
#print axioms ground_positive_injective
#print axioms ground_negative_injective
end M16SU2Harmonic
