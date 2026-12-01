import M16S3Frame

/-! The round sphere tangent fibres are actual submodules of the ambient
quaternion space. The global frame is a linear equivalence, not merely
a choice of three independent vectors. The dual fibre and quaternionic
spin representation are constructed explicitly. Smooth bundle and spin
principal bundle identifications are separate from these fibre results. -/

noncomputable section
open M16S3Geometry M16S3Frame

namespace M16GeometricFibres

abbrev R3 := ℝ × ℝ × ℝ

def imag (a : R3) : Q := (0,a.1,a.2.1,a.2.2)

def vec (q : Q) : R3 := q.2

def dot3 (a b : R3) : ℝ :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

def tangent (x : S3) : Submodule ℝ Q where
  carrier := {v | qDot x.val v = 0}
  zero_mem' := by simp [qDot]
  add_mem' := by
    intro a b ha hb
    change qDot x.val a = 0 at ha
    change qDot x.val b = 0 at hb
    change qDot x.val (a+b) = 0
    simp only [qDot,Prod.fst_add,Prod.snd_add] at *
    linear_combination ha + hb
  smul_mem' := by
    intro c a ha
    change qDot x.val a = 0 at ha
    change qDot x.val (c • a) = 0
    simp only [qDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linear_combination c * ha

theorem tangent_frame_mem (x : S3) (a : R3) :
    qMul x.val (imag a) ∈ tangent x := by
  change qDot x.val (qMul x.val (imag a)) = 0
  simp [qDot,qMul,imag] <;> ring

def frameMap (x : S3) : R3 →ₗ[ℝ] tangent x where
  toFun a := ⟨qMul x.val (imag a),tangent_frame_mem x a⟩
  map_add' a b := by
    apply Subtype.ext
    change qMul x.val (imag (a+b)) =
      qMul x.val (imag a)+qMul x.val (imag b)
    apply Prod.ext
    · simp [imag,qMul] <;> ring
    · apply Prod.ext
      · simp [imag,qMul] <;> ring
      · apply Prod.ext <;> simp [imag,qMul] <;> ring
  map_smul' c a := by
    apply Subtype.ext
    change qMul x.val (imag (c • a)) = c • qMul x.val (imag a)
    apply Prod.ext
    · simp [imag,qMul,smul_eq_mul] <;> ring
    · apply Prod.ext
      · simp [imag,qMul,smul_eq_mul] <;> ring
      · apply Prod.ext <;> simp [imag,qMul,smul_eq_mul] <;> ring

def frameCoords (x : S3) (v : tangent x) : R3 :=
  vec (qMul (qConj x.val) v.val)

theorem frameCoords_frameMap (x : S3) (a : R3) :
    frameCoords x (frameMap x a) = a := by
  change vec (qMul (qConj x.val) (qMul x.val (imag a))) = a
  rw [← qMul_assoc,qConj_mul_self x.val x.property,qOne_mul]
  rfl

theorem frameMap_frameCoords (x : S3) (v : tangent x) :
    frameMap x (frameCoords x v) = v := by
  apply Subtype.ext
  have hz : (qMul (qConj x.val) v.val).1 = 0 :=
    (tangent_coordinates x.val v.val).trans v.property
  have h : imag (vec (qMul (qConj x.val) v.val)) =
      qMul (qConj x.val) v.val := by
    apply Prod.ext
    · exact hz.symm
    · rfl
  change qMul x.val (imag (vec (qMul (qConj x.val) v.val))) = v.val
  rw [h,← qMul_assoc,qMul_self_conj x.val x.property,qOne_mul]

def tangentEquiv (x : S3) : R3 ≃ₗ[ℝ] tangent x :=
  { frameMap x with
    invFun := frameCoords x
    left_inv := frameCoords_frameMap x
    right_inv := frameMap_frameCoords x }

theorem tangent_metric (x : S3) (a b : R3) :
    qDot (tangentEquiv x a).val (tangentEquiv x b).val = dot3 a b := by
  change qDot (qMul x.val (imag a)) (qMul x.val (imag b)) = _
  rw [qMul_dot,x.property,one_mul]
  simp [qDot,imag,dot3]

/-- The global tangent trivialization as a dependent-fibre equivalence. -/
def tangentTotalEquiv : (S3 × R3) ≃ (Σ x : S3, tangent x) where
  toFun p := ⟨p.1,tangentEquiv p.1 p.2⟩
  invFun p := (p.1,(tangentEquiv p.1).symm p.2)
  left_inv p := by
    rcases p with ⟨x,a⟩
    simp
  right_inv p := by
    rcases p with ⟨x,v⟩
    simp

abbrev Cotangent (x : S3) := tangent x →ₗ[ℝ] ℝ

def dualMap (x : S3) (a : Cotangent x) : R3 →ₗ[ℝ] ℝ :=
  a.comp (tangentEquiv x).toLinearMap

def undualMap (x : S3) (a : R3 →ₗ[ℝ] ℝ) : Cotangent x :=
  a.comp (tangentEquiv x).symm.toLinearMap

theorem dual_roundtrip (x : S3) (a : Cotangent x) :
    undualMap x (dualMap x a) = a := by
  ext v
  simp [undualMap,dualMap]

theorem undual_roundtrip (x : S3) (a : R3 →ₗ[ℝ] ℝ) :
    dualMap x (undualMap x a) = a := by
  apply LinearMap.ext
  intro v
  change a ((tangentEquiv x).symm (tangentEquiv x v)) = a v
  rw [LinearEquiv.symm_apply_apply]

def cotangentEquiv (x : S3) : Cotangent x ≃ (R3 →ₗ[ℝ] ℝ) where
  toFun := dualMap x
  invFun := undualMap x
  left_inv := dual_roundtrip x
  right_inv := undual_roundtrip x

def cross3 (a b : R3) : R3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,
   a.2.2*b.1-a.1*b.2.2,
   a.1*b.2.1-a.2.1*b.1)

/-- Evaluation of the two-form with cyclic coefficients c on tangent vectors. -/
def twoFormEval (x : S3) (c : R3) (u v : tangent x) : ℝ :=
  dot3 c (cross3 (frameCoords x u) (frameCoords x v))

theorem twoForm_alternating (x : S3) (c : R3) (u : tangent x) :
    twoFormEval x c u u = 0 := by
  simp [twoFormEval,cross3,dot3] <;> ring

theorem twoForm_skew (x : S3) (c : R3) (u v : tangent x) :
    twoFormEval x c u v = -twoFormEval x c v u := by
  simp [twoFormEval,cross3,dot3] <;> ring

theorem twoForm_coefficients (x : S3) (c : R3) :
    twoFormEval x c (frameMap x (0,1,0)) (frameMap x (0,0,1)) = c.1 ∧
    twoFormEval x c (frameMap x (0,0,1)) (frameMap x (1,0,0)) = c.2.1 ∧
    twoFormEval x c (frameMap x (1,0,0)) (frameMap x (0,1,0)) = c.2.2 := by
  simp [twoFormEval,frameCoords_frameMap,cross3,dot3]

theorem twoForm_coefficients_injective (x : S3) (c d : R3)
    (h : ∀ u v, twoFormEval x c u v = twoFormEval x d u v) : c = d := by
  have hc := twoForm_coefficients x c
  have hd := twoForm_coefficients x d
  apply Prod.ext
  · exact hc.1.symm.trans ((h _ _).trans hd.1)
  · apply Prod.ext
    · exact hc.2.1.symm.trans ((h _ _).trans hd.2.1)
    · exact hc.2.2.symm.trans ((h _ _).trans hd.2.2)

/-- The right quaternionic complex structure corresponds to multiplication
by i on both complex coordinates of the spin fibre. -/
def spinCoords (q : Q) : ℂ × ℂ :=
  (⟨q.1,q.2.1⟩,⟨q.2.2.1,-q.2.2.2⟩)

def spinFromCoords (p : ℂ × ℂ) : Q :=
  (p.1.re,p.1.im,p.2.re,-p.2.im)

theorem spinCoords_roundtrip (q : Q) :
    spinFromCoords (spinCoords q) = q := by
  simp [spinCoords,spinFromCoords]

theorem spinFromCoords_roundtrip (p : ℂ × ℂ) :
    spinCoords (spinFromCoords p) = p := by
  apply Prod.ext <;> apply Complex.ext <;> simp [spinCoords,spinFromCoords]

def spinFibreEquiv : Q ≃ (ℂ × ℂ) where
  toFun := spinCoords
  invFun := spinFromCoords
  left_inv := spinCoords_roundtrip
  right_inv := spinFromCoords_roundtrip

theorem spinCoords_I (q : Q) :
    spinCoords (qMul q qi) = Complex.I • spinCoords q := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [spinCoords,qMul,qi,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> ring

theorem spinCoords_normSq (q : Q) :
    Complex.normSq (spinCoords q).1 + Complex.normSq (spinCoords q).2 = qSq q := by
  simp [spinCoords,Complex.normSq_apply,qSq] <;> ring

#print axioms tangent_frame_mem
#print axioms frameCoords_frameMap
#print axioms frameMap_frameCoords
#print axioms tangentEquiv
#print axioms tangent_metric
#print axioms tangentTotalEquiv
#print axioms dual_roundtrip
#print axioms undual_roundtrip
#print axioms cotangentEquiv
#print axioms twoForm_alternating
#print axioms twoForm_skew
#print axioms twoForm_coefficients
#print axioms twoForm_coefficients_injective
#print axioms spinCoords_roundtrip
#print axioms spinFromCoords_roundtrip
#print axioms spinFibreEquiv
#print axioms spinCoords_I
#print axioms spinCoords_normSq
end M16GeometricFibres
