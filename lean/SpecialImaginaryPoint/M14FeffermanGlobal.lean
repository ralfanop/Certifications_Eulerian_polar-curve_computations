import SpecialImaginaryPoint.EulerianQuaternionHaar
import Mathlib

/-! M14 Proposition 5.7: the actual global circle/sphere map
Phi(z,q)=(z,conj(z)q), in the identification H=C+Cj. It is a
homeomorphism, intertwines the two distinct deck involutions and
preserves the product of time measure and normalized round sphere
measure on every Borel set. The Lorentzian smooth-metric and wave
operator identification is a further obligation. -/
noncomputable section
namespace Manuscript14.FeffermanGlobal
open M14.EulerianSpin Set Metric MeasureTheory
open scoped Quaternion ENNReal
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩

abbrev C := UnitSphere ℂ
abbrev Q := UnitSphere ℍ

def phase (z : C) : Q := ⟨(z.val:ℍ),by
  have hz : ‖z.val‖=1 := by simpa [mem_sphere,dist_zero_right] using z.property
  have hs : Quaternion.normSq (z.val:ℍ)=1 := by
    rw [Quaternion.normSq_def']
    have h := Complex.sq_norm z.val
    rw [hz,one_pow,Complex.normSq_apply] at h
    simpa [pow_two] using h.symm
  rw [Quaternion.normSq_eq_norm_mul_self] at hs
  rw [mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (z.val:ℍ)]⟩

def conjugate (z : C) : C := ⟨star z.val,by
  have hz : ‖z.val‖=1 := by simpa [mem_sphere,dist_zero_right] using z.property
  simpa [mem_sphere,dist_zero_right] using hz⟩

def minusCircle (z : C) : C := ⟨-z.val,by
  simpa [mem_sphere,dist_zero_right] using z.property⟩
def minusSphere (q : Q) : Q := ⟨-q.val,by
  simpa [mem_sphere,dist_zero_right] using q.property⟩

theorem phase_continuous : Continuous phase := by
  apply Continuous.subtype_mk
  have h : Continuous (Quaternion.ofComplex : ℂ → ℍ) :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  exact h.comp continuous_subtype_val

theorem conjugate_continuous : Continuous conjugate := by
  apply Continuous.subtype_mk
  exact continuous_star.comp continuous_subtype_val

theorem phase_inverse_mul (z : C) :
    (phase (conjugate z)).val*(phase z).val=1 ∧
      (phase z).val*(phase (conjugate z)).val=1 := by
  have hz : ‖z.val‖=1 := by simpa [mem_sphere,dist_zero_right] using z.property
  have h := Complex.sq_norm z.val
  rw [hz,one_pow,Complex.normSq_apply] at h
  have h1 : star z.val*z.val=1 := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith
  have h2 : z.val*star z.val=1 := by rw [mul_comm,h1]
  change ((star z.val:ℂ):ℍ)*(z.val:ℍ)=1 ∧
    (z.val:ℍ)*((star z.val:ℂ):ℍ)=1
  rw [← Quaternion.coeComplex_mul,← Quaternion.coeComplex_mul,h1,h2]
  simp

def phi (p : C × Q) : C × Q :=
  (p.1,quaternionLeft (phase (conjugate p.1)) p.2)
def phiInv (p : C × Q) : C × Q :=
  (p.1,quaternionLeft (phase p.1) p.2)

theorem phi_left_inverse (p : C × Q) : phiInv (phi p)=p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (quaternionLeft (phase p.1)
      (quaternionLeft (phase (conjugate p.1)) p.2)).val=p.2.val
    rw [quaternionLeft_value,quaternionLeft_value,← mul_assoc,(phase_inverse_mul p.1).2,one_mul]

theorem phi_right_inverse (p : C × Q) : phi (phiInv p)=p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (quaternionLeft (phase (conjugate p.1))
      (quaternionLeft (phase p.1) p.2)).val=p.2.val
    rw [quaternionLeft_value,quaternionLeft_value,← mul_assoc,(phase_inverse_mul p.1).1,one_mul]

theorem phi_continuous : Continuous phi := by
  apply continuous_fst.prodMk
  apply Continuous.subtype_mk
  change Continuous (fun p : C × Q => (phase (conjugate p.1)).val*p.2.val)
  exact (continuous_subtype_val.comp
    (phase_continuous.comp (conjugate_continuous.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)

theorem phiInv_continuous : Continuous phiInv := by
  apply continuous_fst.prodMk
  apply Continuous.subtype_mk
  change Continuous (fun p : C × Q => (phase p.1).val*p.2.val)
  exact (continuous_subtype_val.comp (phase_continuous.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

def globalHomeomorphism : (C × Q) ≃ₜ (C × Q) :=
  { toFun := phi
    invFun := phiInv
    left_inv := phi_left_inverse
    right_inv := phi_right_inverse
    continuous_toFun := phi_continuous
    continuous_invFun := phiInv_continuous }

def deckF (p : C × Q) : C × Q := (minusCircle p.1,minusSphere p.2)
def deckE (p : C × Q) : C × Q := (minusCircle p.1,p.2)

theorem deck_equivariance (p : C × Q) : phi (deckF p)=deckE (phi p) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (quaternionLeft (phase (conjugate (minusCircle p.1)))
      (minusSphere p.2)).val =
      (quaternionLeft (phase (conjugate p.1)) p.2).val
    rw [quaternionLeft_value,quaternionLeft_value]
    have he : (phase (conjugate (minusCircle p.1))).val =
        -(phase (conjugate p.1)).val := by
      change ((star (-p.1.val):ℂ):ℍ)= -((star p.1.val:ℂ):ℍ)
      rw [star_neg]
      apply Quaternion.ext <;> simp
    rw [he]
    change -(phase (conjugate p.1)).val * (-p.2.val) = _
    simp

def axial (q : Q) : ℝ := q.val.re^2+q.val.imI^2-q.val.imJ^2-q.val.imK^2

theorem phase_axial_invariant (z : C) (q : Q) :
    axial (quaternionLeft (phase z) q)=axial q := by
  have hz : ‖z.val‖=1 := by simpa [mem_sphere,dist_zero_right] using z.property
  have h := Complex.sq_norm z.val
  rw [hz,one_pow,Complex.normSq_apply] at h
  simp [axial,quaternionLeft_value,phase,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  linear_combination -(q.val.re^2+q.val.imI^2-q.val.imJ^2-q.val.imK^2)*h

theorem phi_axial_invariant (p : C × Q) : axial (phi p).2=axial p.2 :=
  phase_axial_invariant _ _

/-- Actual product-measure equality, established by Tonelli on every
measurable set. No invariant-product-measure premise is used. -/
theorem phi_measure (mu : Measure C) :
    (mu.prod quaternionHaar).map phi = mu.prod quaternionHaar := by
  apply Measure.ext
  intro S hS
  have hm := phi_continuous.measurable
  rw [Measure.map_apply hm hS,Measure.prod_apply (hm hS),Measure.prod_apply hS]
  apply lintegral_congr
  intro z
  have hz : MeasurableSet (Prod.mk z ⁻¹' S) :=
    (measurable_const.prodMk measurable_id) hS
  have h := congrArg (fun m : Measure Q => m (Prod.mk z ⁻¹' S))
    (quaternionHaar_left (phase (conjugate z)))
  have hleft : Measurable (quaternionLeft (phase (conjugate z))) :=
    (sphereLift_continuous _).measurable
  rw [Measure.map_apply hleft hz] at h
  exact h

theorem phi_measurePreserving (mu : Measure C) :
    MeasurePreserving phi (mu.prod quaternionHaar) (mu.prod quaternionHaar) :=
  ⟨phi_continuous.measurable,phi_measure mu⟩

#print axioms phase_continuous
#print axioms conjugate_continuous
#print axioms phase_inverse_mul
#print axioms phi_left_inverse
#print axioms phi_right_inverse
#print axioms phi_continuous
#print axioms phiInv_continuous
#print axioms deck_equivariance
#print axioms phase_axial_invariant
#print axioms phi_axial_invariant
#print axioms phi_measure
#print axioms phi_measurePreserving
end Manuscript14.FeffermanGlobal
