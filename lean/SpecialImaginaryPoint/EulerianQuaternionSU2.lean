import SpecialImaginaryPoint.EulerianQuaternionHaar
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Explicit unit quaternion representation in Mathlib's actual SU(2).
The map, inverse, multiplication, trace and transported measure are concrete. -/
namespace M14.EulerianSpin
noncomputable section
open Set Metric MeasureTheory Matrix
open scoped Quaternion ENNReal

local instance su2TransportQuaternionMeasurable : MeasurableSpace ℍ := borel ℍ
local instance su2TransportQuaternionBorel : BorelSpace ℍ := ⟨rfl⟩
local instance su2TransportQuaternionFiniteDim : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

local instance su2TransportMatrixMeasurable : MeasurableSpace SU2 := borel SU2
local instance su2TransportMatrixBorel : BorelSpace SU2 := ⟨rfl⟩

def quaternionMatrix (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re,q.imI⟩, ⟨q.imJ,q.imK⟩;
     ⟨-q.imJ,q.imK⟩, ⟨q.re,-q.imI⟩]

theorem quaternionMatrix_mul (q p : ℍ) :
    quaternionMatrix (q*p) = quaternionMatrix q * quaternionMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix,Matrix.mul_apply,Fin.sum_univ_two,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem quaternionMatrix_det (q : ℍ) :
    (quaternionMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [quaternionMatrix,Quaternion.normSq_def',Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,pow_two] <;> ring

theorem quaternionMatrix_unitary (q : UnitSphere ℍ) :
    quaternionMatrix q.val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  have h := quaternion_unit_coordinates q
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Matrix.one_apply] <;>
    nlinarith

def quaternionToSU2 (q : UnitSphere ℍ) : SU2 :=
  ⟨quaternionMatrix q.val,Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨quaternionMatrix_unitary q,by
      rw [quaternionMatrix_det,Quaternion.normSq_def',quaternion_unit_coordinates q]
      norm_num⟩⟩

theorem quaternionToSU2_mul (q p : UnitSphere ℍ) :
    quaternionToSU2 (quaternionLeft q p) = quaternionToSU2 q * quaternionToSU2 p := by
  apply Subtype.ext
  change quaternionMatrix (quaternionLeft q p).val =
    quaternionMatrix q.val * quaternionMatrix p.val
  rw [quaternionLeft_value,quaternionMatrix_mul]

theorem quaternionToSU2_right (q p : UnitSphere ℍ) :
    quaternionToSU2 (quaternionRight q p) = quaternionToSU2 p * quaternionToSU2 q := by
  apply Subtype.ext
  change quaternionMatrix (quaternionRight q p).val =
    quaternionMatrix p.val * quaternionMatrix q.val
  rw [quaternionRight_value,quaternionMatrix_mul]

theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by
  intro q p h
  have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  apply Quaternion.ext
  · exact congrArg Complex.re h0
  · exact congrArg Complex.im h0
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1

theorem quaternionToSU2_injective : Function.Injective quaternionToSU2 := by
  intro q p h
  apply Subtype.ext
  exact quaternionMatrix_injective (congrArg Subtype.val h)

theorem su2_star_eq_adjugate (U : SU2) :
    star U.val = U.val.adjugate := by
  have hm := Matrix.mem_specialUnitaryGroup_iff.mp U.property
  have h1 := Matrix.mem_unitaryGroup_iff'.mp hm.1
  have h2 : U.val * U.val.adjugate = 1 := by
    rw [Matrix.mul_adjugate,hm.2,one_smul]
  calc
    star U.val = star U.val * (U.val * U.val.adjugate) := by rw [h2,Matrix.mul_one]
    _ = U.val.adjugate := by rw [← Matrix.mul_assoc,h1,Matrix.one_mul]

theorem su2_lower_row (U : SU2) :
    U.val 1 1 = star (U.val 0 0) ∧ U.val 1 0 = -star (U.val 0 1) := by
  have h := su2_star_eq_adjugate U
  rw [Matrix.star_eq_conjTranspose,Matrix.adjugate_fin_two] at h
  have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) h
  constructor
  · simpa [Matrix.conjTranspose_apply] using h0.symm
  · have hh : star (U.val 0 1) = -U.val 1 0 := by
      simpa [Matrix.conjTranspose_apply] using h1
    rw [hh,neg_neg]

def su2Quaternion (U : SU2) : ℍ :=
  ⟨(U.val 0 0).re,(U.val 0 0).im,(U.val 0 1).re,(U.val 0 1).im⟩

theorem su2Quaternion_matrix (U : SU2) :
    quaternionMatrix (su2Quaternion U) = U.val := by
  have h := su2_lower_row U
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix,su2Quaternion,h.1,h.2,Complex.neg_re,Complex.neg_im]

theorem su2Quaternion_norm (U : SU2) : ‖su2Quaternion U‖=1 := by
  have h := Matrix.mem_specialUnitaryGroup_iff.mp U.property
  have hd := quaternionMatrix_det (su2Quaternion U)
  rw [su2Quaternion_matrix,h.2] at hd
  have hr := congrArg Complex.re hd
  simp only [Complex.one_re,Complex.ofReal_re] at hr
  rw [Quaternion.normSq_eq_norm_mul_self] at hr
  nlinarith [norm_nonneg (su2Quaternion U)]

def su2ToQuaternion (U : SU2) : UnitSphere ℍ :=
  ⟨su2Quaternion U,by simpa [mem_sphere,dist_zero_right] using su2Quaternion_norm U⟩

theorem quaternionToSU2_surjective : Function.Surjective quaternionToSU2 := by
  intro U
  refine ⟨su2ToQuaternion U,?_⟩
  apply Subtype.ext
  exact su2Quaternion_matrix U

def quaternionSU2Equiv : UnitSphere ℍ ≃ SU2 :=
  Equiv.ofBijective quaternionToSU2 ⟨quaternionToSU2_injective,quaternionToSU2_surjective⟩

theorem quaternionToSU2_trace (q : UnitSphere ℍ) :
    Matrix.trace (quaternionToSU2 q).val = (2*q.val.re:ℝ) := by
  change Matrix.trace (quaternionMatrix q.val) = _
  apply Complex.ext <;> simp [Matrix.trace,Fin.sum_univ_two,quaternionMatrix] <;> ring

theorem quaternionMatrix_continuous : Continuous quaternionMatrix := by
  unfold quaternionMatrix
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc (f g : ℍ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun q => Complex.mk (f q) (g q)) := by
    have he : (fun q => Complex.mk (f q) (g q)) =
        (fun q => (f q : ℂ) + (g q : ℂ) * Complex.I) := by
      funext q
      apply Complex.ext <;> simp
    rw [he]
    exact (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  fin_cases i <;> fin_cases j
  · exact hc _ _ Quaternion.continuous_re Quaternion.continuous_imI
  · exact hc _ _ Quaternion.continuous_imJ Quaternion.continuous_imK
  · exact hc _ _ Quaternion.continuous_imJ.neg Quaternion.continuous_imK
  · exact hc _ _ Quaternion.continuous_re Quaternion.continuous_imI.neg

theorem quaternionToSU2_continuous : Continuous quaternionToSU2 := by
  apply Continuous.subtype_mk
  exact quaternionMatrix_continuous.comp continuous_subtype_val

def su2Haar : Measure SU2 := quaternionHaar.map quaternionToSU2

theorem su2Haar_mass : su2Haar univ = 1 := by
  unfold su2Haar
  rw [Measure.map_apply quaternionToSU2_continuous.measurable (MeasurableSet.univ),
      preimage_univ,quaternionHaar_mass]

theorem su2Haar_left (U : SU2) :
    su2Haar.map (fun V => U*V) = su2Haar := by
  obtain ⟨q,rfl⟩ := quaternionToSU2_surjective U
  have hm : Measurable (quaternionLeft q) :=
    (sphereLift_continuous _).measurable
  have hM : Measurable (fun V : SU2 => quaternionToSU2 q * V) := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  unfold su2Haar
  rw [Measure.map_map hM quaternionToSU2_continuous.measurable]
  have he : (fun V : SU2 => quaternionToSU2 q * V) ∘ quaternionToSU2 =
      quaternionToSU2 ∘ quaternionLeft q := by
    funext x
    exact (quaternionToSU2_mul q x).symm
  rw [he,← Measure.map_map quaternionToSU2_continuous.measurable hm,quaternionHaar_left]

theorem su2Haar_right (U : SU2) :
    su2Haar.map (fun V => V*U) = su2Haar := by
  obtain ⟨q,rfl⟩ := quaternionToSU2_surjective U
  have hm : Measurable (quaternionRight q) :=
    (sphereLift_continuous _).measurable
  have hM : Measurable (fun V : SU2 => V * quaternionToSU2 q) := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact continuous_subtype_val.mul continuous_const
  unfold su2Haar
  rw [Measure.map_map hM quaternionToSU2_continuous.measurable]
  have he : (fun V : SU2 => V * quaternionToSU2 q) ∘ quaternionToSU2 =
      quaternionToSU2 ∘ quaternionRight q := by
    funext x
    exact (quaternionToSU2_right q x).symm
  rw [he,← Measure.map_map quaternionToSU2_continuous.measurable hm,quaternionHaar_right]

theorem su2_traceSquare_law :
    su2Haar.map (fun U : SU2 => ((Matrix.trace U.val).re/2)^2) =
      quaternionSquareLaw := by
  have hm : Measurable (fun U : SU2 => ((Matrix.trace U.val).re/2)^2) := by
    apply Continuous.measurable
    unfold Matrix.trace
    fun_prop
  unfold su2Haar quaternionSquareLaw
  rw [Measure.map_map hm quaternionToSU2_continuous.measurable]
  congr 1
  funext q
  simp [Function.comp_def,quaternionToSU2_trace]

#print axioms quaternionMatrix_mul
#print axioms quaternionMatrix_det
#print axioms quaternionMatrix_unitary
#print axioms quaternionToSU2_mul
#print axioms quaternionToSU2_right
#print axioms quaternionMatrix_injective
#print axioms quaternionToSU2_injective
#print axioms su2_star_eq_adjugate
#print axioms su2_lower_row
#print axioms su2Quaternion_matrix
#print axioms su2Quaternion_norm
#print axioms quaternionToSU2_surjective
#print axioms quaternionToSU2_trace
#print axioms quaternionMatrix_continuous
#print axioms quaternionToSU2_continuous
#print axioms su2Haar_mass
#print axioms su2Haar_left
#print axioms su2Haar_right
#print axioms su2_traceSquare_law
end
end M14.EulerianSpin
