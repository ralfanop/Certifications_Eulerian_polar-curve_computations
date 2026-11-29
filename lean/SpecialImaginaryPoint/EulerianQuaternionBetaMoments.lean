import SpecialImaginaryPoint.EulerianQuaternionHaar
import SpecialImaginaryPoint.EulerianCatalanMomentBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Independent moment calculation for the actual normalized quaternion sphere
measure, using infinitesimal invariance under each of the three quaternion
one-parameter rotations. No angular law or beta marginal is assumed. -/
namespace M14.EulerianSpin
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Quaternion ENNReal Topology

local instance quaternionMomentQuaternionMeasurable : MeasurableSpace ℍ := borel ℍ
local instance quaternionMomentQuaternionBorel : BorelSpace ℍ := ⟨rfl⟩
local instance quaternionMomentQuaternionFiniteDim : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩
local instance : CompactSpace (UnitSphere ℍ) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℍ) 1)

def qr (q : UnitSphere ℍ) : ℝ := q.val.re
def qi (j : Fin 3) (q : UnitSphere ℍ) : ℝ :=
  if j = 0 then q.val.imI else if j = 1 then q.val.imJ else q.val.imK

theorem qr_continuous : Continuous qr :=
  Quaternion.continuous_re.comp continuous_subtype_val

theorem qi_continuous (j : Fin 3) : Continuous (qi j) := by
  fin_cases j <;> simp [qi] <;>
    first
    | exact Quaternion.continuous_imI.comp continuous_subtype_val
    | exact Quaternion.continuous_imJ.comp continuous_subtype_val
    | exact Quaternion.continuous_imK.comp continuous_subtype_val

theorem qr_abs_le (q : UnitSphere ℍ) : |qr q| ≤ 1 := by
  have h := quaternion_unit_coordinates q
  unfold qr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg q.val.imI,sq_nonneg q.val.imJ,sq_nonneg q.val.imK]

theorem qi_abs_le (j : Fin 3) (q : UnitSphere ℍ) : |qi j q| ≤ 1 := by
  have h := quaternion_unit_coordinates q
  fin_cases j <;> simp [qi,abs_le] <;>
    constructor <;> nlinarith [sq_nonneg q.val.re,sq_nonneg q.val.imI,sq_nonneg q.val.imJ,sq_nonneg q.val.imK]

def axisQuaternion (j : Fin 3) (t : ℝ) : ℍ :=
  ⟨Real.cos t, if j=0 then Real.sin t else 0,
    if j=1 then Real.sin t else 0, if j=2 then Real.sin t else 0⟩

theorem axisQuaternion_unit (j : Fin 3) (t : ℝ) : ‖axisQuaternion j t‖ = 1 := by
  have h : Quaternion.normSq (axisQuaternion j t) = 1 := by
    rw [Quaternion.normSq_def']
    fin_cases j <;> simp [axisQuaternion] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (axisQuaternion j t)]

def axisUnit (j : Fin 3) (t : ℝ) : UnitSphere ℍ :=
  ⟨axisQuaternion j t,by simpa [mem_sphere,dist_zero_right] using axisQuaternion_unit j t⟩

def rotA (j : Fin 3) (t : ℝ) (q : UnitSphere ℍ) :=
  Real.cos t * qr q - Real.sin t * qi j q
def rotB (j : Fin 3) (t : ℝ) (q : UnitSphere ℍ) :=
  Real.sin t * qr q + Real.cos t * qi j q

theorem rotation_coordinates (j : Fin 3) (t : ℝ) (q : UnitSphere ℍ) :
    qr (quaternionLeft (axisUnit j t) q) = rotA j t q ∧
    qi j (quaternionLeft (axisUnit j t) q) = rotB j t q := by
  fin_cases j <;> constructor <;>
    simp [qr,qi,rotA,rotB,axisUnit,axisQuaternion,quaternionLeft_value,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

theorem rotA_cont (j : Fin 3) (t : ℝ) : Continuous (rotA j t) :=
  (qr_continuous.const_mul _).sub ((qi_continuous j).const_mul _)
theorem rotB_cont (j : Fin 3) (t : ℝ) : Continuous (rotB j t) :=
  (qr_continuous.const_mul _).add ((qi_continuous j).const_mul _)

theorem rotA_abs_le (j : Fin 3) (t : ℝ) (q : UnitSphere ℍ) : |rotA j t q| ≤ 1 := by
  rw [← (rotation_coordinates j t q).1]
  exact qr_abs_le _
theorem rotB_abs_le (j : Fin 3) (t : ℝ) (q : UnitSphere ℍ) : |rotB j t q| ≤ 1 := by
  rw [← (rotation_coordinates j t q).2]
  exact qi_abs_le _ _

def rotationTest (j : Fin 3) (k : ℕ) (t : ℝ) (q : UnitSphere ℍ) :=
  rotA j t q^(k+1)*rotB j t q

def rotationDerivative (j : Fin 3) (k : ℕ) (t : ℝ) (q : UnitSphere ℍ) :=
  rotA j t q^(k+2)-((k:ℝ)+1)*rotA j t q^k*rotB j t q^2

theorem rotationTest_derivative (j : Fin 3) (k : ℕ) (t : ℝ) (q : UnitSphere ℍ) :
    HasDerivAt (fun u => rotationTest j k u q) (rotationDerivative j k t q) t := by
  have ha : HasDerivAt (fun u => rotA j u q) (-rotB j t q) t := by
    unfold rotA rotB
    convert (((Real.hasDerivAt_cos t).mul_const (qr q)).sub
      ((Real.hasDerivAt_sin t).mul_const (qi j q))) using 1 <;> ring
  have hb : HasDerivAt (fun u => rotB j u q) (rotA j t q) t := by
    unfold rotA rotB
    convert (((Real.hasDerivAt_sin t).mul_const (qr q)).add
      ((Real.hasDerivAt_cos t).mul_const (qi j q))) using 1 <;> ring
  unfold rotationTest rotationDerivative
  convert (ha.pow (k+1)).mul hb using 1 <;>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, Pi.mul_apply, Pi.pow_apply] <;> ring

theorem rotationDerivative_bound (j : Fin 3) (k : ℕ) (t : ℝ) (q : UnitSphere ℍ) :
    ‖rotationDerivative j k t q‖ ≤ (k:ℝ)+2 := by
  have ha (m : ℕ) : |rotA j t q|^m ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (rotA_abs_le j t q)
  have hb : |rotB j t q|^2 ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (rotB_abs_le j t q)
  have hc : ((k:ℝ)+1)*|rotA j t q|^k*|rotB j t q|^2 ≤ (k:ℝ)+1 := by
    calc
      _ ≤ ((k:ℝ)+1)*1*1 := by
        gcongr
        exact ha k
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  unfold rotationDerivative
  calc
    _ ≤ |rotA j t q^(k+2)| + |((k:ℝ)+1)*rotA j t q^k*rotB j t q^2| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
      linarith [ha (k+2)]

theorem quaternion_rotation_integral_constant (j : Fin 3) (k : ℕ) (t : ℝ) :
    (∫ q, rotationTest j k t q ∂quaternionHaar) =
      ∫ q, qr q^(k+1)*qi j q ∂quaternionHaar := by
  let f : UnitSphere ℍ → ℝ := fun q => qr q^(k+1)*qi j q
  have hf : Continuous f := (qr_continuous.pow _).mul (qi_continuous j)
  have hm : Measurable (quaternionLeft (axisUnit j t)) :=
    (sphereLift_continuous _).measurable
  have h := integral_map hm.aemeasurable
    (hf.measurable.aestronglyMeasurable : AEStronglyMeasurable f (quaternionHaar.map (quaternionLeft (axisUnit j t))))
  rw [quaternionHaar_left] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with q
  change rotationTest j k t q = qr (quaternionLeft (axisUnit j t) q)^(k+1)*qi j (quaternionLeft (axisUnit j t) q)
  rw [(rotation_coordinates j t q).1,(rotation_coordinates j t q).2]
  rfl

theorem quaternion_rotation_derivative_zero (j : Fin 3) (k : ℕ) :
    (∫ q, rotationDerivative j k 0 q ∂quaternionHaar) = 0 := by
  have hc (t : ℝ) : Continuous (rotationTest j k t) :=
    ((rotA_cont j t).pow _).mul (rotB_cont j t)
  have hd (t : ℝ) : Continuous (rotationDerivative j k t) :=
    ((rotA_cont j t).pow _).sub ((((rotA_cont j t).pow _).const_mul _).mul ((rotB_cont j t).pow _))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := quaternionHaar) (F := rotationTest j k) (F' := rotationDerivative j k)
    (x₀ := (0:ℝ)) (s := Set.univ) (bound := fun _ => (k:ℝ)+2)
    univ_mem
    (Filter.Eventually.of_forall fun t => (hc t).measurable.aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hd 0).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ => rotationDerivative_bound j k t q)
    (integrable_const _)
    (Filter.Eventually.of_forall fun q t _ => rotationTest_derivative j k t q)
  have he : (fun t => ∫ q, rotationTest j k t q ∂quaternionHaar) =
      fun _ : ℝ => ∫ q, qr q^(k+1)*qi j q ∂quaternionHaar := by
    funext t
    exact quaternion_rotation_integral_constant j k t
  have hh := h.2
  rw [he] at hh
  exact hh.unique (hasDerivAt_const 0 _)

def quaternionRealMoment (k : ℕ) := ∫ q, qr q^k ∂quaternionHaar
def quaternionMixedMoment (j : Fin 3) (k : ℕ) :=
  ∫ q, qr q^k*qi j q^2 ∂quaternionHaar

theorem quaternionMixedMoment_identity (j : Fin 3) (k : ℕ) :
    quaternionRealMoment (k+2) = ((k:ℝ)+1)*quaternionMixedMoment j k := by
  have h := quaternion_rotation_derivative_zero j k
  have he : (fun q => rotationDerivative j k 0 q) =
      fun q => qr q^(k+2)-((k:ℝ)+1)*(qr q^k*qi j q^2) := by
    funext q
    simp [rotationDerivative,rotA,rotB] <;> ring
  rw [he,integral_sub,integral_const_mul] at h
  · unfold quaternionRealMoment quaternionMixedMoment
    linarith
  · exact (qr_continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (((qr_continuous.pow _).mul ((qi_continuous j).pow _)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem quaternionRealMoment_recurrence (k : ℕ) :
    ((k:ℝ)+4)*quaternionRealMoment (k+2) =
      ((k:ℝ)+1)*quaternionRealMoment k := by
  have hi (j : Fin 3) : Integrable (fun q => qr q^k*qi j q^2) quaternionHaar :=
    ((qr_continuous.pow _).mul ((qi_continuous j).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun q => qr q^(k+2)) quaternionHaar :=
    (qr_continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (q : UnitSphere ℍ) : qr q^k =
      qr q^(k+2)+qr q^k*qi 0 q^2+qr q^k*qi 1 q^2+qr q^k*qi 2 q^2 := by
    simp [qr,qi,pow_add]
    linear_combination -q.val.re^k*(quaternion_unit_coordinates q)
  have he : quaternionRealMoment k =
      quaternionRealMoment (k+2)+quaternionMixedMoment 0 k+
        quaternionMixedMoment 1 k+quaternionMixedMoment 2 k := by
    unfold quaternionRealMoment quaternionMixedMoment
    calc
      _ = ∫ q, qr q^(k+2)+qr q^k*qi 0 q^2+qr q^k*qi 1 q^2+qr q^k*qi 2 q^2 ∂quaternionHaar := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact hpoint q
      _ = _ := by
        have h01 : Integrable (fun q => qr q^(k+2)+qr q^k*qi 0 q^2) quaternionHaar := hr.add (hi 0)
        have h012 : Integrable (fun q => qr q^(k+2)+qr q^k*qi 0 q^2+qr q^k*qi 1 q^2) quaternionHaar := h01.add (hi 1)
        rw [integral_add h012 (hi 2), integral_add h01 (hi 1), integral_add hr (hi 0)]
  linear_combination (quaternionMixedMoment_identity 0 k) +
    (quaternionMixedMoment_identity 1 k) + (quaternionMixedMoment_identity 2 k) -
    ((k:ℝ)+1)*he

theorem quaternionSquareLaw_moments (n : ℕ) :
    (∫ t, t^n ∂quaternionSquareLaw) = catMoment n := by
  rw [quaternionSquareLaw_integral (fun t : ℝ => t^n) (by fun_prop)]
  simp only [← pow_mul]
  change quaternionRealMoment (2*n) = catMoment n
  induction n with
  | zero =>
    simp [quaternionRealMoment, catMoment_zero, Measure.real, quaternionHaar_mass]
  | succ n ih =>
    have h := quaternionRealMoment_recurrence (2*n)
    rw [show 2*(n+1)=2*n+2 by omega]
    rw [ih] at h
    push_cast at h
    have hh := catMoment_recurrence n
    apply mul_left_cancel₀ (show (n:ℝ)+2 ≠ 0 by positivity)
    linarith

#print axioms qr_continuous
#print axioms qi_continuous
#print axioms qr_abs_le
#print axioms qi_abs_le
#print axioms axisQuaternion_unit
#print axioms rotation_coordinates
#print axioms rotA_cont
#print axioms rotB_cont
#print axioms rotA_abs_le
#print axioms rotB_abs_le
#print axioms rotationTest_derivative
#print axioms rotationDerivative_bound
#print axioms quaternion_rotation_integral_constant
#print axioms quaternion_rotation_derivative_zero
#print axioms quaternionMixedMoment_identity
#print axioms quaternionRealMoment_recurrence
#print axioms quaternionSquareLaw_moments
end
end M14.EulerianSpin
