import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Normalized Euclidean sphere measure and its invariance under the actual
left and right multiplications by unit quaternions. This uses Mathlib's
cone construction of sphere measure, not an assumed angular law. -/
namespace M14.EulerianSpin
noncomputable section
open Set Metric MeasureTheory
open scoped Quaternion Pointwise ENNReal

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

def sphereLift (e : E ≃ₗᵢ[ℝ] E) (x : UnitSphere E) : UnitSphere E :=
  ⟨e x.val,by simpa [mem_sphere,dist_zero_right,e.norm_map] using x.property⟩

theorem sphereLift_continuous (e : E ≃ₗᵢ[ℝ] E) :
    Continuous (sphereLift e) := by
  apply Continuous.subtype_mk
  exact e.continuous.comp continuous_subtype_val

theorem sphereLift_symm_apply (e : E ≃ₗᵢ[ℝ] E) (x : UnitSphere E) :
    sphereLift e.symm (sphereLift e x)=x := by
  apply Subtype.ext
  exact e.symm_apply_apply x.val

theorem sphereCone_preimage (e : E ≃ₗᵢ[ℝ] E) (S : Set (UnitSphere E)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereLift e ⁻¹' S)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · rintro ⟨a,ha,q,⟨u,hu,rfl⟩,rfl⟩
    change e (a • u.val) ∈ (Ioo (0:ℝ) 1 • (Subtype.val '' S) : Set E)
    refine ⟨a,ha,(sphereLift e u).val,⟨sphereLift e u,hu,rfl⟩,?_⟩
    change a • e u.val = e (a • u.val)
    exact (e.map_smul a u.val).symm
  · intro hx
    change e x ∈ (Ioo (0:ℝ) 1 • (Subtype.val '' S) : Set E) at hx
    rcases hx with ⟨a,ha,q,⟨u,hu,rfl⟩,he⟩
    let v := sphereLift e.symm u
    have hv : sphereLift e v = u := by
      apply Subtype.ext
      exact e.apply_symm_apply u.val
    refine ⟨a,ha,v.val,⟨v,?_,rfl⟩,?_⟩
    · change sphereLift e v ∈ S
      rw [hv]
      exact hu
    · apply e.injective
      rw [e.map_smul]
      change a • e (e.symm u.val) = e x
      rw [e.apply_symm_apply]
      exact he

theorem sphereVolume_invariant (e : E ≃ₗᵢ[ℝ] E) :
    ((volume : Measure E).toSphere).map (sphereLift e) =
      (volume : Measure E).toSphere := by
  apply Measure.ext
  intro S hS
  have hf := (sphereLift_continuous e).measurable
  rw [Measure.map_apply hf hS,Measure.toSphere_apply' _ (hf hS),
    Measure.toSphere_apply' _ hS,sphereCone_preimage]
  have hm := congrArg (fun μ : Measure E => μ (Ioo (0:ℝ) 1 • (Subtype.val '' S)))
    e.measurePreserving.map_eq
  change (volume : Measure E).map e (Ioo (0:ℝ) 1 • (Subtype.val '' S)) =
      (volume : Measure E) (Ioo (0:ℝ) 1 • (Subtype.val '' S)) at hm
  rw [← LinearIsometryEquiv.coe_toMeasurableEquiv e,
    e.toMeasurableEquiv.map_apply] at hm
  change (volume : Measure E) (e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S))) = _ at hm
  rw [hm]

def normalizedSphereVolume : Measure (UnitSphere E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

theorem normalizedSphereVolume_univ :
    normalizedSphereVolume (E:=E) univ = 1 := by
  have h0 : (volume : Measure E).toSphere univ ≠ 0 := by
    intro hz
    apply Measure.toSphere_ne_zero (volume : Measure E)
    apply Measure.ext
    intro S hS
    have hle : (volume : Measure E).toSphere S ≤ (volume : Measure E).toSphere univ :=
      measure_mono (subset_univ S)
    rw [hz] at hle
    have hzero : (volume : Measure E).toSphere S = 0 := le_antisymm hle bot_le
    simpa using hzero
  have htop : (volume : Measure E).toSphere univ ≠ ∞ :=
    (measure_lt_top _ _).ne
  unfold normalizedSphereVolume
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 htop]

theorem normalizedSphereVolume_invariant (e : E ≃ₗᵢ[ℝ] E) :
    (normalizedSphereVolume (E:=E)).map (sphereLift e) =
      normalizedSphereVolume (E:=E) := by
  unfold normalizedSphereVolume
  rw [Measure.map_smul _ (sphereLift_continuous e).measurable.aemeasurable,
    sphereVolume_invariant]

#print axioms normalizedSphereVolume_invariant
end Sphere

section Quaternion

local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective

def quaternionLeftIso (q : ℍ) (hq : ‖q‖=1) : ℍ ≃ₗᵢ[ℝ] ℍ := by
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  let e : ℍ ≃ₗ[ℝ] ℍ := {
    toFun := fun x => q*x
    invFun := fun x => q⁻¹*x
    left_inv := fun x => by dsimp; rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    right_inv := fun x => by dsimp; rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    map_add' := fun x y => mul_add q x y
    map_smul' := fun c x => by simp [mul_smul_comm]
    }
  exact ⟨e, fun x => by change ‖q*x‖ = ‖x‖; rw [norm_mul,hq,one_mul]⟩

def quaternionRightIso (q : ℍ) (hq : ‖q‖=1) : ℍ ≃ₗᵢ[ℝ] ℍ := by
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  let e : ℍ ≃ₗ[ℝ] ℍ := {
    toFun := fun x => x*q
    invFun := fun x => x*q⁻¹
    left_inv := fun x => by dsimp; rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
    right_inv := fun x => by dsimp; rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]
    map_add' := fun x y => add_mul x y q
    map_smul' := fun c x => by simp [smul_mul_assoc]
    }
  exact ⟨e, fun x => by change ‖x*q‖ = ‖x‖; rw [norm_mul,hq,mul_one]⟩

def quaternionHaar : Measure (UnitSphere ℍ) := normalizedSphereVolume

def quaternionLeft (q : UnitSphere ℍ) : UnitSphere ℍ → UnitSphere ℍ :=
  sphereLift (quaternionLeftIso q.val (by simpa [mem_sphere,dist_zero_right] using q.property))

def quaternionRight (q : UnitSphere ℍ) : UnitSphere ℍ → UnitSphere ℍ :=
  sphereLift (quaternionRightIso q.val (by simpa [mem_sphere,dist_zero_right] using q.property))

theorem quaternionLeft_value (q x : UnitSphere ℍ) :
    (quaternionLeft q x).val=q.val*x.val := rfl

theorem quaternionRight_value (q x : UnitSphere ℍ) :
    (quaternionRight q x).val=x.val*q.val := rfl

theorem quaternionHaar_mass : quaternionHaar univ=1 :=
  normalizedSphereVolume_univ

theorem quaternionHaar_left (q : UnitSphere ℍ) :
    quaternionHaar.map (quaternionLeft q)=quaternionHaar := by
  unfold quaternionHaar quaternionLeft
  exact normalizedSphereVolume_invariant _

theorem quaternionHaar_right (q : UnitSphere ℍ) :
    quaternionHaar.map (quaternionRight q)=quaternionHaar := by
  unfold quaternionHaar quaternionRight
  exact normalizedSphereVolume_invariant _

theorem quaternion_unit_coordinates (q : UnitSphere ℍ) :
    q.val.re^2+q.val.imI^2+q.val.imJ^2+q.val.imK^2=1 := by
  have hq : ‖q.val‖=1 := by simpa [mem_sphere,dist_zero_right] using q.property
  rw [← Quaternion.normSq_def',Quaternion.normSq_eq_norm_mul_self,hq,mul_one]

theorem quaternion_re_square_range (q : UnitSphere ℍ) :
    q.val.re^2 ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  nlinarith [quaternion_unit_coordinates q,sq_nonneg q.val.imI,
    sq_nonneg q.val.imJ,sq_nonneg q.val.imK]

def quaternionSquareLaw : Measure ℝ :=
  quaternionHaar.map (fun q : UnitSphere ℍ => q.val.re^2)

theorem quaternionSquareLaw_mass : quaternionSquareLaw univ=1 := by
  unfold quaternionSquareLaw
  have hm : Measurable (fun q : UnitSphere ℍ => q.val.re^2) :=
    ((Quaternion.continuous_re.comp continuous_subtype_val).pow 2).measurable
  rw [Measure.map_apply hm
    MeasurableSet.univ,preimage_univ,quaternionHaar_mass]

theorem quaternionSquareLaw_supported :
    quaternionSquareLaw (Icc (0:ℝ) 1)=1 := by
  unfold quaternionSquareLaw
  have hm : Measurable (fun q : UnitSphere ℍ => q.val.re^2) :=
    ((Quaternion.continuous_re.comp continuous_subtype_val).pow 2).measurable
  rw [Measure.map_apply hm
    measurableSet_Icc]
  have he : (fun q : UnitSphere ℍ => q.val.re^2) ⁻¹' Icc (0:ℝ) 1 = univ := by
    ext q
    simp only [mem_preimage,mem_univ,iff_true]
    exact quaternion_re_square_range q
  rw [he,quaternionHaar_mass]


/-! Integration against the actual quaternion square law is transported
back to the normalized sphere measure without assuming a beta density. -/
theorem quaternionSquareLaw_integral (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ t, f t ∂quaternionSquareLaw =
      ∫ q : UnitSphere ℍ, f (q.val.re^2) ∂quaternionHaar := by
  unfold quaternionSquareLaw
  have hm : Measurable (fun q : UnitSphere ℍ => q.val.re^2) :=
    ((Quaternion.continuous_re.comp continuous_subtype_val).pow 2).measurable
  exact integral_map hm.aemeasurable hf.aestronglyMeasurable

#print axioms quaternionSquareLaw_integral

end Quaternion

#print axioms sphereLift_continuous
#print axioms sphereLift_symm_apply
#print axioms sphereCone_preimage
#print axioms sphereVolume_invariant
#print axioms normalizedSphereVolume_univ
#print axioms quaternionLeft_value
#print axioms quaternionRight_value
#print axioms quaternionHaar_mass
#print axioms quaternionHaar_left
#print axioms quaternionHaar_right
#print axioms quaternion_unit_coordinates
#print axioms quaternion_re_square_range
#print axioms quaternionSquareLaw_mass
#print axioms quaternionSquareLaw_supported
end
end M14.EulerianSpin
