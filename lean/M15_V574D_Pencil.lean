import M15_V574D_PencilNull
noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "H" => Ltwo base.measure
local notation "K" => Ltwo (Profile.measure P)
local notation "U" => generalFrequencyUnitary base q hq
local notation "A" => generalPhysicalOperator base q hq
local notation "D" => generalFrequencyDet base q hq
local notation "W" => generalFrequencyWronskian base q hq

def generalPhysicalPencil (σ : ℝ) (z : ℂ) : H →L[ℂ] H := 1+A σ z

theorem generalPhysicalPencil_intertwines (σ : ℝ) (z : ℂ) (f : H) :
    outgoingPencil P σ z (U f) = U (generalPhysicalPencil base q hq σ z f) := by
  change (1+generalFrequencyOperator base q hq σ z) (U f) = U ((1+A σ z) f)
  rw [add_apply,add_apply,one_apply,one_apply,map_add,generalFrequencyUnitary_intertwines]

def physicalPullback (B : K →L[ℂ] K) : H →L[ℂ] H :=
  (U).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
     (B.comp (U).toContinuousLinearEquiv.toContinuousLinearMap)

theorem physicalPullback_apply (B : K →L[ℂ] K) (f : H) :
    physicalPullback base q hq B f = (U).symm (B (U f)) := rfl

theorem generalPhysicalPencil_unit_of_det (σ : ℝ) (z : ℂ) (hd : D σ z ≠ 0) :
    IsUnit (generalPhysicalPencil base q hq σ z) := by
  let B := outgoingPencil P σ z
  let C := Ring.inverse B
  have hb : IsUnit B := outgoingPencil_unit P σ z hd
  have hl : B*C = 1 := Ring.mul_inverse_cancel _ hb
  have hr : C*B = 1 := Ring.inverse_mul_cancel _ hb
  refine isUnit_iff_exists.mpr ⟨physicalPullback base q hq C,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    rw [mul_apply,one_apply]
    apply (U).injective
    rw [← generalPhysicalPencil_intertwines,physicalPullback_apply,(U).apply_symm_apply]
    change (B*C) (U f) = U f
    rw [hl,one_apply]
  · apply ContinuousLinearMap.ext
    intro f
    rw [mul_apply,one_apply,physicalPullback_apply,← generalPhysicalPencil_intertwines]
    change (U).symm ((C*B) (U f)) = f
    rw [hr,one_apply,(U).symm_apply_apply]

theorem generalPhysicalPencil_null_of_det_zero (σ : ℝ) (z : ℂ) (hd : D σ z = 0) :
    ∃ f : H, f ≠ 0 ∧ generalPhysicalPencil base q hq σ z f = 0 := by
  obtain ⟨f,hf,hker⟩ := outgoingPencil_null_of_det_zero P σ z hd
  refine ⟨(U).symm f,?_,?_⟩
  · intro h
    apply hf
    calc
      f = U ((U).symm f) := ((U).apply_symm_apply f).symm
      _ = 0 := by rw [h,map_zero]
  · apply (U).injective
    rw [← generalPhysicalPencil_intertwines,(U).apply_symm_apply,hker,map_zero]

theorem generalPhysicalPencil_unit_iff_det (σ : ℝ) (z : ℂ) :
    IsUnit (generalPhysicalPencil base q hq σ z) ↔ D σ z ≠ 0 := by
  refine ⟨?_,generalPhysicalPencil_unit_of_det base q hq σ z⟩
  intro h hd
  obtain ⟨f,hf,hker⟩ := generalPhysicalPencil_null_of_det_zero base q hq σ z hd
  apply hf
  calc
    f = (Ring.inverse (generalPhysicalPencil base q hq σ z)*generalPhysicalPencil base q hq σ z) f := by
      rw [Ring.inverse_mul_cancel _ h,one_apply]
    _ = 0 := by rw [mul_apply,hker,map_zero]

theorem generalPhysicalPencil_unit_iff_wronskian (σ : ℝ) (z : ℂ) (x : ℝ) :
    IsUnit (generalPhysicalPencil base q hq σ z) ↔ W σ z x ≠ 0 := by
  rw [generalPhysicalPencil_unit_iff_det,generalFrequencyWronskian_identity]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [mul_ne_zero,Complex.I_ne_zero,hq']

theorem generalPhysicalPencil_real_unit (σ d : ℝ) :
    IsUnit (generalPhysicalPencil base q hq σ (d:ℂ)) :=
  (generalPhysicalPencil_unit_iff_det base q hq σ d).mpr
    (generalFrequencyDet_nonzero base q hq σ d)

theorem generalPhysicalPencil_null_of_wronskian_zero (σ : ℝ) (z : ℂ) (x : ℝ)
    (hw : W σ z x = 0) : ∃ f : H, f ≠ 0 ∧ generalPhysicalPencil base q hq σ z f = 0 := by
  apply generalPhysicalPencil_null_of_det_zero
  by_contra h
  exact (generalPhysicalPencil_unit_iff_wronskian base q hq σ z x).mp
    ((generalPhysicalPencil_unit_iff_det base q hq σ z).mpr h) hw

theorem generalWronskian_nonzero_real (σ d x : ℝ) : W σ (d:ℂ) x ≠ 0 :=
  (generalPhysicalPencil_unit_iff_wronskian base q hq σ d x).mp (generalPhysicalPencil_real_unit base q hq σ d)

end M15.Jost522.Fredholm.Parametric.General
