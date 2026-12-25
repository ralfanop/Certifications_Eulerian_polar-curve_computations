import M15_V574D_PhysicalTrace
import M15_Jost540_GlobalPencil

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm

variable (P : Profile)
local notation "H" => Ltwo P.measure

theorem outgoingPencil_null_of_det_zero (σ : ℝ) (z : ℂ) (hd : concreteMinorDet P σ z = 0) :
    ∃ f : H, f ≠ 0 ∧ outgoingPencil P σ z f = 0 := by
  let u := Ring.inverse (1-volterraOp P σ z) ((Complex.I/2) • constantVector P)
  let ell := innerSL ℂ (dualWeight P σ z)
  have he : 1+ell u = 0 := (global_rank_correction P σ z).trans hd
  have hu : u ≠ 0 := by
    intro h
    simp [h] at he
  have hr : (1+updateRank u ell) u = 0 := by
    simp only [add_apply,one_apply,updateRank,smulRight_apply]
    calc
      _ = (1+ell u) • u := by rw [add_smul,one_smul]
      _ = 0 := by rw [he,zero_smul]
  have hfact : (phaseOp P false * outgoingPencil P σ z * phaseOp P true) u = 0 := by
    rw [outgoingPencil_factor]
    change ((1-volterraOp P σ z)*(1+Ring.inverse (1-volterraOp P σ z) *
      (rankKernel P σ z).op P.measure)) u = 0
    rw [rankKernel_rank_one]
    change ((1-volterraOp P σ z)*(1+Ring.inverse (1-volterraOp P σ z)*
      updateRank ((Complex.I/2) • constantVector P) ell)) u = 0
    rw [updateRank_left,mul_apply]
    change (1-volterraOp P σ z) ((1+updateRank u ell) u) = 0
    rw [hr,map_zero]
  refine ⟨phaseOp P true u,?_,?_⟩
  · intro h
    apply hu
    have hh := congrArg (fun (f : H) => phaseOp P false f) h
    change phaseOp P false (phaseOp P true u) = phaseOp P false 0 at hh
    rw [map_zero,← mul_apply,phaseOp_inverse_left,one_apply] at hh
    exact hh
  · rw [mul_apply,mul_apply] at hfact
    have hh := congrArg (fun (f : H) => phaseOp P true f) hfact
    change phaseOp P true (phaseOp P false (outgoingPencil P σ z (phaseOp P true u))) = phaseOp P true 0 at hh
    rw [map_zero,← mul_apply,phaseOp_inverse_right,one_apply] at hh
    exact hh

theorem outgoingPencil_unit_iff_det (σ : ℝ) (z : ℂ) :
    IsUnit (outgoingPencil P σ z) ↔ concreteMinorDet P σ z ≠ 0 := by
  refine ⟨?_,outgoingPencil_unit P σ z⟩
  intro h hd
  obtain ⟨f,hf,hk⟩ := outgoingPencil_null_of_det_zero P σ z hd
  apply hf
  calc
    f = (Ring.inverse (outgoingPencil P σ z)*outgoingPencil P σ z) f := by
      rw [Ring.inverse_mul_cancel _ h,one_apply]
    _ = 0 := by rw [mul_apply,hk,map_zero]

end M15.Jost522.Fredholm.Parametric

