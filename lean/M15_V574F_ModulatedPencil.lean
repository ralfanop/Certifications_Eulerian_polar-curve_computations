import M15_V574F_DeterminantGerm

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (ν : Measure ℝ) [IsFiniteMeasure ν] [Nontrivial (Ltwo ν)]
variable (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
local notation "H" => Ltwo ν
local notation "Op" => H →L[ℂ] H
local notation "V" => (volKernel k U hU C hC).op ν
local notation "M" => (modKernel k U hU C hC).op ν
local notation "u" => ((Complex.I/2) • constVec ν)
local notation "E" => ell ν U hU C hC

theorem mod_pencil_rank : (1+M : Op) = (1-V)+updateRank u E := by
  rw [modKernel_rank_minus_vol k ν U hU C hC]
  abel

theorem mod_pencil_scalar : 1+E (Ring.inverse (1-V) u) = minorDet k ν U := by
  have hv : IsUnit (1-V) := vol_resolvent_unit k ν U hU C hC
  have h := rank_correction_amplitude k ν U hU C hC 1 (by simpa only [one_smul] using hv)
  unfold rankCorrection scaledResolvent at h
  simp only [one_smul,one_mul] at h
  rw [h]
  simpa only [one_mul] using (integral_minor_jost_pais k ν U hU C hC).symm

theorem mod_pencil_unit_iff_det : IsUnit (1+M : Op) ↔ minorDet k ν U ≠ 0 := by
  have hv := vol_resolvent_unit k ν U hU C hC
  rw [mod_pencil_rank k ν U hU C hC]
  refine ⟨?_,fun hd => rank_pencil_unit _ _ _ hv (by rwa [mod_pencil_scalar k ν U hU C hC])⟩
  intro hp hd
  let v := Ring.inverse (1-V) u
  have he : 1+E v = 0 := (mod_pencil_scalar k ν U hU C hC).trans hd
  have hn : v ≠ 0 := by intro h; simp [h] at he
  have hr : (1+updateRank v E) v = 0 := by
    simp only [add_apply,one_apply,updateRank,smulRight_apply]
    calc
      _ = (1+E v) • v := by rw [add_smul,one_smul]
      _ = 0 := by rw [he,zero_smul]
  have hz : ((1-V)+updateRank u E) v = 0 := by
    rw [rank_pencil_factor _ _ _ hv,mul_apply]
    exact (congrArg (fun w : H => (1-V : Op) w) hr).trans (map_zero _)
  exact hn ((ContinuousLinearMap.isUnit_iff_bijective.mp hp).1 (hz.trans (map_zero _).symm))

end M15.Jost522.Fredholm.ComplexWave
