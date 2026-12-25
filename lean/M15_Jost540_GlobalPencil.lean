import M15_Jost540_GlobalVolterra

/-! The weighted outgoing pencil is invertible at every real coupling and
every strictly positive real wave number. No norm-small base assumption. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm

variable (P : Profile)
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H
local notation "V" => volterraOp P
local notation "U" => fun σ z => Ring.inverse (1-V σ z)
abbrev rankOp (σ : ℝ) (z : ℂ) := (rankKernel P σ z).op P.measure
local notation "R" => rankOp P

def outgoingPencil (σ : ℝ) (z : ℂ) : Op := 1+P.G*couplingOp P σ z

theorem outgoingPencil_phase (σ : ℝ) (z : ℂ) :
    phaseOp P false * outgoingPencil P σ z * phaseOp P true =
      1 - V σ z + R σ z := by
  unfold outgoingPencil
  rw [mul_add,mul_one,add_mul,phaseOp_inverse_left,phase_operator_decomposition]
  unfold volterraOp
  abel

theorem outgoingPencil_factor (σ : ℝ) (z : ℂ) :
    phaseOp P false * outgoingPencil P σ z * phaseOp P true =
    (1-V σ z)*(1+(U σ z)*(R σ z)) := by
  rw [outgoingPencil_phase,mul_add,mul_one,← mul_assoc,
    Ring.mul_inverse_cancel _ (volterra_inverse_unit P σ z),one_mul]

theorem outgoingPencil_rank_unit (σ : ℝ) (z : ℂ) (hd : concreteMinorDet P σ z ≠ 0) :
    IsUnit (1+(U σ z)*(R σ z)) := by
  change IsUnit (1+(U σ z)*((rankKernel P σ z).op P.measure))
  rw [rankKernel_rank_one]
  change IsUnit (1+(Ring.inverse (1-V σ z))*updateRank ((Complex.I/2) • constantVector P) (innerSL ℂ (dualWeight P σ z)))
  rw [updateRank_left]
  apply rank_one_unit
  rw [global_rank_correction P σ z]
  exact hd

theorem outgoingPencil_unit (σ : ℝ) (z : ℂ) (hd : concreteMinorDet P σ z ≠ 0) :
    IsUnit (outgoingPencil P σ z) := by
  have hp := (volterra_inverse_unit P σ z).mul (outgoingPencil_rank_unit P σ z hd)
  rw [← outgoingPencil_factor P σ z] at hp
  have hphase1 : IsUnit (phaseOp P true) :=
    isUnit_iff_exists.mpr ⟨phaseOp P false, phaseOp_inverse_right P,phaseOp_inverse_left P⟩
  have hphase2 : IsUnit (phaseOp P false) :=
    isUnit_iff_exists.mpr ⟨phaseOp P true, phaseOp_inverse_left P,phaseOp_inverse_right P⟩
  have he := (hphase1.mul hp).mul hphase2
  have heq : phaseOp P true * (phaseOp P false * outgoingPencil P σ z * phaseOp P true) *
      phaseOp P false = outgoingPencil P σ z := by
    calc
      _ = (phaseOp P true*phaseOp P false)*outgoingPencil P σ z*(phaseOp P true*phaseOp P false) := by noncomm_ring
      _ = _ := by rw [phaseOp_inverse_right,one_mul,mul_one]
  rwa [heq] at he

theorem outgoingPencil_real_unit (σ d : ℝ) :
    IsUnit (outgoingPencil P σ (d:ℂ)) := by
  apply outgoingPencil_unit P
  rw [concrete_integral_minor_jost_pais P]
  exact real_incoming_nonzero P σ d

theorem outgoingPencil_zero (σ : ℝ) : outgoingPencil P σ 0 = 1+P.G*P.V := by
  rw [outgoingPencil,couplingOp_eq]
  simp

theorem outgoingPencil_base_unit :
    IsUnit (1+P.G*P.V) := by
  simpa only [Complex.ofReal_zero, outgoingPencil_zero] using outgoingPencil_real_unit P 1 0

def outgoingRadial : Op := M15.Fredholm.radial P.G P.V P.Wop

theorem outgoingRadial_nuclear : Nuclear (outgoingRadial P) :=
  radial_nuclear _ _ _ P.G_astra_nuclear

theorem outgoingRadial_eq : (1+P.G*P.V)*outgoingRadial P = P.G*P.Wop :=
  radial_equation _ _ _ (outgoingPencil_base_unit P)

theorem outgoingPencil_relative (σ : ℝ) (z : ℂ) :
    outgoingPencil P σ z = (1+P.G*P.V)*(1-((σ:ℂ)*z) • outgoingRadial P) := by
  rw [outgoingPencil,couplingOp_eq]
  rw [mul_comm z (σ:ℂ)]
  exact pencil _ _ _ (outgoingPencil_base_unit P) _

theorem outgoingPencil_relative_unit (σ d : ℝ) :
    IsUnit (1-((σ:ℂ)*(d:ℂ)) • outgoingRadial P) := by
  have hb := outgoingPencil_base_unit P
  have h := outgoingPencil_real_unit P σ d
  rw [outgoingPencil_relative P σ] at h
  have hi : IsUnit (Ring.inverse (1+P.G*P.V)) := isUnit_iff_exists.mpr
    ⟨_,Ring.inverse_mul_cancel _ hb,Ring.mul_inverse_cancel _ hb⟩
  have hh := hi.mul h
  have he : (Ring.inverse (1+P.G*P.V) * ((1+P.G*P.V)*(1-((σ:ℂ)*(d:ℂ)) • outgoingRadial P))) =
      1-((σ:ℂ)*(d:ℂ)) • outgoingRadial P := by
    rw [← mul_assoc,Ring.inverse_mul_cancel _ hb,one_mul]
  rwa [he] at hh

variable (q : ℝ) (hq : 0 < q)
local notation "Pq" => frequencyProfile q hq

theorem frequencyPencil_real_unit (σ d : ℝ) :
    IsUnit (1+frequencyOperator q hq σ (d:ℂ)) := outgoingPencil_real_unit Pq σ d

theorem frequencyPencil_unit_of_det (σ : ℝ) (z : ℂ)
    (hD : frequencyDet q hq σ z ≠ 0) :
    IsUnit (1+frequencyOperator q hq σ z) := outgoingPencil_unit Pq σ z hD

theorem frequencyRadial_equation :
    (1+(frequencyProfile q hq).G*(frequencyProfile q hq).V)*outgoingRadial Pq = (frequencyProfile q hq).G*(frequencyProfile q hq).Wop := outgoingRadial_eq Pq

theorem frequencyPencil_relative (σ : ℝ) (z : ℂ) :
    1+frequencyOperator q hq σ z =
    (1+(frequencyProfile q hq).G*(frequencyProfile q hq).V)*(1-((σ:ℂ)*z) • outgoingRadial Pq) := outgoingPencil_relative Pq σ z

end M15.Jost522.Fredholm.Parametric
