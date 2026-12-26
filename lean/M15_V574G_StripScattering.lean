import M15_V574G_StripHolomorphic
import M15_V574G_OutgoingObstruction

/-! The outgoing continuation of the Wronskian and reciprocal determinant
on the exponential-moment strip; distinction from the incoming branch. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology Matrix
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)
variable (base : Profile)

theorem upperWitness_raw (k : UpperWave) (x y : ℝ) :
    outgoingRaw k.q x y = physicalGreen k x y := (physicalGreen_exact k x y).symm

theorem allPhysicalMinor_agrees (k : UpperWave) (σ : ℝ) (z : ℂ)
    {n : ℕ} (x : TupleSpace n) :
    allPhysicalMinor k.q (couplingWeight base σ z) x = physicalMinor k base σ z x := by
  unfold allPhysicalMinor physicalMinor
  simp_rw [upperWitness_raw]

theorem allPhysicalTerm_agrees (k : UpperWave) (σ : ℝ) (z : ℂ) (n : ℕ) :
    allPhysicalTerm k.q base.measure (couplingWeight base σ z) n = physicalTerm k base σ z n := by
  unfold allPhysicalTerm physicalTerm
  simp_rw [allPhysicalMinor_agrees]

theorem frequencyDet_agrees_closed_upper (b : ℝ) (hb : 0 ≤ b)
    (hν : Integrable (expWeight b) base.measure) (k : UpperWave) (σ : ℝ) (z : ℂ) :
    frequencyDet base.measure (couplingWeight base σ z) k.q = determinant k base σ z := by
  rw [frequencyDet_full_strip b hb k.q (by linarith [k.im_nonneg]) _ hν _ (couplingWeight_cont base σ z)
      _ (couplingWeight_norm base σ z),determinant_full_minors]
  simp_rw [allPhysicalTerm_agrees]

theorem physical_frequency_strip_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (hν : Integrable (expWeight b) base.measure) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (frequencyDet base.measure (couplingWeight base σ z)) (puncturedStrip b) :=
  frequencyDet_strip_holomorphic b hb base.measure hν _ (couplingWeight_cont base σ z) _ (couplingWeight_norm base σ z)

theorem frequencyWronskian_strip_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (hν : Integrable (expWeight b) base.measure) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (frequencyWronskian base σ z) (puncturedStrip b) := by
  unfold frequencyWronskian
  exact ((differentiable_const _).mul differentiable_id).differentiableOn.mul
    (physical_frequency_strip_holomorphic base b hb hν σ z)

theorem frequencyWronskian_agrees_closed_upper (b : ℝ) (hb : 0 ≤ b)
    (hν : Integrable (expWeight b) base.measure) (k : UpperWave) (σ : ℝ) (z : ℂ) (x : ℝ) :
    frequencyWronskian base σ z k.q = wronskian k base σ z x := by
  rw [frequencyWronskian,frequencyDet_agrees_closed_upper base b hb hν k σ z,wronskian_identity]

def stripRegular (b : ℝ) (σ : ℝ) (z : ℂ) : Set ℂ :=
    puncturedStrip b ∩ {q | frequencyDet base.measure (couplingWeight base σ z) q ≠ 0}

theorem stripTransmission_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (hν : Integrable (expWeight b) base.measure) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (analyticTransmission base σ z) (stripRegular base b σ z) := by
  intro q hq
  exact ((physical_frequency_strip_holomorphic base b hb hν σ z q hq.1).mono inter_subset_left).inv hq.2

theorem stripTransmission_wronskian (b : ℝ) (σ : ℝ) (z q : ℂ)
    (hq : q ∈ stripRegular base b σ z) :
    analyticTransmission base σ z q = 2*Complex.I*q/frequencyWronskian base σ z q := by
  have hq0 : q ≠ 0 := hq.1.2
  have hd : frequencyDet base.measure (couplingWeight base σ z) q ≠ 0 := hq.2
  unfold analyticTransmission frequencyWronskian
  field_simp [hq0,hd,Complex.I_ne_zero]

theorem stripWronskian_zero_iff_det (b : ℝ) (σ : ℝ) (z q : ℂ)
    (hq : q ∈ puncturedStrip b) :
    frequencyWronskian base σ z q = 0 ↔ frequencyDet base.measure (couplingWeight base σ z) q = 0 := by
  have hq0 : q ≠ 0 := hq.2
  simp [frequencyWronskian,hq0]

def cutoffWronskian (ν : Measure ℝ) (R : ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    2*Complex.I*q*cutoffDet ν R U q

def cutoffRegular (ν : Measure ℝ) (R : ℝ) (U : ℝ → ℂ) : Set ℂ :=
    {q | q ≠ 0 ∧ cutoffDet ν R U q ≠ 0}

def cutoffTransmission (ν : Measure ℝ) (R : ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    (cutoffDet ν R U q)⁻¹

theorem cutoffWronskian_holomorphic (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ) (hR : 0 ≤ R)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (cutoffWronskian ν R U) {q | q ≠ 0} := by
  unfold cutoffWronskian
  exact ((differentiable_const _).mul differentiable_id).differentiableOn.mul
    (cutoffDet_holomorphic ν R hR U hU C hC)

theorem cutoffTransmission_holomorphic (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ) (hR : 0 ≤ R)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (cutoffTransmission ν R U) (cutoffRegular ν R U) := by
  intro q hq
  exact ((cutoffDet_holomorphic ν R hR U hU C hC q hq.1).mono (fun _ h => h.1)).inv hq.2

theorem cutoffTransmission_wronskian (ν : Measure ℝ) (R : ℝ) (U : ℝ → ℂ) (q : ℂ)
    (hq : q ∈ cutoffRegular ν R U) :
    cutoffTransmission ν R U q = 2*Complex.I*q/cutoffWronskian ν R U q := by
  have hq0 : q ≠ 0 := hq.1
  have hd : cutoffDet ν R U q ≠ 0 := hq.2
  unfold cutoffTransmission cutoffWronskian
  field_simp [hq0,hd,Complex.I_ne_zero]

end M15.Jost522.Fredholm.ComplexWave
