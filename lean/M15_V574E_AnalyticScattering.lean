import M15_V574E_Holomorphic
import M15_V574E_Angular

/-! Analytic scattering functions on the open upper half-plane and their
agreement with the actual Wronskian. No real-frequency flux interpretation
is assigned to complex q. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight)
variable (base : Profile)

def frequencyWronskian (σ : ℝ) (z q : ℂ) : ℂ :=
  2*Complex.I*q*frequencyDet base.measure (couplingWeight base σ z) q

theorem frequencyWronskian_agrees (σ : ℝ) (z q : ℂ) (hq : q ∈ upperHalf) (x : ℝ) :
    frequencyWronskian base σ z q = wronskian (openWave q hq) base σ z x := by
  rw [wronskian_identity,frequencyWronskian,frequencyDet_eq]
  rfl

theorem frequencyWronskian_holomorphic (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (frequencyWronskian base σ z) upperHalf := by
  unfold frequencyWronskian
  exact ((differentiable_const _).mul differentiable_id).differentiableOn.mul
    (physical_frequency_holomorphic base σ z)

def frequencyRegular (σ : ℝ) (z : ℂ) : Set ℂ :=
    upperHalf ∩ {q | frequencyDet base.measure (couplingWeight base σ z) q ≠ 0}

def analyticTransmission (σ : ℝ) (z q : ℂ) : ℂ :=
    (frequencyDet base.measure (couplingWeight base σ z) q)⁻¹

theorem analyticTransmission_holomorphic (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (analyticTransmission base σ z) (frequencyRegular base σ z) := by
  intro q hq
  exact ((physical_frequency_holomorphic base σ z q hq.1).mono (inter_subset_left)).inv hq.2

theorem analyticTransmission_wronskian (σ : ℝ) (z q : ℂ) (hq : q ∈ frequencyRegular base σ z) (x : ℝ) :
    analyticTransmission base σ z q = 2*Complex.I*q / wronskian (openWave q hq.1) base σ z x := by
  unfold analyticTransmission
  rw [frequencyDet_eq base σ z q hq.1]
  have hn : determinant (openWave q hq.1) base σ z ≠ 0 := by
    rw [← frequencyDet_eq base σ z q hq.1]
    exact hq.2
  exact transmission_identity (openWave q hq.1) base σ z x hn

theorem wronskian_relative (k : UpperWave) (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian k base σ z x / wronskian k base σ 0 x =
      determinant k base σ z / determinant k base σ 0 := by
  rw [wronskian_identity,wronskian_identity]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero)

theorem lowerHalf_outgoing_growth (q : ℂ) (hq : q.im < 0) (x : ℝ) :
    Tendsto (fun y : ℝ => ‖Complex.exp (Complex.I*q*((|x-y|:ℝ):ℂ))‖) atTop atTop := by
  have h : (fun y : ℝ => ‖Complex.exp (Complex.I*q*((|x-y|:ℝ):ℂ))‖) =ᶠ[atTop]
      fun y => Real.exp ((-q.im)*(y-x)) := by
    filter_upwards [eventually_ge_atTop x] with y hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy),Complex.norm_exp]
    congr 1
    push_cast
    simp [Complex.mul_re,Complex.mul_im]
  have ht : Tendsto (fun y : ℝ => (-q.im)*(y-x)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-x) tendsto_id).const_mul_atTop (neg_pos.mpr hq)
  exact (Real.tendsto_exp_atTop.comp ht).congr' h.symm

end M15.Jost522.Fredholm.ComplexWave

namespace M15.Normalized
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric.General
local notation "P" n => Generator.scatteringProfile (normalizedGenerator n)

theorem normalized_complex_wronskian (n : ℕ) (k : UpperWave) (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian k (P n) σ z x =
      2*Complex.I*k.q*(1+∑' j : ℕ, physicalTerm k (P n) σ z j) :=
  wronskian_full_minors k (P n) σ z x

theorem normalized_complex_minor_summable (n : ℕ) (k : UpperWave) (σ : ℝ) (z : ℂ) :
    Summable (fun j => ‖physicalTerm k (P n) σ z j‖) :=
  physicalTerm_norm_summable k (P n) σ z

theorem normalized_complex_holomorphic (n : ℕ) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (frequencyWronskian (P n) σ z) upperHalf :=
  frequencyWronskian_holomorphic (P n) σ z

theorem normalized_angular (n : ℕ) (q : ℝ) (hq : 0 < q) (σ d : ℝ) :
    generalFrequencyFlux (P n) q hq σ d = Real.sin (throatAngle (P n) q hq σ d)^2 :=
  generalFlux_angular (P n) q hq σ d

end M15.Normalized
