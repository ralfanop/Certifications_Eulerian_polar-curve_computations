import M15_V574F_ComplexFredholmAudit

/-! The decaying physical branch below the real axis uses the opposite
wave number. It is not the outgoing continuation through the real axis. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight)
open M15.Fredholm

def lowerHalf : Set ℂ := {q | q.im < 0}

theorem lowerHalf_open : IsOpen lowerHalf := isOpen_lt Complex.continuous_im continuous_const

theorem neg_mem_upper {q : ℂ} (hq : q ∈ lowerHalf) : -q ∈ upperHalf := by
  change 0 < (-q).im
  rw [Complex.neg_im]
  exact neg_pos.mpr hq

theorem lowerHalf_nonzero {q : ℂ} (hq : q ∈ lowerHalf) : q ≠ 0 := by
  intro h
  exact upperHalf_nonzero (neg_mem_upper hq) (by simp [h])

def incomingWave (q : ℂ) (hq : q ∈ lowerHalf) : UpperWave := openWave (-q) (neg_mem_upper hq)

def outgoingRaw (q : ℂ) (x y : ℝ) : ℂ :=
    Complex.I/(2*q)*Complex.exp (Complex.I*q*((|x-y|:ℝ):ℂ))

theorem outgoingRaw_upper (q : ℂ) (hq : q ∈ upperHalf) (x y : ℝ) :
    outgoingRaw q x y = physicalGreen (openWave q hq) x y := by
  rw [physicalGreen_exact]; rfl

theorem outgoingRaw_diag (q : ℂ) (x : ℝ) : outgoingRaw q x x = Complex.I/(2*q) := by
  simp [outgoingRaw]

theorem incomingGreen_exact (q : ℂ) (hq : q ∈ lowerHalf) (x y : ℝ) :
    physicalGreen (incomingWave q hq) x y =
      -Complex.I/(2*q)*Complex.exp (-Complex.I*q*((|x-y|:ℝ):ℂ)) := by
  rw [physicalGreen_exact]
  simp only [incomingWave,openWave,mul_neg,div_neg,neg_div]
  ring_nf

theorem incoming_not_outgoing (q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    physicalGreen (incomingWave q hq) x x ≠ outgoingRaw q x x := by
  rw [incomingGreen_exact,outgoingRaw_diag]
  simp only [sub_self,abs_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  intro h
  have he := (div_left_inj' (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (lowerHalf_nonzero hq))).mp h
  have hn : (2:ℂ)*Complex.I=0 := by linear_combination -he
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn

theorem phase_norm_all (q : ℂ) (x : ℝ) :
    ‖Complex.exp (Complex.I*q*(x:ℂ))‖ = Real.exp (-q.im*x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem outgoingRaw_norm_exact (q : ℂ) (x y : ℝ) :
    ‖outgoingRaw q x y‖ = (1/(2*‖q‖))*Real.exp (-q.im*|x-y|) := by
  rw [outgoingRaw,norm_mul,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num,phase_norm_all]

variable (base : Profile)

def incomingDet (σ : ℝ) (z q : ℂ) : ℂ :=
    frequencyDet base.measure (couplingWeight base σ z) (-q)

def incomingWronskian (σ : ℝ) (z q : ℂ) : ℂ :=
    frequencyWronskian base σ z (-q)

def incomingRegular (σ : ℝ) (z : ℂ) : Set ℂ :=
    lowerHalf ∩ {q | incomingDet base σ z q ≠ 0}

def incomingTransmission (σ : ℝ) (z q : ℂ) : ℂ :=
    (incomingDet base σ z q)⁻¹

theorem incomingDet_holomorphic (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (incomingDet base σ z) lowerHalf := by
  exact (physical_frequency_holomorphic base σ z).comp
    differentiable_id.neg.differentiableOn (fun _ h => neg_mem_upper h)

theorem incomingWronskian_holomorphic (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (incomingWronskian base σ z) lowerHalf := by
  exact (frequencyWronskian_holomorphic base σ z).comp
    differentiable_id.neg.differentiableOn (fun _ h => neg_mem_upper h)

theorem incomingTransmission_holomorphic (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (incomingTransmission base σ z) (incomingRegular base σ z) := by
  intro q hq
  exact ((incomingDet_holomorphic base σ z q hq.1).mono inter_subset_left).inv hq.2

theorem incomingDet_agrees (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    incomingDet base σ z q = determinant (incomingWave q hq) base σ z :=
  frequencyDet_eq base σ z (-q) (neg_mem_upper hq)

theorem incomingWronskian_agrees (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    incomingWronskian base σ z q = wronskian (incomingWave q hq) base σ z x :=
  frequencyWronskian_agrees base σ z (-q) (neg_mem_upper hq) x

theorem incomingWronskian_det (σ : ℝ) (z q : ℂ) :
    incomingWronskian base σ z q = -2*Complex.I*q*incomingDet base σ z q := by
  unfold incomingWronskian frequencyWronskian incomingDet
  ring

theorem incomingDet_full_minors (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    incomingDet base σ z q = 1 + ∑' n : ℕ, physicalTerm (incomingWave q hq) base σ z n := by
  rw [incomingDet_agrees base σ z q hq,determinant_full_minors]

theorem incoming_minors_summable (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    Summable (fun n => ‖physicalTerm (incomingWave q hq) base σ z n‖) :=
  physicalTerm_norm_summable (incomingWave q hq) base σ z

def incomingOp (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    Ltwo base.measure →L[ℂ] Ltwo base.measure := physicalOperator (incomingWave q hq) base σ z

theorem incomingOp_nuclear (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    Nuclear (incomingOp base σ z q hq) :=
  physicalOperator_nuclear (incomingWave q hq) base σ z

theorem incomingOp_ae (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) (f : Ltwo base.measure) :
    (fun x => incomingOp base σ z q hq f x) =ᵐ[base.measure]
      fun x => ∫ y, (-Complex.I/(2*q)*Complex.exp (-Complex.I*q*((|x-y|:ℝ):ℂ)))*
        couplingWeight base σ z y*f y ∂base.measure := by
  unfold incomingOp
  simpa only [incomingGreen_exact] using physicalOperator_ae (incomingWave q hq) base σ z f

theorem incomingOp_unit_iff_det (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    IsUnit (1+incomingOp base σ z q hq) ↔ incomingDet base σ z q ≠ 0 := by
  rw [incomingDet_agrees base σ z q hq]
  exact physical_pencil_unit_iff_det (incomingWave q hq) base σ z

theorem incomingOp_unit_iff_wronskian (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    IsUnit (1+incomingOp base σ z q hq) ↔ incomingWronskian base σ z q ≠ 0 := by
  rw [incomingWronskian_agrees base σ z q hq x]
  exact physical_pencil_unit_iff_wronskian (incomingWave q hq) base σ z x

theorem incomingOp_null_iff (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    (∃ f : Ltwo base.measure, f ≠ 0 ∧ (1+incomingOp base σ z q hq) f = 0) ↔
      incomingWronskian base σ z q = 0 := by
  rw [incomingWronskian_agrees base σ z q hq x]
  exact physical_pencil_null_iff_wronskian_zero (incomingWave q hq) base σ z x

theorem incomingTransmission_wronskian (σ : ℝ) (z q : ℂ) (hq : q ∈ incomingRegular base σ z) :
    incomingTransmission base σ z q = (-2*Complex.I*q)/incomingWronskian base σ z q := by
  rw [incomingTransmission,incomingWronskian_det]
  have hd : incomingDet base σ z q ≠ 0 := hq.2
  have hq0 := lowerHalf_nonzero hq.1
  field_simp [hq0,hd,Complex.I_ne_zero]

end M15.Jost522.Fredholm.ComplexWave
