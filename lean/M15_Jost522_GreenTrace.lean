import M15_Jost522_ConcreteGreen
import M15_Jost522_HSTraceKernel
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The first operator trace of the actual outgoing Green kernel equals the
integral of its diagonal. No diagonal trace formula is taken as an axiom. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem NuclearPresentation.diagonal_summable {ι : Type*}
    (P : NuclearPresentation E) (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ⟪e i,P.operator (e i)⟫_ℂ) := by
  have h := (P.double_summable_norm e).of_norm
  have hh : Summable (fun i => ∑' j, P.ell j (e i) * ⟪e i,P.u j⟫_ℂ) := h.prod_symm.prod
  simpa only [← P.diagonal_sum e] using hh

theorem nuclear_trace_cycle {ι : Type*} (P : NuclearPresentation E)
    (e : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) :
    (∑' i, ⟪e i,(P.operator.comp T) (e i)⟫_ℂ) =
      ∑' i, ⟪e i,(T.comp P.operator) (e i)⟫_ℂ := by
  rw [← P.rightMultiply_operator T, (P.rightMultiply T).basis_trace e]
  change _ = ∑' i, ⟪e i,(T*P.operator) (e i)⟫_ℂ
  rw [← P.leftMultiply_operator T, (P.leftMultiply T).basis_trace e]
  simp [NuclearPresentation.powerTrace, NuclearPresentation.leftMultiply,
    NuclearPresentation.rightMultiply]

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
  (hm : Integrable (fun x : ℝ => |x|) ν)
  [Nontrivial (Ltwo ν)]

theorem tailOp_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) (positive : Bool) :
    (∑' j, ⟪e j,tailOp ν hm positive (e j)⟫_ℂ) =
      ∫ x, tailPair positive x x ∂ν := by
  obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable ι := countable_orthonormal_index b b.orthonormal
  rw [tailOp, L2Kernel.trace_adjoint_product b e]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (∫ s, tailFactor positive x s * conj (conj (tailFactor positive x s))) =
      tailPair positive x x
  simp [tailPair]

theorem phaseRank_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,phaseRank ν (e j)⟫_ℂ) = ∫ x, (Complex.I/2)*phase x*phase x ∂ν := by
  have hp : (fun x => phaseVec ν x) =ᵐ[ν] phase := MemLp.coeFn_toLp _
  have hc : (fun x => conjPhaseVec ν x) =ᵐ[ν] fun x => conj (phase x) := MemLp.coeFn_toLp _
  calc
    _ = (innerSL ℂ (conjPhaseVec ν)) ((Complex.I/2) • phaseVec ν) := by
      simpa only [phaseRank,smulRight_apply,inner_smul_right] using
        rankOne_trace_sum e ((Complex.I/2) • phaseVec ν) (innerSL ℂ (conjPhaseVec ν))
    _ = _ := by
      change ⟪conjPhaseVec ν, (Complex.I/2) • phaseVec ν⟫_ℂ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp,hc,Lp.coeFn_smul (Complex.I/2) (phaseVec ν)] with x hpx hcx hs
      simp only [Pi.smul_apply,smul_eq_mul] at hs
      rw [RCLike.inner_apply,hs,hpx,hcx,Complex.conj_conj]

theorem outgoingGreen_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,outgoingGreen ν hm (e j)⟫_ℂ) = ∫ x, freeGreen x x ∂ν := by
  obtain ⟨P,hP⟩ := rankOne_nuclear ((Complex.I/2) • phaseVec ν) (innerSL ℂ (conjPhaseVec ν))
  obtain ⟨Q,hQ⟩ := tailOp_nuclear ν hm true
  obtain ⟨R,hR⟩ := tailOp_nuclear ν hm false
  have hP' : P.operator = phaseRank ν := hP
  have hp := P.diagonal_summable e
  have hq := Q.diagonal_summable e
  have hr := R.diagonal_summable e
  rw [hP'] at hp
  rw [hQ] at hq
  rw [hR] at hr
  simp only [outgoingGreen,add_apply,inner_add_right]
  rw [(hp.add hq).tsum_add hr,hp.tsum_add hq,phaseRank_trace ν e,
    tailOp_trace ν hm e true,tailOp_trace ν hm e false]
  have h0 : Integrable (fun x => (Complex.I/2)*phase x*phase x) ν := by
    refine (integrable_const (1/2:ℝ)).mono' ((phase_meas.const_mul _).mul phase_meas).aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by simp only [norm_mul,phase_norm,mul_one,norm_div,Complex.norm_I]; norm_num)
  have h1 (positive : Bool) : Integrable (fun x => tailPair positive x x) ν := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => tailPair_le_one positive x x)
    unfold tailPair
    have h := (tailFactor_meas positive).mul (tailFactor_meas positive)
    exact h.integral_prod_right'.aestronglyMeasurable
  rw [← integral_add h0 (h1 true)]
  have hadd := integral_add (h0.add (h1 true)) (h1 false)
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => (green_tail_decomposition x x).symm)

theorem outgoingGreen_trace_constant {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,outgoingGreen ν hm (e j)⟫_ℂ) =
      (ν.real univ : ℂ) * (Complex.I/2) := by
  rw [outgoingGreen_trace ν hm e]
  simp only [freeGreen,waveKernel_diag,mul_one,integral_const,smul_eq_mul]
  norm_cast

end M15.Jost522.Fredholm
