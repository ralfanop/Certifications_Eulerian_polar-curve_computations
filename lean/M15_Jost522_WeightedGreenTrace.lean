import M15_Jost522_GreenTrace
import M15_Jost522_WeightedOperator

/-! Weighted diagonal trace of the genuine outgoing Green operator. The
multiplication factor is arbitrary bounded and strongly measurable. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
  (hm : Integrable (fun x : ℝ => |x|) ν)
  [Nontrivial (Ltwo ν)]
  (m : ℝ → ℂ) (hmel : StronglyMeasurable m) (c : ℝ) (hc : ∀ x, ‖m x‖ ≤ c)

def weightedTailKernel (positive : Bool) : L2Kernel ν (volume : Measure ℝ) := by
  have hk : StronglyMeasurable (fun p : ℝ × ℝ => m p.1 * tailFactor positive p.1 p.2) :=
    (hmel.comp_measurable measurable_fst).mul (tailFactor_meas positive)
  have hrow (x : ℝ) : Integrable (fun s => ‖m x * tailFactor positive x s‖^2) volume := by
    simpa only [norm_mul,mul_pow] using (tailFactor_integrable_sq positive x).const_mul (‖m x‖^2)
  have hmass : Integrable (fun x => ∫ s, ‖m x * tailFactor positive x s‖^2) ν := by
    refine ((tailFactor_mass_integrable positive ν hm).const_mul (c^2)).mono'
      ((hk.norm.pow 2).integral_prod_right').aestronglyMeasurable ?_
    refine ae_of_all _ (fun x => ?_)
    simp_rw [norm_mul,mul_pow,integral_const_mul,Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
      (integral_nonneg (fun _ => sq_nonneg _))
  exact L2Kernel.ofSquareIntegral _ hk hrow hmass

theorem weightedTailKernel_operator (positive : Bool) :
    (weightedTailKernel ν hm m hmel c hc positive).operator =
      (weightedMul m hmel c hc).comp (tailKernel positive ν hm).operator := by
  ext f
  filter_upwards [(weightedTailKernel ν hm m hmel c hc positive).operator_ae f,
    (tailKernel positive ν hm).operator_ae f,
    weightedMul_ae m hmel c hc ((tailKernel positive ν hm).operator f)] with x h1 h2 h3
  change (weightedTailKernel ν hm m hmel c hc positive).operator f x =
    weightedMul m hmel c hc ((tailKernel positive ν hm).operator f) x
  rw [h1,h3,h2,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by change m x * tailFactor positive x y * f y = m x * (tailFactor positive x y * f y); ring)

theorem weighted_tail_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) (positive : Bool) :
    (∑' j, ⟪e j,(tailOp ν hm positive).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, m x * tailPair positive x x ∂ν := by
  obtain ⟨P,hP⟩ := tailOp_nuclear ν hm positive
  rw [← hP,nuclear_trace_cycle P e, hP]
  obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable ι := countable_orthonormal_index b b.orthonormal
  rw [tailOp,← comp_assoc,← weightedTailKernel_operator ν hm m hmel c hc positive,
    L2Kernel.trace_adjoint_product b e]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (∫ s, m x * tailFactor positive x s * conj (conj (tailFactor positive x s))) =
    m x * tailPair positive x x
  simp_rw [Complex.conj_conj,mul_assoc]
  rw [integral_const_mul]
  rfl

theorem weighted_phase_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,(phaseRank ν).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, m x * ((Complex.I/2)*phase x*phase x) ∂ν := by
  let u := (Complex.I/2) • phaseVec ν
  let ell := (innerSL ℂ (conjPhaseVec ν)).comp (weightedMul m hmel c hc)
  have hp : (fun x => phaseVec ν x) =ᵐ[ν] phase := MemLp.coeFn_toLp _
  have hv : (fun x => conjPhaseVec ν x) =ᵐ[ν] fun x => conj (phase x) := MemLp.coeFn_toLp _
  calc
    _ = ell u := by
      simpa only [phaseRank,coe_comp',Function.comp_apply,smulRight_apply,inner_smul_right,
        ell,u] using rankOne_trace_sum e u ell
    _ = _ := by
      change ⟪conjPhaseVec ν, weightedMul m hmel c hc u⟫_ℂ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp,hv,weightedMul_ae m hmel c hc u,
        Lp.coeFn_smul (Complex.I/2) (phaseVec ν)] with x hpx hvx hw hs
      simp only [Pi.smul_apply,smul_eq_mul] at hs
      change u x = _ at hs
      rw [RCLike.inner_apply,hw,hs,hpx,hvx,Complex.conj_conj]
      ring

theorem weighted_outgoing_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,(outgoingGreen ν hm).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, freeGreen x x * m x ∂ν := by
  obtain ⟨P,hP⟩ := rankOne_nuclear ((Complex.I/2) • phaseVec ν) (innerSL ℂ (conjPhaseVec ν))
  obtain ⟨Q,hQ⟩ := tailOp_nuclear ν hm true
  obtain ⟨R,hR⟩ := tailOp_nuclear ν hm false
  have hP' : P.operator = phaseRank ν := hP
  let T : Ltwo ν →L[ℂ] Ltwo ν := weightedMul m hmel c hc
  have hp := (P.rightMultiply T).diagonal_summable e
  have hq := (Q.rightMultiply T).diagonal_summable e
  have hr := (R.rightMultiply T).diagonal_summable e
  rw [P.rightMultiply_operator,hP'] at hp
  rw [Q.rightMultiply_operator,hQ] at hq
  rw [R.rightMultiply_operator,hR] at hr
  simp only [outgoingGreen,coe_comp',Function.comp_apply,add_apply,inner_add_right]
  change (∑' j, (⟪e j,((phaseRank ν).comp T) (e j)⟫_ℂ +
    ⟪e j,((tailOp ν hm true).comp T) (e j)⟫_ℂ +
    ⟪e j,((tailOp ν hm false).comp T) (e j)⟫_ℂ)) = _
  rw [(hp.add hq).tsum_add hr,hp.tsum_add hq]
  dsimp only [T]
  rw [weighted_phase_trace ν m hmel c hc e,
    weighted_tail_trace ν hm m hmel c hc e true,weighted_tail_trace ν hm m hmel c hc e false]
  have h0 : Integrable (fun x => m x*((Complex.I/2)*phase x*phase x)) ν := by
    refine (integrable_const (c/2)).mono'
      (hmel.mul ((phase_meas.const_mul _).mul phase_meas)).aestronglyMeasurable ?_
    refine ae_of_all _ (fun x => ?_)
    simp only [norm_mul,phase_norm,mul_one,norm_div,Complex.norm_I]
    rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    linarith [hc x]
  have h1 (positive : Bool) : Integrable (fun x => m x*tailPair positive x x) ν := by
    refine (integrable_const c).mono' ?_ (ae_of_all _ fun x => ?_)
    · have h := ((tailFactor_meas positive).mul (tailFactor_meas positive)).integral_prod_right' (ν := (volume : Measure ℝ))
      exact (hmel.mul h).aestronglyMeasurable
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (tailPair_le_one positive x x) (norm_nonneg _)).trans
        (by simpa using hc x)
  rw [← integral_add h0 (h1 true)]
  have hadd := integral_add (h0.add (h1 true)) (h1 false)
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change m x * ((Complex.I/2)*phase x*phase x) + m x * tailPair true x x + m x * tailPair false x x = freeGreen x x * m x
  rw [green_tail_decomposition]; ring

end M15.Jost522.Fredholm
