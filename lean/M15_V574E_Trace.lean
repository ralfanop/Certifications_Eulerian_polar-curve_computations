import M15_V574E_GreenOperator
import M15_Jost540_CycleTrace

/-! The diagonal trace and every iterated cyclic kernel trace are identified
with the actual complex-frequency nuclear weighted operator. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
variable (k : UpperWave)

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
  (hm : Integrable (fun x : ℝ => |x|) ν)
  [Nontrivial (Ltwo ν)]
  (m : ℝ → ℂ) (hmel : StronglyMeasurable m) (c : ℝ) (hc : ∀ x, ‖m x‖ ≤ c)

def weightedTailKernel (positive : Bool) : L2Kernel ν (volume : Measure ℝ) := by
  have hk : StronglyMeasurable (fun p : ℝ × ℝ => m p.1 * (tailFactor k) positive p.1 p.2) :=
    (hmel.comp_measurable measurable_fst).mul ((tailFactor_meas k) positive)
  have hrow (x : ℝ) : Integrable (fun s => ‖m x * (tailFactor k) positive x s‖^2) volume := by
    simpa only [norm_mul,mul_pow] using ((tailFactor_integrable_sq k) positive x).const_mul (‖m x‖^2)
  have hmass : Integrable (fun x => ∫ s, ‖m x * (tailFactor k) positive x s‖^2) ν := by
    refine (((tailFactor_mass_integrable k) positive ν hm).const_mul (c^2)).mono'
      ((hk.norm.pow 2).integral_prod_right').aestronglyMeasurable ?_
    refine ae_of_all _ (fun x => ?_)
    simp_rw [norm_mul,mul_pow,integral_const_mul,Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
      (integral_nonneg (fun _ => sq_nonneg _))
  exact L2Kernel.ofSquareIntegral _ hk hrow hmass

theorem weightedTailKernel_operator (positive : Bool) :
    ((weightedTailKernel k) ν hm m hmel c hc positive).operator =
      (weightedMul m hmel c hc).comp ((tailKernel k) positive ν hm).operator := by
  ext f
  filter_upwards [((weightedTailKernel k) ν hm m hmel c hc positive).operator_ae f,
    ((tailKernel k) positive ν hm).operator_ae f,
    weightedMul_ae m hmel c hc (((tailKernel k) positive ν hm).operator f)] with x h1 h2 h3
  change ((weightedTailKernel k) ν hm m hmel c hc positive).operator f x =
    weightedMul m hmel c hc (((tailKernel k) positive ν hm).operator f) x
  rw [h1,h3,h2,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by change m x * (tailFactor k) positive x y * f y = m x * ((tailFactor k) positive x y * f y); ring)

theorem weighted_tail_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) (positive : Bool) :
    (∑' j, ⟪e j,((tailOp k) ν hm positive).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, m x * (tailPair k) positive x x ∂ν := by
  obtain ⟨P,hP⟩ := (tailOp_nuclear k) ν hm positive
  rw [← hP,nuclear_trace_cycle P e, hP]
  obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable ι := countable_orthonormal_index b b.orthonormal
  rw [tailOp,← comp_assoc,← (weightedTailKernel_operator k) ν hm m hmel c hc positive,
    L2Kernel.trace_adjoint_product b e]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (∫ s, m x * (tailFactor k) positive x s * conj (conj ((tailFactor k) positive x s))) =
    m x * (tailPair k) positive x x
  simp_rw [Complex.conj_conj,mul_assoc]
  rw [integral_const_mul]
  rfl

theorem weighted_phase_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,((phaseRank k) ν).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, m x * ((Complex.I/(2*k.q))*(phase k) x*(phase k) x) ∂ν := by
  let u := (Complex.I/(2*k.q)) • (phaseVec k) ν
  let ell := (innerSL ℂ ((conjPhaseVec k) ν)).comp (weightedMul m hmel c hc)
  have hp : (fun x => (phaseVec k) ν x) =ᵐ[ν] (phase k) := MemLp.coeFn_toLp _
  have hv : (fun x => (conjPhaseVec k) ν x) =ᵐ[ν] fun x => conj ((phase k) x) := MemLp.coeFn_toLp _
  calc
    _ = ell u := by
      simpa only [phaseRank,coe_comp',Function.comp_apply,smulRight_apply,inner_smul_right,
        ell,u] using rankOne_trace_sum e u ell
    _ = _ := by
      change ⟪(conjPhaseVec k) ν, weightedMul m hmel c hc u⟫_ℂ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp,hv,weightedMul_ae m hmel c hc u,
        Lp.coeFn_smul (Complex.I/(2*k.q)) ((phaseVec k) ν)] with x hpx hvx hw hs
      simp only [Pi.smul_apply,smul_eq_mul] at hs
      change u x = _ at hs
      rw [RCLike.inner_apply,hw,hs,hpx,hvx,Complex.conj_conj]
      ring

theorem weighted_outgoing_trace {κ : Type*} (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,((outgoingGreen k) ν hm).comp (weightedMul m hmel c hc) (e j)⟫_ℂ) =
      ∫ x, physicalGreen k x x * m x ∂ν := by
  obtain ⟨P,hP⟩ := rankOne_nuclear ((Complex.I/(2*k.q)) • (phaseVec k) ν) (innerSL ℂ ((conjPhaseVec k) ν))
  obtain ⟨Q,hQ⟩ := (tailOp_nuclear k) ν hm true
  obtain ⟨R,hR⟩ := (tailOp_nuclear k) ν hm false
  have hP' : P.operator = (phaseRank k) ν := hP
  let T : Ltwo ν →L[ℂ] Ltwo ν := weightedMul m hmel c hc
  have hp := (P.rightMultiply T).diagonal_summable e
  have hq := (Q.rightMultiply T).diagonal_summable e
  have hr := (R.rightMultiply T).diagonal_summable e
  rw [P.rightMultiply_operator,hP'] at hp
  rw [Q.rightMultiply_operator,hQ] at hq
  rw [R.rightMultiply_operator,hR] at hr
  simp only [outgoingGreen,coe_comp',Function.comp_apply,add_apply,inner_add_right]
  change (∑' j, (⟪e j,(((phaseRank k) ν).comp T) (e j)⟫_ℂ +
    ⟪e j,(((tailOp k) ν hm true).comp T) (e j)⟫_ℂ +
    ⟪e j,(((tailOp k) ν hm false).comp T) (e j)⟫_ℂ)) = _
  rw [(hp.add hq).tsum_add hr,hp.tsum_add hq]
  dsimp only [T]
  rw [(weighted_phase_trace k) ν m hmel c hc e,
    (weighted_tail_trace k) ν hm m hmel c hc e true,(weighted_tail_trace k) ν hm m hmel c hc e false]
  have h0 : Integrable (fun x => m x*((Complex.I/(2*k.q))*(phase k) x*(phase k) x)) ν := by
    refine (integrable_const (c/(2*‖k.q‖))).mono'
      (hmel.mul (((phase_meas k).const_mul _).mul (phase_meas k))).aestronglyMeasurable ?_
    refine ae_of_all _ (fun x => ?_)
    rw [norm_mul,norm_mul,norm_mul,norm_div,Complex.norm_I,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    have hp : ‖(phase k) x‖*‖(phase k) x‖ ≤ 1 := by
      simpa using mul_le_mul ((phase_norm k) x) ((phase_norm k) x) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have hc0 : 0 ≤ c := (norm_nonneg (m x)).trans (hc x)
    calc
      _ = ‖m x‖*(1/(2*‖k.q‖)*(‖(phase k) x‖*‖(phase k) x‖)) := by ring
      _ ≤ c*(1/(2*‖k.q‖)*1) :=
        mul_le_mul (hc x) (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) hc0
      _ = _ := by ring
  have h1 (positive : Bool) : Integrable (fun x => m x*(tailPair k) positive x x) ν := by
    refine (integrable_const (c*(1/‖k.q‖))).mono' ?_ (ae_of_all _ fun x => ?_)
    · have h := (((tailFactor_meas k) positive).mul ((tailFactor_meas k) positive)).integral_prod_right' (ν := (volume : Measure ℝ))
      exact (hmel.mul h).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hc x) ((tailPair_bound k) positive x x) (norm_nonneg _) ((norm_nonneg (m x)).trans (hc x))
  rw [← integral_add h0 (h1 true)]
  have hadd := integral_add (h0.add (h1 true)) (h1 false)
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change m x * ((Complex.I/(2*k.q))*(phase k) x*(phase k) x) + m x * (tailPair k) true x x + m x * (tailPair k) false x x = physicalGreen k x x * m x
  rw [green_tail_decomposition]; ring


section actual
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm couplingOp)
open M15.Fredholm
variable (base : Profile)

theorem physical_first_trace {ι : Type*} (e : HilbertBasis ι ℂ (Ltwo base.measure)) (σ : ℝ) (z : ℂ) :
    tr e (physicalOperator k base σ z) = ∫ x, physicalGreen k x x * couplingWeight base σ z x ∂base.measure := by
  rw [physical_operator_factorization]
  exact weighted_outgoing_trace k base.measure base.measure_firstMoment
    (couplingWeight base σ z) (couplingWeight_cont base σ z).stronglyMeasurable _ (couplingWeight_norm base σ z) e

def physicalCycle (σ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∫ x, ((physicalBoundedKernel k base σ z).positivePower base.measure n).k x x ∂base.measure

theorem physical_all_power_traces {ι : Type*} (e : HilbertBasis ι ℂ (Ltwo base.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    tr e ((physicalOperator k base σ z)^(n+1)) = physicalCycle k base σ z n := by
  cases n with
  | zero =>
    rw [pow_one,physical_first_trace]
    rfl
  | succ n =>
    exact (physicalBoundedKernel k base σ z).trace_power_ge_two base.measure e n

theorem physical_cycle_basis_independent {ι κ : Type*}
    (e : HilbertBasis ι ℂ (Ltwo base.measure)) (b : HilbertBasis κ ℂ (Ltwo base.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    tr e ((physicalOperator k base σ z)^(n+1)) = tr b ((physicalOperator k base σ z)^(n+1)) := by
  rw [physical_all_power_traces,physical_all_power_traces]

theorem physical_cycle_log_summable {ι : Type*} (e : HilbertBasis ι ℂ (Ltwo base.measure))
    (σ : ℝ) (z t : ℂ) (h : ‖t • physicalOperator k base σ z‖ < 1) :
    Summable (fun n => ‖absoluteLogTerm e (-(t • physicalOperator k base σ z)) n‖) := by
  have hn := nuc_smul _ (physicalOperator_nuclear k base σ z) (-t)
  rw [neg_smul] at hn
  exact absoluteLog_summable e hn (by simpa using h)

end actual
end M15.Jost522.Fredholm.ComplexWave
