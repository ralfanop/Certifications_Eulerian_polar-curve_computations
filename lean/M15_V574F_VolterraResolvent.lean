import M15_V574F_TraceGauge
import M15_Jost540_GlobalVolterra

noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (ν : Measure ℝ) [IsFiniteMeasure ν] [Nontrivial (Ltwo ν)]
variable (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
local notation "H" => Ltwo ν
local notation "Op" => H →L[ℂ] H
local notation "K" => volKernel k U hU C hC
local notation "V" => (volKernel k U hU C hC).op ν
local notation "M" => (modKernel k U hU C hC).op ν
local notation "m" => ν.real univ

theorem vol_row_norm (x : ℝ) :
    ‖((K).toL2 ν).row x‖ ≤ Real.sqrt m * C := by
  let L := (K).toL2 ν
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have he : ‖L.row x‖^2 = ∫ y, ‖L.k x y‖^2 ∂ν := by
    rw [L2Kernel.row,row_norm_sq]
    simp only [RCLike.norm_conj]
  have hi : Integrable (fun y => ‖L.k x y‖^2) ν :=
    (integrable_const (C^2)).mono' (((K).row_meas x).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖‖L.k x y‖^2‖ ≤ C^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((K).norm_le x y) 2)
  have hle : ‖L.row x‖^2 ≤ m*C^2 := by
    rw [he,← smul_eq_mul,← integral_const]
    apply integral_mono hi (integrable_const _)
    exact fun y => pow_le_pow_left₀ (norm_nonneg _) ((K).norm_le x y) 2
  have hs : (Real.sqrt m*C)^2 = m*C^2 := by rw [mul_pow,Real.sq_sqrt hm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc)).mp (hle.trans_eq hs.symm)

theorem vol_raw_bound (f : H) (x : ℝ) :
    ‖((K).toL2 ν).raw f x‖ ≤ Real.sqrt m*C*‖f‖ :=
  (((K).toL2 ν).raw_bound f x).trans (mul_le_mul_of_nonneg_right (vol_row_norm k ν U hU C hC x) (norm_nonneg _))

theorem vol_iterate_ae (f : H) (n : ℕ) :
    (fun x => (V^(n+1):Op) f x) =ᵐ[ν] homogeneousIter k ν U (((K).toL2 ν).raw f) n := by
  induction n with
  | zero => simpa only [Nat.zero_add,pow_one,homogeneousIter] using ((K).toL2 ν).operator_raw_ae f
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [((K).toL2 ν).operator_ae ((V^(n+1):Op) f)] with x hx
    change V ((V^(n+1):Op) f) x = _
    rw [show V ((V^(n+1):Op) f) x = _ from hx,homogeneousIter]
    apply integral_congr_ae
    filter_upwards [ih] with y hy
    change gapKernel k x y*U y*((V^(n+1):Op) f y) = _
    rw [hy]

theorem vol_power_pointwise (f : H) (n : ℕ) :
    ∀ᵐ x ∂ν, ‖(V^(n+1):Op) f x‖ ≤ (Real.sqrt m*C*‖f‖)*((C*m)^n/(n.factorial:ℝ)) := by
  filter_upwards [vol_iterate_ae k ν U hU C hC f n] with x hx
  rw [hx]
  exact homogeneous_iterate_bound k ν U (((K).toL2 ν).raw f) hU (((K).toL2 ν).raw_meas f) C _ hC
    (vol_raw_bound k ν U hU C hC f) n x

theorem vol_power_norm (n : ℕ) :
    ‖(V^(n+1):Op)‖ ≤ (C*m)*((C*m)^n/(n.factorial:ℝ)) := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hn : 0 ≤ (C*m)^n/(n.factorial:ℝ) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let L := Real.sqrt m*C*‖f‖*((C*m)^n/(n.factorial:ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hle : ‖(V^(n+1):Op) f‖^2 ≤ m*L^2 := by
    rw [ltwo_norm_sq,← smul_eq_mul,← integral_const]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide)) (integrable_const _)
    filter_upwards [vol_power_pointwise k ν U hU C hC f n] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have he : m*L^2 = ((C*m)*((C*m)^n/(n.factorial:ℝ))*‖f‖)^2 := by
    dsimp [L]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm]
    ring
  rw [he] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

theorem vol_power_summable : Summable (fun n : ℕ => ‖(V^n:Op)‖) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (vol_power_norm k ν U hU C hC)
    ((Real.summable_pow_div_factorial (C*m)).mul_left _)

theorem vol_resolvent_unit : IsUnit (1-V) :=
  (summable_power_inverse _ (vol_power_summable k ν U hU C hC)).1

theorem vol_resolvent_series : Ring.inverse (1-V) = ∑' n : ℕ, V^n :=
  (summable_power_inverse _ (vol_power_summable k ν U hU C hC)).2

def scaledSol (t : ℂ) : ℝ → ℂ := volterraSolution k ν (fun y => t*U y)

include hU hC in
theorem scaledSol_meas (t : ℂ) : StronglyMeasurable (scaledSol k ν U t) :=
  volterraSolution_meas k ν _ (continuous_const.mul hU) (‖t‖*C)
    (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))

include hU hC in
theorem scaledSol_bound (t : ℂ) (x : ℝ) :
    ‖scaledSol k ν U t x‖ ≤ ∑' n : ℕ, (‖t‖*C*m)^n/(n.factorial:ℝ) :=
  volterraSolution_bound k ν _ (continuous_const.mul hU) (‖t‖*C)
    (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)) x

def scaledSolVec (t : ℂ) : H :=
  boundedVec ν _ (scaledSol_meas k ν U hU C hC t) _ (scaledSol_bound k ν U hU C hC t)

theorem scaledSolVec_eq (t : ℂ) :
    (1-t • V) (scaledSolVec k ν U hU C hC t) = constVec ν := by
  let f := scaledSolVec k ν U hU C hC t
  have hf : (fun x => f x) =ᵐ[ν] scaledSol k ν U t := boundedVec_ae ν _ _ _ _
  have hh : f = constVec ν+t • V f := by
    apply Lp.ext
    filter_upwards [hf,((K).toL2 ν).operator_ae f,Lp.coeFn_add (constVec ν) (t • V f),Lp.coeFn_smul t (V f),constVec_ae ν] with x hx hv ha ht hc
    rw [hx,ha]
    simp only [Pi.add_apply,hc,ht,Pi.smul_apply,smul_eq_mul]
    change scaledSol k ν U t x = 1+t*V f x
    rw [hv,← integral_const_mul]
    unfold scaledSol
    rw [volterraSolution_equation k ν _ (continuous_const.mul hU) (‖t‖*C)
      (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)) x]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    change _ = t*(gapKernel k x y*U y*f y)
    rw [hy]
    unfold scaledSol
    ring
  change (1-t • V) f = constVec ν
  simp only [sub_apply,one_apply,smul_apply]
  conv_lhs => lhs; rw [hh]
  abel

theorem scaledSolVec_inverse (t : ℂ) (h : IsUnit (1-t • V)) :
    scaledResolvent V t (constVec ν) = scaledSolVec k ν U hU C hC t := by
  rw [← scaledSolVec_eq k ν U hU C hC t]
  change (scaledResolvent V t*(1-t • V)) _ = _
  unfold scaledResolvent
  rw [Ring.inverse_mul_cancel _ h,one_apply]

theorem rank_correction_amplitude (t : ℂ) (h : IsUnit (1-t • V)) :
    rankCorrection V ((Complex.I/2) • constVec ν) (ell ν U hU C hC) t =
      incomingAmplitude k ν (fun y => t*U y) := by
  unfold rankCorrection
  rw [map_smul,scaledSolVec_inverse k ν U hU C hC t h,map_smul]
  change 1+t*((Complex.I/2)*ell ν U hU C hC (scaledSolVec k ν U hU C hC t)) = _
  unfold incomingAmplitude
  congr 1
  rw [ell_apply,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [boundedVec_ae ν _ (scaledSol_meas k ν U hU C hC t) _ (scaledSol_bound k ν U hU C hC t)] with y hy
  change scaledSolVec k ν U hU C hC t y = _ at hy
  rw [hy]
  unfold scaledSol
  ring

theorem mod_det_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) :
    (fun t : ℂ => absoluteDet e (-(t • M))) =ᶠ[𝓝 0] fun t => minorDet k ν (fun y => t*U y) := by
  have h := scaled_rank_det_germ e V ((Complex.I/2) • constVec ν) (ell ν U hU C hC)
      (volKernel_nuclear k ν U hU C hC hi hm) (volKernel_all_trace_zero k ν U hU C hC e hi hm)
  have hf : ∀ᶠ t : ℂ in 𝓝 0, ‖t • V‖ < 1 := by
    have hc : Continuous (fun t : ℂ => ‖t • V‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h,hf] with t ht hsmall
  rw [modKernel_rank_minus_vol k ν U hU C hC,← smul_neg,neg_sub,ht,
    rank_correction_amplitude k ν U hU C hC t (scaledResolvent_unit _ _ hsmall)]
  exact (integral_minor_jost_pais k ν _ (continuous_const.mul hU) (‖t‖*C)
    (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))).symm

end M15.Jost522.Fredholm.ComplexWave
