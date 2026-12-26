import M15_V574F_ModulatedTrace

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (ν : Measure ℝ) [IsFiniteMeasure ν] [Nontrivial (Ltwo ν)]
variable (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
local notation "H" => Ltwo ν
local notation "M" => (modKernel k U hU C hC).op ν
local notation "V" => (volKernel k U hU C hC).op ν

theorem derivOp_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) :
    tr e (derivOp k ν U hU C hC hi hm) =
      ∫ x, (∫ s, derivFactor k x s*segmentFactor x s)*U x ∂ν := by
  obtain ⟨κ,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable κ := countable_orthonormal_index _ b.orthonormal
  unfold tr derivOp
  rw [L2Kernel.trace_adjoint_product b e]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (∫ s, derivFactor k x s * conj (conj (U x*segmentFactor x s))) = _
    simp only [Complex.conj_conj]
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by dsimp only; ring

theorem modKernel_first_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) :
    tr e M = ∫ x, modGreen k x x*U x ∂ν := by
  let R := updateRank (rankVec k ν) (ell ν U hU C hC)
  let D := derivOp k ν U hU C hC hi hm
  let c := (Complex.I/2)*(2*Complex.I*k.q)
  have hnR : Nuclear R := updateRank_nuclear _ _
  have hnD : Nuclear D := derivOp_nuclear k ν U hU C hC hi hm
  rw [modKernel_decomposition k ν U hU C hC hi hm, trace_add e hnR (nuc_smul _ hnD _),
    updateRank_trace]
  have hs : tr e (c • D) = c*tr e D := by
    unfold tr
    simp only [smul_apply,inner_smul_right,smul_eq_mul,tsum_mul_left]
  rw [hs,derivOp_trace k ν U hU C hC e hi hm,ell_apply]
  have h1 : (∫ y, U y*rankVec k ν y ∂ν) = ∫ y, U y*modGreen k y 0 ∂ν := by
    apply integral_congr_ae
    filter_upwards [rankVec_ae k ν] with x hx
    rw [hx]
  rw [h1]
  have hi₁ : Integrable (fun y => U y*modGreen k y 0) ν := by
    refine BoundedKernel.integrable_bounded ν _ ((hU.mul (show Continuous (fun y => modGreen k y 0) by unfold modGreen; fun_prop)).stronglyMeasurable) (C/2) ?_
    intro y; rw [norm_mul]
    have h := mul_le_mul (hC y) (modGreen_norm k y 0) (norm_nonneg _) ((norm_nonneg _).trans (hC y))
    linarith
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero)
  have he (y : ℝ) : (∫ s, derivFactor k y s*segmentFactor y s) = (modGreen k y y-modGreen k y 0)/c := by
    apply (eq_div_iff hc).mpr
    have h := modGreen_derivative_factor k y y
    dsimp [c] at h ⊢
    linear_combination -h
  have hi₂ : Integrable (fun y => (∫ s, derivFactor k y s*segmentFactor y s)*U y) ν := by
    simp_rw [he]
    refine BoundedKernel.integrable_bounded ν _ (show Continuous (fun y => ((modGreen k y y-modGreen k y 0)/c)*U y) by unfold modGreen; fun_prop).stronglyMeasurable (C/‖c‖) ?_
    intro y
    rw [norm_mul,norm_div,mul_comm (‖modGreen k y y-modGreen k y 0‖ / ‖c‖)]
    have h := (norm_sub_le (modGreen k y y) (modGreen k y 0)).trans (add_le_add (modGreen_norm k y y) (modGreen_norm k y 0))
    have h' : ‖modGreen k y y-modGreen k y 0‖ ≤ 1 := by linarith
    calc
      _ ≤ C*(1/‖c‖) := mul_le_mul (hC y) (div_le_div_of_nonneg_right h' (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans (hC y))
      _ = _ := by ring
  rw [← integral_const_mul,← integral_add hi₁ (hi₂.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [modGreen_derivative_factor k y y]; dsimp [c]; ring

theorem modKernel_all_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) (n : ℕ) :
    tr e (M^(n+1)) = ∫ x, ((modKernel k U hU C hC).positivePower ν n).k x x ∂ν := by
  cases n with
  | zero => rw [pow_one,modKernel_first_trace k ν U hU C hC e hi hm]; rfl
  | succ n => exact (modKernel k U hU C hC).trace_power_ge_two ν e n

theorem volKernel_first_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) :
    tr e V = 0 := by
  have he : V = updateRank ((Complex.I/2) • constVec ν) (ell ν U hU C hC) - M := by
    rw [modKernel_rank_minus_vol k ν U hU C hC]; abel
  rw [he,trace_sub_eq e _ _ (updateRank_nuclear _ _) (modKernel_nuclear k ν U hU C hC hi hm),
    updateRank_trace,modKernel_first_trace k ν U hU C hC e hi hm,ell_apply]
  have h : (∫ y, U y*((Complex.I/2) • constVec ν : H) y ∂ν) = ∫ y, modGreen k y y*U y ∂ν := by
    apply integral_congr_ae
    filter_upwards [constVec_ae ν,Lp.coeFn_smul (Complex.I/2) (constVec ν)] with y hy hs
    simp only [Pi.smul_apply,smul_eq_mul,hy,mul_one] at hs
    rw [hs,modGreen_diag]; ring
  rw [h,sub_self]

theorem volKernel_all_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (hm : Integrable (fun y : ℝ => |y|) ν) (n : ℕ) :
    tr e (V^(n+1)) = 0 := by
  cases n with
  | zero => rw [pow_one]; exact volKernel_first_trace_zero k ν U hU C hC e hi hm
  | succ n =>
    rw [show tr e (V^(n+1+1)) = ∫ x, ((volKernel k U hU C hC).positivePower ν (n+1)).k x x ∂ν from
      (volKernel k U hU C hC).trace_power_ge_two ν e n]
    simp_rw [vol_power_diag k ν U hU C hC]; exact integral_zero _ _

section physical
open Parametric (couplingWeight)
variable (base : Profile)
local notation "P" => physicalOperator k base
local notation "K" => physicalBoundedKernel k base
local notation "L" => fun σ z => modKernel k (scaledWeight k base σ z) (scaledWeight_cont k base σ z) (scaledBound k σ z) (scaledWeight_norm k base σ z)

theorem physical_mod_gauge (σ : ℝ) (z : ℂ) (x y : ℝ) :
    (L σ z).k x y = (gauge k x)⁻¹*(K σ z).k x y*gauge k y := by
  change modGreen k x y * (couplingWeight base σ z y / k.q) =
    (gauge k x)⁻¹*(physicalGreen k x y*couplingWeight base σ z y)*gauge k y
  rw [modGreen_gauge,physicalGreen]; ring

theorem physical_mod_trace {ι : Type*} (e : HilbertBasis ι ℂ (Ltwo base.measure))
    (hi : 0 < k.q.im) (σ : ℝ) (z : ℂ) (n : ℕ) :
    tr e ((P σ z)^(n+1)) = tr e (((L σ z).op base.measure)^(n+1)) := by
  rw [physical_all_power_traces,modKernel_all_trace k _ _ _ _ _ e hi base.measure_firstMoment]
  unfold physicalCycle
  simp_rw [cyclic_gauge_diagonal base.measure (K σ z) (L σ z) (gauge k) (gauge_ne k) (physical_mod_gauge k base σ z)]

end physical
end M15.Jost522.Fredholm.ComplexWave
