import M15_V574F_DerivativeFactors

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
local notation "M" => (modKernel k U hU C hC).op ν
local notation "V" => (volKernel k U hU C hC).op ν

def boundedVec (f : ℝ → ℂ) (hf : StronglyMeasurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) : H :=
  (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)).toLp f

theorem boundedVec_ae (f : ℝ → ℂ) (hf : StronglyMeasurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    (fun x => boundedVec ν f hf B hB x) =ᵐ[ν] f :=
  MemLp.coeFn_toLp _

def dualVec : H := boundedVec ν (fun y => conj (U y))
    (Complex.continuous_conj.comp_stronglyMeasurable hU.stronglyMeasurable) C
    (fun y => by simpa only [Complex.norm_conj] using hC y)

def ell : H →L[ℂ] ℂ := innerSL ℂ (dualVec ν U hU C hC)

theorem ell_apply (f : H) : ell ν U hU C hC f = ∫ y, U y*f y ∂ν := by
  unfold ell
  change ⟪dualVec ν U hU C hC,f⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedVec_ae ν (fun y => conj (U y))
    (Complex.continuous_conj.comp_stronglyMeasurable hU.stronglyMeasurable) C
    (fun y => by simpa only [Complex.norm_conj] using hC y)] with y hy
  change dualVec ν U hU C hC y = _ at hy
  simp [RCLike.inner_apply,hy,mul_comm]

def rankVec : H := boundedVec ν (fun x => modGreen k x 0)
  (show Continuous (fun x => modGreen k x 0) by unfold modGreen; fun_prop).stronglyMeasurable
  (1/2) (fun x => modGreen_norm k x 0)

def constVec : H := boundedVec ν (fun _ => (1:ℂ)) stronglyMeasurable_const 1 (fun _ => by simp)

theorem constVec_ae : (fun x => constVec ν x) =ᵐ[ν] fun _ => 1 :=
  boundedVec_ae ν _ _ _ _

theorem rankVec_ae : (fun x => rankVec k ν x) =ᵐ[ν] fun x => modGreen k x 0 :=
  boundedVec_ae ν _ _ _ _

def derivOp (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) : Op :=
  (derivativeKernel k ν hi).operator.comp (weightedSegment ν U hU C hC hm).operator.adjoint

theorem derivOp_nuclear (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) :
    Nuclear (derivOp k ν U hU C hC hi hm) := by
  obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  obtain ⟨P,hP⟩ := hs_adjoint_product_nuclear b (derivativeKernel k ν hi).operator
    (weightedSegment ν U hU C hC hm).operator
    ((derivativeKernel k ν hi).operator_hs b b.orthonormal)
    ((weightedSegment ν U hU C hC hm).operator_hs b b.orthonormal)
  unfold derivOp
  rw [← hP]
  exact P.astra_nuclear

theorem derivOp_ae (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) (f : H) :
    (fun x => derivOp k ν U hU C hC hi hm f x) =ᵐ[ν]
      fun x => ∫ y, ((∫ s, derivFactor k x s*segmentFactor y s)*U y)*f y ∂ν := by
  let A := derivativeKernel k ν hi
  let B := weightedSegment ν U hU C hC hm
  filter_upwards [A.operator_raw_ae (B.operator.adjoint f)] with x hx
  change derivOp k ν U hU C hC hi hm f x = A.raw (B.operator.adjoint f) x at hx
  rw [hx,L2Kernel.raw,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.operator_ae (A.row x)] with y hy
  rw [RCLike.inner_apply,hy]
  have hr : (fun s => A.row x s) =ᵐ[volume] fun s => conj (derivFactor k x s) := (A.row_mem x).coeFn_toLp
  have he : (∫ s, B.k y s*A.row x s) = ∫ s, conj (U y*segmentFactor y s)*conj (derivFactor k x s) := by
    apply integral_congr_ae
    filter_upwards [hr] with s hs
    rw [hs]; rfl
  change f y*conj (∫ s, B.k y s*A.row x s) = _
  rw [he,← integral_conj]
  simp only [map_mul,Complex.conj_conj]
  have hh : (∫ s, U y*segmentFactor y s*derivFactor k x s) =
      U y*(∫ s, derivFactor k x s*segmentFactor y s) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by dsimp only; ring
  rw [hh]; ring

theorem modKernel_decomposition (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) :
    M = updateRank (rankVec k ν) (ell ν U hU C hC) +
      ((Complex.I/2)*(2*Complex.I*k.q)) • derivOp k ν U hU C hC hi hm := by
  ext f
  let R := updateRank (rankVec k ν) (ell ν U hU C hC)
  let D := derivOp k ν U hU C hC hi hm
  let c := (Complex.I/2)*(2*Complex.I*k.q)
  filter_upwards [(modKernel k U hU C hC).toL2 ν |>.operator_ae f,
    Lp.coeFn_add (R f) (c • D f), Lp.coeFn_smul c (D f),
    Lp.coeFn_smul (ell ν U hU C hC f) (rankVec k ν),
    rankVec_ae k ν,derivOp_ae k ν U hU C hC hi hm f] with x hx ha hs hr hv hd
  change M f x = (R f+c • D f) x
  rw [ha]
  simp only [Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  change R f x = _ at hr
  simp only [Pi.smul_apply,smul_eq_mul] at hr
  change D f x = _ at hd
  rw [hr,hv,hd,hx,ell_apply]
  change (∫ y, modGreen k x y*U y*f y ∂ν) = _ 
  have hi₁ : Integrable (fun y => U y*f y) ν :=
    bounded_product_integrable ν U hU.stronglyMeasurable C hC f
  have hi₂ : Integrable (fun y => ((∫ s, derivFactor k x s*segmentFactor y s)*U y)*f y) ν := by
    have hc : c ≠ 0 := mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero)
    have he (y : ℝ) : (∫ s, derivFactor k x s*segmentFactor y s) =
        (modGreen k x y-modGreen k x 0)/c := by
      have h := modGreen_derivative_factor k x y
      dsimp [c] at hc ⊢
      apply (eq_div_iff hc).mpr
      linear_combination -h
    simp_rw [he]
    apply bounded_product_integrable ν _ (show StronglyMeasurable (fun y => ((modGreen k x y-modGreen k x 0)/c)*U y) by
      apply Continuous.stronglyMeasurable; unfold modGreen; fun_prop) (C/‖c‖) _ f
    intro y
    rw [norm_mul,norm_div,mul_comm (‖modGreen k x y-modGreen k x 0‖ / ‖c‖)]
    have h := (norm_sub_le (modGreen k x y) (modGreen k x 0)).trans (add_le_add (modGreen_norm k x y) (modGreen_norm k x 0))
    have h' : ‖modGreen k x y-modGreen k x 0‖ ≤ 1 := by linarith
    calc
      _ ≤ C*(1/‖c‖) := mul_le_mul (hC y) (div_le_div_of_nonneg_right h' (norm_nonneg _)) (by positivity) ((norm_nonneg (U y)).trans (hC y))
      _ = _ := by ring
  rw [mul_comm (∫ y, U y*f y ∂ν),← integral_const_mul,← integral_const_mul,← integral_add (hi₁.const_mul _) (hi₂.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [modGreen_derivative_factor k x y]
    ring

theorem modKernel_nuclear (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) :
    Nuclear M := by
  rw [modKernel_decomposition k ν U hU C hC hi hm]
  exact (updateRank_nuclear _ _).add' (nuc_smul _ (derivOp_nuclear k ν U hU C hC hi hm) _)

theorem modKernel_rank_minus_vol :
    M = updateRank ((Complex.I/2) • constVec ν) (ell ν U hU C hC) - V := by
  ext f
  let R := updateRank ((Complex.I/2) • constVec ν) (ell ν U hU C hC)
  filter_upwards [(modKernel k U hU C hC).toL2 ν |>.operator_ae f,
    (volKernel k U hU C hC).toL2 ν |>.operator_ae f,
    Lp.coeFn_sub (R f) (V f), Lp.coeFn_smul (ell ν U hU C hC f) ((Complex.I/2) • constVec ν),
    Lp.coeFn_smul (Complex.I/2) (constVec ν),constVec_ae ν] with x hx hv hs hr hc hcx
  change M f x = (R f-V f) x
  rw [hs]
  simp only [Pi.sub_apply]
  change R f x = _ at hr
  rw [hr]
  simp only [Pi.smul_apply,smul_eq_mul,hc,hcx,mul_one]
  rw [hx,hv,ell_apply]
  change (∫ y, modGreen k x y*U y*f y ∂ν) = (∫ y, U y*f y ∂ν)*(Complex.I/2) - ∫ y, (volKernel k U hU C hC).k x y*f y ∂ν
  have h1 := bounded_product_integrable ν U hU.stronglyMeasurable C hC f
  have h2 := bounded_product_integrable ν ((volKernel k U hU C hC).k x)
    ((volKernel k U hU C hC).row_meas x) C ((volKernel k U hU C hC).norm_le x) f
  rw [mul_comm (∫ y, U y*f y ∂ν),← integral_const_mul,← integral_sub (h1.const_mul _) h2]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only [volKernel]; rw [modGreen_rank_gap]; ring

theorem volKernel_nuclear (hi : 0 < k.q.im) (hm : Integrable (fun y : ℝ => |y|) ν) :
    Nuclear V := by
  have hh := modKernel_rank_minus_vol k ν U hU C hC
  have he : V = updateRank ((Complex.I/2) • constVec ν) (ell ν U hU C hC) - M := by rw [hh]; abel
  rw [he]
  exact nuc_sub _ _ (updateRank_nuclear _ _) (modKernel_nuclear k ν U hU C hC hi hm)

end M15.Jost522.Fredholm.ComplexWave
