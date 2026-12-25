import M15_Jost540_ParamTransmission

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)

open M15.Fredholm

local notation "H" => Ltwo potential.measure
local notation "Op" => H →L[ℂ] H

def scaledWeight (σ : ℝ) (z t : ℂ) (x : ℝ) : ℂ := t*(couplingWeight potential) σ z x
def scaledBound (σ : ℝ) (z t : ℂ) : ℝ := ‖t‖*(1+‖(σ:ℂ)*z‖)

theorem scaledWeight_cont (σ : ℝ) (z t : ℂ) : Continuous ((scaledWeight potential) σ z t) :=
  continuous_const.mul ((couplingWeight_cont potential) σ z)

theorem scaledWeight_bound (σ : ℝ) (z t : ℂ) (x : ℝ) :
    ‖(scaledWeight potential) σ z t x‖ ≤ scaledBound σ z t := by
  rw [scaledWeight,scaledBound,norm_mul]
  exact mul_le_mul_of_nonneg_left ((couplingWeight_norm potential) σ z x) (norm_nonneg _)

def scaledSolution (σ : ℝ) (z t : ℂ) : ℝ → ℂ :=
  volterraSolution potential.measure ((scaledWeight potential) σ z t)

def scaledSolutionVector (σ : ℝ) (z t : ℂ) : H :=
  (MemLp.of_bound (volterraSolution_meas potential.measure _ ((scaledWeight_cont potential) σ z t)
    _ ((scaledWeight_bound potential) σ z t)).aestronglyMeasurable _
    (ae_of_all _ (volterraSolution_bound potential.measure _ ((scaledWeight_cont potential) σ z t)
      _ ((scaledWeight_bound potential) σ z t)))).toLp ((scaledSolution potential) σ z t)

theorem scaledSolutionVector_ae (σ : ℝ) (z t : ℂ) :
    (fun x => (scaledSolutionVector potential) σ z t x) =ᵐ[potential.measure] (scaledSolution potential) σ z t :=
  MemLp.coeFn_toLp _

theorem scaledSolutionVector_eq (σ : ℝ) (z t : ℂ) :
    (1-t • ((concreteVolterraKernel potential) σ z).op potential.measure) ((scaledSolutionVector potential) σ z t) =
      (constantVector potential) := by
  let V := ((concreteVolterraKernel potential) σ z).op potential.measure
  let f := (scaledSolutionVector potential) σ z t
  have hh : f = (constantVector potential) + t • V f := by
    apply Lp.ext
    filter_upwards [(scaledSolutionVector_ae potential) σ z t,
      (((concreteVolterraKernel potential) σ z).toL2 potential.measure).operator_ae f,
      Lp.coeFn_add (constantVector potential) (t • V f),Lp.coeFn_smul t (V f),
      (show (fun x => (constantVector potential) x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)]
      with x hf hv ha ht hc
    rw [hf,ha]
    simp only [Pi.add_apply,hc,ht,Pi.smul_apply,smul_eq_mul]
    change (scaledSolution potential) σ z t x = 1+t*V f x
    rw [hv,← integral_const_mul]
    unfold scaledSolution
    rw [volterraSolution_equation potential.measure _ ((scaledWeight_cont potential) σ z t)
      _ ((scaledWeight_bound potential) σ z t) x]
    congr 1
    apply integral_congr_ae
    filter_upwards [(scaledSolutionVector_ae potential) σ z t] with y hy
    change _ = t*(gapKernel x y*(couplingWeight potential) σ z y*f y)
    rw [hy]
    unfold scaledSolution scaledWeight
    ring
  change (1-t • V) f = (constantVector potential)
  simp only [sub_apply,one_apply,smul_apply]
  conv_lhs => lhs; rw [hh]
  abel

theorem scaledSolutionVector_inverse (σ : ℝ) (z t : ℂ)
    (h : ‖t • ((concreteVolterraKernel potential) σ z).op potential.measure‖ < 1) :
    scaledResolvent (((concreteVolterraKernel potential) σ z).op potential.measure) t (constantVector potential) =
      (scaledSolutionVector potential) σ z t := by
  let V := ((concreteVolterraKernel potential) σ z).op potential.measure
  rw [← (scaledSolutionVector_eq potential) σ z t]
  change (scaledResolvent V t * (1-t • V)) ((scaledSolutionVector potential) σ z t) = _
  unfold scaledResolvent
  rw [Ring.inverse_mul_cancel _ (scaledResolvent_unit V t h),one_apply]

theorem scaled_rank_correction_eq_amplitude (σ : ℝ) (z t : ℂ)
    (h : ‖t • ((concreteVolterraKernel potential) σ z).op potential.measure‖ < 1) :
    rankCorrection (((concreteVolterraKernel potential) σ z).op potential.measure)
      ((Complex.I/2) • (constantVector potential)) (innerSL ℂ ((dualWeight potential) σ z)) t =
      incomingAmplitude potential.measure ((scaledWeight potential) σ z t) := by
  unfold rankCorrection
  rw [map_smul,(scaledSolutionVector_inverse potential) σ z t h,map_smul]
  change 1+t*((Complex.I/2)*⟪(dualWeight potential) σ z,(scaledSolutionVector potential) σ z t⟫_ℂ) = _
  unfold incomingAmplitude
  congr 1
  rw [L2.inner_def,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(show (fun y => (dualWeight potential) σ z y) =ᵐ[potential.measure]
      fun y => conj ((couplingWeight potential) σ z y) from MemLp.coeFn_toLp _),
      (scaledSolutionVector_ae potential) σ z t] with y hw hf
  rw [RCLike.inner_apply,hw,hf]
  simp only [RCLike.conj_conj]
  unfold scaledSolution scaledWeight
  ring

theorem concrete_volterra_nuclear (σ : ℝ) (z : ℂ) :
    Nuclear (((concreteVolterraKernel potential) σ z).op potential.measure) := by
  let V := ((concreteVolterraKernel potential) σ z).op potential.measure
  let R := ((rankKernel potential) σ z).op potential.measure
  let T := (phaseOp potential) false * (potential.G*(couplingOp potential) σ z)*(phaseOp potential) true
  have hT : Nuclear T := (((potential.G_astra_nuclear.right _).left _).right _)
  have hR : Nuclear R := by
    unfold R
    rw [rankKernel_rank_one]
    exact updateRank_nuclear _ _
  have he : V = R-T := by
    unfold T
    rw [phase_operator_decomposition]
    change V = R-(R-V)
    abel
  change Nuclear V
  rw [he,sub_eq_add_neg,show -T = (-1:Op)*T by simp]
  exact hR.add' (hT.left _)

def scaledMinorDet (σ : ℝ) (z t : ℂ) : ℂ :=
  minorDet potential.measure ((scaledWeight potential) σ z t)

theorem scaledMinorDet_entire (σ : ℝ) (z : ℂ) : Differentiable ℂ ((scaledMinorDet potential) σ z) := by
  have he : (scaledMinorDet potential) σ z = fun t : ℂ => minorDet potential.measure
      (fun y => 0 + (couplingWeight potential) σ z y*t) := by
    funext t
    unfold scaledMinorDet
    congr 1
    funext y
    rw [scaledWeight,zero_add,mul_comm]
  rw [he]
  exact affine_minor_det_entire potential.measure _ _ continuous_const ((couplingWeight_cont potential) σ z)
    0 (1+‖(σ:ℂ)*z‖) (fun _ => by simp) ((couplingWeight_norm potential) σ z)

theorem scaledMinorDet_one (σ : ℝ) (z : ℂ) :
    (scaledMinorDet potential) σ z 1 = (concreteMinorDet potential) σ z := by
  unfold scaledMinorDet concreteMinorDet
  congr 1
  funext x
  simp [scaledWeight]

theorem concrete_det_germ_eq_scaled_minor {ι : Type*}
    (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => absoluteDet e (-(t • (potential.G*(couplingOp potential) σ z)))) =ᶠ[𝓝 0]
      (scaledMinorDet potential) σ z := by
  let V := ((concreteVolterraKernel potential) σ z).op potential.measure
  let R := ((rankKernel potential) σ z).op potential.measure
  let T := potential.G*(couplingOp potential) σ z
  have hT : Nuclear T := potential.G_astra_nuclear.right _
  have hV := (concrete_volterra_nuclear potential) σ z
  have hzero (n : ℕ) : tr e (V^(n+1)) = 0 := (concrete_volterra_all_power_traces potential) e σ z n
  have hR : R = updateRank ((Complex.I/2) • (constantVector potential)) (innerSL ℂ ((dualWeight potential) σ z)) :=
    (rankKernel_rank_one potential) σ z
  have h := scaled_rank_det_germ e V ((Complex.I/2) • (constantVector potential))
    (innerSL ℂ ((dualWeight potential) σ z)) hV hzero
  rw [← hR] at h
  have hv : ∀ᶠ t : ℂ in 𝓝 0, ‖t • V‖ < 1 := by
    have hc : Continuous (fun t : ℂ => ‖t • V‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h,hv] with t ht hvt
  have hn : Nuclear (-(t • T)) := by
    rw [show -(t • T) = (-(t • (1:Op)))*T by simp [smul_mul_assoc] ]
    exact hT.left _
  have hs := absoluteDet_similarity e hn ((phaseOp potential) false) ((phaseOp potential) true) (phaseOp_inverse_right potential) (phaseOp_inverse_left potential)
  have hep : (phaseOp potential) false * (-(t • T)) * (phaseOp potential) true = t • (V-R) := by
    rw [mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
    change -(t • ((phaseOp potential) false*(potential.G*(couplingOp potential) σ z)*(phaseOp potential) true)) = _
    rw [phase_operator_decomposition,smul_sub,neg_sub,← smul_sub]
  change absoluteDet e (-(t • T)) = (scaledMinorDet potential) σ z t
  rw [← hs,hep]
  rw [ht,(scaled_rank_correction_eq_amplitude potential) σ z t hvt]
  exact (integral_minor_jost_pais potential.measure _ ((scaledWeight_cont potential) σ z t) _
    ((scaledWeight_bound potential) σ z t)).symm

/- The definition of the ordinary determinant by unique entire continuation
of its norm-small trace-log germ is justified here on each concrete ray. -/
theorem concrete_determinant_unique_entire {ι : Type*}
    (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) (D : ℂ → ℂ)
    (hD : Differentiable ℂ D)
    (hg : D =ᶠ[𝓝 0] (fun t : ℂ => absoluteDet e (-(t • (potential.G*(couplingOp potential) σ z))))) :
    D = (scaledMinorDet potential) σ z := by
  have he := hg.trans ((concrete_det_germ_eq_scaled_minor potential) e σ z)
  exact (hD.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq (((scaledMinorDet_entire potential) σ z).differentiableOn.analyticOnNhd isOpen_univ)
    he


end M15.Jost522.Fredholm.Parametric
