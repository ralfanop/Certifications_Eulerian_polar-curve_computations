import M15_Jost540_RankOneDet
import M15_Jost540_Transmission

/-! The genuine nuclear operator trace-log determinant germ along scalar
multiples of each concrete Eulerian kernel is the germ of the entire integral
minor determinant. The latter is thus its unique entire continuation. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm

local notation "H" => Ltwo potential.measure
local notation "Op" => H →L[ℂ] H

def scaledWeight (σ : ℝ) (z t : ℂ) (x : ℝ) : ℂ := t*couplingWeight σ z x
def scaledBound (σ : ℝ) (z t : ℂ) : ℝ := ‖t‖*(1+‖(σ:ℂ)*z‖)

theorem scaledWeight_cont (σ : ℝ) (z t : ℂ) : Continuous (scaledWeight σ z t) :=
  continuous_const.mul (couplingWeight_cont σ z)

theorem scaledWeight_bound (σ : ℝ) (z t : ℂ) (x : ℝ) :
    ‖scaledWeight σ z t x‖ ≤ scaledBound σ z t := by
  rw [scaledWeight,scaledBound,norm_mul]
  exact mul_le_mul_of_nonneg_left (couplingWeight_norm σ z x) (norm_nonneg _)

def scaledSolution (σ : ℝ) (z t : ℂ) : ℝ → ℂ :=
  volterraSolution potential.measure (scaledWeight σ z t)

def scaledSolutionVector (σ : ℝ) (z t : ℂ) : H :=
  (MemLp.of_bound (volterraSolution_meas potential.measure _ (scaledWeight_cont σ z t)
    _ (scaledWeight_bound σ z t)).aestronglyMeasurable _
    (ae_of_all _ (volterraSolution_bound potential.measure _ (scaledWeight_cont σ z t)
      _ (scaledWeight_bound σ z t)))).toLp (scaledSolution σ z t)

theorem scaledSolutionVector_ae (σ : ℝ) (z t : ℂ) :
    (fun x => scaledSolutionVector σ z t x) =ᵐ[potential.measure] scaledSolution σ z t :=
  MemLp.coeFn_toLp _

theorem scaledSolutionVector_eq (σ : ℝ) (z t : ℂ) :
    (1-t • (concreteVolterraKernel σ z).op potential.measure) (scaledSolutionVector σ z t) =
      constantVector := by
  let V := (concreteVolterraKernel σ z).op potential.measure
  let f := scaledSolutionVector σ z t
  have hh : f = constantVector + t • V f := by
    apply Lp.ext
    filter_upwards [scaledSolutionVector_ae σ z t,
      ((concreteVolterraKernel σ z).toL2 potential.measure).operator_ae f,
      Lp.coeFn_add constantVector (t • V f),Lp.coeFn_smul t (V f),
      (show (fun x => constantVector x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)]
      with x hf hv ha ht hc
    rw [hf,ha]
    simp only [Pi.add_apply,hc,ht,Pi.smul_apply,smul_eq_mul]
    change scaledSolution σ z t x = 1+t*V f x
    rw [hv,← integral_const_mul]
    unfold scaledSolution
    rw [volterraSolution_equation potential.measure _ (scaledWeight_cont σ z t)
      _ (scaledWeight_bound σ z t) x]
    congr 1
    apply integral_congr_ae
    filter_upwards [scaledSolutionVector_ae σ z t] with y hy
    change _ = t*(gapKernel x y*couplingWeight σ z y*f y)
    rw [hy]
    unfold scaledSolution scaledWeight
    ring
  change (1-t • V) f = constantVector
  simp only [sub_apply,one_apply,smul_apply]
  conv_lhs => lhs; rw [hh]
  abel

theorem scaledSolutionVector_inverse (σ : ℝ) (z t : ℂ)
    (h : ‖t • (concreteVolterraKernel σ z).op potential.measure‖ < 1) :
    scaledResolvent ((concreteVolterraKernel σ z).op potential.measure) t constantVector =
      scaledSolutionVector σ z t := by
  let V := (concreteVolterraKernel σ z).op potential.measure
  rw [← scaledSolutionVector_eq σ z t]
  change (scaledResolvent V t * (1-t • V)) (scaledSolutionVector σ z t) = _
  unfold scaledResolvent
  rw [Ring.inverse_mul_cancel _ (scaledResolvent_unit V t h),one_apply]

theorem scaled_rank_correction_eq_amplitude (σ : ℝ) (z t : ℂ)
    (h : ‖t • (concreteVolterraKernel σ z).op potential.measure‖ < 1) :
    rankCorrection ((concreteVolterraKernel σ z).op potential.measure)
      ((Complex.I/2) • constantVector) (innerSL ℂ (dualWeight σ z)) t =
      incomingAmplitude potential.measure (scaledWeight σ z t) := by
  unfold rankCorrection
  rw [map_smul,scaledSolutionVector_inverse σ z t h,map_smul]
  change 1+t*((Complex.I/2)*⟪dualWeight σ z,scaledSolutionVector σ z t⟫_ℂ) = _
  unfold incomingAmplitude
  congr 1
  rw [L2.inner_def,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(show (fun y => dualWeight σ z y) =ᵐ[potential.measure]
      fun y => conj (couplingWeight σ z y) from MemLp.coeFn_toLp _),
      scaledSolutionVector_ae σ z t] with y hw hf
  rw [RCLike.inner_apply,hw,hf]
  simp only [RCLike.conj_conj]
  unfold scaledSolution scaledWeight
  ring

theorem concrete_volterra_nuclear (σ : ℝ) (z : ℂ) :
    Nuclear ((concreteVolterraKernel σ z).op potential.measure) := by
  let V := (concreteVolterraKernel σ z).op potential.measure
  let R := (rankKernel σ z).op potential.measure
  let T := phaseOp false * (potential.G*couplingOp σ z)*phaseOp true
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
  minorDet potential.measure (scaledWeight σ z t)

theorem scaledMinorDet_entire (σ : ℝ) (z : ℂ) : Differentiable ℂ (scaledMinorDet σ z) := by
  have he : scaledMinorDet σ z = fun t : ℂ => minorDet potential.measure
      (fun y => 0 + couplingWeight σ z y*t) := by
    funext t
    unfold scaledMinorDet
    congr 1
    funext y
    rw [scaledWeight,zero_add,mul_comm]
  rw [he]
  exact affine_minor_det_entire potential.measure _ _ continuous_const (couplingWeight_cont σ z)
    0 (1+‖(σ:ℂ)*z‖) (fun _ => by simp) (couplingWeight_norm σ z)

theorem scaledMinorDet_one (σ : ℝ) (z : ℂ) :
    scaledMinorDet σ z 1 = concreteMinorDet σ z := by
  unfold scaledMinorDet concreteMinorDet
  congr 1
  funext x
  simp [scaledWeight]

theorem concrete_det_germ_eq_scaled_minor {ι : Type*}
    (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => absoluteDet e (-(t • (potential.G*couplingOp σ z)))) =ᶠ[𝓝 0]
      scaledMinorDet σ z := by
  let V := (concreteVolterraKernel σ z).op potential.measure
  let R := (rankKernel σ z).op potential.measure
  let T := potential.G*couplingOp σ z
  have hT : Nuclear T := potential.G_astra_nuclear.right _
  have hV := concrete_volterra_nuclear σ z
  have hzero (n : ℕ) : tr e (V^(n+1)) = 0 := concrete_volterra_all_power_traces e σ z n
  have hR : R = updateRank ((Complex.I/2) • constantVector) (innerSL ℂ (dualWeight σ z)) :=
    rankKernel_rank_one σ z
  have h := scaled_rank_det_germ e V ((Complex.I/2) • constantVector)
    (innerSL ℂ (dualWeight σ z)) hV hzero
  rw [← hR] at h
  have hv : ∀ᶠ t : ℂ in 𝓝 0, ‖t • V‖ < 1 := by
    have hc : Continuous (fun t : ℂ => ‖t • V‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h,hv] with t ht hvt
  have hn : Nuclear (-(t • T)) := by
    rw [show -(t • T) = (-(t • (1:Op)))*T by simp [smul_mul_assoc]]
    exact hT.left _
  have hs := absoluteDet_similarity e hn (phaseOp false) (phaseOp true) phaseOp_inverse_right phaseOp_inverse_left
  have hep : phaseOp false * (-(t • T)) * phaseOp true = t • (V-R) := by
    rw [mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
    change -(t • (phaseOp false*(potential.G*couplingOp σ z)*phaseOp true)) = _
    rw [phase_operator_decomposition,smul_sub,neg_sub,← smul_sub]
  change absoluteDet e (-(t • T)) = scaledMinorDet σ z t
  rw [← hs,hep]
  rw [ht,scaled_rank_correction_eq_amplitude σ z t hvt]
  exact (integral_minor_jost_pais potential.measure _ (scaledWeight_cont σ z t) _
    (scaledWeight_bound σ z t)).symm

/- The definition of the ordinary determinant by unique entire continuation
of its norm-small trace-log germ is justified here on each concrete ray. -/
theorem concrete_determinant_unique_entire {ι : Type*}
    (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) (D : ℂ → ℂ)
    (hD : Differentiable ℂ D)
    (hg : D =ᶠ[𝓝 0] (fun t : ℂ => absoluteDet e (-(t • (potential.G*couplingOp σ z))))) :
    D = scaledMinorDet σ z := by
  have he := hg.trans (concrete_det_germ_eq_scaled_minor e σ z)
  exact (hD.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq ((scaledMinorDet_entire σ z).differentiableOn.analyticOnNhd isOpen_univ)
    he

end M15.Jost522.Fredholm.Eulerian
