import M15_V590R_LaplaceOperator
import M15_V590R_QuotientQuadratic

noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

abbrev BO := BSpace →L[ℂ] BSpace

theorem difference_to_zero (V : ℝ → BO) (D : BO)
    (h : Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (V r-V 0)) (𝓝[>] (0:ℝ)) (𝓝 D)) :
    Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) := by
  have hr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := (hr.smul h).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => V 0) (𝓝[>] 0) (𝓝 (V 0)))
  have hz : (0:ℂ) • D = 0 := zero_smul ℂ D
  rw [hz,zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [smul_smul,mul_inv_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'),one_smul,sub_add_cancel]

theorem inverse_diffquot (V : ℝ → BO) (D : BO) (hu : ∀ r, IsUnit (1-V r))
    (h : Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (V r-V 0)) (𝓝[>] (0:ℝ)) (𝓝 D)) :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (Ring.inverse (1-V r)-Ring.inverse (1-V 0)))
      (𝓝[>] (0:ℝ)) (𝓝 (Ring.inverse (1-V 0)*D*Ring.inverse (1-V 0))) := by
  let R (r : ℝ) := Ring.inverse (1-V r)
  have hc : Tendsto (fun r => 1-V r) (𝓝[>] (0:ℝ)) (𝓝 (1-V 0)) := tendsto_const_nhds.sub (difference_to_zero V D h)
  obtain ⟨u,hu0⟩ := hu 0
  have hi : ContinuousAt (Ring.inverse : BO → BO) (1-V 0) := by
    rw [← hu0]
    exact NormedRing.inverse_continuousAt (R:=BO) u
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) := hi.tendsto.comp hc
  have he (r : ℝ) : R r-R 0 = R r*(V r-V 0)*R 0 := by
    have hleft : R r*(1-V r) = 1 := Ring.inverse_mul_cancel _ (hu r)
    have hright : (1-V 0)*R 0 = 1 := Ring.mul_inverse_cancel _ (hu 0)
    calc
      _ = R r*((1-V 0)*R 0)-(R r*(1-V r))*R 0 := by rw [hleft,hright,mul_one,one_mul]
      _ = _ := by simp only [mul_sub,sub_mul,one_mul,mul_assoc]; abel
  have ht := (hR.mul h).mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => R 0) (𝓝[>] 0) (𝓝 (R 0)))
  apply ht.congr
  intro r
  change R r*((r:ℂ)⁻¹ • (V r-V 0))*R 0 = (r:ℂ)⁻¹ • (R r-R 0)
  rw [he]
  ext f x
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]

variable (base : Profile) [IsFiniteMeasure (moment2 base)] (σ : ℝ) (c : ℂ)

def solutionBCF (r : ℝ) : BSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup (laplaceSol base σ c r) (laplaceSol_cont base σ c r)
    (∑' j,major 0 base σ c j) (laplaceSol_bound base σ c r)

theorem solutionBCF_apply (r x : ℝ) :
    solutionBCF base σ c r x=laplaceSol base σ c r x := rfl

theorem radialV_unit (r : ℝ) : IsUnit (1-radialV base σ c r) := by
  unfold radialV
  exact volCLM_unit _ _ _ _ _ _

theorem solutionBCF_equation (r : ℝ) :
    (1-radialV base σ c r) (solutionBCF base σ c r) = 1 := by
  ext x
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.coe_one,Pi.one_apply,radialV,volCLM_apply,solutionBCF_apply,radialKernel,kernel2_integral]
  rw [eq_comm,eq_sub_iff_add_eq]
  exact (sol_equation 0 base σ c _ _ x).symm

theorem solutionBCF_inverse (r : ℝ) :
    solutionBCF base σ c r = Ring.inverse (1-radialV base σ c r) 1 := by
  have h : Ring.inverse (1-radialV base σ c r)*(1-radialV base σ c r)=1 :=
    Ring.inverse_mul_cancel _ (radialV_unit base σ c r)
  have h' := congrArg (fun T : BO => T (solutionBCF base σ c r)) h
  change Ring.inverse (1-radialV base σ c r) ((1-radialV base σ c r) (solutionBCF base σ c r)) = solutionBCF base σ c r at h'
  rw [solutionBCF_equation] at h'
  exact h'.symm

def solutionDerivative : BSpace :=
  (Ring.inverse (1-radialV base σ c 0)*(-radialD base σ c)*Ring.inverse (1-radialV base σ c 0)) 1

theorem solutionBCF_derivative :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (solutionBCF base σ c r-solutionBCF base σ c 0))
      (𝓝[>] (0:ℝ)) (𝓝 (solutionDerivative base σ c)) := by
  have h := inverse_diffquot (radialV base σ c) (-radialD base σ c) (radialV_unit base σ c) (radialV_derivative base σ c)
  have ht := (ContinuousLinearMap.apply ℂ BSpace (1:BSpace)).continuous.continuousAt.tendsto.comp h
  simpa [solutionBCF_inverse,solutionDerivative,Function.comp_def] using ht

theorem laplaceA_derivative :
    Tendsto (fun r : ℝ => (laplaceA base σ c r-laplaceA base σ c 0)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (solutionDerivative base σ c 0)) := by
  have h := (BoundedContinuousFunction.evalCLM ℂ (0:ℝ)).continuous.continuousAt.tendsto.comp (solutionBCF_derivative base σ c)
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm,solutionBCF_apply,laplaceA,rightData,laplaceSol] using h

end M15.Threshold
