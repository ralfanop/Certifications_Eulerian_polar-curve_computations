import M15_V590R_SecondMoment
import M15_V590R_VolterraBCF

noncomputable section
set_option maxHeartbeats 850000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

def derivativeKernelFun (x y : ℝ) : ℂ :=
  ((gapDistance 0 x y)^2/(b y)^2:ℝ)

def derivativeKernel : OrderedKernel := by
  refine ⟨derivativeKernelFun,?_,?_,?_⟩
  · unfold derivativeKernelFun
    apply Complex.continuous_ofReal.comp
    exact (by unfold gapDistance; fun_prop : Continuous (fun p : ℝ×ℝ => (gapDistance 0 p.1 p.2)^2)).div
      ((b_cont.comp continuous_snd).pow 2) (fun p => pow_ne_zero 2 (b_pos p.2).ne')
  · intro x y
    rw [derivativeKernelFun,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (div_le_one (pow_pos (b_pos y) 2)).mpr (pow_le_pow_left₀ (le_max_right _ _) (distance_le_b x y) 2)
  · intro x y hy
    have hh : y-max 0 x ≤ 0 := sub_nonpos.mpr (hy.trans (le_max_right _ _))
    simp [derivativeKernelFun,gapDistance,max_eq_right hh]

def radialKernel (r : ℝ) := kernel2 (laplaceWave r).val (laplaceWave r).property

theorem radialGap {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
    gap (laplaceWave r).val d = (laplaceGap (2*r) d:ℂ) := by
  rw [show (laplaceWave r).val = imaginaryWave (2*r) by simp [laplaceWave,imaginaryWave,max_eq_left hr]; ring]
  exact gap_imaginary _ _

theorem radialKernel_error {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    ‖(gapKernel (radialKernel r) x y-gapKernel (radialKernel 0) x y)/(r:ℂ)+gapKernel derivativeKernel x y‖
      ≤ min 1 ((2/3)*r*b y) := by
  let d := gapDistance 0 x y
  have hd : 0 ≤ d := le_max_right _ _
  have hb := b_pos y
  have h0 : laplaceGap (2*0) d=d := by simp [laplaceGap]
  have he : (gapKernel (radialKernel r) x y-gapKernel (radialKernel 0) x y)/(r:ℂ)+gapKernel derivativeKernel x y =
    (laplaceRemainder (2*r) d/(r*b y^2):ℝ) := by
    change (kernel2Fun (laplaceWave r).val x y-kernel2Fun (laplaceWave 0).val x y)/(r:ℂ)+derivativeKernelFun x y = _
    unfold kernel2Fun derivativeKernelFun
    rw [radialGap hr.le,radialGap (le_rfl : (0:ℝ) ≤ 0)]
    change ((laplaceGap (2*r) d:ℂ)/(b y:ℂ)^2-(laplaceGap (2*0) d:ℂ)/(b y:ℂ)^2)/(r:ℂ)+(↑(d^2/b y^2):ℂ)=_
    rw [h0,laplaceGap_remainder]
    push_cast
    field_simp [b_complex_ne y,show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
    <;> ring
  rw [he,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (laplaceRemainder_nonneg (by positivity : 0 ≤ 2*r) hd) (by positivity))]
  apply le_min
  · apply (div_le_iff₀ (mul_pos hr (pow_pos hb 2))).mpr
    have h := laplaceRemainder_linear_upper (show 0 ≤ 2*r by positivity) hd
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (distance_le_b x y) 2) hr.le
    nlinarith
  · apply (div_le_iff₀ (mul_pos hr (pow_pos hb 2))).mpr
    have h := laplaceRemainder_quadratic_upper (show 0 ≤ 2*r by positivity) hd
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (distance_le_b x y) 3) (sq_nonneg r)
    nlinarith

variable (base : Profile) [IsFiniteMeasure (moment2 base)] (σ : ℝ) (c : ℂ)

def radialV (r : ℝ) : BSpace →L[ℂ] BSpace :=
  volCLM (radialKernel r) (moment2 base) (couplingWeight base σ c) (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c)

def radialD : BSpace →L[ℂ] BSpace :=
  volCLM derivativeKernel (moment2 base) (couplingWeight base σ c) (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c)

def errorMajor (r y : ℝ) : ℝ := min 1 ((2/3)*r*b y)

theorem errorMajor_limit :
    Tendsto (fun r : ℝ => ∫ y, errorMajor r y ∂moment2 base) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : (∫ y : ℝ, (0:ℝ) ∂moment2 base) = 0 := integral_zero _ _
  conv_rhs => rw [← h]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun r => (by unfold errorMajor b; fun_prop : Continuous (errorMajor r)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ae_of_all _ fun y => by
      have hp : 0 ≤ errorMajor r y := le_min zero_le_one (by unfold b; have : 0 ≤ r := hr.le; positivity)
      rw [Real.norm_of_nonneg hp]
      exact min_le_left _ _
  · exact integrable_const _
  · exact ae_of_all _ fun y => by
      have hc : Continuous (fun r => errorMajor r y) := by unfold errorMajor; fun_prop
      simpa [errorMajor] using (hc.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem radialV_error_bound {r : ℝ} (hr : 0 < r) :
    ‖(r:ℂ)⁻¹ • (radialV base σ c r-radialV base σ c 0)+radialD base σ c‖ ≤
      (1+‖(σ:ℂ)*c‖)*(∫ y, errorMajor r y ∂moment2 base) := by
  let ν := moment2 base
  let C := 1+‖(σ:ℂ)*c‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : Integrable (errorMajor r) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (by unfold errorMajor b; fun_prop : Continuous (errorMajor r)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        have hn : 0 ≤ errorMajor r y := le_min zero_le_one (by have := b_pos y; positivity)
        rw [Real.norm_of_nonneg hn]
        exact min_le_left _ _
  have hnonneg : 0 ≤ (∫ y, errorMajor r y ∂ν) := integral_nonneg fun y => le_min zero_le_one (by have := b_pos y; positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hnonneg)
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hC hnonneg) (norm_nonneg _))).mpr
  intro x
  let U := couplingWeight base σ c
  have hi (k : OrderedKernel) := volRaw_integrable k ν U (couplingWeight_cont base σ c) C (couplingWeight_norm base σ c) f x
  have he : ((r:ℂ)⁻¹ • (radialV base σ c r-radialV base σ c 0)+radialD base σ c) f x =
      ∫ y, (((gapKernel (radialKernel r) x y-gapKernel (radialKernel 0) x y)/(r:ℂ)+gapKernel derivativeKernel x y)*U y*f y) ∂ν := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,radialV,radialD,volCLM_apply]
    change (r:ℂ)⁻¹ * ((∫ y, gapKernel (radialKernel r) x y*U y*f y ∂ν)-(∫ y, gapKernel (radialKernel 0) x y*U y*f y ∂ν)) + (∫ y, gapKernel derivativeKernel x y*U y*f y ∂ν) = _
    rw [← integral_sub (hi _) (hi _),← integral_const_mul]
    rw [← integral_add (f:=fun y => (r:ℂ)⁻¹*(gapKernel (radialKernel r) x y*U y*f y-gapKernel (radialKernel 0) x y*U y*f y)) (g:=fun y => gapKernel derivativeKernel x y*U y*f y) (((hi (radialKernel r)).sub (hi (radialKernel 0))).const_mul _) (hi derivativeKernel)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring
  rw [he]
  calc
    _ ≤ ∫ y, C*errorMajor r y*‖f‖ ∂ν := by
      apply norm_integral_le_of_norm_le ((hM.const_mul C).mul_const ‖f‖)
      exact ae_of_all _ fun y => by
        rw [norm_mul,norm_mul]
        calc
          _ ≤ errorMajor r y*C*‖f‖ := mul_le_mul (mul_le_mul (radialKernel_error hr x y) (couplingWeight_norm base σ c y) (norm_nonneg _) (by have := b_pos y; exact le_min zero_le_one (by positivity))) (f.norm_coe_le_norm y) (norm_nonneg _) (mul_nonneg (le_min zero_le_one (by have := b_pos y; positivity)) hC)
          _ = _ := by ring
    _ = _ := by rw [integral_mul_const,integral_const_mul]

theorem radialV_derivative :
    Tendsto (fun r : ℝ => (r:ℂ)⁻¹ • (radialV base σ c r-radialV base σ c 0))
      (𝓝[>] (0:ℝ)) (𝓝 (-radialD base σ c)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h : Tendsto (fun r : ℝ => (1+‖(σ:ℂ)*c‖)*(∫ y, errorMajor r y ∂moment2 base)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (errorMajor_limit base).const_mul (1+‖(σ:ℂ)*c‖)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [sub_neg_eq_add]
  exact radialV_error_bound base σ c hr

end M15.Threshold
