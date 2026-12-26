import M15_V590P_UniformThresholdTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An Abelian threshold limit for the product of actual modulated Jost
data. Only a finite first moment is required; uniform tail estimates
are independent of frequency. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

def laplaceWave (r : ℝ) : ClosedWave :=
  ⟨(max r 0:ℝ)*I,by simp [Complex.mul_im]⟩

theorem laplaceWave_cont : Continuous laplaceWave :=
  ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul continuous_const).subtype_mk _

theorem laplaceWave_zero : laplaceWave 0=zeroWave := by
  apply Subtype.ext
  simp [laplaceWave,zeroWave]

def laplaceSol (base : Profile) (σ : ℝ) (c : ℂ) (r x : ℝ) : ℂ :=
  sol 0 base σ c (laplaceWave r).val (laplaceWave r).property x

theorem laplaceSol_cont (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :
    Continuous (laplaceSol base σ c r) :=
  sol_fixed_cont 0 base σ c (laplaceWave r)

theorem laplaceSol_bound (base : Profile) (σ : ℝ) (c : ℂ) (r x : ℝ) :
    ‖laplaceSol base σ c r x‖ ≤ ∑' j, major 0 base σ c j :=
  sol_bound 0 base σ c _ _ x

theorem laplaceSol_rescaled (base : Profile) (σ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => laplaceSol base σ c r (t/r)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply sol_along_diverging
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht

theorem laplaceSol_zero_rescaled (base : Profile) (σ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => laplaceSol base σ c 0 (t/r)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply sol_along_diverging
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht

def scaledProduct (base : Profile) (σ : ℝ) (c : ℂ) (r t : ℝ) : ℂ :=
    (Real.exp (-t):ℂ)*laplaceSol base σ c r (t/r)*laplaceSol base σ c 0 (t/r)

theorem scaledProduct_cont (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :
    Continuous (scaledProduct base σ c r) :=
  ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
    ((laplaceSol_cont base σ c r).comp (continuous_id.div_const r))).mul
    ((laplaceSol_cont base σ c 0).comp (continuous_id.div_const r))

theorem scaledProduct_limit (base : Profile) (σ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => scaledProduct base σ c r t) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-t):ℂ)) := by
  simpa [scaledProduct] using ((laplaceSol_rescaled base σ c ht).const_mul (Real.exp (-t):ℂ)).mul
    (laplaceSol_zero_rescaled base σ c ht)

theorem abel_threshold (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => ∫ t in Ioi (0:ℝ), scaledProduct base σ c r t)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let M := ∑' j, major 0 base σ c j
  have hM : 0 ≤ M := (norm_nonneg _).trans (laplaceSol_bound base σ c 0 0)
  have h : Tendsto (fun r : ℝ => ∫ t in Ioi (0:ℝ), scaledProduct base σ c r t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), (Real.exp (-t):ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => (M*M)*Real.exp (-t))
    · exact Eventually.of_forall fun r => (scaledProduct_cont base σ c r).aestronglyMeasurable
    · exact Eventually.of_forall fun r => ae_of_all _ fun t => by
        rw [scaledProduct,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          _ ≤ Real.exp (-t)*M*M := mul_le_mul
            (mul_le_mul_of_nonneg_left (laplaceSol_bound base σ c r _) (Real.exp_pos _).le)
            (laplaceSol_bound base σ c 0 _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
          _ = _ := by ring
    · exact (integrableOn_exp_neg_Ioi (0:ℝ)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact scaledProduct_limit base σ c ht
  have he : (∫ t in Ioi (0:ℝ), (Real.exp (-t):ℂ)) = 1 := by
    simp_rw [Complex.ofReal_exp,Complex.ofReal_neg,show ∀ t : ℝ, -(t:ℂ)=(-1:ℂ)*(t:ℂ) from fun t => by ring]
    rw [integral_exp_mul_complex_Ioi (by norm_num : ((-1:ℂ).re)<0)]
    norm_num
  rwa [he] at h

def laplaceProduct (base : Profile) (σ : ℝ) (c : ℂ) (r x : ℝ) :=
  (Real.exp (-r*x):ℂ)*laplaceSol base σ c r x*laplaceSol base σ c 0 x

theorem laplaceProduct_integrable (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (laplaceProduct base σ c r) (Ioi 0) := by
  let M := ∑' j, major 0 base σ c j
  have hM : 0 ≤ M := (norm_nonneg _).trans (laplaceSol_bound base σ c 0 0)
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) (0:ℝ)).const_mul (M*M)).mono'
  · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (laplaceSol_cont base σ c r)).mul (laplaceSol_cont base σ c 0)).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [laplaceProduct,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-r*x)*M*M := mul_le_mul
          (mul_le_mul_of_nonneg_left (laplaceSol_bound base σ c r _) (Real.exp_pos _).le)
          (laplaceSol_bound base σ c 0 _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
        _ = _ := by ring

theorem scaledProduct_integral (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), scaledProduct base σ c r t) =
      (r:ℂ)*(∫ x in Ioi (0:ℝ), laplaceProduct base σ c r x) := by
  have hfun : scaledProduct base σ c r = fun t => laplaceProduct base σ c r (r⁻¹*t) := by
    funext t
    unfold scaledProduct laplaceProduct
    rw [show r⁻¹*t=t/r by ring,show -r*(t/r)=-t by field_simp; ring]
  rw [hfun,integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hr),mul_zero,inv_inv,Complex.real_smul]

theorem abel_unscaled_limit (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => (r:ℂ)*(∫ x in Ioi (0:ℝ), laplaceProduct base σ c r x))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply (abel_threshold base σ c).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact scaledProduct_integral base σ c hr

end M15.Threshold
