import M15_V590P_QuantitativeTail

noncomputable section
set_option maxHeartbeats 300000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

theorem laplaceSol_freq_cont (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Continuous (fun r => laplaceSol base σ c r x) :=
  (sol_fixed_q_cont 0 base σ c x).comp laplaceWave_cont

def reducedProduct (base : Profile) (σ : ℝ) (c : ℂ) (r x : ℝ) :=
  (Real.exp (-r*x):ℂ)*(laplaceSol base σ c r x*laplaceSol base σ c 0 x-1)

theorem reducedProduct_cont (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) :
    Continuous (reducedProduct base σ c r) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
    (((laplaceSol_cont base σ c r).mul (laplaceSol_cont base σ c 0)).sub continuous_const)

theorem reducedProduct_limit (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Tendsto (fun r : ℝ => reducedProduct base σ c r x) (𝓝[>] (0:ℝ))
      (𝓝 (laplaceSol base σ c 0 x^2-1)) := by
  have h : Continuous (fun r : ℝ => reducedProduct base σ c r x) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.neg.mul (continuous_const (y:=x))))).mul
      (((laplaceSol_freq_cont base σ c x).mul continuous_const).sub continuous_const)
  simpa [reducedProduct,pow_two] using (h.continuousAt (x:=0)).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

def tailMajor (M C : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then M^2+1 else (M+1)*C*M/2*x^(-2:ℝ)

theorem tailMajor_integrable (M C : ℝ) :
    IntegrableOn (tailMajor M C) (Ioi 0) := by
  have hconst : IntegrableOn (fun _ : ℝ => M^2+1) (Ioc 0 1) :=
    integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have h₁ : IntegrableOn (tailMajor M C) (Ioc 0 1) :=
    hconst.congr_fun (fun x hx => (if_pos hx.2).symm) measurableSet_Ioc
  have hpow : IntegrableOn (fun x : ℝ => ((M+1)*C*M/2)*x^(-2:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) (c:=1) zero_lt_one).const_mul _
  have h₂ : IntegrableOn (tailMajor M C) (Ioi 1) :=
    hpow.congr_fun (fun x hx => (if_neg (not_le_of_gt hx)).symm) measurableSet_Ioi
  have h := h₁.union h₂
  rwa [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)] at h

theorem reducedProduct_bound (base : Profile) (σ : ℝ) (c : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ x : ℝ, ‖Parametric.physicalPotential base σ c x‖ ≤ C/(1+|x|)^4)
    {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    ‖reducedProduct base σ c r x‖ ≤ tailMajor (∑' j, major 0 base σ c j) C x := by
  let M := ∑' j, major 0 base σ c j
  have hM : 0 ≤ M := (norm_nonneg _).trans (laplaceSol_bound base σ c 0 0)
  have he : ‖(Real.exp (-r*x):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hx
  rw [reducedProduct,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) he).trans
  by_cases h : x ≤ 1
  · rw [tailMajor,if_pos h,pow_two]
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul,norm_one]
      gcongr
      exacts [laplaceSol_bound base σ c r x,laplaceSol_bound base σ c 0 x])
  · have hx1 : 1 ≤ x := (lt_of_not_ge h).le
    have hs (r : ℝ) : ‖laplaceSol base σ c r x-1‖ ≤ C*M/(2*x^2) :=
      sol_inverse_square_tail base σ c C hC hv _ _ hx1
    have hi : laplaceSol base σ c r x*laplaceSol base σ c 0 x-1 =
      (laplaceSol base σ c r x-1)*laplaceSol base σ c 0 x+(laplaceSol base σ c 0 x-1) := by ring
    rw [hi,tailMajor,if_neg h]
    calc
      _ ≤ C*M/(2*x^2)*M+C*M/(2*x^2) := by
        apply (norm_add_le _ _).trans
        rw [norm_mul]
        exact add_le_add (mul_le_mul (hs r) (laplaceSol_bound base σ c 0 x) (norm_nonneg _) (by positivity)) (hs 0)
      _ = _ := by
        rw [Real.rpow_neg hx,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
        ring

theorem reducedProduct_integral_limit (base : Profile) (σ : ℝ) (c : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ x : ℝ, ‖Parametric.physicalPotential base σ c x‖ ≤ C/(1+|x|)^4) :
    Tendsto (fun r : ℝ => ∫ x in Ioi (0:ℝ), reducedProduct base σ c r x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Ioi (0:ℝ), laplaceSol base σ c 0 x^2-1)) := by
  apply tendsto_integral_filter_of_dominated_convergence (tailMajor (∑' j, major 0 base σ c j) C)
  · exact Eventually.of_forall fun r => (reducedProduct_cont base σ c r).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact reducedProduct_bound base σ c C hC hv (le_of_lt hr) (le_of_lt hx)
  · exact tailMajor_integrable _ _
  · exact ae_of_all _ fun x => reducedProduct_limit base σ c x

theorem laplace_exp_integral {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), (Real.exp (-r*x):ℂ)) = 1/(r:ℂ) := by
  simp_rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hr : (-(r:ℂ)).re<0)]
  simp

theorem reducedProduct_subtraction (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), reducedProduct base σ c r x) =
      (∫ x in Ioi (0:ℝ), laplaceProduct base σ c r x)-1/(r:ℂ) := by
  have he : IntegrableOn (fun x : ℝ => (Real.exp (-r*x):ℂ)) (Ioi 0) := by
    exact (Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0))
  have hf : reducedProduct base σ c r = fun x => laplaceProduct base σ c r x-(Real.exp (-r*x):ℂ) := by
    funext x
    unfold reducedProduct laplaceProduct
    ring
  rw [hf]
  rw [integral_sub (laplaceProduct_integrable base σ c hr) he,laplace_exp_integral hr]

theorem laplaceCross_quadratic (base : Profile) (σ : ℝ) (c : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ x : ℝ, ‖Parametric.physicalPotential base σ c x‖ ≤ C/(1+|x|)^4) :
    Tendsto (fun r : ℝ => (laplaceCross base σ c r+(r:ℂ))/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫ x in Ioi (0:ℝ), laplaceSol base σ c 0 x^2-1))) := by
  apply (reducedProduct_integral_limit base σ c C hC hv).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [reducedProduct_subtraction base σ c hr,laplaceCross_integral base σ c hr]
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
  ring

end M15.Threshold
