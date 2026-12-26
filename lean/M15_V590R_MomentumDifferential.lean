import M15_V590R_JostDifferential

noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (physicalPotential physicalPotential_cont)

variable (base : Profile) [IsFiniteMeasure (moment2 base)] (σ : ℝ) (c : ℂ)

def expQuot (r y : ℝ) : ℂ := ((Real.exp (-2*r*y)-1)/r:ℝ)

theorem expQuot_limit (y : ℝ) :
    Tendsto (fun r => expQuot r y) (𝓝[>] (0:ℝ)) (𝓝 ((-2*y:ℝ):ℂ)) := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-2*r*y)) (-2*y) 0 := by
    convert (( (hasDerivAt_id (0:ℝ)).const_mul (-2)).mul_const y).exp using 1 <;> norm_num
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ by intro x hx; simpa using ne_of_gt hx))
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun r => by simp [Function.comp_def,slope,expQuot,div_eq_mul_inv,mul_comm]

theorem expQuot_bound {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) : ‖expQuot r y‖ ≤ 2*|y| := by
  have h₁ : Real.exp (-2*r*y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₂ := Real.add_one_le_exp (-2*r*y)
  rw [expQuot,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hr.le),abs_of_nonneg hy,← neg_div]
  apply (div_le_iff₀ hr).mpr
  linarith

def expWeight (r y : ℝ) : ℂ := (Real.exp (-2*r*y):ℂ)

theorem expWeight_bound {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) : ‖expWeight r y‖ ≤ 1 := by
  rw [expWeight,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  nlinarith

theorem modulated_laplace {r : ℝ} (hr : 0 ≤ r) :
    modulated 0 base σ c 0 (laplaceWave r) =
      ∫ y in Ioi (0:ℝ), expWeight r y*(physicalPotential base σ c y*laplaceSol base σ c r y) := by
  have hp (y : ℝ) : 2*I*(laplaceWave r).val*((y-0:ℝ):ℂ) = ((-2*r*y:ℝ):ℂ) := by
    simp only [sub_zero,laplaceWave,max_eq_left hr,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
    calc
      _ = (I*I)*(2*(r:ℂ)*(y:ℂ)) := by ring
      _ = _ := by rw [I_mul_I]; ring
  simp only [modulated,expWeight,laplaceSol,hp,Complex.ofReal_exp]

theorem B_laplace_expression {r : ℝ} (hr : 0 ≤ r) :
    laplaceB base σ c r = -(r:ℂ)*laplaceA base σ c r -
      ∫ y in Ioi (0:ℝ), expWeight r y*(physicalPotential base σ c y*laplaceSol base σ c r y) := by
  have hp : I*(laplaceWave r).val = -(r:ℂ) := by
    simp only [laplaceWave,max_eq_left hr]
    rw [← mul_left_comm,I_mul_I,mul_neg_one]
  rw [laplaceB,momentumData,modulated_laplace base σ c hr]
  simp only [ofReal_zero,mul_zero,exp_zero,one_mul,hp,laplaceA,rightData]

def differenceBCF (r : ℝ) : BSpace :=
  (r:ℂ)⁻¹ • (solutionBCF base σ c r-solutionBCF base σ c 0)

theorem differenceBCF_apply (r y : ℝ) :
    differenceBCF base σ c r y = (laplaceSol base σ c r y-laplaceSol base σ c 0 y)/(r:ℂ) := by
  simp [differenceBCF,solutionBCF_apply,div_eq_mul_inv,mul_comm]

theorem differenceBCF_limit :
    Tendsto (differenceBCF base σ c) (𝓝[>] (0:ℝ)) (𝓝 (solutionDerivative base σ c)) :=
  solutionBCF_derivative base σ c

theorem differenceBCF_eventually_bound :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖differenceBCF base σ c r‖ ≤ ‖solutionDerivative base σ c‖+1 := by
  have h := (differenceBCF_limit base σ c).norm
  exact (h.eventually_lt_const (by linarith)).mono fun r hr => hr.le

def modDerivativeIntegrand (r y : ℝ) : ℂ :=
    physicalPotential base σ c y*(expQuot r y*laplaceSol base σ c 0 y+
      expWeight r y*differenceBCF base σ c r y)

def modDerivativeLimit (y : ℝ) : ℂ :=
    physicalPotential base σ c y*(((-2*y:ℝ):ℂ)*laplaceSol base σ c 0 y+solutionDerivative base σ c y)

theorem modDerivativeIntegrand_limit (y : ℝ) :
    Tendsto (fun r => modDerivativeIntegrand base σ c r y) (𝓝[>] (0:ℝ)) (𝓝 (modDerivativeLimit base σ c y)) := by
  have hD := (BoundedContinuousFunction.evalCLM ℂ y).continuous.continuousAt.tendsto.comp (differenceBCF_limit base σ c)
  have hE : Tendsto (fun r => expWeight r y) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hc : Continuous (fun r => expWeight r y) := by unfold expWeight; fun_prop
    simpa [expWeight] using hc.continuousAt (x:=0).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa [modDerivativeIntegrand,modDerivativeLimit,Function.comp_def] using
    (((expQuot_limit y).mul_const (laplaceSol base σ c 0 y)).add (hE.mul hD)).const_mul (physicalPotential base σ c y)

theorem modDerivative_integral :
    Tendsto (fun r => ∫ y in Ioi (0:ℝ), modDerivativeIntegrand base σ c r y)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in Ioi (0:ℝ), modDerivativeLimit base σ c y)) := by
  let M := ∑' j,major 0 base σ c j
  let C := 1+‖(σ:ℂ)*c‖
  let K := ‖solutionDerivative base σ c‖+1
  have hM : 0 ≤ M := (norm_nonneg _).trans (laplaceSol_bound base σ c 0 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply tendsto_integral_filter_of_dominated_convergence (fun y => (C*base.density y)*(2*|y| *M+K))
  · exact Eventually.of_forall fun r => ((physicalPotential_cont base σ c).mul
      (((by unfold expQuot; fun_prop : Continuous (expQuot r)).mul (laplaceSol_cont base σ c 0)).add
        ((by unfold expWeight; fun_prop : Continuous (expWeight r)).mul (differenceBCF base σ c r).continuous))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,differenceBCF_eventually_bound base σ c] with r hr hD
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [modDerivativeIntegrand,norm_mul]
    apply mul_le_mul (potential_norm_all base σ c y) _ (norm_nonneg _) (mul_nonneg hC (base.density_pos y).le)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    refine add_le_add (mul_le_mul (expQuot_bound hr hy.le) (laplaceSol_bound base σ c 0 y) (norm_nonneg _) (by positivity)) ?_
    exact (mul_le_mul (expWeight_bound hr.le hy.le) ((differenceBCF base σ c r).norm_coe_le_norm y |>.trans hD) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hi := (base.firstMoment.const_mul (C*2*M)).add (base.density_integrable.const_mul (C*K))
    apply (hi.congr (ae_of_all _ (fun y => by dsimp [Pi.add_apply]; unfold Profile.density; ring))).integrableOn
  · exact ae_of_all _ (modDerivativeIntegrand_limit base σ c)

theorem laplaceB_derivative :
    Tendsto (fun r : ℝ => (laplaceB base σ c r-laplaceB base σ c 0)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-laplaceA base σ c 0-∫ y in Ioi (0:ℝ), modDerivativeLimit base σ c y)) := by
  have hA : Tendsto (laplaceA base σ c) (𝓝[>] (0:ℝ)) (𝓝 (laplaceA base σ c 0)) :=
    (laplaceA_cont base σ c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply (hA.neg.sub (modDerivative_integral base σ c)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hInt (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun y => expWeight s y*(physicalPotential base σ c y*laplaceSol base σ c s y)) (Ioi 0) := by
    let M := ∑' j,major 0 base σ c j
    let C := 1+‖(σ:ℂ)*c‖
    have hM : 0 ≤ M := (norm_nonneg _).trans (laplaceSol_bound base σ c 0 0)
    apply ((base.density_integrable.const_mul (C*M)).integrableOn).mono'
    · exact ((by unfold expWeight; fun_prop : Continuous (expWeight s)).mul ((physicalPotential_cont base σ c).mul (laplaceSol_cont base σ c s))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul,norm_mul]
      calc
        _ ≤ 1*((C*base.density y)*M) := mul_le_mul (expWeight_bound hs hy.le) (mul_le_mul (potential_norm_all base σ c y) (laplaceSol_bound base σ c s y) (norm_nonneg _) (mul_nonneg (by dsimp [C]; positivity) (base.density_pos y).le)) (by positivity) zero_le_one
        _ = _ := by unfold Profile.density; ring
  rw [B_laplace_expression base σ c hr.le,B_laplace_expression base σ c le_rfl]
  have he : (∫ y in Ioi (0:ℝ),modDerivativeIntegrand base σ c r y) =
    ((∫ y in Ioi (0:ℝ), expWeight r y*(physicalPotential base σ c y*laplaceSol base σ c r y))-
     (∫ y in Ioi (0:ℝ), expWeight 0 y*(physicalPotential base σ c y*laplaceSol base σ c 0 y)))/(r:ℂ) := by
    rw [← integral_sub (hInt r hr.le) (hInt 0 le_rfl),← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      rw [modDerivativeIntegrand,differenceBCF_apply]
      unfold expWeight expQuot
      push_cast
      simp
      ring
  rw [he]
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring

end M15.Threshold
