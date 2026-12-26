import M15_V590N_ThresholdKernel

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
open scoped ENNReal
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm coupling_integral_density physicalPotential)

def gapDistance (A x y : ℝ) := max (y-max A x) 0

def burden (A y : ℝ) := 1+|A|+|y|

theorem burden_pos (A y : ℝ) : 0 < burden A y := by unfold burden; positivity

theorem gapDistance_le (A x y : ℝ) : gapDistance A x y ≤ burden A y := by
  unfold gapDistance burden
  have h := le_max_left A x
  exact max_le (by linarith [le_abs_self y,neg_abs_le A]) (by positivity)

def kernelFun (A : ℝ) (q : ℂ) (x y : ℝ) : ℂ :=
  gap q (gapDistance A x y)/(burden A y:ℂ)

theorem kernelFun_cont (A : ℝ) (q : ℂ) : Continuous (fun xy : ℝ×ℝ => kernelFun A q xy.1 xy.2) := by
  unfold kernelFun gapDistance burden
  apply (gap_cont.comp (continuous_const.prodMk (by fun_prop))).div
  · fun_prop
  · intro p
    exact_mod_cast (show 1+|A|+|p.2| ≠ 0 by positivity)

theorem kernelFun_norm (A : ℝ) {q : ℂ} (hq : 0 ≤ q.im) (x y : ℝ) : ‖kernelFun A q x y‖ ≤ 1 := by
  rw [kernelFun,norm_div,Complex.norm_real,Real.norm_of_nonneg (burden_pos A y).le]
  exact (div_le_one (burden_pos A y)).mpr ((gap_norm hq (le_max_right _ _)).trans (gapDistance_le A x y))

theorem kernelFun_below (A : ℝ) (q : ℂ) {x y : ℝ} (h : y ≤ x) : kernelFun A q x y = 0 := by
  have hh : y-max A x ≤ 0 := sub_nonpos.mpr (h.trans (le_max_right _ _))
  simp [kernelFun,gapDistance,max_eq_right hh,gap_zero_distance]

def kernel (A : ℝ) (q : ℂ) (hq : 0 ≤ q.im) : OrderedKernel :=
  ⟨kernelFun A q,kernelFun_cont A q,kernelFun_norm A hq,fun h => kernelFun_below A q h⟩

def momentMeasure (A : ℝ) (base : Profile) : Measure ℝ :=
  base.measure.withDensity fun y => ENNReal.ofReal (burden A y)

theorem burden_integrable (A : ℝ) (base : Profile) : Integrable (burden A) base.measure := by
  exact (integrable_const (1+|A|)).add base.measure_firstMoment

instance (A : ℝ) (base : Profile) : IsFiniteMeasure (momentMeasure A base) :=
  isFiniteMeasure_withDensity_ofReal (burden_integrable A base).hasFiniteIntegral

theorem moment_integral (A : ℝ) (base : Profile) (f : ℝ → ℂ) :
    (∫ y, f y ∂momentMeasure A base) = ∫ y, (burden A y:ℂ)*f y ∂base.measure := by
  unfold momentMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold burden; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by change (ENNReal.ofReal (burden A y)).toReal • f y = _; rw [ENNReal.toReal_ofReal (burden_pos A y).le,Complex.real_smul]

def sol (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (q : ℂ) (hq : 0 ≤ q.im) :=
  volterraSolution (kernel A q hq) (momentMeasure A base) (couplingWeight base σ c)

theorem sol_bound (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (q : ℂ) (hq : 0 ≤ q.im) (x : ℝ) :
    ‖sol A base σ c q hq x‖ ≤ ∑' n : ℕ, ((1+‖(σ:ℂ)*c‖)*(momentMeasure A base).real univ)^n/(n.factorial:ℝ) :=
  volterraSolution_bound _ _ _ (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c) x

theorem sol_meas (A : ℝ) (base : Profile) (σ : ℝ) (c q : ℂ) (hq : 0 ≤ q.im) :
    StronglyMeasurable (sol A base σ c q hq) :=
  volterraSolution_meas _ _ _ (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c)

theorem sol_normalized (A : ℝ) (base : Profile) (σ : ℝ) (c q : ℂ) (hq : 0 ≤ q.im) :
    Tendsto (sol A base σ c q hq) atTop (𝓝 1) :=
  volterraSolution_normalized _ _ _ (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c)

theorem sol_equation (A : ℝ) (base : Profile) (σ : ℝ) (c q : ℂ) (hq : 0 ≤ q.im) (x : ℝ) :
    sol A base σ c q hq x = 1+∫ y, gap q (gapDistance A x y)*physicalPotential base σ c y*sol A base σ c q hq y := by
  conv_lhs => rw [sol,volterraSolution_equation _ _ _ (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c)]
  congr 1
  rw [moment_integral]
  calc
    _ = ∫ y, couplingWeight base σ c y*(gap q (gapDistance A x y)*sol A base σ c q hq y) ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (burden A y:ℂ)*(kernelFun A q x y*couplingWeight base σ c y*sol A base σ c q hq y)=_
        unfold kernelFun
        field_simp [show (burden A y:ℂ) ≠ 0 by exact_mod_cast (burden_pos A y).ne']
        ring
    _ = _ := by rw [coupling_integral_density]; apply integral_congr_ae; exact ae_of_all _ fun y => by unfold physicalPotential; ring

end M15.Threshold
