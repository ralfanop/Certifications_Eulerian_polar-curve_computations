import M15_V590N_ThresholdContinuity

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm coupling_integral_density physicalPotential)
open M15.Jost522.Fredholm.ComplexWave (UpperWave physicalGap solution solution_bound solution_meas solution_equation solution_cont)

theorem kernel_integral (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (q : ℂ) (hq : 0 ≤ q.im)
    (x : ℝ) (f : ℝ → ℂ) :
    (∫ y, gapKernel (kernel A q hq) x y*couplingWeight base σ c y*f y ∂momentMeasure A base) =
    ∫ y, gap q (gapDistance A x y)*physicalPotential base σ c y*f y := by
  rw [moment_integral]
  calc
    _ = ∫ y, couplingWeight base σ c y*(gap q (gapDistance A x y)*f y) ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (burden A y:ℂ)*(kernelFun A q x y*couplingWeight base σ c y*f y)=_
        unfold kernelFun
        field_simp [show (burden A y:ℂ) ≠ 0 by exact_mod_cast (burden_pos A y).ne']
        ring
    _ = _ := by
      rw [coupling_integral_density]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold physicalPotential; ring

theorem gap_physical (A : ℝ) (w : UpperWave) (x y : ℝ) :
    gap w.q (gapDistance A x y) = physicalGap w (max A x) y := by
  rw [gap_exact w.nonzero]
  unfold physicalGap M15.Jost522.Fredholm.ComplexWave.gapKernel gapDistance
  ring

theorem gap_clamp_source (A : ℝ) (q : ℂ) (x y : ℝ) (f : ℝ → ℂ) :
    gap q (gapDistance A x y)*f (max A y) = gap q (gapDistance A x y)*f y := by
  by_cases h : A ≤ y
  · rw [max_eq_right h]
  · have hx : y-max A x ≤ 0 := sub_nonpos.mpr ((le_of_not_ge h).trans (le_max_left _ _))
    simp [gapDistance,max_eq_right hx,gap_zero_distance]

theorem sol_agrees_nonzero (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (w : UpperWave) :
    sol A base σ c w.q w.im_nonneg = fun x => solution w base σ c (max A x) := by
  symm
  apply solution_unique (kernel A w.q w.im_nonneg) (momentMeasure A base)
    (couplingWeight base σ c) (couplingWeight_cont base σ c) _
    (couplingWeight_norm base σ c) (fun x => solution w base σ c (max A x))
    ((solution_cont w base σ c).comp (continuous_const.max continuous_id)).stronglyMeasurable
    _ (fun y => solution_bound w base σ c (max A y))
  intro x
  rw [kernel_integral,solution_equation w base σ c (max A x)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [← gap_physical A w x y]
    calc
      _ = (gap w.q (gapDistance A x y)*solution w base σ c y)*physicalPotential base σ c y := by ring
      _ = (gap w.q (gapDistance A x y)*solution w base σ c (max A y))*physicalPotential base σ c y := by rw [gap_clamp_source]
      _ = _ := by ring

theorem sol_zero_equation (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    sol A base σ c 0 (by simp) x =
      1+∫ y, (gapDistance A x y:ℂ)*physicalPotential base σ c y*sol A base σ c 0 (by simp) y := by
  rw [sol_equation A base σ c 0 (by simp)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [gap_zero]

theorem physical_threshold_limit (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) (hx : A ≤ x)
    (q : ℕ → UpperWave) (h : Tendsto (fun j => (⟨(q j).q,(q j).im_nonneg⟩:ClosedWave)) atTop (𝓝 zeroWave)) :
    Tendsto (fun j => solution (q j) base σ c x) atTop (𝓝 (sol A base σ c 0 (by simp) x)) := by
  apply ((sol_at_threshold A base σ c x).comp h).congr'
  exact Eventually.of_forall fun j => by
    rw [Function.comp_apply,sol_agrees_nonzero]; dsimp only; rw [max_eq_right hx]

end M15.Threshold
