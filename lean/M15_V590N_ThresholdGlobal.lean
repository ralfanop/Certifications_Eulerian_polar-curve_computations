import M15_V590N_ThresholdSections

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm coupling_integral_density physicalPotential physicalPotential_cont)
open M15.Jost522.Fredholm (rightTail rightTail_cont rightTail_deriv)

theorem clamp_agrees {A B : ℝ} (hAB : A ≤ B) (base : Profile) (σ : ℝ) (c q : ℂ) (hq : 0 ≤ q.im) :
    sol B base σ c q hq = fun x => sol A base σ c q hq (max B x) := by
  symm
  apply M15.GeneralContour.solution_unique (kernel B q hq) (momentMeasure B base)
    (couplingWeight base σ c) (couplingWeight_cont base σ c) _
    (couplingWeight_norm base σ c) (fun x => sol A base σ c q hq (max B x))
    ((sol_meas A base σ c q hq).comp_measurable (continuous_const.max continuous_id).measurable)
    _ (fun y => sol_bound A base σ c q hq (max B y))
  intro x
  rw [kernel_integral,sol_equation A base σ c q hq (max B x)]
  congr 1
  have h : max A (max B x) = max B x := max_eq_right (hAB.trans (le_max_left _ _))
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [show gapDistance A (max B x) y = gapDistance B x y by simp [gapDistance,h] ]
    calc
      _ = (gap q (gapDistance B x y)*sol A base σ c q hq y)*physicalPotential base σ c y := by ring
      _ = (gap q (gapDistance B x y)*sol A base σ c q hq (max B y))*physicalPotential base σ c y := by rw [gap_clamp_source]
      _ = _ := by ring

def rightZero (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) : ℂ := sol x base σ c 0 (by simp) x

theorem rightZero_cutoff (base : Profile) (σ : ℝ) (c : ℂ) {A x : ℝ} (hx : A ≤ x) :
    rightZero base σ c x = sol A base σ c 0 (by simp) x := by
  unfold rightZero
  rw [clamp_agrees hx]; dsimp only; rw [max_self]

theorem rightZero_cont (base : Profile) (σ : ℝ) (c : ℂ) : Continuous (rightZero base σ c) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : rightZero base σ c =ᶠ[𝓝 x] sol (x-1) base σ c 0 (by simp) := by
    filter_upwards [Ioi_mem_nhds (show x-1 < x by linarith)] with y hy
    exact rightZero_cutoff base σ c hy.le
  exact (sol_fixed_cont (x-1) base σ c zeroWave).continuousAt.congr he.symm

theorem rightZero_normalized (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (rightZero base σ c) atTop (𝓝 1) := by
  apply (sol_normalized 0 base σ c 0 (by simp)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact (rightZero_cutoff base σ c hx).symm

end M15.Threshold
