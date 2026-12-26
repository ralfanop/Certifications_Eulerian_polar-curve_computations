import M15_V590N_ThresholdGlobal

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm coupling_integral_density physicalPotential physicalPotential_cont)
open M15.Jost522.Fredholm (rightTail rightTail_cont rightTail_deriv)

def truncatedSource (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (y : ℝ) :=
  physicalPotential base σ c y*sol A base σ c 0 (by simp) y

theorem potential_norm (base : Profile) (σ : ℝ) (c : ℂ) (y : ℝ) :
    ‖physicalPotential base σ c y‖ ≤ (1+‖(σ:ℂ)*c‖)*base.density y := by
  rw [show physicalPotential base σ c y = couplingWeight base σ c y*(base.density y:ℂ) from
    (M15.Jost522.Fredholm.Parametric.couplingWeight_density base σ c y).symm]
  rw [norm_mul,Complex.norm_real]
  have hden : 0 ≤ base.density y := (base.density_pos y).le
  rw [Real.norm_of_nonneg hden]
  exact mul_le_mul_of_nonneg_right (couplingWeight_norm base σ c y) (base.density_pos y).le

theorem source_bound (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (y : ℝ) :
    ‖truncatedSource A base σ c y‖ ≤
      ((1+‖(σ:ℂ)*c‖)*(∑' n,major A base σ c n))*base.density y := by
  rw [truncatedSource,norm_mul]
  have h := mul_le_mul (potential_norm base σ c y) (sol_bound A base σ c 0 (by simp) y)
    (norm_nonneg _) (mul_nonneg (by positivity) (base.density_pos y).le)
  change _ ≤ ((1+‖(σ:ℂ)*c‖)*base.density y)*(∑' n,major A base σ c n) at h
  convert h using 1; ring

theorem source_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) :
    Continuous (truncatedSource A base σ c) :=
  (physicalPotential_cont base σ c).mul
    (sol_fixed_cont A base σ c zeroWave)

theorem source_integrable (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) :
    Integrable (truncatedSource A base σ c) :=
  (base.density_integrable.const_mul _).mono' (source_cont A base σ c).aestronglyMeasurable
    (ae_of_all _ (source_bound A base σ c))

theorem source_moment_integrable (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) :
    Integrable (fun y : ℝ => (y:ℂ)*truncatedSource A base σ c y) := by
  apply (base.firstMoment.const_mul ((1+‖(σ:ℂ)*c‖)*(∑' n,major A base σ c n))).mono'
    (Complex.continuous_ofReal.mul (source_cont A base σ c)).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left (source_bound A base σ c y) (abs_nonneg y)
    convert h using 1
    change _ = |y| * (_*base.density y)
    unfold Profile.density
    ring

theorem zero_tail_expression (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A ≤ x) :
    sol A base σ c 0 (by simp) x =
      1+rightTail (fun y : ℝ => (y:ℂ)*truncatedSource A base σ c y) x-
        (x:ℂ)*rightTail (truncatedSource A base σ c) x := by
  rw [sol_zero_equation]
  have he : (∫ y, (gapDistance A x y:ℂ)*physicalPotential base σ c y*sol A base σ c 0 (by simp) y) =
      ∫ y in Ioi x, ((y-x:ℝ):ℂ)*truncatedSource A base σ c y := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    by_cases h : y ∈ Ioi x
    · rw [indicator_of_mem h,gapDistance,max_eq_right hx,max_eq_left (sub_nonneg.mpr h.le),truncatedSource]
      ring
    · rw [indicator_of_not_mem h,gapDistance,max_eq_right hx,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      simp
  rw [he]
  unfold rightTail
  rw [show (fun y : ℝ => ((y-x:ℝ):ℂ)*truncatedSource A base σ c y) =
    (fun y : ℝ => (y:ℂ)*truncatedSource A base σ c y-(x:ℂ)*truncatedSource A base σ c y) from
    funext fun y => by push_cast; ring,
    integral_sub (source_moment_integrable A base σ c).integrableOn ((source_integrable A base σ c).const_mul _).integrableOn,
    integral_const_mul]
  ring

def zeroMomentum (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :=
    -rightTail (truncatedSource A base σ c) x

theorem zero_sol_deriv (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A < x) :
    HasDerivAt (sol A base σ c 0 (by simp)) (zeroMomentum A base σ c x) x := by
  have he : sol A base σ c 0 (by simp) =ᶠ[𝓝 x]
      (fun t => 1+rightTail (fun y : ℝ => (y:ℂ)*truncatedSource A base σ c y) t-
        (t:ℂ)*rightTail (truncatedSource A base σ c) t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact zero_tail_expression A base σ c ht.le
  have h1 := rightTail_deriv _ (source_moment_integrable A base σ c)
    (Complex.continuous_ofReal.mul (source_cont A base σ c)) x
  have h2 := rightTail_deriv _ (source_integrable A base σ c) (source_cont A base σ c) x
  have hd := ((hasDerivAt_const x (1:ℂ)).add h1).sub
    ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul h2)
  have hh : HasDerivAt (fun t : ℝ => 1+rightTail (fun y : ℝ => (y:ℂ)*truncatedSource A base σ c y) t-
        (t:ℂ)*rightTail (truncatedSource A base σ c) t) (zeroMomentum A base σ c x) x := by
    convert hd using 1
    simp [zeroMomentum]
  exact hh.congr_of_eventuallyEq he

theorem rightZero_deriv_local (base : Profile) (σ : ℝ) (c : ℂ) {A x : ℝ} (hx : A < x) :
    HasDerivAt (rightZero base σ c) (zeroMomentum A base σ c x) x := by
  apply (zero_sol_deriv A base σ c hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact rightZero_cutoff base σ c ht.le

theorem zeroMomentum_deriv (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (zeroMomentum A base σ c) (truncatedSource A base σ c x) x := by
  simpa [zeroMomentum] using (rightTail_deriv _ (source_integrable A base σ c)
    (source_cont A base σ c) x).neg

theorem rightZero_ode (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (deriv (rightZero base σ c))
      (physicalPotential base σ c x*rightZero base σ c x) x := by
  let A := x-1
  have hA : A < x := by dsimp [A]; linarith
  have he : deriv (rightZero base σ c) =ᶠ[𝓝 x] zeroMomentum A base σ c := by
    filter_upwards [Ioi_mem_nhds hA] with t ht
    exact (rightZero_deriv_local base σ c ht).deriv
  have h := zeroMomentum_deriv A base σ c x
  rw [truncatedSource,← rightZero_cutoff base σ c hA.le] at h
  exact h.congr_of_eventuallyEq he

end M15.Threshold
