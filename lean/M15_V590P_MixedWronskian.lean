import M15_V590P_AbelThreshold

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.SpatialContinuation

def positiveWave (r : ℝ) (hr : 0 < r) : UpperWave :=
  ⟨(laplaceWave r).val,(laplaceWave r).property,by
    change ((max r 0:ℝ):ℂ)*I ≠ 0
    rw [max_eq_left hr.le]
    exact mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero⟩

theorem positiveWave_val {r : ℝ} (hr : 0 < r) :
    (positiveWave r hr).q=(r:ℂ)*I := by
  simp [positiveWave,laplaceWave,max_eq_left hr.le]

theorem positiveWave_phase {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expPhase (I*(positiveWave r hr).q) x = (Real.exp (-r*x):ℂ) := by
  rw [positiveWave_val,expPhase,Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    _ = (I*I)*((r:ℂ)*(x:ℂ)) := by ring
    _ = _ := by rw [I_mul_I]; ring

theorem positiveWave_energy {r : ℝ} (hr : 0 < r) :
    (positiveWave r hr).q^2= -(r:ℂ)^2 := by
  rw [positiveWave_val,mul_pow,I_sq]; ring

theorem positiveWave_jost {r : ℝ} (hr : 0 < r) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    rightJost (positiveWave r hr) base σ c x =
      (Real.exp (-r*x):ℂ)*laplaceSol base σ c r x := by
  rw [rightJost,positiveWave_phase hr,laplaceSol]
  change _ = _*sol 0 base σ c (positiveWave r hr).q (positiveWave r hr).im_nonneg x
  rw [sol_agrees_nonzero]
  simp [max_eq_right hx]

theorem laplaceSol_zero_matches (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    laplaceSol base σ c 0 x = rightZero base σ c x := by
  rw [rightZero_cutoff base σ c hx]
  simp [laplaceSol,laplaceWave]

theorem positiveWave_phase_top {r : ℝ} (hr : 0 < r) :
    Tendsto (expPhase (I*(positiveWave r hr).q)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [funext (positiveWave_phase hr)]
  simpa only [Function.comp_def,Complex.ofReal_zero] using hh

theorem positiveWave_jost_top {r : ℝ} (hr : 0 < r) (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (rightJost (positiveWave r hr) base σ c) atTop (𝓝 0) := by
  simpa [rightJost] using (positiveWave_phase_top hr).mul (solution_normalized (positiveWave r hr) base σ c)

theorem positiveWave_deriv_top {r : ℝ} (hr : 0 < r) (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (deriv (rightJost (positiveWave r hr) base σ c)) atTop (𝓝 0) := by
  have h := (positiveWave_phase_top hr).mul
    (((solution_normalized (positiveWave r hr) base σ c).const_mul (I*(positiveWave r hr).q)).add
      (solution_deriv_top (positiveWave r hr) base σ c))
  simp only [mul_one,add_zero,zero_mul] at h
  exact h.congr (fun x => ((rightJost_deriv (positiveWave r hr) base σ c x).deriv).symm)

theorem rightZero_deriv_top (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (deriv (rightZero base σ c)) atTop (𝓝 0) := by
  have h := (rightTail_top _ (source_integrable (0:ℝ) base σ c)).neg
  simp only [neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (rightZero_deriv_local base σ c hx).deriv.symm

def mixedWronskian (base : Profile) (σ : ℝ) (c : ℂ) (r : ℝ) (hr : 0 < r) (x : ℝ) :=
  realWronskian (rightZero base σ c) (rightJost (positiveWave r hr) base σ c) x

theorem mixedWronskian_deriv (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (mixedWronskian base σ c r hr)
      ((r:ℂ)^2*rightZero base σ c x*rightJost (positiveWave r hr) base σ c x) x := by
  let w := positiveWave r hr
  have h0 := ((rightZero_solves base σ c).1 x).hasDerivAt
  have h1 := (rightZero_solves base σ c).2 x
  have h2 := (rightJost_deriv w base σ c x)
  rw [← h2.deriv] at h2
  have h3 := rightJost_ode w base σ c x
  unfold mixedWronskian realWronskian
  convert (h0.mul h3).sub (h1.mul h2) using 1
  rw [positiveWave_energy hr]
  ring

theorem mixedWronskian_top (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (mixedWronskian base σ c r hr) atTop (𝓝 0) := by
  have h := ((rightZero_normalized base σ c).mul (positiveWave_deriv_top hr base σ c)).sub
    ((rightZero_deriv_top base σ c).mul (positiveWave_jost_top hr base σ c))
  simpa [mixedWronskian,realWronskian] using h

theorem mixedWronskian_integral (base : Profile) (σ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    mixedWronskian base σ c r hr 0 =
      -(r:ℂ)^2*(∫ x in Ioi (0:ℝ), laplaceProduct base σ c r x) := by
  have he (x : ℝ) (hx : 0 ≤ x) :
      (r:ℂ)^2*rightZero base σ c x*rightJost (positiveWave r hr) base σ c x =
        (r:ℂ)^2*laplaceProduct base σ c r x := by
    rw [positiveWave_jost hr base σ c hx,← laplaceSol_zero_matches base σ c hx,laplaceProduct]
    ring
  have hd (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt (mixedWronskian base σ c r hr) ((r:ℂ)^2*laplaceProduct base σ c r x) x := by
    rw [← he x hx]
    exact mixedWronskian_deriv base σ c hr x
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((laplaceProduct_integrable base σ c hr).const_mul ((r:ℂ)^2)) (mixedWronskian_top base σ c hr)
  rw [integral_const_mul,zero_sub] at hint
  linear_combination hint

end M15.Threshold
