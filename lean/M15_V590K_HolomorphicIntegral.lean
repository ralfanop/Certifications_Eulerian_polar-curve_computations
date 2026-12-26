import M15_V590J_RayJostAudit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Holomorphic dominated integration with a summable scalar majorant.
Cauchy's derivative estimate supplies the derivative domination; no
unproved differentiability-under-the-integral premise is needed. -/
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology MeasureTheory Metric Complex
namespace M15.HolomorphicVolterra

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem derivative_measurable {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ}
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (ha : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun z => F z t) U) {z : ℂ} (hz : z ∈ U) :
    AEStronglyMeasurable (fun t => deriv (fun w => F w t) z) μ := by
  classical
  let g := fun w : ℂ => fun t : α => if w ∈ U then (w-z)⁻¹ * (F w t-F z t) else 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f:=g)
  · intro w
    by_cases hw : w ∈ U
    · simpa only [g,if_pos hw] using ((hm w hw).sub (hm z hz)).const_mul ((w-z)⁻¹)
    · simpa only [g,if_neg hw] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α => (0:ℂ)) μ)
  · filter_upwards [ha] with t ht
    have hh := hasDerivAt_iff_tendsto_slope.mp ((ht.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    apply hh.congr'
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw
    simp [g,hw,slope_def_field,div_eq_mul_inv,mul_comm]

theorem derivative_cauchy_bound {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : ℂ} {r A : ℝ} (hr : 0 < r) (hsub : closedBall z r ⊆ U)
    (hb : ∀ w ∈ U, ‖f w‖ ≤ A) :
    ‖deriv f z‖ ≤ A/r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · exact (hf.mono (by rw [closure_ball z hr.ne']; exact hsub)).diffContOnCl
  · exact fun w hw => hb w (hsub (sphere_subset_closedBall hw))

theorem integral_hasDeriv {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ}
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (ha : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun z => F z t) U)
    {b : α → ℝ} (hi : Integrable b μ)
    (hb : ∀ᵐ t ∂μ, ∀ z ∈ U, ‖F z t‖ ≤ b t)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t, F w t ∂μ) (∫ t, deriv (fun w => F w t) z ∂μ) z := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU z hz
  let δ := r/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hlocal : ∀ w ∈ ball z δ, closedBall w δ ⊆ U := by
    intro w hw v hv
    apply hsub
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    have h := dist_triangle v w z
    dsimp [δ] at hv hw
    linarith
  have hzU : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    by filter_upwards [hU.mem_nhds hz] with w hw; exact hm w hw
  have hzi : Integrable (F z) μ :=
    hi.mono' (hm z hz) (hb.mono fun t ht => ht z hz)
  have hdm := derivative_measurable hU hm ha hz
  have hbd : ∀ᵐ t ∂μ, ∀ w ∈ ball z δ, ‖deriv (fun v => F v t) w‖ ≤ b t/δ := by
    filter_upwards [ha,hb] with t ht ht'
    intro w hw
    exact derivative_cauchy_bound ht hd (hlocal w hw) ht'
  have hdiff : ∀ᵐ t ∂μ, ∀ w ∈ ball z δ,
      HasDerivAt (fun v => F v t) (deriv (fun v => F v t) w) w := by
    filter_upwards [ha] with t ht
    intro w hw
    exact (ht.differentiableAt (hU.mem_nhds ((hlocal w hw) (mem_closedBall_self hd.le)))).hasDerivAt
  have hbi : Integrable (fun t => b t/δ) μ := hi.div_const δ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F)
    (F':=fun w t => deriv (fun v => F v t) w) hd hzU hzi hdm hbd hbi hdiff).2

theorem integral_holomorphic {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ}
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (ha : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun z => F z t) U)
    {b : α → ℝ} (hi : Integrable b μ)
    (hb : ∀ᵐ t ∂μ, ∀ z ∈ U, ‖F z t‖ ≤ b t) :
    AnalyticOnNhd ℂ (fun w => ∫ t, F w t ∂μ) U := by
  rw [Complex.analyticOnNhd_iff_differentiableOn hU]
  exact fun z hz => (integral_hasDeriv hU hm ha hi hb hz).differentiableAt.differentiableWithinAt

end M15.HolomorphicVolterra
