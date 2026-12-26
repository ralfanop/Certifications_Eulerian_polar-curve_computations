import M15_V590L_CompactAnalytic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Pointwise Cauchy integration in the Banach space of bounded continuous functions
 on a possibly noncompact coordinate space. -/
noncomputable section
set_option maxHeartbeats 300000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.CentralODE
open M15.HolomorphicVolterra

theorem boundedMap_continuous {K : Type*} [TopologicalSpace K]
    {F : ℂ → (BoundedContinuousFunction K ℂ)} {q : ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (ha : ∀ x : K, AnalyticOnNhd ℂ (fun z => F z x) (ball q (3*r)))
    (hb : ∀ z ∈ ball q (3*r), ∀ x : K, ‖F z x‖ ≤ A) :
    ContinuousOn F (closedBall q r) := by
  have hsub : closedBall q r ⊆ ball q (3*r) := closedBall_subset_ball (by linarith)
  have hlocal (z : ℂ) (hz : z ∈ closedBall q r) : closedBall z r ⊆ ball q (3*r) := by
    intro w hw
    rw [mem_closedBall] at hz hw
    apply mem_ball.mpr
    linarith [dist_triangle w z q]
  have hder (x : K) (z : ℂ) (hz : z ∈ closedBall q r) :
      ‖deriv (fun w => F w x) z‖ ≤ A/r :=
    derivative_cauchy_bound (ha x).differentiableOn hr (hlocal z hz) (fun w hw => hb w hw x)
  have hLip (z w : ℂ) (hz : z ∈ closedBall q r) (hw : w ∈ closedBall q r) :
      ‖F w-F z‖ ≤ (A/r)*‖w-z‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    exact (convex_closedBall q r).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (ha x p (hsub hp)).differentiableAt) (hder x) hz hw
  apply Metric.continuousOn_iff.mpr
  intro z hz ε hε
  let δ := ε/(A/r+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,fun w hw hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  apply (hLip z w hz hw).trans_lt
  have h' : ‖w-z‖*(A/r+1) < ε := (lt_div_iff₀ (by positivity)).mp hdist
  nlinarith [norm_nonneg (w-z),div_nonneg hA hr.le]

theorem boundedMap_analytic {K : Type*} [TopologicalSpace K]
    {F : ℂ → (BoundedContinuousFunction K ℂ)} {q : ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (ha : ∀ x : K, AnalyticOnNhd ℂ (fun z => F z x) (ball q (3*r)))
    (hb : ∀ z ∈ ball q (3*r), ∀ x : K, ‖F z x‖ ≤ A) :
    AnalyticAt ℂ F q := by
  have hc := boundedMap_continuous hr hA ha hb
  have hsub : closedBall q r ⊆ ball q (3*r) := closedBall_subset_ball (by linarith)
  let R : NNReal := ⟨r,hr.le⟩
  have hci : CircleIntegrable F q R := (hc.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hcau : AnalyticAt ℂ (fun w => (2 * (Real.pi:ℂ) * I)⁻¹ • circleIntegral (fun u => (u-w)⁻¹ • F u) q r) q :=  (hasFPowerSeriesOn_cauchy_integral hci (show 0 < R from hr)).analyticAt
  apply hcau.congr
  filter_upwards [ball_mem_nhds q hr] with z hz
  have hsphere : ∀ u ∈ sphere q r, u-z ≠ 0 := by
    intro u hu he
    have he' := sub_eq_zero.mp he
    rw [he'] at hu
    exact (ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp hu)
  have hi : CircleIntegrable (fun u => (u-z)⁻¹ • F u) q r :=
    ((continuous_id.sub continuous_const).continuousOn.inv₀ hsphere |>.smul
      (hc.mono sphere_subset_closedBall)).circleIntegrable hr.le
  apply BoundedContinuousFunction.ext
  intro x
  let L : (BoundedContinuousFunction K ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ x
  have hE : L (circleIntegral (fun u => (u-z)⁻¹ • F u) q r) =
      circleIntegral (fun u => (u-z)⁻¹ • F u x) q r := by
    rw [circleIntegral,circleIntegral,← L.intervalIntegral_comp_comm ((circleIntegrable_iff r).mp hi)]
    congr 1
  change ((2 * (Real.pi:ℂ) * I)⁻¹ • L (circleIntegral (fun u => (u-z)⁻¹ • F u) q r)) = F z x
  rw [hE]
  exact two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hz (fun p hp => (ha x p (hsub hp)).continuousAt.continuousWithinAt)
    (fun p hp => (ha x p (ball_subset_closedBall.trans hsub hp.1)).differentiableAt)

end M15.CentralODE
