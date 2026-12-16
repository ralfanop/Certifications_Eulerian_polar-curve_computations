import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set MeasureTheory Filter Metric
open scoped Topology Interval
namespace M12Transfer
set_option maxHeartbeats 900000
theorem extract (q : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (F : ℕ → ℝ → ℝ → ℂ) (G : ℂ → ℂ)
    (hc : ∀ n ≤ q, ContinuousOn (fun p : ℝ × ℝ => F n p.1 p.2)
      (closedBall 0 ρ ×ˢ Icc 0 1))
    (hd : ∀ n < q, ∀ x ∈ ball (0:ℝ) ρ, ∀ v ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F n y v) (F (n+1) x v) x)
    (hg : ∀ n < q, ∀ x ∈ ball (0:ℝ) ρ, DifferentiableAt ℂ (iteratedDeriv n G) (x:ℂ))
    (he : ∀ᶠ x : ℝ in 𝓝 0, (∫ v in (0:ℝ)..1, F 0 x v) = G (x:ℂ)) :
    (∫ v in (0:ℝ)..1, F q 0 v) = iteratedDeriv q G 0 := by
  have hi (n : ℕ) (hn : n ≤ q) (x : ℝ) (hx : x ∈ ball (0:ℝ) ρ) :
      IntervalIntegrable (F n x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hc n hn).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨ball_subset_closedBall hx,hv⟩)
  have step (n : ℕ) (hn : n < q) (x : ℝ) (hx : x ∈ ball (0:ℝ) ρ) :
      HasDerivAt (fun y => ∫ v in (0:ℝ)..1, F n y v)
        (∫ v in (0:ℝ)..1, F (n+1) x v) x := by
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℝ) ρ).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn (hc (n+1) hn)
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F n) (F' := F (n+1)) (bound := fun _ => B) hδ ?_ (hi n hn.le x hx)
      ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [uIoc_of_le zero_le_one]
      exact (hi n hn.le y hy).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one]
      exact (hi (n+1) hn x hx).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one]
      exact Eventually.of_forall fun v hv y hy =>
        hB (y,v) ⟨ball_subset_closedBall (hsub hy),Ioc_subset_Icc_self hv⟩
    · rw [uIoc_of_le zero_le_one]
      exact Eventually.of_forall fun v hv y hy => hd n hn y (hsub hy) v (Ioc_subset_Icc_self hv)
  have H (n : ℕ) (hn : n ≤ q) : (fun x : ℝ => ∫ v in (0:ℝ)..1, F n x v)
      =ᶠ[𝓝 0] (fun x : ℝ => iteratedDeriv n G (x:ℂ)) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using he
    | succ n ih =>
      filter_upwards [(ih (Nat.le_of_succ_le hn)).eventuallyEq_nhds, ball_mem_nhds (0:ℝ) hρ] with x h hx
      have h1 := (step n hn x hx).congr_of_eventuallyEq h.symm
      have h2 := (hg n hn x hx).hasDerivAt.comp_ofReal
      rw [iteratedDeriv_succ]
      exact h1.unique h2
  simpa using (H q le_rfl).eq_of_nhds
#print axioms extract
end M12Transfer

namespace M12Transfer
theorem normalized_transfer (q : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (F : ℕ → ℝ → ℝ → ℂ) (G : ℂ → ℂ)
    (hc : ∀ n ≤ q, ContinuousOn (fun p : ℝ × ℝ => F n p.1 p.2)
      (closedBall 0 ρ ×ˢ Icc 0 1))
    (hd : ∀ n < q, ∀ x ∈ ball (0:ℝ) ρ, ∀ v ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F n y v) (F (n+1) x v) x)
    (hg : ∀ n < q, ∀ x ∈ ball (0:ℝ) ρ, DifferentiableAt ℂ (iteratedDeriv n G) (x:ℂ))
    (he : ∀ᶠ x : ℝ in 𝓝 0, (∫ v in (0:ℝ)..1, F 0 x v) = G (x:ℂ))
    (C : ℂ) (K : ℝ → ℂ) (W : ℂ)
    (hk : ∀ v ∈ Icc (0:ℝ) 1, C * K v = (q.factorial:ℂ)⁻¹ * F q 0 v)
    (hw : (q.factorial:ℂ)⁻¹ * iteratedDeriv q G 0 = W) :
    C * (∫ v in (0:ℝ)..1, K v) = W := by
  rw [← hw, ← extract q ρ hρ F G hc hd hg he,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun v hv => hk v hv
#print axioms normalized_transfer
end M12Transfer
