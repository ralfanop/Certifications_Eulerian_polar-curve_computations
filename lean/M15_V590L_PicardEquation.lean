import M15_V590L_Picard

/-! The full Picard sum, its derivative, and its holomorphic dependence
on the spectral parameter. No truncation of the series is used. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Complex MeasureTheory Metric intervalIntegral
open scoped Interval
namespace M15.CentralODE
open M15.HolomorphicVolterra
namespace System
variable (d : System)

theorem compact_iter_bounds {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hcv : Convex ℝ K) (ha : d.anchor ∈ K)
    (hKs : K ⊆ d.spatial) (hLs : L ⊆ d.spectral) :
    ∃ M V T : ℝ, 0 ≤ M ∧ 0 ≤ V ∧ 0 ≤ T ∧
      (∀ q ∈ L, ∀ z ∈ K, ‖d.A q z‖ ≤ M) ∧
      ∀ m : ℕ, ∀ q ∈ L, ∀ z ∈ K, ‖d.iter q m z‖ ≤ V*T^m/(m.factorial:ℝ) := by
  obtain ⟨M,hM,hMb⟩ := d.uniform_bound hK hL hKs hLs
  obtain ⟨V,hV,hVb⟩ := d.uniform_initial hL hLs
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const).continuousOn : ContinuousOn (fun z : ℂ => z-d.anchor) K)
  refine ⟨M,V,M*max B 0,hM,hV,mul_nonneg hM (le_max_right _ _),hMb,?_⟩
  intro m q hq z hz
  apply (d.iter_bound (hLs hq) hcv ha hKs hM hV (hVb q hq) (hMb q hq) m z hz).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((hB z hz).trans (le_max_left _ _)) hM) _) hV

theorem spectral_local_bounds {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    ∃ r > 0, ball q r ⊆ d.spectral ∧ ∃ K : Set ℂ, Convex ℝ K ∧
      d.anchor ∈ K ∧ z ∈ K ∧ K ⊆ d.spatial ∧
      ∃ M V T : ℝ, 0 ≤ M ∧ 0 ≤ V ∧ 0 ≤ T ∧
        (∀ p ∈ ball q r, ∀ w ∈ K, ‖d.A p w‖ ≤ M) ∧
        ∀ m : ℕ, ∀ p ∈ ball q r, ∀ w ∈ K, ‖d.iter p m w‖ ≤ V*T^m/(m.factorial:ℝ) := by
  obtain ⟨K,hK,hcv,ha,hKs,s,hs,hball⟩ := compact_convex_near d.spatial_open d.spatial_convex d.anchor_mem hz
  have hzK := hball (mem_ball_self hs)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp d.spectral_open q hq
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : closedBall q r ⊆ d.spectral :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub
  obtain ⟨M,V,T,hM,hV,hT,hMb,hb⟩ := d.compact_iter_bounds hK (isCompact_closedBall q r) hcv ha hKs hL
  exact ⟨r,hr,ball_subset_closedBall.trans hL,K,hcv,ha,hzK,hKs,M,V,T,hM,hV,hT,
    fun p hp => hMb p (ball_subset_closedBall hp),fun m p hp => hb m p (ball_subset_closedBall hp)⟩

theorem iter_spectral_analytic (m : ℕ) :
    ∀ z ∈ d.spatial, AnalyticOnNhd ℂ (fun q => d.iter q m z) d.spectral := by
  induction m with
  | zero => exact fun _ _ => d.initial_analytic
  | succ m ih =>
    intro z hz q hq
    obtain ⟨r,hr,hsub,K,hcv,ha,hzK,hKs,M,V,T,hM,hV,hT,hMb,hb⟩ := d.spectral_local_bounds hq hz
    let F := fun p : ℂ => fun t : ℝ => (z-d.anchor) •
      d.A p (seg d.anchor z t) (d.iter p m (seg d.anchor z t))
    have hcont (p : ℂ) (hp : p ∈ ball q r) : ContinuousOn (F p) (Icc (0:ℝ) 1) :=
      vectorIntegrand_cont d.spatial_convex d.anchor_mem hz
        (d.spatial_apply p (hsub hp) _ (d.iter_spatial_analytic (hsub hp) m)).continuousOn
    have H : AnalyticOnNhd ℂ (fun p => ∫ t, F p t ∂unitMeasure) (ball q r) := by
      apply integralPair_analytic isOpen_ball
        (b:=fun _ => ‖z-d.anchor‖*(M*(V*T^m/(m.factorial:ℝ))))
      · intro p hp
        exact ((hcont p hp).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
        have hzt := hKs (seg_mem hcv ha hzK (Ioo_subset_Icc_self ht))
        exact fun p hp => (d.spectral_apply _ hzt _ (ih _ hzt) p (hsub hp)).const_smul
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
        intro p hp
        have hzt := seg_mem hcv ha hzK (Ioo_subset_Icc_self ht)
        dsimp [F]; rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hMb p hp _ hzt) (hb m p hp _ hzt) (norm_nonneg _) hM)) (norm_nonneg _)
    apply (H q (mem_ball_self hr)).congr
    filter_upwards [ball_mem_nhds q hr] with p hp
    rw [iter,vectorPrimitive_eq_unit d.spatial_convex d.anchor_mem hz
      (d.spatial_apply p (hsub hp) _ (d.iter_spatial_analytic (hsub hp) m)).continuousOn]

theorem solution_spectral_analytic {z : ℂ} (hz : z ∈ d.spatial) :
    AnalyticOnNhd ℂ (fun q => d.solution q z) d.spectral := by
  intro q hq
  obtain ⟨r,hr,hsub,K,hcv,ha,hzK,hKs,M,V,T,hM,hV,hT,hMb,hb⟩ := d.spectral_local_bounds hq hz
  have hs : Summable (fun m : ℕ => V*T^m/(m.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial T).mul_left V
  have H := Complex.differentiableOn_tsum_of_summable_norm hs
    (fun m => (d.iter_spectral_analytic m z hz).differentiableOn.mono hsub) isOpen_ball
    (fun m p hp => hb m p hp z hzK)
  exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr H q (mem_ball_self hr)

theorem solution_anchor {q : ℂ} (hq : q ∈ d.spectral) : d.solution q d.anchor = d.initial q := by
  unfold solution
  rw [(d.solution_summable hq d.anchor_mem).of_norm.tsum_eq_zero_add]
  simp [iter,vectorPrimitive_anchor]

theorem solution_integral {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    vectorPrimitive d.anchor (fun w => d.A q w (d.solution q w)) z =
      ∑' m : ℕ, d.iter q (m+1) z := by
  obtain ⟨K,hK,hcv,ha,hKs,r,hr,hball⟩ := compact_convex_near d.spatial_open d.spatial_convex d.anchor_mem hz
  have hzK := hball (mem_ball_self hr)
  obtain ⟨M,V,T,hM,hV,hT,hMb,hb⟩ := d.compact_iter_bounds hK (isCompact_singleton (x:=q)) hcv ha hKs (singleton_subset_iff.mpr hq)
  let F := fun m : ℕ => fun t : ℝ => (z-d.anchor) •
    d.A q (seg d.anchor z t) (d.iter q m (seg d.anchor z t))
  let C := fun m : ℕ => ‖z-d.anchor‖*(M*(V*T^m/(m.factorial:ℝ)))
  have hs : Summable C := by
    unfold C
    simpa only [mul_div_assoc] using (((Real.summable_pow_div_factorial T).mul_left V).mul_left M).mul_left ‖z-d.anchor‖
  have hcont (m : ℕ) : ContinuousOn (F m) (Icc (0:ℝ) 1) :=
    vectorIntegrand_cont d.spatial_convex d.anchor_mem hz
      (d.spatial_apply q hq _ (d.iter_spatial_analytic hq m)).continuousOn
  have hbound (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ‖F m t‖ ≤ C m := by
    have hzt := seg_mem hcv ha hzK (Ioo_subset_Icc_self ht)
    dsimp [F]; rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hMb q (mem_singleton q) _ hzt) (hb m q (mem_singleton q) _ hzt)
        (norm_nonneg _) hM)) (norm_nonneg _)
  have hi (m : ℕ) : Integrable (F m) unitMeasure := by
    apply (integrable_const (C m)).mono' ((hcont m).mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    exact hbound m t ht
  have hsum : Summable (fun m => ∫ t, ‖F m t‖ ∂unitMeasure) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (hs.mul_left (unitMeasure.real univ))
    intro m
    calc
      _ ≤ ∫ _t : ℝ, C m ∂unitMeasure := by
        apply integral_mono_ae (hi m).norm (integrable_const _)
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
        exact hbound m t ht
      _ = _ := by rw [MeasureTheory.integral_const,smul_eq_mul]
  have hterm (m : ℕ) : d.iter q (m+1) z = ∫ t, F m t ∂unitMeasure :=
    vectorPrimitive_eq_unit d.spatial_convex d.anchor_mem hz (d.spatial_apply q hq _ (d.iter_spatial_analytic hq m)).continuousOn
  rw [vectorPrimitive_eq_unit d.spatial_convex d.anchor_mem hz
    (d.spatial_apply q hq _ (d.solution_spatial_analytic hq)).continuousOn]
  simp only [hterm]
  rw [integral_tsum_of_summable_integral_norm hi hsum]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
  have hzt := seg_mem d.spatial_convex d.anchor_mem hz (Ioo_subset_Icc_self ht)
  let A := (z-d.anchor) • d.A q (seg d.anchor z t)
  have hA : A (d.solution q (seg d.anchor z t)) = ∑' m, A (d.iter q m (seg d.anchor z t)) :=
    A.map_tsum (d.solution_summable hq hzt).of_norm
  exact hA

theorem solution_equation {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    d.solution q z = d.initial q + vectorPrimitive d.anchor (fun w => d.A q w (d.solution q w)) z := by
  rw [d.solution_integral hq hz]
  exact (d.solution_summable hq hz).of_norm.tsum_eq_zero_add

theorem solution_deriv {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    HasDerivAt (d.solution q) (d.A q z (d.solution q z)) z := by
  have h := (vectorPrimitive_deriv d.spatial_convex d.spatial_open d.anchor_mem hz
    (d.spatial_apply q hq _ (d.solution_spatial_analytic hq))).const_add (d.initial q)
  apply h.congr_of_eventuallyEq
  filter_upwards [d.spatial_open.mem_nhds hz] with w hw
  exact d.solution_equation hq hw

end System
end M15.CentralODE
