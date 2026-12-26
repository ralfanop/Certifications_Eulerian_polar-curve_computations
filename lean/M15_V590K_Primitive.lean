import M15_V590K_HolomorphicIntegral

/-! Holomorphic primitives on convex domains by straight-line integration.
In particular, all finite iterated analytic path integrals have a
path-independent endpoint value, rather than merely a scalar zero-th term. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Filter Topology Complex MeasureTheory Metric intervalIntegral
open scoped Interval
namespace M15.HolomorphicVolterra

def seg (a z : ℂ) (t : ℝ) : ℂ := a + (t:ℂ)*(z-a)

theorem seg_mem {s : Set ℂ} (hs : Convex ℝ s) {a z : ℂ}
    (ha : a ∈ s) (hz : z ∈ s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    seg a z t ∈ s := by
  have hh := hs (x:=a) ha (y:=z) hz (show 0 ≤ 1-t by linarith [ht.2]) ht.1
      (show 1-t+t=1 by ring)
  convert hh using 1
  simp [seg,Complex.real_smul]
  ring

def primitive (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
    ∫ t in (0:ℝ)..1, (z-a)*f (seg a z t)

theorem primitive_anchor (a : ℂ) (f : ℂ → ℂ) : primitive a f a = 0 := by
  simp [primitive]

def primD (a : ℂ) (f : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
    f (seg a z t)+(z-a)*(t:ℂ)*deriv f (seg a z t)

theorem primD_hasDeriv {a z : ℂ} {t : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f (seg a z t)) :
    HasDerivAt (fun w : ℂ => (w-a)*f (seg a w t)) (primD a f z t) z := by
  have hs : HasDerivAt (fun w : ℂ => seg a w t) (t:ℂ) z := by
    unfold seg
    simpa using (((hasDerivAt_id z).sub_const a).const_mul (t:ℂ)).const_add a
  convert ((hasDerivAt_id z).sub_const a).mul (hf.hasDerivAt.comp z hs) using 1
  simp [primD]
  ring

theorem primitiveD_endpoint {s : Set ℂ} (hs : Convex ℝ s) {a z : ℂ}
    (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) :
    (∫ t in (0:ℝ)..1, primD a f z t) = f z := by
  have hc : ContinuousOn (fun t : ℝ => seg a z t) (Icc (0:ℝ) 1) := by unfold seg; fun_prop
  have hmaps : MapsTo (seg a z) (Icc (0:ℝ) 1) s := fun _ ht => seg_mem hs ha hz ht
  have hfd : ContinuousOn (deriv f) s := fun w hw => (hf w hw).deriv.continuousAt.continuousWithinAt
  have hD : ContinuousOn (primD a f z) (Icc (0:ℝ) 1) := by
    unfold primD
    exact ((hf.continuousOn).comp hc hmaps).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul (hfd.comp hc hmaps))
  have hder (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun t : ℝ => (t:ℂ)*f (seg a z t)) (primD a f z t) t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    have hseg : HasDerivAt (seg a z) (z-a) t := by
      unfold seg
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const (z-a)).const_add a
    convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul
      ((hf _ (hmaps ht')).differentiableAt.hasDerivAt.scomp t hseg) using 1
    simp [primD]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hD.intervalIntegrable_of_Icc (by norm_num))
  simpa [seg] using hh

theorem primIntegrand_continuousOn {s : Set ℂ} (hs : Convex ℝ s) {a w : ℂ}
    (ha : a ∈ s) (hw : w ∈ s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) :
    ContinuousOn (fun t : ℝ => (w-a)*f (seg a w t)) (Icc (0:ℝ) 1) := by
  have hc : Continuous (fun t : ℝ => seg a w t) := by unfold seg; fun_prop
  have hmap : MapsTo (seg a w) (Icc (0:ℝ) 1) s :=
    fun _ ht => seg_mem hs ha hw ht
  exact continuousOn_const.mul (hf.continuousOn.comp hc.continuousOn hmap)

theorem prim_continuousOn {s : Set ℂ} (hs : Convex ℝ s) {a : ℂ}
    (ha : a ∈ s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s)
    {K : Set ℂ} (hK : K ⊆ s) :
    ContinuousOn (fun p : ℂ × ℝ => (p.1-a)*f (seg a p.1 p.2)) (K ×ˢ Icc (0:ℝ) 1) := by
  have hseg : Continuous (fun p : ℂ × ℝ => seg a p.1 p.2) := by unfold seg; fun_prop
  have hmaps : MapsTo (fun p : ℂ × ℝ => seg a p.1 p.2) (K ×ˢ Icc (0:ℝ) 1) s :=
    fun p hp => seg_mem hs ha (hK hp.1) hp.2
  exact (continuous_fst.sub continuous_const).continuousOn.mul (hf.continuousOn.comp hseg.continuousOn hmaps)

theorem primitive_derivative_integrals {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) :
    HasDerivAt (fun w : ℂ => ∫ t in Ioo (0:ℝ) 1, (w-a)*f (seg a w t))
      (∫ t in Ioo (0:ℝ) 1, primD a f z t) z := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  let ε : ℝ := r/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclosed : closedBall z ε ⊆ s :=
    (closedBall_subset_ball (by dsimp [ε]; linarith)).trans hsub
  have hball : ball z ε ⊆ s := ball_subset_closedBall.trans hclosed
  have hc : IsCompact (closedBall z ε ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall z ε).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (prim_continuousOn hs ha hf hclosed)
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let F := fun w : ℂ => fun t : ℝ => (w-a)*f (seg a w t)
  have hm : ∀ w ∈ ball z ε, AEStronglyMeasurable (F w) μ := by
    intro w hw
    exact ((primIntegrand_continuousOn hs ha (hball hw) hf).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hdiff : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun w => F w t) (ball z ε) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    intro w hw
    exact (primD_hasDeriv ((hf _ (seg_mem hs ha (hball hw) (Ioo_subset_Icc_self ht))).differentiableAt)).differentiableAt.differentiableWithinAt
  have hb : ∀ᵐ t ∂μ, ∀ w ∈ ball z ε, ‖F w t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    intro w hw
    exact hM (w,t) ⟨ball_subset_closedBall hw,Ioo_subset_Icc_self ht⟩
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hh := integral_hasDeriv (μ:=μ) (F:=F) (U:=ball z ε) isOpen_ball hm hdiff
    (integrable_const M) hb (mem_ball_self hε)
  have he : (∫ t, deriv (fun w => F w t) z ∂μ) = ∫ t in Ioo (0:ℝ) 1, primD a f z t := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    exact (primD_hasDeriv ((hf _ (seg_mem hs ha hz (Ioo_subset_Icc_self ht))).differentiableAt)).deriv
  rw [he] at hh
  exact hh

theorem primitive_hasDeriv {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) : HasDerivAt (primitive a f) (f z) z := by
  have hh := primitive_derivative_integrals hs ho ha hz hf
  have he (w : ℂ) : primitive a f w = ∫ t in Ioo (0:ℝ) 1, (w-a)*f (seg a w t) := by
    unfold primitive
    rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  have hd : (∫ t in Ioo (0:ℝ) 1, primD a f z t) = f z := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)]
    exact primitiveD_endpoint hs ha hz hf
  rw [hd] at hh
  rw [show primitive a f = fun w => ∫ t in Ioo (0:ℝ) 1, (w-a)*f (seg a w t) from funext he]
  exact hh

theorem primitive_analytic {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {a : ℂ} (ha : a ∈ s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (primitive a f) s := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ho.mem_nhds hz] with w hw
  exact (primitive_hasDeriv hs ho ha hw hf).differentiableAt

end M15.HolomorphicVolterra
