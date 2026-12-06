import UniformLanczos.Theorem515CommonHolomorphic20261206
import UniformLanczos.Theorem516AnalyticProfiles20261205
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem515CommonHolomorphic20261206
open UniformLanczos.Theorem516AnalyticProfiles20261205
namespace UniformLanczos.Theorem516MRSAnalytic20261206

/-- The actual MRS integral is locally holomorphic. Compactness of
the sine image supplies the common complex neighborhood and the
integrable derivative majorant; the differentiation theorem and
complex differentiability-to-analyticity theorem are imported. -/
theorem mrs_holomorphic_germ (a : ℝ) (ha : a ∈ Set.Ioo 0 (1/2:ℝ)) :
    ∃ Hc : ℂ → ℂ, AnalyticAt ℂ Hc (a:ℂ) ∧
      (∀ᶠ x : ℝ in 𝓝 a, Hc (x:ℂ)=(UniformLanczos.Profile.H x:ℂ)) := by
  obtain ⟨U,S,hU,hS,hreal⟩ := canonical_common_extension 0
  let g : ℂ → ℂ := fun z => z*S z
  have hg : AnalyticOnNhd ℂ g U := analyticOnNhd_id.mul hS
  let T := Set.Icc (0:ℝ) (Real.pi/2)
  let K := (fun x : ℝ => (x:ℂ)) '' Set.Icc 0 a
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K⊆U := by
    rintro z ⟨x,hx,rfl⟩
    exact (hreal x (UniformLanczos.Ip_mem hx.1 (hx.2.trans_lt ha.2))).1
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  let V := Metric.ball (a:ℂ) δ
  let J := (fun p : ℂ × ℝ => p.1*(Real.sin p.2:ℂ)) ''
    (Metric.closedBall (a:ℂ) δ ×ˢ T)
  have hJ : IsCompact J := (isCompact_closedBall _ _).prod isCompact_Icc |>.image (by fun_prop)
  have hJsub : J⊆U := by
    rintro z ⟨⟨v,t⟩,ht,rfl⟩
    have hsin := UniformLanczos.sin_mem_Icc ht.2
    have hk : ((a*Real.sin t:ℝ):ℂ) ∈ K :=
      ⟨a*Real.sin t,UniformLanczos.mul_sin_mem ⟨ha.1.le,le_rfl⟩ ht.2,rfl⟩
    have hmem : v*(Real.sin t:ℂ) ∈ Metric.closedBall ((a*Real.sin t:ℝ):ℂ) δ := by
      rw [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_mul,← sub_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hsin.1]
      calc
        _ ≤ ‖v-(a:ℂ)‖*1 := mul_le_mul_of_nonneg_left hsin.2 (norm_nonneg _)
        _ ≤ δ := by simpa only [mul_one,← dist_eq_norm] using ht.1
    exact hthick (Metric.closedBall_subset_cthickening hk δ hmem)
  have hp (v : ℂ) (hv : v ∈ V) (t : ℝ) (ht : t∈T) :
      v*(Real.sin t:ℂ) ∈ J :=
    ⟨(v,t),⟨Metric.ball_subset_closedBall hv,ht⟩,rfl⟩
  have hd : ContinuousOn (deriv g) J := hg.deriv.continuousOn.mono hJsub
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn hd
  let μ := volume.restrict (Set.Ioc (0:ℝ) (Real.pi/2))
  let F : ℂ → ℝ → ℂ := fun v t => g (v*(Real.sin t:ℂ))
  let D : ℂ → ℝ → ℂ := fun v t => deriv g (v*(Real.sin t:ℂ))*(Real.sin t:ℂ)
  have hπ : (0:ℝ)≤Real.pi/2 := by positivity
  have hFi (v : ℂ) (hv : v∈V) : Integrable (F v) μ := by
    have hcon : ContinuousOn (F v) T :=
      hg.continuousOn.comp (by fun_prop) (fun t ht => hJsub (hp v hv t ht))
    exact (hcon.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDi (v : ℂ) (hv : v∈V) : Integrable (D v) μ := by
    have hcon : ContinuousOn (D v) T :=
      (hg.deriv.continuousOn.comp (by fun_prop) (fun t ht => hJsub (hp v hv t ht))).mul
        (by fun_prop)
    exact (hcon.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmem : ∀ᵐ t ∂μ,t∈Set.Ioc (0:ℝ) (Real.pi/2) := ae_restrict_mem measurableSet_Ioc
  have hhol : DifferentiableOn ℂ (fun v => ∫ t,F v t ∂μ) V := by
    intro v hv
    let ε := δ-dist v (a:ℂ)
    have hε : 0<ε := sub_pos.mpr hv
    have hball : Metric.ball v ε⊆V := by
      intro w hw
      change dist w v<ε at hw
      change dist w (a:ℂ)<δ
      exact (dist_triangle w v (a:ℂ)).trans_lt (by dsimp [ε] at hw; linarith)
    have hmeas : ∀ᶠ w in 𝓝 v,AEStronglyMeasurable (F w) μ := by
      filter_upwards [Metric.ball_mem_nhds v hε] with w hw
      exact (hFi w (hball hw)).aestronglyMeasurable
    have hbound : ∀ᵐ t ∂μ,∀ w∈Metric.ball v ε,‖D w t‖≤|C| := by
      filter_upwards [hmem] with t ht
      intro w hw
      have ht' : t∈T := ⟨ht.1.le,ht.2⟩
      have hs := UniformLanczos.sin_mem_Icc ht'
      dsimp [D]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      calc
        _ ≤ ‖deriv g (w*(Real.sin t:ℂ))‖*1 :=
          mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact (hC _ (hp w (hball hw) t ht')).trans (le_abs_self _)
    have hdiff : ∀ᵐ t ∂μ,∀ w∈Metric.ball v ε,
        HasDerivAt (fun u => F u t) (D w t) w := by
      filter_upwards [hmem] with t ht
      intro w hw
      have ht' : t∈T := ⟨ht.1.le,ht.2⟩
      have hlin : HasDerivAt (fun u : ℂ => u*(Real.sin t:ℂ)) (Real.sin t:ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (Real.sin t:ℂ)
      exact ((hg _ (hJsub (hp w (hball hw) t ht'))).differentiableAt.hasDerivAt).comp w hlin
    have hCi : Integrable (fun _ : ℝ => |C|) μ :=
      (continuous_const.intervalIntegrable 0 (Real.pi/2)).1
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε hmeas (hFi v hv)
      (hDi v hv).aestronglyMeasurable hbound hCi hdiff).2.differentiableAt.differentiableWithinAt
  let Hc : ℂ → ℂ := fun z => (1/(Real.pi:ℂ))*∫ t,F z t ∂μ
  have hHa : AnalyticAt ℂ Hc (a:ℂ) :=
    analyticAt_const.mul (hhol.analyticAt (Metric.ball_mem_nhds _ hδ))
  refine ⟨Hc,hHa,?_⟩
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
  have he : (∫ t,F (x:ℂ) t ∂μ) =
      ∫ t, ((x*Real.sin t*UniformLanczos.Ip (x*Real.sin t):ℝ):ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with t ht
    have ht' : t∈T := ⟨ht.1.le,ht.2⟩
    have hx' := UniformLanczos.mul_sin_mem ⟨hx.1.le,le_rfl⟩ ht'
    have h := (hreal _ (UniformLanczos.Ip_mem hx'.1 (hx'.2.trans_lt hx.2))).2
    rw [canonical_f_zero] at h
    dsimp [F,g]
    rw [← Complex.ofReal_mul,h,← Complex.ofReal_mul] <;> rfl
  unfold Hc UniformLanczos.Profile.H UniformLanczos.Hint
  rw [intervalIntegral.integral_of_le hπ,he,integral_complex_ofReal]
  push_cast <;> ring

theorem mrs_analytic :
    AnalyticOnNhd ℝ UniformLanczos.Profile.H (Set.Ioo 0 (1/2:ℝ)) := by
  intro a ha
  obtain ⟨Hc,hHc,hreal⟩ := mrs_holomorphic_germ a ha
  have hc : ContDiffAt ℂ ω Hc (a:ℂ) := hHc.contDiffAt
  apply hc.real_of_complex.analyticAt.congr
  filter_upwards [hreal] with x hx
  rw [hx,Complex.ofReal_re]

theorem actual_mrs_profiles :
    AnalyticOnNhd ℝ UniformLanczos.ActualRecursiveProfile20261204.leading (Set.Ioi 0) ∧
    AnalyticOnNhd ℝ (fun a => 2*deriv UniformLanczos.Profile.H
      (2*UniformLanczos.ActualRecursiveProfile20261204.leading a)) (Set.Ioi 0) :=
  mrs_leading_and_denominator mrs_analytic

end UniformLanczos.Theorem516MRSAnalytic20261206
#print axioms UniformLanczos.Theorem516MRSAnalytic20261206.mrs_holomorphic_germ
#print axioms UniformLanczos.Theorem516MRSAnalytic20261206.mrs_analytic
#print axioms UniformLanczos.Theorem516MRSAnalytic20261206.actual_mrs_profiles
