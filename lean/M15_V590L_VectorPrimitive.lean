import M15_V590L_GlobalJacobian
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Pair-valued holomorphic primitives and differentiation under an
integrable majorant. The maximum norm on the two Cauchy data is used. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory Metric intervalIntegral
open scoped Interval
namespace M15.CentralODE
open M15.HolomorphicVolterra

abbrev State := ℂ × ℂ

def fstL : State →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
def sndL : State →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

theorem analytic_fst {f : ℂ → State} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => (f w).1) z :=
  (fstL.analyticAt (f z)).comp hf

theorem analytic_snd {f : ℂ → State} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => (f w).2) z :=
  (sndL.analyticAt (f z)).comp hf

theorem deriv_fst {f : ℂ → State} {z : ℂ} {v : State} (hf : HasDerivAt f v z) :
    HasDerivAt (fun w => (f w).1) v.1 z := by
  exact fstL.hasFDerivAt.comp_hasDerivAt z hf

theorem deriv_snd {f : ℂ → State} {z : ℂ} {v : State} (hf : HasDerivAt f v z) :
    HasDerivAt (fun w => (f w).2) v.2 z := by
  exact sndL.hasFDerivAt.comp_hasDerivAt z hf

def vectorPrimitive (a : ℂ) (f : ℂ → State) (z : ℂ) : State :=
    (primitive a (fun w => (f w).1) z, primitive a (fun w => (f w).2) z)

theorem vectorPrimitive_anchor (a : ℂ) (f : ℂ → State) : vectorPrimitive a f a = 0 := by
  simp [vectorPrimitive,primitive_anchor]

theorem vectorPrimitive_deriv {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → State} (hf : AnalyticOnNhd ℂ f s) :
    HasDerivAt (vectorPrimitive a f) (f z) z := by
  have h1 := primitive_hasDeriv hs ho ha hz (fun w hw => analytic_fst (hf w hw))
  have h2 := primitive_hasDeriv hs ho ha hz (fun w hw => analytic_snd (hf w hw))
  exact h1.prodMk h2

theorem vectorPrimitive_analytic {s : Set ℂ} (hs : Convex ℝ s) (ho : IsOpen s)
    {a : ℂ} (ha : a ∈ s) {f : ℂ → State} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (vectorPrimitive a f) s :=
  (primitive_analytic hs ho ha (fun w hw => analytic_fst (hf w hw))).prod
    (primitive_analytic hs ho ha (fun w hw => analytic_snd (hf w hw)))

theorem vectorIntegrand_cont {s : Set ℂ} (hs : Convex ℝ s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → State} (hf : ContinuousOn f s) :
    ContinuousOn (fun t : ℝ => (z-a) • f (seg a z t)) (Icc (0:ℝ) 1) := by
  have hc : Continuous (seg a z) := by unfold seg; fun_prop
  exact continuousOn_const.smul (hf.comp hc.continuousOn (fun _ ht => seg_mem hs ha hz ht))

theorem vectorPrimitive_eq_integral {s : Set ℂ} (hs : Convex ℝ s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → State} (hf : ContinuousOn f s) :
    vectorPrimitive a f z = ∫ t in (0:ℝ)..1, (z-a) • f (seg a z t) := by
  have hi := (vectorIntegrand_cont hs ha hz hf).intervalIntegrable_of_Icc (μ:=volume) (by norm_num)
  apply Prod.ext
  · change (∫ t in (0:ℝ)..1, fstL ((z-a) • f (seg a z t))) =
      fstL (∫ t in (0:ℝ)..1, (z-a) • f (seg a z t))
    exact fstL.intervalIntegral_comp_comm hi
  · change (∫ t in (0:ℝ)..1, sndL ((z-a) • f (seg a z t))) =
      sndL (∫ t in (0:ℝ)..1, (z-a) • f (seg a z t))
    exact sndL.intervalIntegral_comp_comm hi

theorem seg_dist (a z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖seg a z t-a‖ = t*‖z-a‖ := by
  rw [show seg a z t-a = (t:ℂ)*(z-a) by unfold seg; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

def unitMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance

theorem vectorPrimitive_eq_unit {s : Set ℂ} (hs : Convex ℝ s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) {f : ℂ → State} (hf : ContinuousOn f s) :
    vectorPrimitive a f z = ∫ t, (z-a) • f (seg a z t) ∂unitMeasure := by
  rw [vectorPrimitive_eq_integral hs ha hz hf,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  rfl

theorem integralPair_analytic {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ → State}
    {b : ℝ → ℝ}
    (hm : ∀ w ∈ U, AEStronglyMeasurable (F w) unitMeasure)
    (ha : ∀ᵐ t ∂unitMeasure, AnalyticOnNhd ℂ (fun w => F w t) U)
    (hb : Integrable b unitMeasure)
    (hbound : ∀ᵐ t ∂unitMeasure, ∀ w ∈ U, ‖F w t‖ ≤ b t) :
    AnalyticOnNhd ℂ (fun w => ∫ t, F w t ∂unitMeasure) U := by
  have h1 : AnalyticOnNhd ℂ (fun w => ∫ t, (F w t).1 ∂unitMeasure) U := by
    apply integral_holomorphic hU (b:=b)
    · exact fun w hw => fstL.continuous.comp_aestronglyMeasurable (hm w hw)
    · filter_upwards [ha] with t ht
      exact fun w hw => (analytic_fst (ht w hw)).differentiableAt.differentiableWithinAt
    · exact hb
    · filter_upwards [hbound] with t ht
      exact fun w hw => (norm_prod_le_iff.mp (ht w hw)).1
  have h2 : AnalyticOnNhd ℂ (fun w => ∫ t, (F w t).2 ∂unitMeasure) U := by
    apply integral_holomorphic hU (b:=b)
    · exact fun w hw => sndL.continuous.comp_aestronglyMeasurable (hm w hw)
    · filter_upwards [ha] with t ht
      exact fun w hw => (analytic_snd (ht w hw)).differentiableAt.differentiableWithinAt
    · exact hb
    · filter_upwards [hbound] with t ht
      exact fun w hw => (norm_prod_le_iff.mp (ht w hw)).2
  intro w hw
  apply ((h1 w hw).prod (h2 w hw)).congr
  filter_upwards [hU.mem_nhds hw] with v hv
  have hi := hb.mono' (hm v hv) (by filter_upwards [hbound] with t ht; exact ht v hv)
  apply Prod.ext
  · exact fstL.integral_comp_comm hi
  · exact sndL.integral_comp_comm hi

end M15.CentralODE
