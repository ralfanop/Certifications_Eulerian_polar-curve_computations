import SpecialImaginaryPoint.EulerianQuaternionBetaIdentification
import SpecialImaginaryPoint.EulerianHaagerupCoefficients

/-! Actual Haar and angular integrals, reusing the previously certified
Catalan/Haar chain. The angular variable parametrizes the arcsine law.
No claim is made here about analytic continuation of the full kernel. -/
namespace M14.Haagerup
open M14.EulerianSpin
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

theorem haar_power_moment (n : ℕ) :
    (∫ U : SU2, (((Matrix.trace U.val).re/2)^2)^n ∂su2Haar) =
      M14.Haagerup.catMoment n := by
  let f : ℝ → ℝ := fun x => x^n
  have hm : Measurable (fun U : SU2 => ((Matrix.trace U.val).re/2)^2) := by
    apply Continuous.measurable
    unfold Matrix.trace
    fun_prop
  have hi := integral_map (μ:=su2Haar) hm.aemeasurable
    (show AEStronglyMeasurable f (su2Haar.map (fun U : SU2 => ((Matrix.trace U.val).re/2)^2)) from
      (show Measurable f by unfold f; fun_prop).aestronglyMeasurable)
  rw [su2_traceSquare_eq_beta] at hi
  change (∫ x, x^n ∂catalanBetaMeasure) =
    ∫ U : SU2, (((Matrix.trace U.val).re/2)^2)^n ∂su2Haar at hi
  rw [← hi,beta_catalan_moments]
  rfl

theorem arcsine_angular_moment (n : ℕ) :
    (1/Real.pi)*(∫ t in (0:ℝ)..Real.pi, Real.sin t^(2*n)) =
      M14.Haagerup.arcMoment n := by
  change (1/Real.pi)*sinEven n = _
  rw [sinEven_central]
  unfold M14.Haagerup.arcMoment
  field_simp [Real.pi_ne_zero]

theorem actual_product_moment (n : ℕ) :
    ((1/Real.pi)*(∫ t in (0:ℝ)..Real.pi, Real.sin t^(2*n))) *
      (∫ U : SU2, (((Matrix.trace U.val).re/2)^2)^n ∂su2Haar) =
      M14.Haagerup.haagerupCoeff n := by
  rw [arcsine_angular_moment,haar_power_moment]
  unfold M14.Haagerup.haagerupCoeff
  ring

theorem beta_half_interval (n : ℕ) :
    (∫ t in (0:ℝ)..(Real.pi/2), Real.sin t^(2*n)*Real.cos t^2) =
      Real.pi*(catalan n:ℝ)/4^(n+1) := by
  let f : ℝ → ℝ := fun t => Real.sin t^(2*n)*Real.cos t^2
  have hc : Continuous f := by unfold f; fun_prop
  have hsymmetric : ∀ t : ℝ, f (Real.pi-t)=f t := by
    intro t
    simp [f,Real.sin_pi_sub,Real.cos_pi_sub]
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=Real.pi/2) Real.pi
  have hh : (∫ t in (0:ℝ)..(Real.pi/2), f t) =
      ∫ t in (Real.pi/2)..Real.pi, f t := by
    simp_rw [hsymmetric] at h
    convert h using 1 <;> ring
  have hl : IntervalIntegrable f volume 0 (Real.pi/2) := hc.intervalIntegrable _ _
  have hr : IntervalIntegrable f volume (Real.pi/2) Real.pi := hc.intervalIntegrable _ _
  have ha := intervalIntegral.integral_add_adjacent_intervals hl hr
  rw [← hh] at ha
  have hm := angularMoment_eq n
  unfold angularMoment M14.EulerianSpin.catMoment at hm
  change (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi, f t) = _ at hm
  rw [← ha] at hm
  change (∫ t in (0:ℝ)..(Real.pi/2), f t) = _
  rw [pow_succ]
  have hp := Real.pi_ne_zero
  field_simp [hp] at hm ⊢
  linarith

theorem haar_angular_stieltjes (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0:ℝ)..Real.pi, haarTransform (s*Real.sin t^2)) =
      ∫ t in (0:ℝ)..Real.pi, 2/(1+Real.sqrt (1+s*Real.sin t^2)) := by
  apply intervalIntegral.integral_congr
  intro t _
  exact haarTransform_closed _ (by positivity)

theorem haar_angular_pade_pointwise (s t : ℝ) (hs : 0 ≤ s) :
    Tendsto (padeIter (haarPadeParameter (s*Real.sin t^2))) atTop
      (𝓝 (2/(1+Real.sqrt (1+s*Real.sin t^2)))) := by
  rw [← haarTransform_closed _ (show 0 ≤ s*Real.sin t^2 by positivity)]
  exact pade_tendsto_Haar_nonneg _ (by positivity)

#print axioms haar_power_moment
#print axioms arcsine_angular_moment
#print axioms actual_product_moment
#print axioms beta_half_interval
#print axioms haar_angular_stieltjes
#print axioms haar_angular_pade_pointwise
end
end M14.Haagerup
