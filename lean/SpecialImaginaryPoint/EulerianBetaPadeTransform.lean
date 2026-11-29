import SpecialImaginaryPoint.EulerianPisotPadeArithmetic
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! The genuine Mathlib beta density and its Stieltjes transform,
independent of the quaternion marginal identification. -/
namespace M14.EulerianSpin
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

theorem beta_half_threeHalf :
    ProbabilityTheory.beta (1/2) (3/2) = Real.pi/2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/2)
  rw [show 1-(1/2:ℝ)=1/2 by norm_num,
      show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two,div_one] at h
  unfold ProbabilityTheory.beta
  rw [show (1/2:ℝ)+(3/2)=2 by norm_num,
      show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
      show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one]
  nlinarith

def catalanBetaDensity (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then (2/Real.pi)*Real.sqrt (1-x)/Real.sqrt x else 0

theorem beta_density_exact (x : ℝ) :
    ProbabilityTheory.betaPDFReal (1/2) (3/2) x = catalanBetaDensity x := by
  unfold ProbabilityTheory.betaPDFReal catalanBetaDensity
  by_cases h : 0 < x ∧ x < 1
  · rw [if_pos h,if_pos h,beta_half_threeHalf,
      show (1/2:ℝ)-1= -(1/2) by norm_num,
      show (3/2:ℝ)-1=1/2 by norm_num,
      Real.rpow_neg h.1.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    have hx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h.1).ne'
    field_simp [hp,hx] <;> ring
  · rw [if_neg h,if_neg h]

theorem catalanBeta_probability :
    ProbabilityTheory.betaMeasure (1/2) (3/2) univ=1 := by
  letI := ProbabilityTheory.isProbabilityMeasureBeta
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<3/2 by norm_num)
  exact measure_univ

theorem sinSquare_image :
    (fun t : ℝ => Real.sin t^2) '' Ioo 0 (Real.pi/2) = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo
      (show t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
    exact ⟨sq_pos_of_pos hp,by nlinarith [Real.sin_sq_add_cos_sq t,sq_pos_of_pos hc]⟩
  · intro hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hs1 : Real.sqrt x < 1 := by
      have hx1 : x < 1 := hx.2
      nlinarith [Real.sq_sqrt hx.1.le,Real.sqrt_nonneg x]
    refine ⟨Real.arcsin (Real.sqrt x),⟨Real.arcsin_pos.2 hs,
      Real.arcsin_lt_pi_div_two.2 hs1⟩,?_⟩
    change Real.sin (Real.arcsin (Real.sqrt x))^2 = x
    rw [Real.sin_arcsin (by linarith) hs1.le,Real.sq_sqrt hx.1.le]

theorem sinSquare_injOn :
    InjOn (fun t : ℝ => Real.sin t^2) (Ioo 0 (Real.pi/2)) := by
  intro x hx y hy h
  have hxp := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hyp := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2,Real.pi_pos])
  apply Real.strictMonoOn_sin.injOn
    ⟨by linarith [hx.1,Real.pi_pos],hx.2.le⟩
    ⟨by linarith [hy.1,Real.pi_pos],hy.2.le⟩
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by linarith)

theorem catalanBeta_sine_density (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi/2)) :
    |2*Real.sin t*Real.cos t| * catalanBetaDensity (Real.sin t^2) =
      (4/Real.pi)*Real.cos t^2 := by
  have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo
      (show t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  have hx : 0 < Real.sin t^2 ∧ Real.sin t^2 < 1 :=
    ⟨sq_pos_of_pos hp,by nlinarith [Real.sin_sq_add_cos_sq t,sq_pos_of_pos hc]⟩
  have he : 1-Real.sin t^2=Real.cos t^2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [catalanBetaDensity,if_pos hx,he,Real.sqrt_sq hc.le,Real.sqrt_sq hp.le,
      abs_of_pos (by positivity)]
  field_simp [hp.ne',Real.pi_ne_zero] <;> ring

theorem catalanBeta_setIntegral (f : ℝ → ℝ) :
    (∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*f x) =
      ∫ t in Ioo (0:ℝ) (Real.pi/2), (4/Real.pi)*Real.cos t^2*f (Real.sin t^2) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f:=fun t : ℝ => Real.sin t^2) (f':=fun t => 2*Real.sin t*Real.cos t)
    (s:=Ioo (0:ℝ) (Real.pi/2)) measurableSet_Ioo
    (fun t _ => (show HasDerivAt (fun t : ℝ => Real.sin t^2)
      (2*Real.sin t*Real.cos t) t from by
        convert (Real.hasDerivAt_sin t).pow 2 using 1 <;> ring).hasDerivWithinAt)
    sinSquare_injOn (fun x => catalanBetaDensity x*f x)
  rw [sinSquare_image] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change |2*Real.sin t*Real.cos t| • (catalanBetaDensity (Real.sin t^2)*f (Real.sin t^2)) = _
  rw [smul_eq_mul,← mul_assoc,catalanBeta_sine_density t ht]

theorem beta_transform_half (s : ℝ) :
    (∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*(1/(1+s*x))) =
      ∫ t in Ioo (0:ℝ) (Real.pi/2),
        (4/Real.pi)*Real.cos t^2*(1/(1+s*Real.sin t^2)) :=
  catalanBeta_setIntegral _

theorem weightedResolvent_half (s : ℝ) (hs : 0 ≤ s) :
    weightedResolvent s 0 =
      ∫ t in Ioo (0:ℝ) (Real.pi/2),
        (4/Real.pi)*Real.cos t^2*(1/(1+s*Real.sin t^2)) := by
  let f := weightedIntegrand s 0
  have hc : Continuous f := weightedIntegrand_cont s hs 0
  have hsymmetric : ∀ t : ℝ, f (Real.pi-t)=f t := by
    intro t
    simp [f,weightedIntegrand,stieltjesDen,Real.sin_pi_sub,Real.cos_pi_sub]
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=Real.pi/2) Real.pi
  have hh : (∫ t in (0:ℝ)..(Real.pi/2), f t) =
      ∫ t in (Real.pi/2)..Real.pi, f t := by
    simp_rw [hsymmetric] at h
    convert h using 1 <;> ring
  have hleft : IntervalIntegrable f volume 0 (Real.pi/2) := hc.intervalIntegrable _ _
  have hright : IntervalIntegrable f volume (Real.pi/2) Real.pi := hc.intervalIntegrable _ _
  have ha := intervalIntegral.integral_add_adjacent_intervals hleft hright
  rw [← hh] at ha
  unfold weightedResolvent
  change (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi, f t) = _
  rw [← ha,← two_mul,← mul_assoc,intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2),
      ← integral_const_mul]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp [f,weightedIntegrand,stieltjesDen]
  simp only [Nat.mul_zero,pow_zero,one_mul]
  ring

theorem beta_density_transform_exact (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*
      (1/(1+(4*r/(1-r)^2)*x))) = 1-r := by
  rw [beta_transform_half,← weightedResolvent_half _ (by positivity),
      angular_resolvent_exact r hr hr1]

theorem pade_tendsto_angular (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (padeIter r) atTop (𝓝 (weightedResolvent (4*r/(1-r)^2) 0)) := by
  rw [angular_resolvent_exact r hr hr1]
  have hn : ‖-r‖ < 1 := by rw [Real.norm_eq_abs,abs_neg,abs_of_pos hr]; exact hr1
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have h1 : Tendsto (fun n : ℕ => (-r)^(n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using h.mul_const (-r)
  have h2 : Tendsto (fun n : ℕ => (-r)^(n+2)) atTop (𝓝 0) := by
    simpa [pow_succ] using h1.mul_const (-r)
  have hh : Tendsto (fun n : ℕ => (1-r)*(1-(-r)^(n+1))/(1-(-r)^(n+2)))
      atTop (𝓝 ((1-r)*(1-0)/(1-0))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)).div
      (tendsto_const_nhds.sub h2) (by norm_num)
  simpa [← padeIter_closed r hr hr1] using hh

theorem pade_tendsto_beta_density (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (padeIter r) atTop
      (𝓝 (∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*(1/(1+(4*r/(1-r)^2)*x)))) := by
  rw [beta_density_transform_exact r hr hr1,← angular_resolvent_exact r hr hr1]
  exact pade_tendsto_angular r hr hr1

#print axioms beta_half_threeHalf
#print axioms beta_density_exact
#print axioms catalanBeta_probability
#print axioms sinSquare_image
#print axioms sinSquare_injOn
#print axioms catalanBeta_sine_density
#print axioms catalanBeta_setIntegral
#print axioms beta_transform_half
#print axioms weightedResolvent_half
#print axioms beta_density_transform_exact
#print axioms pade_tendsto_angular
#print axioms pade_tendsto_beta_density
end
end M14.EulerianSpin
