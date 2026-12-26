import M15_V574F_Modulated

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
variable (k : UpperWave)

-- The derivative is integrated on the signed segment from zero to y.
def derivFactor (x s : ℝ) : ℂ :=
  if x < s then Complex.exp ((2*Complex.I*k.q)*((s-x:ℝ):ℂ)) else 0

def segmentFactor (y s : ℝ) : ℂ :=
  if s ∈ Ioc 0 y then 1 else if s ∈ Ioc y 0 then -1 else 0

theorem derivFactor_meas : StronglyMeasurable (fun p : ℝ × ℝ => derivFactor k p.1 p.2) := by
  unfold derivFactor
  apply Measurable.stronglyMeasurable
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

theorem segmentFactor_meas : StronglyMeasurable (fun p : ℝ × ℝ => segmentFactor p.1 p.2) := by
  unfold segmentFactor
  apply Measurable.stronglyMeasurable
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)) measurable_const
    (Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const)

theorem derivFactor_sq (x s : ℝ) :
    ‖derivFactor k x s‖^2 = (Ioi x).indicator
      (fun s => Real.exp (-4*k.q.im*(s-x))) s := by
  by_cases h : x < s
  · rw [derivFactor,if_pos h,indicator_of_mem (show s ∈ Ioi x from h)]
    change ‖expPhase (2*Complex.I*k.q) (s-x)‖^2 = _
    rw [doubled_phase_norm,pow_two,← Real.exp_add]
    congr 1; ring
  · rw [derivFactor,if_neg h,indicator_of_not_mem (show s ∉ Ioi x from h)]
    simp

theorem derivFactor_sq_integrable (hi : 0 < k.q.im) (x : ℝ) :
    Integrable (fun s => ‖derivFactor k x s‖^2) volume := by
  simp_rw [derivFactor_sq]
  rw [integrable_indicator_iff measurableSet_Ioi]
  have he : (fun s : ℝ => Real.exp (-4*k.q.im*(s-x))) =
      fun s => Real.exp (4*k.q.im*x)*Real.exp (-4*k.q.im*s) := by
    funext s; rw [← Real.exp_add]; congr 1; ring
  rw [he]
  exact (integrableOn_exp_mul_Ioi (a := -4*k.q.im) (by linarith) x).const_mul _

theorem derivFactor_sq_mass (hi : 0 < k.q.im) (x : ℝ) :
    (∫ s, ‖derivFactor k x s‖^2) = 1/(4*k.q.im) := by
  simp_rw [derivFactor_sq]
  rw [integral_indicator measurableSet_Ioi]
  have he : (fun s : ℝ => Real.exp (-4*k.q.im*(s-x))) =
      fun s => Real.exp (4*k.q.im*x)*Real.exp (-4*k.q.im*s) := by
    funext s; rw [← Real.exp_add]; congr 1; ring
  rw [he,integral_const_mul,integral_exp_mul_Ioi (by linarith : -4*k.q.im < 0)]
  rw [← mul_div_assoc, mul_neg, ← Real.exp_add, show 4*k.q.im*x + -4*k.q.im*x = 0 by ring, Real.exp_zero]
  ring

theorem segmentFactor_sq (y s : ℝ) :
    ‖segmentFactor y s‖^2 = (Ioc (min 0 y) (max 0 y)).indicator (fun _ => (1:ℝ)) s := by
  by_cases hy : 0 ≤ y
  · have hn : s ∉ Ioc y 0 := fun h => (not_lt_of_ge (h.2.trans hy)) h.1
    rw [min_eq_left hy,max_eq_right hy,segmentFactor,if_neg hn]
    by_cases h : s ∈ Ioc 0 y
    · simp [h,indicator_of_mem h]
    · simp [h,indicator_of_not_mem h]
  · have hy' := le_of_not_ge hy
    have hn : s ∉ Ioc 0 y := fun h => (not_lt_of_ge (h.2.trans hy')) h.1
    rw [min_eq_right hy',max_eq_left hy',segmentFactor,if_neg hn]
    by_cases h : s ∈ Ioc y 0
    · simp [h,indicator_of_mem h]
    · simp [h,indicator_of_not_mem h]

theorem segmentFactor_sq_integrable (y : ℝ) : Integrable (fun s => ‖segmentFactor y s‖^2) volume := by
  simp_rw [segmentFactor_sq]
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioc]))

theorem segmentFactor_sq_mass (y : ℝ) : (∫ s, ‖segmentFactor y s‖^2) = |y| := by
  simp_rw [segmentFactor_sq]
  rw [integral_indicator measurableSet_Ioc,integral_const]
  simp only [Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul,mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_trans (min_le_left _ _) (le_max_left _ _)))]
  by_cases hy : 0 ≤ y
  · simp [min_eq_left hy,max_eq_right hy,abs_of_nonneg hy,hy]
  · simp [min_eq_right (le_of_not_ge hy),max_eq_left (le_of_not_ge hy),abs_of_nonpos (le_of_not_ge hy),le_of_not_ge hy]

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

def derivativeKernel (hi : 0 < k.q.im) : L2Kernel ν (volume : Measure ℝ) :=
  L2Kernel.ofSquareIntegral (derivFactor k) (derivFactor_meas k) (derivFactor_sq_integrable k hi)
    (by simp_rw [derivFactor_sq_mass k hi]; exact integrable_const _)

def weightedSegment (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
    (hm : Integrable (fun y : ℝ => |y|) ν) : L2Kernel ν (volume : Measure ℝ) := by
  let f := fun y s => conj (U y*segmentFactor y s)
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) :=
    Complex.continuous_conj.comp_stronglyMeasurable ((hU.comp continuous_fst).stronglyMeasurable.mul segmentFactor_meas)
  have hr (y : ℝ) : Integrable (fun s => ‖f y s‖^2) volume := by
    simpa only [f,Complex.norm_conj,norm_mul,mul_pow] using (segmentFactor_sq_integrable y).const_mul (‖U y‖^2)
  refine L2Kernel.ofSquareIntegral f hf hr ?_
  refine (hm.const_mul (C^2)).mono' (hf.norm.pow 2).integral_prod_right'.aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  simp only [f,Complex.norm_conj,norm_mul,mul_pow,integral_const_mul,segmentFactor_sq_mass,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC y) 2) (abs_nonneg _)

theorem segmentDerivative_integral (x y : ℝ) :
    (∫ s, derivFactor k x s * segmentFactor y s) =
      ∫ s in (0:ℝ)..y, derivFactor k x s := by
  by_cases hy : 0 ≤ y
  · rw [intervalIntegral.integral_of_le hy,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      have hn : s ∉ Ioc y 0 := fun h => (not_lt_of_ge (h.2.trans hy)) h.1
      by_cases h : s ∈ Ioc 0 y <;> simp [segmentFactor,h,hn]
  · have hy' := le_of_not_ge hy
    rw [intervalIntegral.integral_of_ge hy',← integral_indicator measurableSet_Ioc,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      have hn : s ∉ Ioc 0 y := fun h => (not_lt_of_ge (h.2.trans hy')) h.1
      by_cases h : s ∈ Ioc y 0 <;> simp [segmentFactor,h,hn]

theorem derivative_interval_above (x a b : ℝ) (ha : x ≤ a) (hb : a ≤ b) :
    (∫ s in a..b, derivFactor k x s) =
    (Complex.exp ((2*Complex.I*k.q)*((b-x:ℝ):ℂ)) -
     Complex.exp ((2*Complex.I*k.q)*((a-x:ℝ):ℂ)))/(2*Complex.I*k.q) := by
  have hn : (2*Complex.I*k.q:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero
  have he : (∫ s in a..b, derivFactor k x s) =
      ∫ s in a..b, Complex.exp ((2*Complex.I*k.q)*((s-x:ℝ):ℂ)) := by
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    rw [derivFactor,if_pos (ha.trans_lt hs.1)]
  rw [he]
  have he' (s : ℝ) : Complex.exp ((2*Complex.I*k.q)*((s-x:ℝ):ℂ)) =
      Complex.exp (-(2*Complex.I*k.q)*(x:ℂ))*Complex.exp ((2*Complex.I*k.q)*(s:ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [he',intervalIntegral.integral_const_mul,integral_exp_mul_complex hn]
  rw [← mul_div_assoc,mul_sub,← Complex.exp_add,← Complex.exp_add]

theorem derivative_interval_below (x a b : ℝ) (ha : a ≤ b) (hb : b ≤ x) :
    (∫ s in a..b, derivFactor k x s) = 0 := by
  rw [intervalIntegral.integral_of_le ha,← integral_zero ℝ ℂ (μ := volume.restrict (Ioc a b))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact if_neg (not_lt_of_ge (hs.2.trans hb))

theorem derivative_interval_ordered (x a b : ℝ) (hab : a ≤ b) :
    (Complex.I/2)*(2*Complex.I*k.q)*(∫ s in a..b, derivFactor k x s) =
      modGreen k x b-modGreen k x a := by
  have hn : (2*Complex.I*k.q:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero
  by_cases ha : x ≤ a
  · rw [derivative_interval_above k x a b ha hab,modGreen,modGreen,
      max_eq_left (sub_nonneg.mpr (ha.trans hab)),max_eq_left (sub_nonneg.mpr ha)]
    field_simp [hn]; ring
  · by_cases hb : b ≤ x
    · rw [derivative_interval_below k x a b hab hb,modGreen,modGreen,
        max_eq_right (sub_nonpos.mpr hb),max_eq_right (sub_nonpos.mpr (hab.trans hb))]
      ring
    · have hax := le_of_not_ge ha
      have hxb := le_of_not_ge hb
      have hi1 : IntervalIntegrable (derivFactor k x) volume a x := by
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mpr
        apply (integrableOn_congr_fun (g := fun _ => (0:ℂ)) (fun s hs => if_neg (not_lt_of_ge hs.2)) measurableSet_Ioc).mpr
        exact integrableOn_zero
      have hi2 : IntervalIntegrable (derivFactor k x) volume x b := by
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hxb).mpr
        apply (integrableOn_congr_fun (g := fun s => Complex.exp ((2*Complex.I*k.q)*((s-x:ℝ):ℂ)))
          (fun s hs => if_pos hs.1) measurableSet_Ioc).mpr
        exact (show Continuous (fun s : ℝ => Complex.exp ((2*Complex.I*k.q)*((s-x:ℝ):ℂ))) by fun_prop).intervalIntegrable _ _ |>.1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        derivative_interval_below k x a x hax le_rfl,zero_add,
        derivative_interval_above k x x b le_rfl hxb,modGreen,modGreen,
        max_eq_left (sub_nonneg.mpr hxb),max_eq_right (sub_nonpos.mpr hax),sub_self]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      field_simp [hn]; ring

theorem modGreen_derivative_factor (x y : ℝ) :
    modGreen k x y = modGreen k x 0 +
      ((Complex.I/2)*(2*Complex.I*k.q))*(∫ s, derivFactor k x s*segmentFactor y s) := by
  rw [segmentDerivative_integral]
  by_cases hy : 0 ≤ y
  · rw [derivative_interval_ordered k x 0 y hy]; ring
  · rw [intervalIntegral.integral_symm y 0,mul_neg,derivative_interval_ordered k x y 0 (le_of_not_ge hy)]
    ring

end M15.Jost522.Fredholm.ComplexWave
