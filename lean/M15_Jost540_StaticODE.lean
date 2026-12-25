import M15_Jost540_StaticTraceBound
import M15_Jost540_StaticNoNode
import M15_Jost540_GroundStateForm

/-! The pointwise Fredholm resonance solves the actual radial differential
equation. The integrating factor is the concrete Eulerian radius. -/
noncomputable section
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
namespace M15.Jost522.Fredholm.Eulerian
local notation "ω" => staticMassMeasure

theorem staticJ_negative (x : ℝ) (hx : x ≤ 0) : staticJ x = staticJ 0 := by
  unfold staticJ Measure.real staticBaseMeasure
  rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [inter_eq_right.mpr (Ici_subset_Ici.mpr hx),inter_self]

theorem staticJ_global_integral (x : ℝ) :
    staticJ x = staticJ 0-(∫ y in (0:ℝ)..max 0 x, staticDensity y) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx,← staticJ_sub_interval 0 x le_rfl hx]
    ring
  · have hh := le_of_not_ge hx
    rw [max_eq_left hh,intervalIntegral.integral_same,sub_zero,staticJ_negative x hh]

theorem staticJ_cont : Continuous staticJ := by
  rw [show staticJ = fun x => staticJ 0-(∫ y in (0:ℝ)..max 0 x, staticDensity y)
      from funext staticJ_global_integral]
  have hc : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..x, staticDensity y) :=
    continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (staticDensity_cont.intervalIntegrable 0 x)
        staticDensity_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        staticDensity_cont.continuousAt).continuousAt
  exact continuous_const.sub (hc.comp (continuous_const.max continuous_id))

theorem staticJ_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt staticJ (-staticDensity x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (staticDensity_cont.intervalIntegrable 0 x)
    staticDensity_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    staticDensity_cont.continuousAt).const_sub (staticJ 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [staticJ_global_integral,max_eq_right (le_of_lt hy)]

theorem staticY_cont (ξ : ℂ) : Continuous (staticY ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun z : ℝ => ∫ y, (staticGap z y:ℂ)*staticY ξ y ∂ω) (𝓝 x)
      (𝓝 (∫ y, (staticGap x y:ℂ)*staticY ξ y ∂ω)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => staticJ y*staticYBound ξ)
    · exact Eventually.of_forall fun z =>
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          ((staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable)).mul
            (staticY_meas ξ)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticGap_nonneg z y)]
        exact mul_le_mul (staticGap_le z y) (staticY_bound ξ y) (norm_nonneg _) (staticJ_nonneg y)
    · exact staticDiagonal_integrable.mul_const _
    · exact ae_of_all _ fun y => by
        have hc : Continuous (fun z => (staticGap z y:ℂ)*staticY ξ y) := by
          unfold staticGap
          exact (Complex.continuous_ofReal.comp
            (continuous_const.sub (staticJ_cont.comp (continuous_id.max continuous_const)))).mul continuous_const
        exact hc.continuousAt.tendsto
  have he := (tendsto_const_nhds (x := (1:ℂ)) (f := 𝓝 x)).sub (ht.const_mul ξ)
  rw [← staticY_equation] at he
  exact he.congr' (Eventually.of_forall fun z => (staticY_equation ξ z).symm)

def staticMassPrimitive (ξ : ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x, (staticMassDensity y:ℂ)*staticY ξ y

def staticJMassPrimitive (ξ : ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x, (staticJ y:ℂ)*(staticMassDensity y:ℂ)*staticY ξ y

theorem staticMassIntegrand_cont (ξ : ℂ) :
    Continuous (fun y => (staticMassDensity y:ℂ)*staticY ξ y) :=
  (Complex.continuous_ofReal.comp staticMassDensity_cont).mul (staticY_cont ξ)

theorem staticJMassIntegrand_cont (ξ : ℂ) :
    Continuous (fun y => (staticJ y:ℂ)*(staticMassDensity y:ℂ)*staticY ξ y) :=
  ((Complex.continuous_ofReal.comp staticJ_cont).mul
    (Complex.continuous_ofReal.comp staticMassDensity_cont)).mul (staticY_cont ξ)

theorem staticMassPrimitive_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (staticMassPrimitive ξ) ((staticMassDensity x:ℂ)*staticY ξ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((staticMassIntegrand_cont ξ).intervalIntegrable 0 x)
    (staticMassIntegrand_cont ξ).stronglyMeasurable.stronglyMeasurableAtFilter
    (staticMassIntegrand_cont ξ).continuousAt

theorem staticJMassPrimitive_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (staticJMassPrimitive ξ) ((staticJ x:ℂ)*(staticMassDensity x:ℂ)*staticY ξ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((staticJMassIntegrand_cont ξ).intervalIntegrable 0 x)
    (staticJMassIntegrand_cont ξ).stronglyMeasurable.stronglyMeasurableAtFilter
    (staticJMassIntegrand_cont ξ).continuousAt

theorem staticMass_integral_interval (f : ℝ → ℂ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Icc 0 x, f y ∂ω) = ∫ y in (0:ℝ)..x, (staticMassDensity y:ℂ)*f y := by
  unfold staticMassMeasure
  rw [restrict_withDensity,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Ici_self : Icc (0:ℝ) x ⊆ Ici 0),
    integral_withDensity_eq_integral_toReal_smul
      (staticMassDensity_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hx,integral_Icc_eq_integral_Ioc]
  simp [ENNReal.toReal_ofReal (staticMassDensity_nonneg _),Complex.real_smul]
  all_goals exact measurableSet_Icc

theorem staticY_primitives (ξ : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    staticY ξ x = 1-ξ*(staticJMassPrimitive ξ x-(staticJ x:ℂ)*staticMassPrimitive ξ x) := by
  rw [staticY_halfline_equation,staticMass_integral_interval _ x hx]
  unfold staticJMassPrimitive staticMassPrimitive
  rw [← intervalIntegral.integral_const_mul (staticJ x:ℂ),← intervalIntegral.integral_sub
    ((staticJMassIntegrand_cont ξ).intervalIntegrable _ _)
    ((continuous_const.mul (staticMassIntegrand_cont ξ)).intervalIntegrable _ _)]
  congr 2
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem staticY_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (staticY ξ) (-ξ*(staticDensity x:ℂ)*staticMassPrimitive ξ x) x := by
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (staticJ_deriv x hx)
  have hm := (staticJMassPrimitive_deriv ξ x).sub (hJ.mul (staticMassPrimitive_deriv ξ x))
  have hd := (hm.const_mul ξ).const_sub 1
  have he : HasDerivAt (fun y => 1-ξ*(staticJMassPrimitive ξ y-(staticJ y:ℂ)*staticMassPrimitive ξ y))
      (-ξ*(staticDensity x:ℂ)*staticMassPrimitive ξ x) x := by
    convert hd using 1
    simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_neg]
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact staticY_primitives ξ y hy.le

theorem staticY_flux (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    (r x:ℂ)^2*deriv (staticY ξ) x = -ξ*staticMassPrimitive ξ x := by
  rw [(staticY_deriv ξ x hx).deriv,staticDensity,Complex.ofReal_inv,Complex.ofReal_pow]
  have hn : (r x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r_pos x).ne'
  field_simp [hn]
  ring

theorem staticY_flux_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => (r y:ℂ)^2*deriv (staticY ξ) y)
      (-ξ*(staticMassDensity x:ℂ)*staticY ξ x) x := by
  have hd := (staticMassPrimitive_deriv ξ x).const_mul (-ξ)
  have he : HasDerivAt (fun y => -ξ*staticMassPrimitive ξ y)
      (-ξ*(staticMassDensity x:ℂ)*staticY ξ x) x := by
    simpa only [mul_assoc] using hd
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact staticY_flux ξ y hy

def staticPsiSlope (ξ : ℂ) (x : ℝ) : ℂ :=
    (p x:ℂ)*staticY ξ x-ξ*staticMassPrimitive ξ x/(r x:ℂ)

theorem staticPsi_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (staticPsi ξ) (staticPsiSlope ξ x) x := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (r_deriv x)
  have hh := hr.mul (staticY_deriv ξ x hx)
  convert hh using 1
  simp only [staticPsiSlope,Function.comp_def,Complex.ofRealCLM_apply,staticDensity,
    Complex.ofReal_inv,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr (r_pos x).ne']
  ring

theorem staticPsiSlope_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (staticPsiSlope ξ) (((v x:ℂ)-ξ*(W x:ℂ))*staticPsi ξ x) x := by
  have hp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (p_deriv x)
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (r_deriv x)
  have h := (hp.mul (staticY_deriv ξ x hx)).sub
    (((staticMassPrimitive_deriv ξ x).const_mul ξ).div hr
      (Complex.ofReal_ne_zero.mpr (r_pos x).ne'))
  convert h using 1
  simp only [v,radialV,staticPsi,staticMassDensity,staticDensity,Function.comp_def,
    Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (r_pos x).ne']
  ring

theorem staticPsi_second_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    deriv (deriv (staticPsi ξ)) x = ((v x:ℂ)-ξ*(W x:ℂ))*staticPsi ξ x := by
  have hd := staticPsiSlope_deriv ξ x hx
  have he : deriv (staticPsi ξ) =ᶠ[𝓝 x] staticPsiSlope ξ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (staticPsi_deriv ξ y hy).deriv
  exact (hd.congr_of_eventuallyEq he).deriv

end M15.Jost522.Fredholm.Eulerian
