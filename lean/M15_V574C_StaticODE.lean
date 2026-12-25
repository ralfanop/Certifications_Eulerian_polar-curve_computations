import M15_V574C_StaticNoNode
import M15_Jost540_GroundStateForm

/-! The pointwise Fredholm resonance solves the actual radial differential
equation. The integrating factor is the concrete Eulerian radius. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
local notation "ω" => gen.staticMassMeasure

theorem staticJ_sub_interval (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    gen.staticJ x-gen.staticJ y = ∫ z in x..y, gen.staticDensity z := by
  have hi (z : ℝ) (hz : 0 ≤ z) : IntegrableOn gen.staticDensity (Ioi z) :=
    (gen.staticDensity_integrableOn z hz).mono_set Ioi_subset_Ici_self
  have ht (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun b : ℝ => ∫ t in z..b, gen.staticDensity t) atTop (𝓝 (gen.staticJ z)) := by
    rw [gen.staticJ_integral z hz,integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi z (hi z hz) tendsto_id
  have hlim := (ht x hx).sub (ht y (hx.trans hy))
  have he : (fun b : ℝ => (∫ t in x..b, gen.staticDensity t)-(∫ t in y..b, gen.staticDensity t)) =
      fun _ : ℝ => ∫ t in x..y, gen.staticDensity t := by
    funext b
    have h := intervalIntegral.integral_add_adjacent_intervals
      (gen.staticDensity_cont.intervalIntegrable (μ := volume) x y) (gen.staticDensity_cont.intervalIntegrable y b)
    linarith
  change Tendsto (fun b : ℝ => (∫ t in x..b, gen.staticDensity t)-(∫ t in y..b, gen.staticDensity t))
    atTop (𝓝 (gen.staticJ x-gen.staticJ y)) at hlim
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem staticJ_negative (x : ℝ) (hx : x ≤ 0) : gen.staticJ x = gen.staticJ 0 := by
  unfold staticJ Measure.real staticBaseMeasure
  rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [inter_eq_right.mpr (Ici_subset_Ici.mpr hx),inter_self]

theorem staticJ_global_integral (x : ℝ) :
    gen.staticJ x = gen.staticJ 0-(∫ y in (0:ℝ)..max 0 x, gen.staticDensity y) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx,← gen.staticJ_sub_interval 0 x le_rfl hx]
    ring
  · have hh := le_of_not_ge hx
    rw [max_eq_left hh,intervalIntegral.integral_same,sub_zero,gen.staticJ_negative x hh]

theorem staticJ_cont : Continuous gen.staticJ := by
  rw [show gen.staticJ = fun x => gen.staticJ 0-(∫ y in (0:ℝ)..max 0 x, gen.staticDensity y)
      from funext gen.staticJ_global_integral]
  have hc : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..x, gen.staticDensity y) :=
    continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (gen.staticDensity_cont.intervalIntegrable 0 x)
        gen.staticDensity_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        gen.staticDensity_cont.continuousAt).continuousAt
  exact continuous_const.sub (hc.comp (continuous_const.max continuous_id))

theorem staticJ_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt gen.staticJ (-gen.staticDensity x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (gen.staticDensity_cont.intervalIntegrable 0 x)
    gen.staticDensity_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    gen.staticDensity_cont.continuousAt).const_sub (gen.staticJ 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [gen.staticJ_global_integral,max_eq_right (le_of_lt hy)]

theorem staticY_cont (ξ : ℂ) : Continuous (gen.staticY ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun z : ℝ => ∫ y, (gen.staticGap z y:ℂ)*gen.staticY ξ y ∂ω) (𝓝 x)
      (𝓝 (∫ y, (gen.staticGap x y:ℂ)*gen.staticY ξ y ∂ω)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => gen.staticJ y*gen.staticYBound ξ)
    · exact Eventually.of_forall fun z =>
        ((Complex.continuous_ofReal.comp_stronglyMeasurable
          ((gen.staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable)).mul
            (gen.staticY_meas ξ)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticGap_nonneg z y)]
        exact mul_le_mul (gen.staticGap_le z y) (gen.staticY_bound ξ y) (norm_nonneg _) (gen.staticJ_nonneg y)
    · exact gen.staticDiagonal_integrable.mul_const _
    · exact ae_of_all _ fun y => by
        have hc : Continuous (fun z => (gen.staticGap z y:ℂ)*gen.staticY ξ y) := by
          unfold staticGap
          exact (Complex.continuous_ofReal.comp
            (continuous_const.sub (gen.staticJ_cont.comp (continuous_id.max continuous_const)))).mul continuous_const
        exact hc.continuousAt.tendsto
  have he := (tendsto_const_nhds (x := (1:ℂ)) (f := 𝓝 x)).sub (ht.const_mul ξ)
  rw [← gen.staticY_equation] at he
  exact he.congr' (Eventually.of_forall fun z => (gen.staticY_equation ξ z).symm)

def staticMassPrimitive (ξ : ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x, (gen.staticMassDensity y:ℂ)*gen.staticY ξ y

def staticJMassPrimitive (ξ : ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x, (gen.staticJ y:ℂ)*(gen.staticMassDensity y:ℂ)*gen.staticY ξ y

theorem staticMassIntegrand_cont (ξ : ℂ) :
    Continuous (fun y => (gen.staticMassDensity y:ℂ)*gen.staticY ξ y) :=
  (Complex.continuous_ofReal.comp gen.staticMassDensity_cont).mul (gen.staticY_cont ξ)

theorem staticJMassIntegrand_cont (ξ : ℂ) :
    Continuous (fun y => (gen.staticJ y:ℂ)*(gen.staticMassDensity y:ℂ)*gen.staticY ξ y) :=
  ((Complex.continuous_ofReal.comp gen.staticJ_cont).mul
    (Complex.continuous_ofReal.comp gen.staticMassDensity_cont)).mul (gen.staticY_cont ξ)

theorem staticMassPrimitive_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (gen.staticMassPrimitive ξ) ((gen.staticMassDensity x:ℂ)*gen.staticY ξ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((gen.staticMassIntegrand_cont ξ).intervalIntegrable 0 x)
    (gen.staticMassIntegrand_cont ξ).stronglyMeasurable.stronglyMeasurableAtFilter
    (gen.staticMassIntegrand_cont ξ).continuousAt

theorem staticJMassPrimitive_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (gen.staticJMassPrimitive ξ) ((gen.staticJ x:ℂ)*(gen.staticMassDensity x:ℂ)*gen.staticY ξ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((gen.staticJMassIntegrand_cont ξ).intervalIntegrable 0 x)
    (gen.staticJMassIntegrand_cont ξ).stronglyMeasurable.stronglyMeasurableAtFilter
    (gen.staticJMassIntegrand_cont ξ).continuousAt

theorem staticMass_integral_interval (f : ℝ → ℂ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Icc 0 x, f y ∂ω) = ∫ y in (0:ℝ)..x, (gen.staticMassDensity y:ℂ)*f y := by
  unfold staticMassMeasure
  rw [restrict_withDensity,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Ici_self : Icc (0:ℝ) x ⊆ Ici 0),
    integral_withDensity_eq_integral_toReal_smul
      (gen.staticMassDensity_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hx,integral_Icc_eq_integral_Ioc]
  simp [ENNReal.toReal_ofReal (gen.staticMassDensity_nonneg _),Complex.real_smul]
  all_goals exact measurableSet_Icc

theorem staticY_primitives (ξ : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    gen.staticY ξ x = 1-ξ*(gen.staticJMassPrimitive ξ x-(gen.staticJ x:ℂ)*gen.staticMassPrimitive ξ x) := by
  rw [gen.staticY_halfline_equation,gen.staticMass_integral_interval _ x hx]
  unfold staticJMassPrimitive staticMassPrimitive
  rw [← intervalIntegral.integral_const_mul (gen.staticJ x:ℂ),← intervalIntegral.integral_sub
    ((gen.staticJMassIntegrand_cont ξ).intervalIntegrable _ _)
    ((continuous_const.mul (gen.staticMassIntegrand_cont ξ)).intervalIntegrable _ _)]
  congr 2
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem staticY_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gen.staticY ξ) (-ξ*(gen.staticDensity x:ℂ)*gen.staticMassPrimitive ξ x) x := by
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (gen.staticJ_deriv x hx)
  have hm := (gen.staticJMassPrimitive_deriv ξ x).sub (hJ.mul (gen.staticMassPrimitive_deriv ξ x))
  have hd := (hm.const_mul ξ).const_sub 1
  have he : HasDerivAt (fun y => 1-ξ*(gen.staticJMassPrimitive ξ y-(gen.staticJ y:ℂ)*gen.staticMassPrimitive ξ y))
      (-ξ*(gen.staticDensity x:ℂ)*gen.staticMassPrimitive ξ x) x := by
    convert hd using 1
    simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_neg]
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact gen.staticY_primitives ξ y hy.le

theorem staticY_flux (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    (gen.r x:ℂ)^2*deriv (gen.staticY ξ) x = -ξ*gen.staticMassPrimitive ξ x := by
  rw [(gen.staticY_deriv ξ x hx).deriv,staticDensity,Complex.ofReal_inv,Complex.ofReal_pow]
  have hn : (gen.r x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne'
  field_simp [hn]
  ring

theorem staticY_flux_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => (gen.r y:ℂ)^2*deriv (gen.staticY ξ) y)
      (-ξ*(gen.staticMassDensity x:ℂ)*gen.staticY ξ x) x := by
  have hd := (gen.staticMassPrimitive_deriv ξ x).const_mul (-ξ)
  have he : HasDerivAt (fun y => -ξ*gen.staticMassPrimitive ξ y)
      (-ξ*(gen.staticMassDensity x:ℂ)*gen.staticY ξ x) x := by
    simpa only [mul_assoc] using hd
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact gen.staticY_flux ξ y hy

def staticPsiSlope (ξ : ℂ) (x : ℝ) : ℂ :=
    (gen.p x:ℂ)*gen.staticY ξ x-ξ*gen.staticMassPrimitive ξ x/(gen.r x:ℂ)

theorem staticPsi_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gen.staticPsi ξ) (gen.staticPsiSlope ξ x) x := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (gen.r_deriv x)
  have hh := hr.mul (gen.staticY_deriv ξ x hx)
  convert hh using 1
  simp only [staticPsiSlope,Function.comp_def,Complex.ofRealCLM_apply,staticDensity,
    Complex.ofReal_inv,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne']
  ring

theorem staticPsiSlope_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (gen.staticPsiSlope ξ) (((gen.v x:ℂ)-ξ*(gen.W x:ℂ))*gen.staticPsi ξ x) x := by
  have hp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (gen.p_deriv x)
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (gen.r_deriv x)
  have h := (hp.mul (gen.staticY_deriv ξ x hx)).sub
    (((gen.staticMassPrimitive_deriv ξ x).const_mul ξ).div hr
      (Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne'))
  convert h using 1
  simp only [v,radialV,staticPsi,staticMassDensity,staticDensity,Function.comp_def,
    Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne']
  ring

theorem staticPsi_second_deriv (ξ : ℂ) (x : ℝ) (hx : 0 < x) :
    deriv (deriv (gen.staticPsi ξ)) x = ((gen.v x:ℂ)-ξ*(gen.W x:ℂ))*gen.staticPsi ξ x := by
  have hd := gen.staticPsiSlope_deriv ξ x hx
  have he : deriv (gen.staticPsi ξ) =ᶠ[𝓝 x] gen.staticPsiSlope ξ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (gen.staticPsi_deriv ξ y hy).deriv
  exact (hd.congr_of_eventuallyEq he).deriv

end M15.Normalized.Generator
