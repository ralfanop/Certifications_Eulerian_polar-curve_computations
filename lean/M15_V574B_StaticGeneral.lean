import M15_Jost574_NormalizedNonnegative
import M15_Jost540_StaticThreshold

/-! The actual static Birman--Schwinger kernel at every normalized order.
The diagonal estimate does not require finite mass of the static measure. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Interval
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (g : Generator)

theorem static_radius_lower (x : ℝ) (hx : 0 ≤ x) : (1+x)/3 ≤ g.r x := by
  have h := g.radius_controls_distance x
  rw [abs_of_nonneg hx] at h
  linarith [g.r_ge_one x]

theorem static_radius_upper (x : ℝ) (hx : 0 ≤ x) : g.r x ≤ 1+x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => g.r_deriv t) (g.p_cont.intervalIntegrable 0 x)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hx (g.p_cont.intervalIntegrable 0 x)
    (continuous_const.intervalIntegrable 0 x) (fun t _ => (abs_lt.mp (g.p_abs_lt_one t)).2.le)
  rw [he,g.r_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hm
  linarith

def staticDensity (x : ℝ) : ℝ := (g.r x^2)⁻¹
def staticMassDensity (x : ℝ) : ℝ := g.r x^2*g.W x

theorem staticDensity_pos (x : ℝ) : 0 < g.staticDensity x := inv_pos.mpr (pow_pos (g.r_pos x) _)
theorem staticDensity_nonneg (x : ℝ) : 0 ≤ g.staticDensity x := (g.staticDensity_pos x).le
theorem staticMassDensity_pos (x : ℝ) : 0 < g.staticMassDensity x := mul_pos (pow_pos (g.r_pos x) _) (g.W_pos x)
theorem staticMassDensity_nonneg (x : ℝ) : 0 ≤ g.staticMassDensity x := (g.staticMassDensity_pos x).le
theorem staticDensity_cont : Continuous g.staticDensity :=
  (g.r_cont.pow 2).inv₀ (fun x => pow_ne_zero _ (g.r_pos x).ne')
theorem staticMassDensity_cont : Continuous g.staticMassDensity := (g.r_cont.pow 2).mul g.W_cont

theorem staticDensity_bound (x : ℝ) (hx : 0 ≤ x) :
    g.staticDensity x ≤ 9*((1+x)^2)⁻¹ := by
  have hs : ((1+x)/3)^2 ≤ g.r x^2 := pow_le_pow_left₀ (by positivity) (g.static_radius_lower x hx) 2
  have he : 9*((1+x)^2)⁻¹ = (((1+x)/3)^2)⁻¹ := by field_simp; ring
  rw [he,staticDensity]
  exact (inv_le_inv₀ (pow_pos (g.r_pos x) 2) (by positivity)).2 hs

theorem staticDensity_integrableOn (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn g.staticDensity (Ici x) := by
  refine ((Eulerian.staticMajorant_integrable x hx).const_mul 9).mono'
    g.staticDensity_cont.stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [Real.norm_of_nonneg (g.staticDensity_nonneg y)]
  exact g.staticDensity_bound y (hx.trans hy)

def staticBaseMeasure : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun x => ENNReal.ofReal (g.staticDensity x))
def staticMassMeasure : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun x => ENNReal.ofReal (g.staticMassDensity x))

instance staticBase_finite : IsFiniteMeasure g.staticBaseMeasure :=
  isFiniteMeasure_withDensity_ofReal (g.staticDensity_integrableOn 0 le_rfl).2
instance staticMass_sigmaFinite : SigmaFinite g.staticMassMeasure := by unfold staticMassMeasure; infer_instance

def staticJ (x : ℝ) : ℝ := g.staticBaseMeasure.real (Ici x)
theorem staticJ_nonneg (x : ℝ) : 0 ≤ g.staticJ x := ENNReal.toReal_nonneg
theorem staticJ_antitone : Antitone g.staticJ := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.mpr hxy))
theorem staticJ_meas : Measurable g.staticJ := g.staticJ_antitone.measurable
theorem staticJ_integral (x : ℝ) (hx : 0 ≤ x) :
    g.staticJ x = ∫ y in Ici x, g.staticDensity y := by
  unfold staticJ Measure.real staticBaseMeasure
  rw [withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr hx),
    ← ofReal_integral_eq_lintegral_ofReal (g.staticDensity_integrableOn x hx) (ae_of_all _ g.staticDensity_nonneg)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => g.staticDensity_nonneg _)
theorem staticJ_crude_bound (x : ℝ) (hx : 0 ≤ x) :
    g.staticJ x ≤ 9*(1+x)⁻¹ := by
  rw [g.staticJ_integral x hx,← Eulerian.staticMajorant_integral x hx,← integral_const_mul]
  apply integral_mono_ae (g.staticDensity_integrableOn x hx) ((Eulerian.staticMajorant_integrable x hx).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact g.staticDensity_bound y (hx.trans hy)

theorem staticMassDensity_bound (x : ℝ) :
    g.staticMassDensity x ≤ 4*g.r x*g.q x := by
  unfold staticMassDensity
  have hh := mul_le_mul_of_nonneg_left (g.W_le x) (sq_nonneg (g.r x))
  unfold v at hh
  have he : g.r x^2*(4*(g.q x/g.r x)) = 4*g.r x*g.q x := by
    field_simp [(g.r_pos x).ne']; ring
  rwa [he] at hh

local notation "θ" => g.staticBaseMeasure
local notation "ω" => g.staticMassMeasure
local notation "H" => Ltwo ω
local notation "G" => Ltwo θ

theorem staticDiagonal_bound (x : ℝ) (hx : 0 ≤ x) :
    g.staticJ x * g.staticMassDensity x ≤ 36*g.q x := by
  have h1 := mul_le_mul (g.staticJ_crude_bound x hx) (g.staticMassDensity_bound x)
    (g.staticMassDensity_nonneg x) (by positivity)
  have hr := g.static_radius_upper x hx
  have hr' : (1+x)⁻¹*g.r x ≤ 1 := by
    rw [inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr hr
  calc
    _ ≤ 9*(1+x)⁻¹*(4*g.r x*g.q x) := h1
    _ = (36*g.q x)*((1+x)⁻¹*g.r x) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (g.q_pos x).le) hr'

theorem staticDiagonal_density_integrable :
    IntegrableOn (fun x => g.staticJ x*g.staticMassDensity x) (Ici 0) := by
  refine ((g.q_integrable.const_mul 36).integrableOn).mono'
    (g.staticJ_meas.stronglyMeasurable.mul g.staticMassDensity_cont.stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (g.staticJ_nonneg x) (g.staticMassDensity_nonneg x))]
  simpa [mul_comm] using g.staticDiagonal_bound x hx

theorem staticDiagonal_integrable : Integrable g.staticJ ω := by
  unfold staticMassMeasure
  rw [integrable_withDensity_iff_integrable_smul' (g.staticMassDensity_cont.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (g.staticMassDensity_nonneg _),smul_eq_mul,mul_comm] using
    g.staticDiagonal_density_integrable

local notation "factor" => Eulerian.staticFactor
theorem staticFactor_row (x : ℝ) :
    Integrable (fun y => ‖factor x y‖^2) θ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((Eulerian.staticFactor_meas.comp_measurable (measurable_const.prodMk measurable_id)).norm.pow 2).aestronglyMeasurable
  · exact ae_of_all _ fun y => by by_cases h : x ≤ y <;> simp [Eulerian.staticFactor,h]

theorem staticFactor_row_integral (x : ℝ) :
    (∫ y, ‖factor x y‖^2 ∂θ) = g.staticJ x := by
  rw [show (fun y => ‖factor x y‖^2) = (Ici x).indicator (fun _ => (1:ℝ)) by
    funext y; by_cases h : x ≤ y <;> simp [Eulerian.staticFactor,h,indicator] ]
  rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rfl

def staticFactorKernel : L2Kernel ω θ :=
  L2Kernel.ofSquareIntegral factor Eulerian.staticFactor_meas g.staticFactor_row (by
    simp_rw [g.staticFactor_row_integral]
    exact g.staticDiagonal_integrable)

def staticOp : H →L[ℂ] H := g.staticFactorKernel.operator.comp g.staticFactorKernel.operator.adjoint

theorem staticOp_nuclear : M15.Fredholm.Nuclear g.staticOp := by
  by_cases hn : Nontrivial H
  · letI := hn
    obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ G
    have hs := g.staticFactorKernel.operator_hs b b.orthonormal
    obtain ⟨N,hN⟩ := hs_adjoint_product_nuclear b _ _ hs hs
    rw [staticOp,← hN]
    exact N.astra_nuclear
  · letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
    have he : g.staticOp = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      exact Subsingleton.elim _ _
    rw [he]
    exact M15.Fredholm.Nuclear.zero'

theorem staticOp_selfAdjoint : g.staticOp.adjoint = g.staticOp := by
  unfold staticOp
  rw [adjoint_comp,adjoint_adjoint]

theorem staticOp_quadratic (f : H) :
    ⟪f,g.staticOp f⟫_ℂ = (‖g.staticFactorKernel.operator.adjoint f‖^2 : ℝ) := by
  unfold staticOp
  rw [comp_apply,← adjoint_inner_left,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem staticOp_positive (f : H) : 0 ≤ (⟪f,g.staticOp f⟫_ℂ).re := by
  rw [g.staticOp_quadratic,Complex.ofReal_re]
  positivity

theorem staticFactor_pair (x y : ℝ) :
    (∫ s, factor x s * conj (factor y s) ∂θ) = (g.staticJ (max x y):ℂ) := by
  have he : (fun s => factor x s*conj (factor y s)) =
      (Ici (max x y)).indicator (fun _ => (1:ℂ)) := by
    funext s
    by_cases hx : x ≤ s <;> by_cases hy : y ≤ s <;>
      simp [Eulerian.staticFactor,hx,hy,max_le_iff,indicator]
  rw [he,integral_indicator measurableSet_Ici,integral_const,Complex.real_smul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rfl

theorem staticOp_kernel (f : H) :
    (fun x => g.staticOp f x) =ᵐ[ω] fun x => ∫ y, (g.staticJ (max x y):ℂ)*f y ∂ω := by
  let A := g.staticFactorKernel
  filter_upwards [A.operator_raw_ae (A.operator.adjoint f)] with x hx
  change g.staticOp f x = A.raw (A.operator.adjoint f) x at hx
  rw [hx,L2Kernel.raw,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.operator_ae (A.row x)] with y hy
  rw [RCLike.inner_apply,hy]
  have hrow : (fun s => A.row x s) =ᵐ[θ] fun s => conj (factor x s) :=
    (A.row_mem x).coeFn_toLp
  have hi : (∫ s, A.k y s * A.row x s ∂θ) =
      ∫ s, factor y s * conj (factor x s) ∂θ := by
    apply integral_congr_ae
    filter_upwards [hrow] with s hs
    rw [hs]
    rfl
  change f y * conj (∫ s, A.k y s * A.row x s ∂θ) = _
  rw [hi,g.staticFactor_pair,max_comm,Complex.conj_ofReal,mul_comm]

theorem staticOp_isPositive : g.staticOp.IsPositive := by
  refine ⟨?_, fun f => ?_⟩
  · unfold IsSelfAdjoint
    rw [ContinuousLinearMap.star_eq_adjoint,g.staticOp_selfAdjoint]
  · rw [reApplyInnerSelf_apply,inner_re_symm]
    exact g.staticOp_positive f

theorem staticJ_pos (x : ℝ) : 0 < g.staticJ x := by
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have hm : g.staticJ (max x 0) ≤ g.staticJ x := g.staticJ_antitone (le_max_left _ _)
  apply lt_of_lt_of_le _ hm
  rw [g.staticJ_integral _ hx]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ g.staticDensity_nonneg)
    (g.staticDensity_integrableOn _ hx)).2
  have h : Function.support g.staticDensity = univ :=
    Set.eq_univ_of_forall fun y => (g.staticDensity_pos y).ne'
  rw [h,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simp

theorem staticMass_interval_eq (a b : ℝ) (ha : 0 ≤ a) :
    ω (Icc a b) = ENNReal.ofReal (∫ x in Icc a b, g.staticMassDensity x) := by
  rw [staticMassMeasure,withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc a b ⊆ Ici 0 from fun x hx => ha.trans hx.1)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (g.staticMassDensity_cont.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ g.staticMassDensity_nonneg)]

theorem staticMass_interval_finite (a b : ℝ) (ha : 0 ≤ a) :
    ω (Icc a b) ≠ ∞ := by rw [g.staticMass_interval_eq a b ha]; exact ENNReal.ofReal_ne_top

theorem staticMass_interval_nonzero (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ω (Icc a b) ≠ 0 := by
  rw [g.staticMass_interval_eq a b ha, ENNReal.ofReal_ne_zero_iff]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ g.staticMassDensity_nonneg)
    (g.staticMassDensity_cont.continuousOn.integrableOn_compact isCompact_Icc)).2
  have he : Function.support g.staticMassDensity = univ :=
    Set.eq_univ_of_forall fun x => (g.staticMassDensity_pos x).ne'
  rw [he,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

instance staticMass_nontrivial : Nontrivial H := by
  let f := indicatorConstLp 2 (measurableSet_Icc (a := (0:ℝ)) (b := 1))
    (g.staticMass_interval_finite 0 1 le_rfl) (1:ℂ)
  have hn : ‖f‖ ≠ 0 := by
    unfold f
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hp : 0 < Measure.real ω (Icc 0 1) := ENNReal.toReal_pos
      (g.staticMass_interval_nonzero 0 1 le_rfl zero_lt_one) (g.staticMass_interval_finite 0 1 le_rfl)
    exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)).ne'
  exact ⟨⟨f,0,fun he => hn (by rw [he,norm_zero])⟩⟩

theorem staticOp_trace {ι : Type*} (e : HilbertBasis ι ℂ H) :
    M15.Fredholm.tr e g.staticOp = (∫ x, g.staticJ x ∂ω : ℝ) := by
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨κ,b,hb⟩ := exists_hilbertBasis ℂ G
  letI : Countable κ := countable_orthonormal_index b b.orthonormal
  unfold M15.Fredholm.tr staticOp
  rw [L2Kernel.trace_adjoint_product b e g.staticFactorKernel g.staticFactorKernel]
  have he (x : ℝ) : (∫ y, g.staticFactorKernel.k x y * conj (g.staticFactorKernel.k x y) ∂θ) =
      (g.staticJ x:ℂ) := by
    change (∫ y, factor x y*conj (factor x y) ∂θ) = _
    rw [g.staticFactor_pair,max_self]
  simp_rw [he]
  exact integral_ofReal

theorem staticTrace_pos : 0 < ∫ x, g.staticJ x ∂ω := by
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ g.staticJ_nonneg) g.staticDiagonal_integrable).2
  have he : Function.support g.staticJ = univ :=
    Set.eq_univ_of_forall fun x => (g.staticJ_pos x).ne'
  rw [he]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (g.staticMass_interval_nonzero 0 1 le_rfl zero_lt_one))
    (measure_mono (subset_univ (Icc (0:ℝ) 1)))

theorem staticOp_ne_zero : g.staticOp ≠ 0 := by
  intro he
  obtain ⟨ι,e,he'⟩ := exists_hilbertBasis ℂ H
  have ht := g.staticOp_trace e
  rw [he] at ht
  simp [M15.Fredholm.tr] at ht
  have hz := congrArg Complex.re ht
  simp at hz
  linarith [g.staticTrace_pos]

def staticCritical : ℝ := M15.StaticSpectral.critical g.staticOp
theorem staticCritical_pos : 0 < g.staticCritical :=
  M15.StaticSpectral.critical_pos _ g.staticOp_ne_zero
theorem staticCritical_norm_mul : g.staticCritical * ‖g.staticOp‖ = 1 :=
  M15.StaticSpectral.critical_mul_norm _ g.staticOp_ne_zero
theorem staticCritical_first_singular :
    IsLeast {c : ℝ | ¬ IsUnit (M15.StaticSpectral.pencil g.staticOp c)} g.staticCritical :=
  M15.StaticSpectral.pencil_first_singular _ g.staticOp_ne_zero g.staticOp_isPositive
theorem staticPencil_positive_iff (c : ℝ) :
    (1-(c:ℂ) • g.staticOp : H →L[ℂ] H).IsPositive ↔ c ≤ g.staticCritical :=
  M15.StaticSpectral.pencil_positive_iff _ g.staticOp_ne_zero g.staticOp_isPositive c
theorem staticPencil_negative_above (c : ℝ) (hc : g.staticCritical < c) :
    ∃ f : H, (1-(c:ℂ) • g.staticOp : H →L[ℂ] H).reApplyInnerSelf f < 0 :=
  M15.StaticSpectral.pencil_supercritical_negative_form _ g.staticOp_ne_zero g.staticOp_isPositive c hc

end M15.Normalized.Generator

namespace M15.Normalized
open Generator M15.Jost522.Fredholm

/-- Every normalized Eulerian order satisfies the exact weighted pencil threshold. -/
theorem normalized_static_first_threshold (n : ℕ) :
    IsLeast {c : ℝ | ¬ IsUnit (M15.StaticSpectral.pencil (normalizedGenerator n).staticOp c)}
      (normalizedGenerator n).staticCritical :=
  (normalizedGenerator n).staticCritical_first_singular

theorem normalized_static_critical_positive (n : ℕ) :
    0 < (normalizedGenerator n).staticCritical :=
  (normalizedGenerator n).staticCritical_pos

theorem normalized_static_nuclear (n : ℕ) :
    M15.Fredholm.Nuclear (normalizedGenerator n).staticOp :=
  (normalizedGenerator n).staticOp_nuclear

end M15.Normalized
