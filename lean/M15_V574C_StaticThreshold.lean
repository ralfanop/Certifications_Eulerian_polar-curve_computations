import M15_V574C_StaticGlobal
import M15_Jost540_StaticSpectral

/-! Concrete first static threshold and bounded radial resonances, M15
Proposition 11.12. The spectral determinant is the actual minor series,
not a separately postulated characteristic function. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
open M15.Fredholm
open M15.StaticSpectral
local notation "ω" => gen.staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

theorem staticCritical_first_zero :
    IsLeast {s : ℝ | gen.staticMinorDet (s : ℂ) = 0} gen.staticCritical :=
  determinant_first_zero _ gen.staticOp_ne_zero gen.staticOp_isPositive _ gen.staticPencil_unit_iff

theorem staticCritical_zero : gen.staticMinorDet (gen.staticCritical : ℂ) = 0 :=
  gen.staticCritical_first_zero.1

theorem staticMinorDet_nonzero_before_threshold (s : ℝ) (hs : s < gen.staticCritical) :
    gen.staticMinorDet (s : ℂ) ≠ 0 :=
  (gen.staticPencil_unit_iff _).mp
    (pencil_unit_lt_critical _ gen.staticOp_ne_zero gen.staticOp_isPositive s hs)

theorem staticPencil_positive_at_threshold :
    (1-(gen.staticCritical:ℂ) • gen.staticOp : Op).IsPositive :=
  (gen.staticPencil_positive_iff _).2 le_rfl

theorem staticPencil_strictly_negative_above (s : ℝ) (hs : gen.staticCritical < s) :
    ∃ f : H, (1-(s:ℂ) • gen.staticOp : Op).reApplyInnerSelf f < 0 :=
  pencil_supercritical_negative_form _ gen.staticOp_ne_zero gen.staticOp_isPositive s hs

theorem staticPencil_form_lower (s : ℝ) (hs : 0 ≤ s) (f : H) :
    (1-s*‖gen.staticOp‖)*‖f‖^2 ≤ (1-(s:ℂ) • gen.staticOp : Op).reApplyInnerSelf f :=
  form_pencil_lower_of_nonnegative gen.staticOp s hs f

theorem staticCritical_max_eigenvector :
    gen.staticYVector (gen.staticCritical:ℂ) ≠ 0 ∧
      gen.staticOp (gen.staticYVector (gen.staticCritical:ℂ)) =
      (‖gen.staticOp‖:ℂ) • gen.staticYVector (gen.staticCritical:ℂ) := by
  obtain ⟨hn,hk⟩ := gen.staticPencil_zero_eigenvector _ gen.staticCritical_zero
  exact ⟨hn,(pencil_critical_kernel_iff _ gen.staticOp_ne_zero _).1 hk⟩

theorem staticY_real (s x : ℝ) : (gen.staticY (s:ℂ) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold staticY
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp

theorem staticDet_real (s : ℝ) : (gen.staticMinorDet (s:ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold staticMinorDet
  rw [map_add,map_one,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  simp [gen.staticCoeff_eq_real]

theorem staticY_as_real (s x : ℝ) : ((gen.staticY (s:ℂ) x).re : ℂ) = gen.staticY (s:ℂ) x := by
  apply Complex.ext
  · simp
  · simp [gen.staticY_real]

theorem staticMinorDet_as_real (s : ℝ) :
    ((gen.staticMinorDet (s:ℂ)).re:ℂ) = gen.staticMinorDet (s:ℂ) := by
  apply Complex.ext
  · simp
  · simp [gen.staticDet_real]

theorem staticY_integrable (ξ : ℂ) : Integrable (gen.staticY ξ) ω :=
  (integrable_const (gen.staticYBound ξ)).mono'
    (gen.staticY_meas ξ).aestronglyMeasurable (ae_of_all _ (gen.staticY_bound ξ))

theorem staticJmaxY_integrable (ξ : ℂ) (x : ℝ) :
    Integrable (fun y => (gen.staticJ (max x y):ℂ)*gen.staticY ξ y) ω := by
  apply (integrable_const (gen.staticJ x*gen.staticYBound ξ)).mono'
  · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
      (gen.staticJ_meas.comp (measurable_const.max measurable_id)).stronglyMeasurable).mul
        (gen.staticY_meas ξ)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticJ_nonneg _)]
      exact mul_le_mul (gen.staticJ_antitone (le_max_left _ _)) (gen.staticY_bound ξ y)
        (norm_nonneg _) (gen.staticJ_nonneg x)

theorem staticY_kernel_equation (ξ : ℂ) (x : ℝ) :
    gen.staticY ξ x = gen.staticMinorDet ξ +
      ξ*(∫ y, (gen.staticJ (max x y):ℂ)*gen.staticY ξ y ∂ω) := by
  rw [gen.staticY_equation,gen.staticMinorDet_response]
  have he : (∫ y, (gen.staticGap x y:ℂ)*gen.staticY ξ y ∂ω) =
      (∫ y, (gen.staticJ y:ℂ)*gen.staticY ξ y ∂ω) -
      (∫ y, (gen.staticJ (max x y):ℂ)*gen.staticY ξ y ∂ω) := by
    rw [← integral_sub (gen.staticY_response_integrable ξ) (gen.staticJmaxY_integrable ξ x)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [staticGap, Complex.ofReal_sub,sub_mul]
  rw [he]
  ring

theorem staticY_at_zero (ξ : ℂ) : gen.staticY ξ 0 = 1 := by
  rw [gen.staticY_halfline_equation]
  have h : (fun y : ℝ => ((gen.staticJ y : ℂ) - (gen.staticJ 0 : ℂ)) * gen.staticY ξ y)
      =ᵐ[gen.staticMassMeasure.restrict (Icc 0 0)] fun _ => (0:ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have he : y = 0 := le_antisymm hy.2 hy.1
    simp [he]
  rw [integral_congr_ae h,integral_zero,mul_zero,sub_zero]

theorem staticY_zero_limit_bound (ξ : ℂ) (h : gen.staticMinorDet ξ = 0) (x : ℝ) :
    ‖gen.staticY ξ x‖ ≤ ‖ξ‖ * (gen.staticMassMeasure.real univ * (gen.staticJ x*gen.staticYBound ξ)) := by
  rw [gen.staticY_kernel_equation ξ x,h,zero_add,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ y, ‖(gen.staticJ (max x y):ℂ)*gen.staticY ξ y‖ ∂ω := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, gen.staticJ x*gen.staticYBound ξ ∂ω := by
      apply integral_mono (gen.staticJmaxY_integrable ξ x).norm (integrable_const _)
      intro y
      change ‖(gen.staticJ (max x y):ℂ)*gen.staticY ξ y‖ ≤ gen.staticJ x*gen.staticYBound ξ
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticJ_nonneg _)]
      exact mul_le_mul (gen.staticJ_antitone (le_max_left _ _)) (gen.staticY_bound ξ y)
        (norm_nonneg _) (gen.staticJ_nonneg x)
    _ = _ := by rw [integral_const,smul_eq_mul]

theorem staticRadius_tendsto : Tendsto gen.r atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (max 0 (3*b))] with x hx
  have hx0 := (le_max_left 0 (3*b)).trans hx
  have h := gen.static_radius_lower x hx0
  have hxb := (le_max_right 0 (3*b)).trans hx
  linarith

def staticPsi (ξ : ℂ) (x : ℝ) : ℂ := (gen.r x:ℂ)*gen.staticY ξ x

theorem staticPsi_at_zero (ξ : ℂ) : gen.staticPsi ξ 0 = 1 := by
  rw [staticPsi,gen.r_zero,gen.staticY_at_zero,Complex.ofReal_one,one_mul]

theorem staticPsi_bounded_of_zero (ξ : ℂ) (h : gen.staticMinorDet ξ = 0) :
    ∃ B : ℝ, ∀ x ≥ 0, ‖gen.staticPsi ξ x‖ ≤ B := by
  let C := ‖ξ‖ * gen.staticMassMeasure.real univ * gen.staticYBound ξ
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (norm_nonneg _) measureReal_nonneg) (gen.staticYBound_nonneg ξ)
  refine ⟨C*(9:ℝ), ?_⟩
  intro x hx
  have hY : ‖gen.staticY ξ x‖ ≤ C*gen.staticJ x := by
    convert gen.staticY_zero_limit_bound ξ h x using 1
    dsimp [C]; ring
  have hJ : gen.r x * gen.staticJ x ≤ (9:ℝ) := by
    calc
      _ ≤ (1+x)*((9:ℝ)*(1+x)⁻¹) :=
        mul_le_mul (gen.static_radius_upper x hx) (gen.staticJ_crude_bound x hx)
          (gen.staticJ_nonneg _) (by linarith)
      _ = _ := by field_simp [show 1+x ≠ 0 by linarith]
  rw [staticPsi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.r_pos _).le]
  calc
    _ ≤ gen.r x*(C*gen.staticJ x) := mul_le_mul_of_nonneg_left hY (gen.r_pos x).le
    _ = C*(gen.r x*gen.staticJ x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ hc

theorem staticMinorDet_zero_of_bounded_Psi (ξ : ℂ)
    (hb : ∃ B : ℝ, ∀ x ≥ 0, ‖gen.staticPsi ξ x‖ ≤ B) :
    gen.staticMinorDet ξ = 0 := by
  obtain ⟨B,hB⟩ := hb
  have hg : Tendsto (fun x : ℝ => B*(gen.r x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp gen.staticRadius_tendsto).const_mul B
  have hY : Tendsto (gen.staticY ξ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ hg
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have h := hB x hx
    rw [staticPsi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.r_pos x).le] at h
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (gen.r_pos x)).2
    simpa [mul_comm] using h
  exact tendsto_nhds_unique (gen.staticY_limit ξ) hY

theorem staticResonance_iff (ξ : ℂ) :
    gen.staticMinorDet ξ = 0 ↔ ∃ B : ℝ, ∀ x ≥ 0, ‖gen.staticPsi ξ x‖ ≤ B :=
  ⟨gen.staticPsi_bounded_of_zero ξ, gen.staticMinorDet_zero_of_bounded_Psi ξ⟩

theorem staticCritical_bounded_resonance :
    ∃ B : ℝ, ∀ x ≥ 0, ‖gen.staticPsi (gen.staticCritical:ℂ) x‖ ≤ B :=
  (gen.staticResonance_iff _).mp gen.staticCritical_zero

theorem staticFirst_bounded_resonance :
    IsLeast {s : ℝ | ∃ B : ℝ, ∀ x ≥ 0, ‖gen.staticPsi (s:ℂ) x‖ ≤ B} gen.staticCritical := by
  have h := gen.staticCritical_first_zero
  refine ⟨gen.staticCritical_bounded_resonance, ?_⟩
  intro s hs
  exact h.2 ((gen.staticResonance_iff _).mpr hs)

end M15.Normalized.Generator
