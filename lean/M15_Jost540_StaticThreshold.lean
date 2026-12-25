import M15_Jost540_StaticGlobal
import M15_Jost540_StaticSpectral

/-! Concrete first static threshold and bounded radial resonances, M15
Proposition 11.12. The spectral determinant is the actual minor series,
not a separately postulated characteristic function. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
open M15.StaticSpectral
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

def staticCritical : ℝ := critical staticOp

theorem staticOp_isPositive : staticOp.IsPositive := by
  refine ⟨?_, fun f => ?_⟩
  · unfold IsSelfAdjoint
    rw [ContinuousLinearMap.star_eq_adjoint,staticOp_selfAdjoint]
  · rw [reApplyInnerSelf_apply,inner_re_symm]
    exact staticOp_positive f

theorem staticCritical_pos : 0 < staticCritical := critical_pos _ staticOp_ne_zero

theorem staticCritical_norm_mul : staticCritical * ‖staticOp‖ = 1 :=
  critical_mul_norm _ staticOp_ne_zero

theorem staticCritical_first_zero :
    IsLeast {s : ℝ | staticMinorDet (s : ℂ) = 0} staticCritical :=
  determinant_first_zero _ staticOp_ne_zero staticOp_isPositive _ staticPencil_unit_iff

theorem staticCritical_zero : staticMinorDet (staticCritical : ℂ) = 0 :=
  staticCritical_first_zero.1

theorem staticMinorDet_nonzero_before_threshold (s : ℝ) (hs : s < staticCritical) :
    staticMinorDet (s : ℂ) ≠ 0 :=
  (staticPencil_unit_iff _).mp
    (pencil_unit_lt_critical _ staticOp_ne_zero staticOp_isPositive s hs)

theorem staticPencil_positive_iff (s : ℝ) :
    (1-(s:ℂ) • staticOp : Op).IsPositive ↔ s ≤ staticCritical :=
  pencil_positive_iff _ staticOp_ne_zero staticOp_isPositive s

theorem staticPencil_positive_at_threshold :
    (1-(staticCritical:ℂ) • staticOp : Op).IsPositive :=
  (staticPencil_positive_iff _).2 le_rfl

theorem staticPencil_strictly_negative_above (s : ℝ) (hs : staticCritical < s) :
    ∃ f : H, (1-(s:ℂ) • staticOp : Op).reApplyInnerSelf f < 0 :=
  pencil_supercritical_negative_form _ staticOp_ne_zero staticOp_isPositive s hs

theorem staticPencil_form_lower (s : ℝ) (hs : 0 ≤ s) (f : H) :
    (1-s*‖staticOp‖)*‖f‖^2 ≤ (1-(s:ℂ) • staticOp : Op).reApplyInnerSelf f :=
  form_pencil_lower_of_nonnegative staticOp s hs f

theorem staticCritical_max_eigenvector :
    staticYVector (staticCritical:ℂ) ≠ 0 ∧
      staticOp (staticYVector (staticCritical:ℂ)) =
      (‖staticOp‖:ℂ) • staticYVector (staticCritical:ℂ) := by
  obtain ⟨hn,hk⟩ := staticPencil_zero_eigenvector _ staticCritical_zero
  exact ⟨hn,(pencil_critical_kernel_iff _ staticOp_ne_zero _).1 hk⟩

theorem staticY_real (s x : ℝ) : (staticY (s:ℂ) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold staticY
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp

theorem staticDet_real (s : ℝ) : (staticMinorDet (s:ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold staticMinorDet
  rw [map_add,map_one,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  simp [staticCoeff_eq_real]

theorem staticY_as_real (s x : ℝ) : ((staticY (s:ℂ) x).re : ℂ) = staticY (s:ℂ) x := by
  apply Complex.ext
  · simp
  · simp [staticY_real]

theorem staticMinorDet_as_real (s : ℝ) :
    ((staticMinorDet (s:ℂ)).re:ℂ) = staticMinorDet (s:ℂ) := by
  apply Complex.ext
  · simp
  · simp [staticDet_real]

theorem staticY_integrable (ξ : ℂ) : Integrable (staticY ξ) ω :=
  (integrable_const (staticYBound ξ)).mono'
    (staticY_meas ξ).aestronglyMeasurable (ae_of_all _ (staticY_bound ξ))

theorem staticJmaxY_integrable (ξ : ℂ) (x : ℝ) :
    Integrable (fun y => (staticJ (max x y):ℂ)*staticY ξ y) ω := by
  apply (integrable_const (staticJ x*staticYBound ξ)).mono'
  · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
      (staticJ_meas.comp (measurable_const.max measurable_id)).stronglyMeasurable).mul
        (staticY_meas ξ)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg _)]
      exact mul_le_mul (staticJ_antitone (le_max_left _ _)) (staticY_bound ξ y)
        (norm_nonneg _) (staticJ_nonneg x)

theorem staticY_kernel_equation (ξ : ℂ) (x : ℝ) :
    staticY ξ x = staticMinorDet ξ +
      ξ*(∫ y, (staticJ (max x y):ℂ)*staticY ξ y ∂ω) := by
  rw [staticY_equation,staticMinorDet_response]
  have he : (∫ y, (staticGap x y:ℂ)*staticY ξ y ∂ω) =
      (∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω) -
      (∫ y, (staticJ (max x y):ℂ)*staticY ξ y ∂ω) := by
    rw [← integral_sub (staticY_response_integrable ξ) (staticJmaxY_integrable ξ x)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [staticGap, Complex.ofReal_sub,sub_mul]
  rw [he]
  ring

theorem staticY_at_zero (ξ : ℂ) : staticY ξ 0 = 1 := by
  rw [staticY_halfline_equation]
  have h : (fun y : ℝ => ((staticJ y : ℂ) - (staticJ 0 : ℂ)) * staticY ξ y)
      =ᵐ[staticMassMeasure.restrict (Icc 0 0)] fun _ => (0:ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have he : y = 0 := le_antisymm hy.2 hy.1
    simp [he]
  rw [integral_congr_ae h,integral_zero,mul_zero,sub_zero]

theorem staticY_zero_limit_bound (ξ : ℂ) (h : staticMinorDet ξ = 0) (x : ℝ) :
    ‖staticY ξ x‖ ≤ ‖ξ‖ * (staticMassMeasure.real univ * (staticJ x*staticYBound ξ)) := by
  rw [staticY_kernel_equation ξ x,h,zero_add,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ y, ‖(staticJ (max x y):ℂ)*staticY ξ y‖ ∂ω := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, staticJ x*staticYBound ξ ∂ω := by
      apply integral_mono (staticJmaxY_integrable ξ x).norm (integrable_const _)
      intro y
      change ‖(staticJ (max x y):ℂ)*staticY ξ y‖ ≤ staticJ x*staticYBound ξ
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg _)]
      exact mul_le_mul (staticJ_antitone (le_max_left _ _)) (staticY_bound ξ y)
        (norm_nonneg _) (staticJ_nonneg x)
    _ = _ := by rw [integral_const,smul_eq_mul]

def staticPsi (ξ : ℂ) (x : ℝ) : ℂ := (r x:ℂ)*staticY ξ x

theorem staticPsi_at_zero (ξ : ℂ) : staticPsi ξ 0 = 1 := by
  rw [staticPsi,r_zero,staticY_at_zero,Complex.ofReal_one,one_mul]

theorem staticPsi_bounded_of_zero (ξ : ℂ) (h : staticMinorDet ξ = 0) :
    ∃ B : ℝ, ∀ x ≥ 0, ‖staticPsi ξ x‖ ≤ B := by
  let C := ‖ξ‖ * staticMassMeasure.real univ * staticYBound ξ
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (norm_nonneg _) measureReal_nonneg) (staticYBound_nonneg ξ)
  refine ⟨C*(staticC^2)⁻¹, ?_⟩
  intro x hx
  have hY : ‖staticY ξ x‖ ≤ C*staticJ x := by
    convert staticY_zero_limit_bound ξ h x using 1
    dsimp [C]; ring
  have hJ : r x * staticJ x ≤ (staticC^2)⁻¹ := by
    calc
      _ ≤ (1+x)*((staticC^2)⁻¹*(1+x)⁻¹) :=
        mul_le_mul (static_radius_upper x hx) (staticJ_crude_bound x hx)
          (staticJ_nonneg _) (by linarith)
      _ = _ := by field_simp [show 1+x ≠ 0 by linarith, staticC_pos.ne']; ring
  rw [staticPsi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r_pos _).le]
  calc
    _ ≤ r x*(C*staticJ x) := mul_le_mul_of_nonneg_left hY (r_pos x).le
    _ = C*(r x*staticJ x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ hc

theorem staticMinorDet_zero_of_bounded_Psi (ξ : ℂ)
    (hb : ∃ B : ℝ, ∀ x ≥ 0, ‖staticPsi ξ x‖ ≤ B) :
    staticMinorDet ξ = 0 := by
  obtain ⟨B,hB⟩ := hb
  have hg : Tendsto (fun x : ℝ => B*(r x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp r_tendsto).const_mul B
  have hY : Tendsto (staticY ξ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ hg
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have h := hB x hx
    rw [staticPsi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r_pos x).le] at h
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (r_pos x)).2
    simpa [mul_comm] using h
  exact tendsto_nhds_unique (staticY_limit ξ) hY

theorem staticResonance_iff (ξ : ℂ) :
    staticMinorDet ξ = 0 ↔ ∃ B : ℝ, ∀ x ≥ 0, ‖staticPsi ξ x‖ ≤ B :=
  ⟨staticPsi_bounded_of_zero ξ, staticMinorDet_zero_of_bounded_Psi ξ⟩

theorem staticCritical_bounded_resonance :
    ∃ B : ℝ, ∀ x ≥ 0, ‖staticPsi (staticCritical:ℂ) x‖ ≤ B :=
  (staticResonance_iff _).mp staticCritical_zero

theorem staticFirst_bounded_resonance :
    IsLeast {s : ℝ | ∃ B : ℝ, ∀ x ≥ 0, ‖staticPsi (s:ℂ) x‖ ≤ B} staticCritical := by
  have h := staticCritical_first_zero
  refine ⟨staticCritical_bounded_resonance, ?_⟩
  intro s hs
  exact h.2 ((staticResonance_iff _).mpr hs)

end M15.Jost522.Fredholm.Eulerian
