import UniformLanczos.ActualComplexResolvent20261202

noncomputable section
open MeasureTheory Set
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexResolvent20261202
namespace UniformLanczos.ActualContourResolvent20261202

/-- Separation from the entire real support, including real-axis
crossings of a contour outside the support. -/
def separated (z : ℂ) (δ : ℝ) : Prop :=
  ∀ x : supportInterval, δ ≤ ‖z-((x:ℝ):ℂ)‖

theorem separation_imaginary (z : ℂ) : separated z (|z.im|) :=
  complex_shift_lower z

theorem separation_exterior_disk (z : ℂ) : separated z (‖z‖-1/2) := by
  intro x
  have h := norm_add_le (z-((x:ℝ):ℂ)) ((x:ℝ):ℂ)
  rw [sub_add_cancel,Complex.norm_real] at h
  linarith [coordinate_bound x]

theorem separated_ne (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : separated z δ)
    (x : supportInterval) : z-((x:ℝ):ℂ)≠0 := by
  intro he
  have h := hz x
  rw [he,norm_zero] at h
  linarith

def contourResolvent (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : separated z δ) :
    C(supportInterval,ℂ) :=
  ⟨fun x => (z-((x:ℝ):ℂ))⁻¹,
    (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).inv₀
      (separated_ne z δ hδ hz)⟩

theorem contour_norm (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : separated z δ) :
    ‖contourResolvent z δ hδ hz‖ ≤ δ⁻¹ := by
  apply (ContinuousMap.norm_le (contourResolvent z δ hδ hz) (inv_nonneg.mpr hδ.le)).2
  intro x
  change ‖(z-((x:ℝ):ℂ))⁻¹‖ ≤ δ⁻¹
  rw [norm_inv]
  exact (inv_le_inv₀ (hδ.trans_le (hz x)) hδ).mpr (hz x)

theorem contour_product (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : separated z δ) :
    complexShift z*contourResolvent z δ hδ hz=1 := by
  ext x
  change (z-((x:ℝ):ℂ))*(z-((x:ℝ):ℂ))⁻¹=1
  exact mul_inv_cancel₀ (separated_ne z δ hδ hz x)

theorem contour_inverse (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : separated z δ) (v : ComplexH M) :
    multiplierOperator M (complexShift z)
      (multiplierOperator M (contourResolvent z δ hδ hz) v)=v ∧
    multiplierOperator M (contourResolvent z δ hδ hz)
      (multiplierOperator M (complexShift z) v)=v := by
  constructor
  · rw [multiplier_product,contour_product,multiplier_one]
  · rw [multiplier_product,mul_comm (contourResolvent z δ hδ hz),contour_product,multiplier_one]

theorem contour_operator_norm (M : ℕ) (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : separated z δ) :
    ‖multiplierOperator M (contourResolvent z δ hδ hz)‖ ≤ δ⁻¹ :=
  (multiplier_operator_norm M _).trans (contour_norm z δ hδ hz)

theorem contour_difference (z w : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : separated z δ) (hw : separated w δ) (x : supportInterval) :
    contourResolvent z δ hδ hz x-contourResolvent w δ hδ hw x =
      (w-z)*contourResolvent z δ hδ hz x*contourResolvent w δ hδ hw x := by
  change (z-((x:ℝ):ℂ))⁻¹-(w-((x:ℝ):ℂ))⁻¹ =
    (w-z)*(z-((x:ℝ):ℂ))⁻¹*(w-((x:ℝ):ℂ))⁻¹
  have h₁ := separated_ne z δ hδ hz x
  have h₂ := separated_ne w δ hδ hw x
  field_simp
  <;> ring

theorem contour_lipschitz (z w : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : separated z δ) (hw : separated w δ) :
    ‖contourResolvent z δ hδ hz-contourResolvent w δ hδ hw‖ ≤
      ‖z-w‖*δ⁻¹*δ⁻¹ := by
  have hp : 0 ≤ ‖z-w‖*δ⁻¹*δ⁻¹ := by positivity
  apply (ContinuousMap.norm_le (contourResolvent z δ hδ hz-contourResolvent w δ hδ hw) hp).2
  intro x
  change ‖contourResolvent z δ hδ hz x-contourResolvent w δ hδ hw x‖ ≤ _
  rw [contour_difference,norm_mul,norm_mul,norm_sub_rev w z]
  have h₁ := (ContinuousMap.norm_coe_le_norm (contourResolvent z δ hδ hz) x).trans
    (contour_norm z δ hδ hz)
  have h₂ := (ContinuousMap.norm_coe_le_norm (contourResolvent w δ hδ hw) x).trans
    (contour_norm w δ hδ hw)
  gcongr

end UniformLanczos.ActualContourResolvent20261202
#print axioms UniformLanczos.ActualContourResolvent20261202.separation_imaginary
#print axioms UniformLanczos.ActualContourResolvent20261202.separation_exterior_disk
#print axioms UniformLanczos.ActualContourResolvent20261202.separated_ne
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_norm
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_product
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_inverse
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_operator_norm
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_difference
#print axioms UniformLanczos.ActualContourResolvent20261202.contour_lipschitz
