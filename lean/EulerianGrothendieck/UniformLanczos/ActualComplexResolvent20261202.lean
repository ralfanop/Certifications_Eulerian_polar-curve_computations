import UniformLanczos.ActualContinuousMultiplier20261202
import Mathlib.Analysis.Complex.Basic

noncomputable section
open MeasureTheory Set
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousMultiplier20261202 (supportCompact)
namespace UniformLanczos.ActualComplexResolvent20261202

abbrev ComplexH (M : ℕ) := MeasureTheory.Lp ℂ 2 (weightedMeasure M)

/-- Actual multiplication in the weighted Hilbert space, for any
continuous scalar function on the compact B-spline support. -/
theorem multiplier_memLp (M : ℕ) (f : C(supportInterval,ℂ))
    (v : ComplexH M) :
    MemLp (fun x : supportInterval => f x*v x) 2 (weightedMeasure M) := by
  apply (MeasureTheory.Lp.memLp v).of_le_mul (c := ‖f‖)
    (f.continuous.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable v))
  filter_upwards [] with x
  change ‖f x*v x‖ ≤ ‖f‖*‖v x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

def multiplierVector (M : ℕ) (f : C(supportInterval,ℂ)) (v : ComplexH M) : ComplexH M :=
  (multiplier_memLp M f v).toLp (fun x => f x*v x)

theorem multiplier_ae (M : ℕ) (f : C(supportInterval,ℂ)) (v : ComplexH M) :
    multiplierVector M f v =ᵐ[weightedMeasure M] (fun x => f x*v x) :=
  (multiplier_memLp M f v).coeFn_toLp

theorem multiplier_norm (M : ℕ) (f : C(supportInterval,ℂ)) (v : ComplexH M) :
    ‖multiplierVector M f v‖ ≤ ‖f‖*‖v‖ := by
  apply MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae M f v] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

def multiplierOperator (M : ℕ) (f : C(supportInterval,ℂ)) :
    ComplexH M →L[ℂ] ComplexH M :=
  (show ComplexH M →ₗ[ℂ] ComplexH M from
    { toFun := multiplierVector M f
      map_add' := by
        intro v w
        apply MeasureTheory.Lp.ext
        filter_upwards [multiplier_ae M f (v+w),multiplier_ae M f v,multiplier_ae M f w,
          MeasureTheory.Lp.coeFn_add v w,
          MeasureTheory.Lp.coeFn_add (multiplierVector M f v) (multiplierVector M f w)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h5,h2,h3]
        ring
      map_smul' := by
        intro a v
        apply MeasureTheory.Lp.ext
        filter_upwards [multiplier_ae M f (a • v),multiplier_ae M f v,
          MeasureTheory.Lp.coeFn_smul a v,
          MeasureTheory.Lp.coeFn_smul a (multiplierVector M f v)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
        change multiplierVector M f (a • v) x = (a • multiplierVector M f v) x
        rw [h1,h3,h4,h2]
        ring }).mkContinuous ‖f‖ (multiplier_norm M f)

theorem multiplier_operator_norm (M : ℕ) (f : C(supportInterval,ℂ)) :
    ‖multiplierOperator M f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (multiplier_norm M f)

theorem multiplier_product (M : ℕ) (f g : C(supportInterval,ℂ)) (v : ComplexH M) :
    multiplierOperator M f (multiplierOperator M g v) = multiplierOperator M (f*g) v := by
  change multiplierVector M f (multiplierVector M g v) = multiplierVector M (f*g) v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M f (multiplierVector M g v),
    multiplier_ae M g v,multiplier_ae M (f*g) v] with x h1 h2 h3
  rw [h1,h2,h3]
  change f x*(g x*v x)=(f x*g x)*v x
  ring

theorem multiplier_one (M : ℕ) (v : ComplexH M) :
    multiplierOperator M (1:C(supportInterval,ℂ)) v=v := by
  change multiplierVector M 1 v=v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M 1 v] with x hx
  rw [hx]
  simp

/-- Complex inverse of the literal shifted coordinate multiplier off the
real axis. This realizes the inverse on the actual weighted measure. -/
def complexShift (z : ℂ) : C(supportInterval,ℂ) :=
  ⟨fun x => z-((x:ℝ):ℂ),continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

theorem complex_shift_lower (z : ℂ) (x : supportInterval) :
    |z.im| ≤ ‖z-((x:ℝ):ℂ)‖ := by
  simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
    Complex.abs_im_le_norm (z-((x:ℝ):ℂ))

theorem complex_shift_ne (z : ℂ) (hz : z.im≠0) (x : supportInterval) :
    z-((x:ℝ):ℂ)≠0 := by
  intro he
  have h := complex_shift_lower z x
  rw [he,norm_zero] at h
  exact (not_lt_of_ge h) (abs_pos.mpr hz)

def complexResolvent (z : ℂ) (hz : z.im≠0) : C(supportInterval,ℂ) :=
  ⟨fun x => (z-((x:ℝ):ℂ))⁻¹,
    (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).inv₀
      (complex_shift_ne z hz)⟩

theorem complex_resolvent_norm (z : ℂ) (hz : z.im≠0) :
    ‖complexResolvent z hz‖ ≤ |z.im|⁻¹ := by
  have hp := abs_pos.mpr hz
  apply (ContinuousMap.norm_le (complexResolvent z hz) (inv_nonneg.mpr hp.le)).2
  intro x
  change ‖(z-((x:ℝ):ℂ))⁻¹‖ ≤ _
  rw [norm_inv]
  exact (inv_le_inv₀ (hp.trans_le (complex_shift_lower z x)) hp).mpr (complex_shift_lower z x)

theorem shift_resolvent_product (z : ℂ) (hz : z.im≠0) :
    complexShift z * complexResolvent z hz = 1 := by
  ext x
  change (z-((x:ℝ):ℂ))*(z-((x:ℝ):ℂ))⁻¹=1
  exact mul_inv_cancel₀ (complex_shift_ne z hz x)

theorem complex_resolvent_inverse (M : ℕ) (z : ℂ) (hz : z.im≠0) (v : ComplexH M) :
    multiplierOperator M (complexShift z) (multiplierOperator M (complexResolvent z hz) v)=v ∧
    multiplierOperator M (complexResolvent z hz) (multiplierOperator M (complexShift z) v)=v := by
  constructor
  · rw [multiplier_product,shift_resolvent_product,multiplier_one]
  · rw [multiplier_product,mul_comm (complexResolvent z hz),shift_resolvent_product,multiplier_one]

theorem complex_resolvent_operator_norm (M : ℕ) (z : ℂ) (hz : z.im≠0) :
    ‖multiplierOperator M (complexResolvent z hz)‖ ≤ |z.im|⁻¹ :=
  (multiplier_operator_norm M _).trans (complex_resolvent_norm z hz)

end UniformLanczos.ActualComplexResolvent20261202
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_memLp
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_ae
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_norm
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_operator_norm
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_product
#print axioms UniformLanczos.ActualComplexResolvent20261202.multiplier_one

#print axioms UniformLanczos.ActualComplexResolvent20261202.complex_shift_lower
#print axioms UniformLanczos.ActualComplexResolvent20261202.complex_shift_ne
#print axioms UniformLanczos.ActualComplexResolvent20261202.complex_resolvent_norm
#print axioms UniformLanczos.ActualComplexResolvent20261202.shift_resolvent_product
#print axioms UniformLanczos.ActualComplexResolvent20261202.complex_resolvent_inverse
#print axioms UniformLanczos.ActualComplexResolvent20261202.complex_resolvent_operator_norm
