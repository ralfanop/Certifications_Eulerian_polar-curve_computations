import UniformLanczos.ActualContinuousMultiplier20261202

noncomputable section
open MeasureTheory Set
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousMultiplier20261202
namespace UniformLanczos.ActualRealResolvent20261202

def shiftFunction (z : ℝ) : C(supportInterval,ℝ) :=
  ⟨fun x => z-(x:ℝ),continuous_const.sub continuous_subtype_val⟩

theorem shift_lower (z : ℝ) (hz : 1 / 2 < |z|) (x : supportInterval) :
    |z| - 1 / 2 ≤ |z - (x : ℝ)| := by
  have h := abs_add_le (z-(x:ℝ)) (x:ℝ)
  rw [sub_add_cancel] at h
  have hx := coordinate_bound x
  rw [Real.norm_eq_abs] at hx
  linarith

theorem shift_ne (z : ℝ) (hz : 1 / 2 < |z|) (x : supportInterval) :
    z-(x:ℝ)≠0 := by
  have h := shift_lower z hz x
  intro he
  rw [he,abs_zero] at h
  linarith

def resolventFunction (z : ℝ) (hz : 1 / 2 < |z|) : C(supportInterval,ℝ) :=
  ⟨fun x => (z-(x:ℝ))⁻¹,
    (continuous_const.sub continuous_subtype_val).inv₀ (shift_ne z hz)⟩

theorem resolvent_point_bound (z : ℝ) (hz : 1 / 2 < |z|) (x : supportInterval) :
    ‖resolventFunction z hz x‖≤ (|z| - 1 / 2)⁻¹ := by
  change ‖(z-(x:ℝ))⁻¹‖≤_
  rw [norm_inv,Real.norm_eq_abs]
  exact (inv_le_inv₀ ((sub_pos.mpr hz).trans_le (shift_lower z hz x)) (sub_pos.mpr hz)).mpr (shift_lower z hz x)

theorem resolventFunction_norm (z : ℝ) (hz : 1 / 2 < |z|) :
    ‖resolventFunction z hz‖≤ (|z| - 1 / 2)⁻¹ := by
  have hp : 0≤ (|z| - 1 / 2)⁻¹ := inv_nonneg.mpr (by linarith)
  apply (ContinuousMap.norm_le (resolventFunction z hz) hp).2
  exact resolvent_point_bound z hz

theorem shift_resolvent_product (z : ℝ) (hz : 1 / 2 < |z|) :
    shiftFunction z*resolventFunction z hz=1 := by
  ext x
  change (z-(x:ℝ))*(z-(x:ℝ))⁻¹=1
  exact mul_inv_cancel₀ (shift_ne z hz x)

/-- Genuine inverse of shifted multiplication, on both sides. -/
theorem real_resolvent_inverse (M : ℕ) (z : ℝ) (hz : 1 / 2 < |z|)
    (v : WeightedH M) :
    multiplierOperator M (shiftFunction z) (multiplierOperator M (resolventFunction z hz) v)=v ∧
    multiplierOperator M (resolventFunction z hz) (multiplierOperator M (shiftFunction z) v)=v := by
  constructor
  · rw [multiplier_product,shift_resolvent_product,multiplier_one]
  · rw [multiplier_product,mul_comm (resolventFunction z hz),shift_resolvent_product,multiplier_one]

theorem real_resolvent_norm (M : ℕ) (z : ℝ) (hz : 1 / 2 < |z|) :
    ‖multiplierOperator M (resolventFunction z hz)‖≤ (|z| - 1 / 2)⁻¹ :=
  (multiplier_operator_norm M _).trans (resolventFunction_norm z hz)

end UniformLanczos.ActualRealResolvent20261202
#print axioms UniformLanczos.ActualRealResolvent20261202.shift_lower
#print axioms UniformLanczos.ActualRealResolvent20261202.shift_ne
#print axioms UniformLanczos.ActualRealResolvent20261202.resolvent_point_bound
#print axioms UniformLanczos.ActualRealResolvent20261202.resolventFunction_norm
#print axioms UniformLanczos.ActualRealResolvent20261202.shift_resolvent_product
#print axioms UniformLanczos.ActualRealResolvent20261202.real_resolvent_inverse
#print axioms UniformLanczos.ActualRealResolvent20261202.real_resolvent_norm
