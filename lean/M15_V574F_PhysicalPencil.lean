import M15_V574D_SignedTrace
import M15_V574F_NullTransfer
import M15_V574F_ModulatedPencil

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (base : Profile)
local notation "H" => Ltwo base.measure
local notation "Op" => H →L[ℂ] H
local notation "K" => physicalBoundedKernel k base
local notation "L" => fun σ z => modKernel k (scaledWeight k base σ z) (scaledWeight_cont k base σ z) (scaledBound k σ z) (scaledWeight_norm k base σ z)

theorem gauge_norm (x : ℝ) : ‖gauge k x‖ = Real.exp (-k.q.im*x) := phase_norm_formula k x

theorem gauge_inv_norm (x : ℝ) : ‖(gauge k x)⁻¹‖ = Real.exp (k.q.im*x) := by
  rw [norm_inv,gauge_norm,← Real.exp_neg]
  congr 1
  ring

theorem gauge_meas : StronglyMeasurable (gauge k) := by
  apply Continuous.stronglyMeasurable
  unfold gauge
  fun_prop

theorem gauge_inv_meas : StronglyMeasurable (fun x => (gauge k x)⁻¹) := by
  apply Continuous.stronglyMeasurable
  simp only [gauge,← Complex.exp_neg]
  fun_prop

theorem physical_mod_null (σ : ℝ) (z : ℂ) :
    (∃ f : H, f ≠ 0 ∧ (1+(K σ z).op base.measure : Op) f = 0) ↔
    (∃ g : H, g ≠ 0 ∧ (1+(L σ z).op base.measure : Op) g = 0) := by
  constructor
  · rintro ⟨f,hf,hker⟩
    obtain ⟨n,hK,hL⟩ := cutKernel_small base.measure (K σ z) (L σ z)
      (fun n => Ioi (n:ℝ)) (fun _ => measurableSet_Ioi) (tail_mass_right base.measure)
    apply null_transfer base.measure (K σ z) (L σ z) (gauge k) (gauge_ne k)
      (physical_mod_gauge k base σ z) (Ioi (n:ℝ)) measurableSet_Ioi
      (gauge_meas k) (gauge_inv_meas k) 1 (Real.exp (k.q.im*n)) zero_le_one
      (Real.exp_pos _).le _ _ hK hL f hf hker
    · intro x hx
      rw [gauge_norm,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k.im_nonneg) ((Nat.cast_nonneg n).trans (le_of_lt hx))
    · intro x hx
      rw [gauge_inv_norm,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hx) k.im_nonneg
  · rintro ⟨g,hg,hker⟩
    obtain ⟨n,hL,hK⟩ := cutKernel_small base.measure (L σ z) (K σ z)
      (fun n => Iio (-(n:ℝ))) (fun _ => measurableSet_Iio) (tail_mass_left base.measure)
    have hrev : ∀ x y, (K σ z).k x y = ((gauge k x)⁻¹)⁻¹*(L σ z).k x y*(gauge k y)⁻¹ := by
      intro x y
      rw [physical_mod_gauge k base σ z,inv_inv]
      field_simp [gauge_ne]
    apply null_transfer base.measure (L σ z) (K σ z) (fun x => (gauge k x)⁻¹)
      (fun x => inv_ne_zero (gauge_ne k x)) hrev (Iio (-(n:ℝ))) measurableSet_Iio
      (gauge_inv_meas k) (by simpa only [inv_inv] using gauge_meas k) 1
      (Real.exp (k.q.im*n)) zero_le_one (Real.exp_pos _).le _ _ hL hK g hg hker
    · intro x hx
      rw [gauge_inv_norm,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos k.im_nonneg (hx.le.trans (neg_nonpos.mpr (Nat.cast_nonneg n)))
    · intro x hx
      rw [inv_inv,gauge_norm,Real.exp_le_exp]
      have hh : -(n:ℝ) ≤ x := le_of_not_gt hx
      nlinarith [mul_le_mul_of_nonneg_left hh k.im_nonneg]

theorem physical_pencil_unit_iff_det_upper (hi : 0 < k.q.im) (σ : ℝ) (z : ℂ) :
    IsUnit (1+physicalOperator k base σ z : Op) ↔ determinant k base σ z ≠ 0 := by
  have hnK := physicalOperator_nuclear k base σ z
  have hnL := modKernel_nuclear k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z) hi base.measure_firstMoment
  have h := (nuclear_not_unit_iff_null _ hnK).trans ((physical_mod_null k base σ z).trans (nuclear_not_unit_iff_null _ hnL).symm)
  have he : IsUnit (1+physicalOperator k base σ z : Op) ↔ IsUnit (1+(L σ z).op base.measure : Op) := by
    simpa only [not_not] using not_congr h
  exact he.trans (mod_pencil_unit_iff_det k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z))

theorem physical_pencil_unit_iff_det (σ : ℝ) (z : ℂ) :
    IsUnit (1+physicalOperator k base σ z : Op) ↔ determinant k base σ z ≠ 0 := by
  by_cases hi : 0 < k.q.im
  · exact physical_pencil_unit_iff_det_upper k base hi σ z
  · have hz : k.q.im = 0 := le_antisymm (le_of_not_gt hi) k.im_nonneg
    have hq : (k.q.re:ℂ) = k.q := by apply Complex.ext <;> simp [hz]
    have hr : k.q.re ≠ 0 := by
      intro h
      apply k.nonzero
      rw [← hq,h,Complex.ofReal_zero]
    have he : k = realWave k.q.re hr := by
      cases k
      simp only [realWave]
      congr
      exact hq.symm
    conv_lhs => rw [he,realWave_operator]
    conv_rhs => rw [he,realWave_det]
    exact Parametric.General.signedPhysicalPencil_unit_iff_det base _ _ σ z

theorem physical_pencil_unit_iff_wronskian (σ : ℝ) (z : ℂ) (x : ℝ) :
    IsUnit (1+physicalOperator k base σ z : Op) ↔ wronskian k base σ z x ≠ 0 := by
  rw [physical_pencil_unit_iff_det,wronskian_identity]
  simp [k.nonzero]

theorem physical_pencil_null_iff_wronskian_zero (σ : ℝ) (z : ℂ) (x : ℝ) :
    (∃ f : H, f ≠ 0 ∧ (1+physicalOperator k base σ z : Op) f = 0) ↔
    wronskian k base σ z x = 0 := by
  rw [← nuclear_not_unit_iff_null _ (physicalOperator_nuclear k base σ z),physical_pencil_unit_iff_wronskian k base σ z x,not_ne_iff]

end M15.Jost522.Fredholm.ComplexWave
