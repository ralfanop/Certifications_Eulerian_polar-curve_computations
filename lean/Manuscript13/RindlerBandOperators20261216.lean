import Manuscript13.MellinPlancherelMultiplier20261124

/-! Actual bounded L² monodromy on the manuscript's angular-frequency
band. The pointwise monodromy and sharp norm are imported, not reproved. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Manuscript13.RindlerBandOperators20261216
noncomputable section
open Manuscript13.MellinRindler20261124 (band multiplier multiplier_pos multiplier_add multiplier_zero multiplier_inverse multiplier_bound)
open Manuscript13.MellinL2LogJacobian20261124 (bandMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124

abbrev BandH := H bandMeasure

theorem rindlerOperator_ae (n : ℤ) (f : BandH) :
    (fun x => rindlerOperator n f x) =ᵐ[bandMeasure]
      (fun x => (multiplier n x : ℂ)*f x) :=
  mulOperator_ae _ _ _ _ _ f

theorem rindler_apply_zero (f : BandH) : rindlerOperator 0 f = f := by
  apply Lp.ext
  filter_upwards [rindlerOperator_ae 0 f] with x hx
  rw [hx,multiplier_zero]
  simp

theorem rindler_apply_add (n m : ℤ) (f : BandH) :
    rindlerOperator (n+m) f = rindlerOperator n (rindlerOperator m f) := by
  apply Lp.ext
  filter_upwards [rindlerOperator_ae (n+m) f,rindlerOperator_ae n (rindlerOperator m f),
    rindlerOperator_ae m f] with x h1 h2 h3
  rw [h1,h2,h3,multiplier_add,Complex.ofReal_mul,mul_assoc]

theorem rindler_apply_inverse (n : ℤ) (f : BandH) :
    rindlerOperator (-n) (rindlerOperator n f) = f := by
  rw [← rindler_apply_add,neg_add_cancel,rindler_apply_zero]

theorem rindler_apply_commute (n m : ℤ) (f : BandH) :
    rindlerOperator n (rindlerOperator m f) = rindlerOperator m (rindlerOperator n f) := by
  rw [← rindler_apply_add,← rindler_apply_add,add_comm]

theorem rindler_operator_identity : rindlerOperator 0 = ContinuousLinearMap.id ℂ BandH := by
  apply ContinuousLinearMap.ext
  intro f
  exact rindler_apply_zero f

theorem rindler_operator_comp (n m : ℤ) :
    rindlerOperator (n+m) = (rindlerOperator n).comp (rindlerOperator m) := by
  apply ContinuousLinearMap.ext
  intro f
  exact rindler_apply_add n m f

def rindlerEquiv (n : ℤ) : BandH ≃L[ℂ] BandH where
  toLinearEquiv :=
    { toLinearMap := (rindlerOperator n).toLinearMap
      invFun := rindlerOperator (-n)
      left_inv := rindler_apply_inverse n
      right_inv := by intro f; simpa using rindler_apply_inverse (-n) f }
  continuous_toFun := (rindlerOperator n).continuous
  continuous_invFun := (rindlerOperator (-n)).continuous

theorem rindlerEquiv_apply (n : ℤ) (f : BandH) : rindlerEquiv n f = rindlerOperator n f := rfl

theorem rindlerEquiv_inverse (n : ℤ) (f : BandH) :
    (rindlerEquiv n).symm f = rindlerOperator (-n) f := rfl

theorem rindler_bijective (n : ℤ) : Function.Bijective (rindlerOperator n) :=
  (rindlerEquiv n).bijective

theorem rindler_norm_upper (n : ℤ) (f : BandH) :
    ‖rindlerOperator n f‖ ≤ Real.exp (Real.pi*|(n : ℝ)|)*‖f‖ := by
  rw [← rindlerOperator_norm n]
  exact ContinuousLinearMap.le_opNorm _ _

theorem rindler_norm_lower (n : ℤ) (f : BandH) :
    Real.exp (-(Real.pi*|(n : ℝ)|))*‖f‖ ≤ ‖rindlerOperator n f‖ := by
  have h := rindler_norm_upper (-n) (rindlerOperator n f)
  rw [rindler_apply_inverse,Int.cast_neg,abs_neg] at h
  rw [Real.exp_neg]
  have hp : 0 < Real.exp (Real.pi*|(n : ℝ)|) := Real.exp_pos _
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hp).2
  simpa only [mul_comm] using h

theorem rindler_inverse_norm (n : ℤ) :
    ‖rindlerOperator (-n)‖ = ‖rindlerOperator n‖ := by
  simp only [rindlerOperator_norm,Int.cast_neg,abs_neg]

theorem rindler_condition_number (n : ℤ) :
    ‖rindlerOperator n‖*‖rindlerOperator (-n)‖ =
      Real.exp (2*Real.pi*|(n : ℝ)|) := by
  rw [rindler_inverse_norm,rindlerOperator_norm,← Real.exp_add]
  congr 1
  ring

theorem rindler_lower_multiplier (n : ℤ) (x : ℝ) (hx : x ∈ band) :
    Real.exp (-(Real.pi*|(n : ℝ)|)) ≤ multiplier n x := by
  have h := multiplier_bound (-n) x hx
  rw [Int.cast_neg,abs_neg] at h
  have hpos := multiplier_pos n x
  have hmul := multiplier_inverse n x
  have he : multiplier (-n) x = (multiplier n x)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hpos.ne').2 (by simpa only [mul_comm] using hmul)
  rw [he] at h
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hpos h

theorem rindler_pointwise_ratio (n m : ℤ) (x : ℝ) :
    multiplier n x / multiplier m x = multiplier (n-m) x := by
  rw [show n-m=n+(-m) by abel,multiplier_add]
  have h := multiplier_inverse m x
  field_simp [(multiplier_pos m x).ne']
  rw [mul_assoc, h, mul_one]

theorem rindler_reflection (n : ℤ) (x : ℝ) :
    multiplier n (-x) = multiplier (-n) x := by
  unfold multiplier
  push_cast
  congr 1
  ring

theorem rindler_right_endpoint (n : ℤ) :
    multiplier n (1/2) = Real.exp (-(Real.pi*(n : ℝ))) := by
  unfold multiplier
  congr 1
  ring

theorem rindler_left_endpoint (n : ℤ) :
    multiplier n (-(1/2)) = Real.exp (Real.pi*(n : ℝ)) := by
  unfold multiplier
  congr 1
  ring

theorem rindler_power (n : ℤ) (k : ℕ) (f : BandH) :
    ((rindlerOperator n)^k) f = rindlerOperator ((k : ℤ)*n) f := by
  induction k with
  | zero => simp [rindler_operator_identity]
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,← rindler_apply_add]
    congr 2
    push_cast
    ring

theorem rindler_difference_estimate (n m : ℤ) (f : BandH) :
    ‖rindlerOperator n f-rindlerOperator m f‖ ≤
      (Real.exp (Real.pi*|(n : ℝ)|)+Real.exp (Real.pi*|(m : ℝ)|))*‖f‖ := by
  calc
    _ ≤ ‖rindlerOperator n f‖+‖rindlerOperator m f‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (rindler_norm_upper n f) (rindler_norm_upper m f)

theorem rindler_norm_strictly_expands (n : ℤ) (hn : n ≠ 0) :
    1 < ‖rindlerOperator n‖ := by
  rw [rindlerOperator_norm,← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  exact mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hn))

theorem rindler_norm_eq_one_iff (n : ℤ) : ‖rindlerOperator n‖ = 1 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh := rindler_norm_strictly_expands n hn
    rw [h] at hh
    exact (lt_irrefl _ hh)
  · rintro rfl
    simp [rindlerOperator_norm]

end
end Manuscript13.RindlerBandOperators20261216
#print axioms Manuscript13.RindlerBandOperators20261216.BandH
#print axioms Manuscript13.RindlerBandOperators20261216.rindlerOperator_ae
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_apply_zero
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_apply_add
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_apply_inverse
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_apply_commute
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_operator_identity
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_operator_comp
#print axioms Manuscript13.RindlerBandOperators20261216.rindlerEquiv
#print axioms Manuscript13.RindlerBandOperators20261216.rindlerEquiv_apply
#print axioms Manuscript13.RindlerBandOperators20261216.rindlerEquiv_inverse
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_bijective
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_norm_upper
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_norm_lower
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_inverse_norm
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_condition_number
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_lower_multiplier
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_pointwise_ratio
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_reflection
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_right_endpoint
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_left_endpoint
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_power
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_difference_estimate
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_norm_strictly_expands
#print axioms Manuscript13.RindlerBandOperators20261216.rindler_norm_eq_one_iff
