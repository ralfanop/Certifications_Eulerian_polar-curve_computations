import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500


/- Replayed historical module EWGeodesicEnergy.lean; source-specific matching recorded separately. -/
noncomputable section
namespace M15.Semantic502Batch7.EWGeodesicEnergy

-- The meridional great-circle reduction of dℓ²+R(ℓ)² dΩ².
theorem angular_momentum_derivative (R l v w : ℝ → ℝ) (t p : ℝ)
    (hR : HasDerivAt R p (l t)) (hl : HasDerivAt l (v t) t)
    (hR0 : R (l t) ≠ 0)
    (hw : HasDerivAt w (-2*p/R (l t)*v t*w t) t) :
    HasDerivAt (fun s => (R (l s))^2*w s) 0 t := by
  have hd := ((hR.comp t hl).pow 2).mul hw
  have he : (2*(R (l t))^(2-1)*(p*v t))*w t+
      (R (l t))^2*(-2*p/R (l t)*v t*w t)=0 := by
    norm_num
    field_simp [hR0] <;> ring
  convert hd using 1
  simp only [Function.comp_def, Pi.pow_apply]
  norm_num at he ⊢
  exact he.symm

theorem spatial_energy_derivative (R l v w : ℝ → ℝ) (t p : ℝ)
    (hR : HasDerivAt R p (l t)) (hl : HasDerivAt l (v t) t)
    (hR0 : R (l t) ≠ 0)
    (hv : HasDerivAt v (R (l t)*p*(w t)^2) t)
    (hw : HasDerivAt w (-2*p/R (l t)*v t*w t) t) :
    HasDerivAt (fun s => (v s)^2+(R (l s))^2*(w s)^2) 0 t := by
  have hd := (hv.pow 2).add (((hR.comp t hl).pow 2).mul (hw.pow 2))
  have he : 2*(v t)^(2-1)*(R (l t)*p*(w t)^2)+
      (2*(R (l t))^(2-1)*(p*v t))*(w t)^2+
        (R (l t))^2*(2*(w t)^(2-1)*(-2*p/R (l t)*v t*w t))=0 := by
    norm_num
    field_simp [hR0] <;> ring
  convert hd using 1
  simp only [Function.comp_def, Pi.pow_apply] at *
  linear_combination -he

theorem geodesic_conserved_quantities (R l v w p : ℝ → ℝ)
    (a b : ℝ) (hab : a < b)
    (hR : ∀ x, HasDerivAt R (p x) x)
    (hl : ∀ t, HasDerivAt l (v t) t)
    (hR0 : ∀ t, R (l t) ≠ 0)
    (hv : ∀ t, HasDerivAt v (R (l t)*p (l t)*(w t)^2) t)
    (hw : ∀ t, HasDerivAt w (-2*p (l t)/R (l t)*v t*w t) t) :
    (R (l a))^2*w a=(R (l b))^2*w b ∧
    (v a)^2+(R (l a))^2*(w a)^2=(v b)^2+(R (l b))^2*(w b)^2 := by
  have hJ (t : ℝ) := angular_momentum_derivative R l v w t (p (l t))
    (hR (l t)) (hl t) (hR0 t) (hw t)
  have hE (t : ℝ) := spatial_energy_derivative R l v w t (p (l t))
    (hR (l t)) (hl t) (hR0 t) (hv t) (hw t)
  constructor
  · exact is_const_of_deriv_eq_zero (fun t => (hJ t).differentiableAt)
      (fun t => (hJ t).deriv) a b
  · exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
      (fun t => (hE t).deriv) a b

theorem geodesic_velocity_bounds (a R v w E : ℝ) (ha : 0 < a)
    (hR : a ≤ R) (hE : v^2+R^2*w^2=E) :
    |v| ≤ Real.sqrt E ∧ |w| ≤ Real.sqrt E/a := by
  have hr : 0 < R := ha.trans_le hR
  have he : 0 ≤ E := by rw [← hE]; positivity
  have hv : v^2 ≤ E := by nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg w)]
  have hw : (a*|w|)^2 ≤ E := by
    have hr2 : a^2 ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+a by positivity)]
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg w),sq_nonneg v]
  constructor
  · have hh := Real.sqrt_le_sqrt hv
    simpa [Real.sqrt_sq_eq_abs] using hh
  · apply (le_div_iff₀ ha).2
    have hh := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a*|w|)] at hh
    simpa [mul_comm] using hh

end M15.Semantic502Batch7.EWGeodesicEnergy


#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.angular_momentum_derivative
#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.spatial_energy_derivative
#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.geodesic_conserved_quantities
#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.geodesic_velocity_bounds

namespace M15.Semantic502Batch7.EWGeodesicEnergy
theorem null_energy (R v w E J : ℝ) (hR : R ≠ 0)
    (hJ : J=R^2*w) (hE : v^2+R^2*w^2=E^2) :
    v^2=E^2-J^2/R^2 := by
  rw [hJ]
  field_simp [hR]
  linear_combination R^2 * hE
theorem null_acceleration (R p w E J : ℝ) (hR : R ≠ 0)
    (hE : E ≠ 0) (hJ : J=R^2*w) :
    R*p*w^2/E^2=J^2*p/(E^2*R^3) := by
  rw [hJ]
  field_simp [hR,hE]
  <;> ring
end M15.Semantic502Batch7.EWGeodesicEnergy
#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.null_energy
#print axioms M15.Semantic502Batch7.EWGeodesicEnergy.null_acceleration
